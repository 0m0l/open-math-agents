import OMAStatements.S_mo_150524

/-!
Proof for MathOverflow 150524: the probability tends to `1`.

Write `D = 2^n`, so the box `I = (-D, D)` is `{0}` together with the pairs `{y, y + D}` for
`-D < y < 0`. If a random `n`-subset `S ⊆ I` has a nonempty subset `T` summing to `b`, then either
`S` contains `0` or a whole pair (probability `O(n^2 / 2^n)`), or `T` is clean. For a clean
`r`-set `T`, map `x ↦ low x` (`x` or `x - D`); then `T` is determined by `R = low(T)` and the
low image `H` of its positive part, and `ΣT = ΣR + D |H|`. So the clean `r`-sets with sum `b`
number at most `C(r, ⌊r/2⌋) · #{R : D ∣ b - ΣR}`, and double counting gives
`r · #{R : D ∣ b - ΣR} ≤ C(D - 1, r - 1)`. A union bound, `C(m, k) 2^k ≤ C(2m, k)`,
`C(r, ⌊r/2⌋)^2 (r + 1) ≤ 4^r` and Cauchy–Schwarz then bound the failure probability by
`n (n + 1) / 2^n + 2 √(2 / (n + 1))`, which tends to `0`.
-/

open OMA.S_mo_150524

namespace OMA.P_mo_150524

open Finset

variable {D : ℤ}

/-- Low representative: `x` if `x < 0`, else `x - D`. -/
def low (D x : ℤ) : ℤ := if x < 0 then x else x - D

/-- A set is clean if it avoids `0` and contains no pair `{y, y + D}`. -/
def Clean (D : ℤ) (T : Finset ℤ) : Prop := (0 : ℤ) ∉ T ∧ ∀ y ∈ T, y + D ∉ T

/-- Rebuild a clean set from its low image `R` and the low image `H` of its positive part. -/
def build (D : ℤ) (R H : Finset ℤ) : Finset ℤ := (R \ H) ∪ H.image (· + D)

lemma low_injOn {T : Finset ℤ} (hT : Clean D T) : Set.InjOn (low D) T := by
  intro x hx x' hx' h
  simp only [low] at h
  split_ifs at h with h1 h2 h2
  · exact h
  · exact absurd (show x + D ∈ T by rw [h]; simpa using hx') (hT.2 x hx)
  · exact absurd (show x' + D ∈ T by rw [← h]; simpa using hx) (hT.2 x' hx')
  · linarith

lemma low_mem {x : ℤ} (hx : x ∈ Ioo (-D) D) (h0 : x ≠ 0) : low D x ∈ Ioo (-D) 0 := by
  rw [mem_Ioo] at hx ⊢
  unfold low
  split_ifs with h
  · exact ⟨hx.1, h⟩
  · have : 0 < x := lt_of_le_of_ne (not_lt.1 h) (Ne.symm h0)
    constructor <;> linarith

lemma build_eq {T : Finset ℤ} (hT : Clean D T) :
    build D (T.image (low D)) ((T.filter (0 < ·)).image (low D)) = T := by
  ext x
  simp only [build, mem_union, mem_sdiff, mem_image, mem_filter]
  constructor
  · rintro (⟨⟨x', hx', rfl⟩, hn⟩ | ⟨h, ⟨x', ⟨hx', hpos⟩, rfl⟩, rfl⟩)
    · by_cases hneg : x' < 0
      · simp [low, hneg, hx']
      · exfalso
        have hpos : 0 < x' := lt_of_le_of_ne (not_lt.1 hneg) (fun h => hT.1 (h ▸ hx'))
        exact hn ⟨x', ⟨hx', hpos⟩, rfl⟩
    · simp [low, not_lt.2 hpos.le, hx']
  · intro hx
    by_cases hneg : x < 0
    · left
      refine ⟨⟨x, hx, by simp [low, hneg]⟩, ?_⟩
      rintro ⟨x', ⟨hx', hpos⟩, hlow⟩
      simp only [low, not_lt.2 hpos.le, if_false] at hlow
      exact hT.2 x hx (by rw [← hlow]; simpa using hx')
    · right
      have hpos : 0 < x := lt_of_le_of_ne (not_lt.1 hneg) (fun h => hT.1 (h ▸ hx))
      exact ⟨x - D, ⟨x, ⟨hx, hpos⟩, by simp [low, hneg]⟩, by ring⟩

lemma sum_eq {T : Finset ℤ} (hT : Clean D T) :
    T.sum id = (T.image (low D)).sum id + D * ((T.filter (0 < ·)).image (low D)).card := by
  rw [sum_image (low_injOn hT), card_image_of_injOn ((low_injOn hT).mono (filter_subset _ _))]
  have : ∀ x ∈ T, id x = low D x + D * (if 0 < x then 1 else 0) := by
    intro x hx
    by_cases hneg : x < 0
    · simp [low, hneg, not_lt.2 hneg.le]
    · have hpos : 0 < x := lt_of_le_of_ne (not_lt.1 hneg) (fun h => hT.1 (h ▸ hx))
      simp [low, hneg, hpos]
  rw [sum_congr rfl this, sum_add_distrib, ← mul_sum, sum_boole]
  simp

/-- Double counting: few `r`-subsets of `L` have a prescribed sum modulo `D`. -/
lemma card_cong_le (b : ℤ) (r : ℕ) :
    r * ((Ioo (-D) 0).powersetCard r |>.filter (fun R => D ∣ b - R.sum id)).card ≤
      (Ioo (-D) 0).card.choose (r - 1) := by
  set Cong := ((Ioo (-D) 0).powersetCard r).filter (fun R => D ∣ b - R.sum id)
  have hsig : (Cong.sigma (fun R => R)).card = r * Cong.card := by
    rw [card_sigma, sum_const_nat (m := r)]
    · ring
    · intro R hR
      exact (mem_powersetCard.1 (mem_filter.1 hR).1).2
  rw [← hsig, ← card_powersetCard]
  refine card_le_card_of_injOn (fun p => p.1.erase p.2) ?_ ?_
  · intro p hp
    rw [mem_coe, mem_sigma] at hp
    have hR := mem_powersetCard.1 (mem_filter.1 hp.1).1
    rw [mem_coe, mem_powersetCard]
    exact ⟨(erase_subset _ _).trans hR.1, by rw [card_erase_of_mem hp.2, hR.2]⟩
  · rintro ⟨R, p⟩ hp ⟨R', p'⟩ hp' heq
    simp only [mem_coe, mem_sigma] at hp hp'
    simp only at heq
    have hR := mem_filter.1 hp.1
    have hR' := mem_filter.1 hp'.1
    have hpL : p ∈ Ioo (-D) 0 := (mem_powersetCard.1 hR.1).1 hp.2
    have hpL' : p' ∈ Ioo (-D) 0 := (mem_powersetCard.1 hR'.1).1 hp'.2
    have e1 := sum_erase_add R id hp.2
    have e2 := sum_erase_add R' id hp'.2
    rw [heq] at e1
    have hdiv : D ∣ p - p' := by
      have h1 := hR.2
      have h2 := hR'.2
      rw [← e1] at h1
      rw [← e2] at h2
      obtain ⟨k1, hk1⟩ := h1
      obtain ⟨k2, hk2⟩ := h2
      simp only [id] at hk1 hk2
      exact ⟨k2 - k1, by rw [mul_sub]; linarith⟩
    rw [mem_Ioo] at hpL hpL'
    have hpp : p = p' := by
      have := Int.eq_zero_of_abs_lt_dvd hdiv (by rw [abs_lt]; constructor <;> linarith)
      linarith
    subst hpp
    have : R = R' := by rw [← insert_erase hp.2, heq, insert_erase hp'.2]
    subst this
    rfl


instance (D : ℤ) (T : Finset ℤ) : Decidable (Clean D T) := by unfold Clean; infer_instance

/-- The clean `r`-subsets of `(-D, D)` with sum `b`. -/
noncomputable def CS (D b : ℤ) (r : ℕ) : Finset (Finset ℤ) :=
  ((Ioo (-D) D).powersetCard r).filter (fun T => Clean D T ∧ T.sum id = b)

lemma fiber_le (hD : 0 < D) (b : ℤ) (r : ℕ) (R : Finset ℤ) (hR : R.card = r) :
    ((CS D b r).filter (fun T => T.image (low D) = R)).card ≤
      if D ∣ b - R.sum id then r.choose (r / 2) else 0 := by
  set F := (CS D b r).filter (fun T => T.image (low D) = R) with hFdef
  have hmem : ∀ T ∈ F, Clean D T ∧ T.sum id = b ∧ T.image (low D) = R := by
    intro T hT
    rw [hFdef, mem_filter, CS, mem_filter] at hT
    exact ⟨hT.1.2.1, hT.1.2.2, hT.2⟩
  have key : ∀ T ∈ F, D * (((T.filter (0 < ·)).image (low D)).card : ℤ) = b - R.sum id := by
    intro T hT
    obtain ⟨hc, hs, hi⟩ := hmem T hT
    have := sum_eq hc
    rw [hs, hi] at this
    linarith
  rcases F.eq_empty_or_nonempty with hF | ⟨T0, hT0⟩
  · rw [hF, card_empty]; exact Nat.zero_le _
  set m := ((T0.filter (0 < ·)).image (low D)).card with hm
  have hdvd : D ∣ b - R.sum id := ⟨m, (key T0 hT0).symm⟩
  rw [if_pos hdvd]
  calc F.card ≤ (R.powersetCard m).card := by
        refine card_le_card_of_injOn (fun T => (T.filter (0 < ·)).image (low D)) ?_ ?_
        · intro T hT
          rw [mem_coe] at hT
          rw [mem_coe, mem_powersetCard]
          refine ⟨?_, ?_⟩
          · rw [← (hmem T hT).2.2]
            exact image_subset_image (filter_subset _ _)
          · have h1 := key T hT
            have h2 := key T0 hT0
            rw [← h2] at h1
            exact_mod_cast mul_left_cancel₀ hD.ne' h1
        · intro T hT T' hT' heq
          rw [mem_coe] at hT hT'
          simp only at heq
          rw [← build_eq (hmem T hT).1, ← build_eq (hmem T' hT').1, (hmem T hT).2.2,
            (hmem T' hT').2.2, heq]
    _ = r.choose m := by rw [card_powersetCard, hR]
    _ ≤ r.choose (r / 2) := Nat.choose_le_middle m r

lemma card_clean_le (hD : 0 < D) (b : ℤ) (r : ℕ) :
    r * (CS D b r).card ≤ (Ioo (-D) 0).card.choose (r - 1) * r.choose (r / 2) := by
  have hmaps : ∀ T ∈ CS D b r, T.image (low D) ∈ (Ioo (-D) 0).powersetCard r := by
    intro T hT
    rw [CS, mem_filter, mem_powersetCard] at hT
    rw [mem_powersetCard]
    refine ⟨?_, ?_⟩
    · intro y hy
      rw [mem_image] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      exact low_mem (hT.1.1 hx) (fun h => hT.2.1.1 (h ▸ hx))
    · rw [card_image_of_injOn (low_injOn hT.2.1), hT.1.2]
  have h1 : (CS D b r).card ≤
      (((Ioo (-D) 0).powersetCard r).filter (fun R => D ∣ b - R.sum id)).card *
        r.choose (r / 2) := by
    rw [card_eq_sum_card_fiberwise hmaps]
    calc ∑ R ∈ (Ioo (-D) 0).powersetCard r,
          ((CS D b r).filter (fun T => T.image (low D) = R)).card
        ≤ ∑ R ∈ (Ioo (-D) 0).powersetCard r,
          (if D ∣ b - R.sum id then r.choose (r / 2) else 0) := by
          refine sum_le_sum fun R hR => fiber_le hD b r R (mem_powersetCard.1 hR).2
      _ = _ := by rw [sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul]
  calc r * (CS D b r).card ≤ r * ((((Ioo (-D) 0).powersetCard r).filter
        (fun R => D ∣ b - R.sum id)).card * r.choose (r / 2)) := Nat.mul_le_mul_left r h1
    _ = (r * (((Ioo (-D) 0).powersetCard r).filter
        (fun R => D ∣ b - R.sum id)).card) * r.choose (r / 2) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (card_cong_le b r)


lemma card_superset_le (I T : Finset ℤ) (hT : T ⊆ I) (n : ℕ) :
    ((I.powersetCard n).filter (fun S => T ⊆ S)).card ≤ (I.card - T.card).choose (n - T.card) := by
  rw [← card_sdiff_of_subset hT, ← card_powersetCard]
  refine card_le_card_of_injOn (fun S => S \ T) ?_ ?_
  · intro S hS
    rw [mem_coe, mem_filter, mem_powersetCard] at hS
    rw [mem_coe, mem_powersetCard]
    exact ⟨sdiff_subset_sdiff hS.1.1 le_rfl, by rw [card_sdiff_of_subset hS.2, hS.1.2]⟩
  · intro S hS S' hS' h
    rw [mem_coe, mem_filter] at hS hS'
    simp only at h
    rw [← sdiff_union_of_subset hS.2, ← sdiff_union_of_subset hS'.2, h]

lemma two_pow_mul_choose_le (m : ℕ) : ∀ k : ℕ, m.choose k * 2 ^ k ≤ (2 * m).choose k
  | 0 => by simp
  | k + 1 => by
    have ih := two_pow_mul_choose_le m k
    have h1 := Nat.choose_succ_right_eq m k
    have h2 := Nat.choose_succ_right_eq (2 * m) k
    have hk : 0 < k + 1 := Nat.succ_pos k
    refine Nat.le_of_mul_le_mul_right ?_ hk
    calc m.choose (k + 1) * 2 ^ (k + 1) * (k + 1) = (m.choose (k + 1) * (k + 1)) * 2 ^ k * 2 := by
          ring
      _ = m.choose k * (m - k) * 2 ^ k * 2 := by rw [h1]
      _ = (m.choose k * 2 ^ k) * (2 * (m - k)) := by ring
      _ ≤ (2 * m).choose k * (2 * m - k) :=
          Nat.mul_le_mul ih (by omega)
      _ = (2 * m).choose (k + 1) * (k + 1) := h2.symm

lemma key_nat_ineq (M n r : ℕ) (hr : 1 ≤ r) (hrn : r ≤ n) :
    M.choose (r - 1) * 2 ^ (r - 1) * (2 * M + 1 - r).choose (n - r) * (2 * M + 1) ≤
      r * (2 * M + 1).choose n * n.choose r := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have h1 := two_pow_mul_choose_le M s
  have h2 := Nat.add_one_mul_choose_eq (2 * M) s
  have h3 := Nat.choose_mul (n := 2 * M + 1) (k := n) (s := s + 1) hrn
  calc M.choose s * 2 ^ s * (2 * M + 1 - (s + 1)).choose (n - (s + 1)) * (2 * M + 1)
      ≤ (2 * M).choose s * (2 * M + 1 - (s + 1)).choose (n - (s + 1)) * (2 * M + 1) := by
        gcongr
    _ = ((2 * M + 1) * (2 * M).choose s) * (2 * M + 1 - (s + 1)).choose (n - (s + 1)) := by ring
    _ = (s + 1) * ((2 * M + 1).choose (s + 1) * (2 * M + 1 - (s + 1)).choose (n - (s + 1))) := by
        rw [h2]; ring
    _ = (s + 1) * (2 * M + 1).choose n * n.choose (s + 1) := by rw [← h3]; ring

lemma central_sq_le (m : ℕ) : (Nat.centralBinom m) ^ 2 * (2 * m + 1) ≤ 16 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := Nat.succ_mul_centralBinom_succ m
    have hpos : 0 < (m + 1) ^ 2 := by positivity
    refine Nat.le_of_mul_le_mul_left ?_ hpos
    calc (m + 1) ^ 2 * ((Nat.centralBinom (m + 1)) ^ 2 * (2 * (m + 1) + 1))
        = ((m + 1) * Nat.centralBinom (m + 1)) ^ 2 * (2 * m + 3) := by ring
      _ = (2 * (2 * m + 1) * Nat.centralBinom m) ^ 2 * (2 * m + 3) := by rw [h]
      _ = (4 * (2 * m + 1) * (2 * m + 3)) * ((Nat.centralBinom m) ^ 2 * (2 * m + 1)) := by ring
      _ ≤ (4 * (2 * m + 1) * (2 * m + 3)) * 16 ^ m := Nat.mul_le_mul_left _ ih
      _ ≤ (16 * (m + 1) ^ 2) * 16 ^ m := Nat.mul_le_mul_right _ (by nlinarith)
      _ = (m + 1) ^ 2 * 16 ^ (m + 1) := by ring

lemma middle_sq_le (r : ℕ) : (r.choose (r / 2)) ^ 2 * (r + 1) ≤ 4 ^ r := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' r
  · have : 2 * m / 2 = m := by omega
    rw [this, ← Nat.centralBinom_eq_two_mul_choose, pow_mul]
    simpa using central_sq_le m
  · have hm : (2 * m + 1) / 2 = m := by omega
    rw [hm]
    have h1 := Nat.add_one_mul_choose_eq (2 * m) m
    have hsym : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := by
      rw [Nat.choose_symm_of_eq_add]; ring
    rw [hsym] at h1
    have hc := central_sq_le m
    rw [Nat.centralBinom_eq_two_mul_choose] at hc
    have hpos : 0 < (m + 1) ^ 2 := by positivity
    refine Nat.le_of_mul_le_mul_left ?_ hpos
    calc (m + 1) ^ 2 * ((2 * m + 1).choose m ^ 2 * (2 * m + 1 + 1))
        = ((2 * m + 1).choose m * (m + 1)) ^ 2 * (2 * m + 2) := by ring
      _ = ((2 * m + 1) * (2 * m).choose m) ^ 2 * (2 * m + 2) := by rw [h1]
      _ = ((2 * m).choose m ^ 2 * (2 * m + 1)) * ((2 * m + 1) * (2 * m + 2)) := by ring
      _ ≤ 16 ^ m * ((2 * m + 1) * (2 * m + 2)) := Nat.mul_le_mul_right _ hc
      _ ≤ 16 ^ m * (4 * (m + 1) ^ 2) := Nat.mul_le_mul_left _ (by nlinarith)
      _ = (m + 1) ^ 2 * 4 ^ (2 * m + 1) := by
          rw [show (4 : ℕ) ^ (2 * m + 1) = 16 ^ m * 4 by rw [pow_succ, pow_mul]; norm_num]; ring


lemma card_L (n : ℕ) : (Ioo (-(2 ^ n : ℤ)) 0).card = 2 ^ n - 1 := by
  rw [Int.card_Ioo]
  have : (0 : ℤ) - -2 ^ n - 1 = ((2 ^ n - 1 : ℕ) : ℤ) := by
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    push_cast [Nat.cast_sub h1]; ring
  rw [this, Int.toNat_natCast]

lemma card_box (n : ℕ) : (OMA.S_mo_150524.box n).card = 2 * (2 ^ n - 1) + 1 := by
  rw [OMA.S_mo_150524.box, Int.card_Ioo]
  have : (2 : ℤ) ^ n - -2 ^ n - 1 = ((2 * (2 ^ n - 1) + 1 : ℕ) : ℤ) := by
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    push_cast [Nat.cast_sub h1]; ring
  rw [this, Int.toNat_natCast]

lemma bad_card_le (n : ℕ) (b : ℤ) :
    (((OMA.S_mo_150524.box n).powersetCard n).filter (fun S => HasSubsetSum S b)).card ≤
      ((OMA.S_mo_150524.box n).card - 1).choose (n - 1) + (2 ^ n - 1) * ((OMA.S_mo_150524.box n).card - 2).choose (n - 2) +
        ∑ r ∈ Icc 1 n, (CS (2 ^ n) b r).card * ((OMA.S_mo_150524.box n).card - r).choose (n - r) := by
  set D : ℤ := 2 ^ n with hD
  have hDpos : 0 < D := by positivity
  set Ω := (OMA.S_mo_150524.box n).powersetCard n with hΩ
  set A0 := Ω.filter (fun S => ({0} : Finset ℤ) ⊆ S)
  set A1 := (Ioo (-D) 0).biUnion (fun y => Ω.filter (fun S => ({y, y + D} : Finset ℤ) ⊆ S))
  set A2 := (Icc 1 n).biUnion (fun r => (CS D b r).biUnion (fun T => Ω.filter (fun S => T ⊆ S)))
  have hsub : Ω.filter (fun S => HasSubsetSum S b) ⊆ A0 ∪ A1 ∪ A2 := by
    intro S hS
    rw [mem_filter] at hS
    obtain ⟨hSΩ, T, hTS, hTne, hsum⟩ := hS
    rw [mem_powerset] at hTS
    have hSI : S ⊆ OMA.S_mo_150524.box n := (mem_powersetCard.1 hSΩ).1
    by_cases h0 : (0 : ℤ) ∈ T
    · refine mem_union_left _ (mem_union_left _ ?_)
      exact mem_filter.2 ⟨hSΩ, by simpa using hTS h0⟩
    by_cases hp : ∃ y ∈ T, y + D ∈ T
    · obtain ⟨y, hy, hyD⟩ := hp
      refine mem_union_left _ (mem_union_right _ ?_)
      have hyI := hSI (hTS hy)
      have hyDI := hSI (hTS hyD)
      rw [OMA.S_mo_150524.box, mem_Ioo] at hyI hyDI
      rw [mem_biUnion]
      refine ⟨y, mem_Ioo.2 ⟨hyI.1, by linarith [hyDI.2]⟩, mem_filter.2 ⟨hSΩ, ?_⟩⟩
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hTS hy
      · exact hTS hyD
    · simp only [not_exists, not_and] at hp
      refine mem_union_right _ ?_
      rw [mem_biUnion]
      have hcard : T.card ≤ n := (card_le_card hTS).trans (mem_powersetCard.1 hSΩ).2.le
      refine ⟨T.card, mem_Icc.2 ⟨hTne.card_pos, hcard⟩, ?_⟩
      rw [mem_biUnion]
      refine ⟨T, ?_, mem_filter.2 ⟨hSΩ, hTS⟩⟩
      rw [CS, mem_filter, mem_powersetCard]
      exact ⟨⟨hTS.trans hSI, rfl⟩, ⟨h0, hp⟩, hsum⟩
  refine (card_le_card hsub).trans ?_
  refine (card_union_le _ _).trans (add_le_add ((card_union_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · have h0I : ({0} : Finset ℤ) ⊆ OMA.S_mo_150524.box n := by
      intro z hz; rw [mem_singleton] at hz; subst hz; rw [OMA.S_mo_150524.box, mem_Ioo]
      exact ⟨neg_lt_zero.2 (by positivity), by positivity⟩
    have := card_superset_le (OMA.S_mo_150524.box n) {0} h0I n
    rwa [card_singleton] at this
  · refine (card_biUnion_le).trans ?_
    rw [← card_L n, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun y hy => ?_
    rw [mem_Ioo] at hy
    have hyI : ({y, y + D} : Finset ℤ) ⊆ OMA.S_mo_150524.box n := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rw [OMA.S_mo_150524.box, mem_Ioo]
      rcases hz with rfl | rfl <;> constructor <;> linarith
    have hc : ({y, y + D} : Finset ℤ).card = 2 := card_pair (by linarith)
    have := card_superset_le (OMA.S_mo_150524.box n) {y, y + D} hyI n
    rwa [hc] at this
  · refine (card_biUnion_le).trans (sum_le_sum fun r hr => ?_)
    refine (card_biUnion_le).trans ?_
    rw [← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun T hT => ?_
    rw [CS, mem_filter, mem_powersetCard] at hT
    have := card_superset_le (OMA.S_mo_150524.box n) T hT.1.1 n
    rwa [hT.1.2] at this

lemma choose_half_sq_le (r : ℕ) :
    ((r.choose (r / 2) : ℝ) / 2 ^ r) ^ 2 ≤ 1 / (r + 1) := by
  have h := middle_sq_le r
  have h' : ((r.choose (r / 2) : ℝ)) ^ 2 * (r + 1) ≤ (4 : ℝ) ^ r := by exact_mod_cast h
  rw [div_pow, show ((2 : ℝ) ^ r) ^ 2 = 4 ^ r by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

lemma sum_choose_div_le (n : ℕ) :
    ∑ r ∈ range (n + 1), (n.choose r : ℝ) / (r + 1) ≤ 2 ^ (n + 1) / (n + 1) := by
  have h1 : ∀ r ∈ range (n + 1), (n.choose r : ℝ) / (r + 1) = ((n + 1).choose (r + 1) : ℝ) / (n + 1) := by
    intro r _
    have := Nat.add_one_mul_choose_eq n r
    rw [div_eq_div_iff (by positivity) (by positivity)]
    exact_mod_cast (by linarith [this] : n.choose r * (n + 1) = (n + 1).choose (r + 1) * (r + 1))
  rw [sum_congr rfl h1, ← sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h2 : ∑ r ∈ range (n + 1), ((n + 1).choose (r + 1) : ℝ) ≤ ∑ k ∈ range (n + 2), ((n + 1).choose k : ℝ) := by
    rw [sum_range_succ' (fun k => ((n + 1).choose k : ℝ))]
    simp
  have h3 : ∑ k ∈ range (n + 2), ((n + 1).choose k : ℝ) = 2 ^ (n + 1) := by
    exact_mod_cast Nat.sum_range_choose (n + 1)
  linarith

lemma sum_beta_le (n : ℕ) :
    ∑ r ∈ range (n + 1), (n.choose r : ℝ) * ((r.choose (r / 2) : ℝ) / 2 ^ r) ≤
      2 ^ n * Real.sqrt (2 / (n + 1)) := by
  set β : ℕ → ℝ := fun r => (r.choose (r / 2) : ℝ) / 2 ^ r
  have hcs := sum_mul_sq_le_sq_mul_sq (range (n + 1)) (fun r => Real.sqrt (n.choose r))
    (fun r => Real.sqrt (n.choose r) * β r)
  have e1 : ∀ r, Real.sqrt (n.choose r) * (Real.sqrt (n.choose r) * β r) = n.choose r * β r := by
    intro r; rw [← mul_assoc, Real.mul_self_sqrt (by positivity)]
  have e2 : ∀ r, Real.sqrt (n.choose r) ^ 2 = n.choose r := fun r => Real.sq_sqrt (by positivity)
  simp only [e1, mul_pow, e2] at hcs
  have hA : ∑ r ∈ range (n + 1), (n.choose r : ℝ) = 2 ^ n := by exact_mod_cast Nat.sum_range_choose n
  have hB : ∑ r ∈ range (n + 1), (n.choose r : ℝ) * β r ^ 2 ≤ 2 ^ (n + 1) / (n + 1) := by
    refine le_trans (sum_le_sum fun r _ => ?_) (sum_choose_div_le n)
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (choose_half_sq_le r) (by positivity)
  rw [hA] at hcs
  have hsq : (∑ r ∈ range (n + 1), (n.choose r : ℝ) * β r) ^ 2 ≤ ((2 : ℝ) ^ n) ^ 2 * (2 / (n + 1)) := by
    calc _ ≤ 2 ^ n * ∑ r ∈ range (n + 1), (n.choose r : ℝ) * β r ^ 2 := hcs
      _ ≤ 2 ^ n * (2 ^ (n + 1) / (n + 1)) := by gcongr
      _ = ((2 : ℝ) ^ n) ^ 2 * (2 / (n + 1)) := by rw [pow_succ]; ring
  have := Real.abs_le_sqrt hsq
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)] at this
  exact (le_abs_self _).trans this


lemma bad_ratio (n : ℕ) (hn : 2 ≤ n) (b : ℤ) :
    ((((OMA.S_mo_150524.box n).powersetCard n).filter (fun S => HasSubsetSum S b)).card : ℝ) /
        ((OMA.S_mo_150524.box n).powersetCard n).card ≤
      n * (n + 1) / 2 ^ n + 2 * Real.sqrt (2 / (n + 1)) := by
  set M := 2 ^ n - 1 with hM
  have h2n : 4 ≤ 2 ^ n := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hM1 : 1 ≤ M := by omega
  have hN : (OMA.S_mo_150524.box n).card = 2 * M + 1 := card_box n
  set W := (2 * M + 1).choose n with hWdef
  have hnN : n ≤ 2 * M + 1 := by
    have := Nat.lt_two_pow_self (n := n); omega
  have hW : ((OMA.S_mo_150524.box n).powersetCard n).card = W := by
    rw [card_powersetCard, hN]
  have hWpos : 0 < W := Nat.choose_pos hnN
  have hbad := bad_card_le n b
  rw [hN, show 2 * M + 1 - 1 = 2 * M by omega, show 2 * M + 1 - 2 = 2 * M - 1 by omega] at hbad
  set bad := (((OMA.S_mo_150524.box n).powersetCard n).filter (fun S => HasSubsetSum S b)).card
  set cs : ℕ → ℕ := fun r => (CS (2 ^ n) b r).card with hcs
  have e1 : (2 * M + 1) * (2 * M).choose (n - 1) = W * n := by
    have := Nat.add_one_mul_choose_eq (2 * M) (n - 1)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ n)] at this
  have e2 : (2 * M) * (2 * M - 1).choose (n - 2) = (2 * M).choose (n - 1) * (n - 1) := by
    have := Nat.add_one_mul_choose_eq (2 * M - 1) (n - 2)
    rwa [show 2 * M - 1 + 1 = 2 * M by omega, show n - 2 + 1 = n - 1 by omega] at this
  have hP12 : (2 * M).choose (n - 1) + M * (2 * M - 1).choose (n - 2) ≤
      (n + 1) * (2 * M).choose (n - 1) := by
    have h1 : M * (2 * M - 1).choose (n - 2) ≤ (2 * M) * (2 * M - 1).choose (n - 2) :=
      Nat.mul_le_mul_right _ (by omega)
    rw [e2] at h1
    have h2 : (2 * M).choose (n - 1) * (n - 1) ≤ (2 * M).choose (n - 1) * n :=
      Nat.mul_le_mul_left _ (by omega)
    nlinarith
  have hP3 : ∀ r ∈ Icc 1 n, cs r * (2 * M + 1 - r).choose (n - r) * 2 ^ (r - 1) * (2 * M + 1) ≤
      W * n.choose r * r.choose (r / 2) := by
    intro r hr
    rw [mem_Icc] at hr
    have hc := card_clean_le (D := (2 : ℤ) ^ n) (by positivity) b r
    rw [card_L] at hc
    have hk := key_nat_ineq M n r hr.1 hr.2
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < r by omega)
    calc r * (cs r * (2 * M + 1 - r).choose (n - r) * 2 ^ (r - 1) * (2 * M + 1))
        = (r * cs r) * ((2 * M + 1 - r).choose (n - r) * 2 ^ (r - 1) * (2 * M + 1)) := by ring
      _ ≤ (M.choose (r - 1) * r.choose (r / 2)) *
          ((2 * M + 1 - r).choose (n - r) * 2 ^ (r - 1) * (2 * M + 1)) := Nat.mul_le_mul_right _ hc
      _ = (M.choose (r - 1) * 2 ^ (r - 1) * (2 * M + 1 - r).choose (n - r) * (2 * M + 1)) *
          r.choose (r / 2) := by ring
      _ ≤ (r * W * n.choose r) * r.choose (r / 2) := Nat.mul_le_mul_right _ hk
      _ = r * (W * n.choose r * r.choose (r / 2)) := by ring
  -- real-number estimates
  set K : ℝ := 2 * (M : ℝ) + 1 with hK
  have hKpos : 0 < K := by positivity
  have hMr : (M : ℝ) = 2 ^ n - 1 := by
    rw [hM, Nat.cast_sub (by omega : 1 ≤ 2 ^ n)]; norm_num
  have hK2 : (2 : ℝ) ^ n ≤ K := by
    rw [hK, hMr]; linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := n)]
  have hWr : (0 : ℝ) < W := by exact_mod_cast hWpos
  set s := Real.sqrt (2 / (n + 1)) with hs
  have hterm : ∀ r ∈ Icc 1 n, ((cs r * (2 * M + 1 - r).choose (n - r) : ℕ) : ℝ) ≤
      (2 * W / K) * ((n.choose r : ℝ) * ((r.choose (r / 2) : ℝ) / 2 ^ r)) := by
    intro r hr
    have h := hP3 r hr
    have hr1 : 1 ≤ r := (mem_Icc.1 hr).1
    have h' : ((cs r * (2 * M + 1 - r).choose (n - r) : ℕ) : ℝ) * (2 ^ (r - 1) * K) ≤
        (W : ℝ) * n.choose r * r.choose (r / 2) := by
      have h'' : cs r * (2 * M + 1 - r).choose (n - r) * (2 ^ (r - 1) * (2 * M + 1)) ≤
          W * n.choose r * r.choose (r / 2) := by
        rw [← mul_assoc]; exact h
      rw [hK]; exact_mod_cast h''
    have h2r : (2 : ℝ) ^ r = 2 * 2 ^ (r - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [← le_div_iff₀ (by positivity)] at h'
    refine h'.trans (le_of_eq ?_)
    rw [h2r]; field_simp
  have hsum1 : ∑ r ∈ Icc 1 n, (n.choose r : ℝ) * ((r.choose (r / 2) : ℝ) / 2 ^ r) ≤ 2 ^ n * s := by
    refine le_trans ?_ (sum_beta_le n)
    refine sum_le_sum_of_subset_of_nonneg (fun r hr => ?_) (fun r _ _ => by positivity)
    rw [mem_Icc] at hr; rw [mem_range]; omega
  have hB : (bad : ℝ) ≤ (n + 1) * n * W / K + (2 * W / K) * (2 ^ n * s) := by
    have h1 : (bad : ℝ) ≤ ((n + 1) * (2 * M).choose (n - 1) : ℕ) +
        ∑ r ∈ Icc 1 n, ((cs r * (2 * M + 1 - r).choose (n - r) : ℕ) : ℝ) := by
      have := hbad.trans (Nat.add_le_add_right hP12 _)
      exact_mod_cast this
    have h2 : (((n + 1) * (2 * M).choose (n - 1) : ℕ) : ℝ) = (n + 1) * n * W / K := by
      rw [eq_div_iff hKpos.ne', hK]
      have : (((2 * M + 1) * (2 * M).choose (n - 1) : ℕ) : ℝ) = ((W * n : ℕ) : ℝ) := by rw [e1]
      push_cast at this ⊢
      linear_combination ((n : ℝ) + 1) * this
    have h3 : ∑ r ∈ Icc 1 n, ((cs r * (2 * M + 1 - r).choose (n - r) : ℕ) : ℝ) ≤
        (2 * W / K) * (2 ^ n * s) := by
      refine (sum_le_sum hterm).trans ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hsum1 (by positivity)
    linarith
  rw [hW, div_le_iff₀ hWr]
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have f1 : (n + 1) * n * W / K ≤ n * (n + 1) / 2 ^ n * W := by
    rw [div_le_iff₀ hKpos]
    have : (n : ℝ) * (n + 1) / 2 ^ n * W * K ≥ (n : ℝ) * (n + 1) / 2 ^ n * W * 2 ^ n :=
      mul_le_mul_of_nonneg_left hK2 (by positivity)
    have e : (n : ℝ) * (n + 1) / 2 ^ n * W * 2 ^ n = (n + 1) * n * W := by field_simp
    linarith
  have f2 : (2 * W / K) * (2 ^ n * s) ≤ 2 * s * W := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hKpos]
    have : 2 * s * W * K ≥ 2 * s * W * 2 ^ n := mul_le_mul_of_nonneg_left hK2 (by positivity)
    nlinarith
  nlinarith

end OMA.P_mo_150524

open OMA.P_mo_150524 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_150524.main := by
  intro ε hε
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) * (n + 1) / 2 ^ n + 2 * Real.sqrt (2 / (n + 1)))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) * (n + 1) / 2 ^ n) atTop (𝓝 0) := by
      have := (tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1 : ℝ) < 2)).add
        (tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 2))
      rw [add_zero] at this
      refine this.congr fun n => ?_
      field_simp
    have h2 : Tendsto (fun n : ℕ => 2 * Real.sqrt (2 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      have h3 : Tendsto (fun n : ℕ => (2 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
        have := (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).comp (tendsto_add_atTop_nat 1)
        refine this.congr fun n => ?_
        simp
      have h4 := (Real.continuous_sqrt.tendsto 0).comp h3
      rw [Real.sqrt_zero] at h4
      simpa using h4.const_mul 2
    simpa using h1.add h2
  obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.1 hlim ε hε
  refine ⟨max N0 2, fun n hn b _ => ?_⟩
  have hn0 : N0 ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hf := hN0 n hn0
  rw [Real.dist_eq, sub_zero] at hf
  have hf' := lt_of_le_of_lt (le_abs_self _) hf
  have hratio := bad_ratio n hn2 b
  set Ω := (OMA.S_mo_150524.box n).powersetCard n
  have hWpos : (0 : ℝ) < Ω.card := by
    have : 0 < Ω.card := by
      rw [Finset.card_powersetCard, card_box]
      apply Nat.choose_pos
      have := Nat.lt_two_pow_self (n := n); omega
    exact_mod_cast this
  have hsplit := Finset.card_filter_add_card_filter_not (s := Ω) (fun S => HasSubsetSum S b)
  have hprob : probNoSubsetSum n b = 1 - ((Ω.filter (fun S => HasSubsetSum S b)).card : ℝ) / Ω.card := by
    unfold probNoSubsetSum
    rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hWpos.ne']
    exact_mod_cast (by omega : (Ω.filter (fun S => ¬ HasSubsetSum S b)).card +
      (Ω.filter (fun S => HasSubsetSum S b)).card = Ω.card)
  rw [hprob]
  linarith
