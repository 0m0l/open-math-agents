import OMAStatements.S_oeis_a386893
import Mathlib

namespace OMA.S_oeis_a386893

def IsFarey (n : ℕ) (q : ℚ) : Prop :=
  0 ≤ q ∧ q ≤ 1 ∧ q.den ≤ n

def BadlyOrdered (n : ℕ) (x y : ℚ) : Prop :=
  IsFarey n x ∧ IsFarey n y ∧ x < y ∧ x.num < y.num ∧ y.den < x.den

private def fareyFinset (n : ℕ) : Finset ℚ :=
  (Finset.Icc 1 n).biUnion (fun q => (Finset.range (q + 1)).image (fun p : ℕ => (p : ℚ) / q))

def betweenFinset (n : ℕ) (x y : ℚ) : Finset ℚ :=
  (fareyFinset n).filter (fun q => x < q ∧ q < y)

def betweenCount (n : ℕ) (x y : ℚ) : ℕ :=
  (betweenFinset n x y).card

theorem mem_fareyFinset {n : ℕ} {x : ℚ} : x ∈ fareyFinset n ↔ IsFarey n x := by
  unfold fareyFinset IsFarey
  simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image, Finset.mem_range,
    Nat.lt_succ_iff]
  constructor
  · rintro ⟨q, ⟨hq, hqn⟩, p, hpq, rfl⟩
    have hq' : (0 : ℚ) < q := by exact_mod_cast (show 0 < q by omega)
    have hdvd : ((((p : ℚ) / q).den : ℕ) : ℤ) ∣ (q : ℤ) := by
      simpa [Rat.divInt_eq_div] using Rat.den_dvd (p : ℤ) (q : ℤ)
    have hdvd' : ((p : ℚ) / q).den ∣ q := by exact_mod_cast hdvd
    refine ⟨by positivity, (div_le_iff₀ hq').2 ?_, (Nat.le_of_dvd (by omega) hdvd').trans hqn⟩
    simpa only [one_mul] using (show (p : ℚ) ≤ q by exact_mod_cast hpq)
  · rintro ⟨hx0, hx1, hxn⟩
    have hnum : 0 ≤ x.num := Rat.num_nonneg.mpr hx0
    have hnumden : x.num ≤ x.den := by simpa [Rat.le_iff] using hx1
    refine ⟨x.den, ⟨x.pos, hxn⟩, x.num.toNat, ?_, ?_⟩
    · omega
    · rw [← Int.cast_natCast, Int.toNat_of_nonneg hnum]
      exact x.num_div_den

theorem mem_fareyList {n : ℕ} {x : ℚ} : x ∈ fareyList n ↔ IsFarey n x := by
  change x ∈ (fareyFinset n).sort (· ≤ ·) ↔ _
  rw [Finset.mem_sort, mem_fareyFinset]

theorem mem_betweenFinset {n : ℕ} {x y q : ℚ} :
    q ∈ betweenFinset n x y ↔ IsFarey n q ∧ x < q ∧ q < y := by
  simp [betweenFinset, mem_fareyFinset]

theorem betweenCount_eq_ncard (n : ℕ) (x y : ℚ) :
    betweenCount n x y = {q : ℚ | IsFarey n q ∧ x < q ∧ q < y}.ncard := by
  rw [betweenCount, ← Set.ncard_coe_finset]
  congr 1
  ext q
  exact mem_betweenFinset

theorem fareyList_pairwise_lt (n : ℕ) : (fareyList n).Pairwise (· < ·) :=
  (fareyFinset n).sortedLT_sort.pairwise

theorem fareyList_get_lt {n : ℕ} {i j : Fin (fareyList n).length} (h : i < j) :
    (fareyList n).get i < (fareyList n).get j :=
  List.pairwise_iff_get.mp (fareyList_pairwise_lt n) _ _ h

theorem strictMono_fareyList_get (n : ℕ) : StrictMono (fareyList n).get :=
  fun _ _ h => fareyList_get_lt h

theorem betweenCount_get (n : ℕ) (i j : Fin (fareyList n).length) :
    betweenCount n ((fareyList n).get i) ((fareyList n).get j) = j.val - i.val - 1 := by
  rw [betweenCount, ← Fin.card_Ioo]
  symm
  apply Finset.card_bij (fun k _ => (fareyList n).get k)
  · intro k hk
    rw [Finset.mem_Ioo] at hk
    exact mem_betweenFinset.mpr ⟨mem_fareyList.mp (List.get_mem ..),
      fareyList_get_lt hk.1, fareyList_get_lt hk.2⟩
  · intro k _ t _ h
    exact (strictMono_fareyList_get n).injective h
  · intro q hq
    obtain ⟨hq, hi, hj⟩ := mem_betweenFinset.mp hq
    obtain ⟨k, hk⟩ := List.mem_iff_get.mp (mem_fareyList.mpr hq)
    refine ⟨k, Finset.mem_Ioo.mpr ⟨?_, ?_⟩, hk⟩
    · exact (strictMono_fareyList_get n).lt_iff_lt.mp (hk ▸ hi)
    · exact (strictMono_fareyList_get n).lt_iff_lt.mp (hk ▸ hj)

theorem not_similarlyOrdered_iff {x y : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x < y) :
    (¬ SimilarlyOrdered x y) ↔ x.num < y.num ∧ y.den < x.den := by
  have hxnum := Rat.num_nonneg.mpr hx
  have hynum := Rat.num_nonneg.mpr hy
  have hprod : x.num * y.den < y.num * x.den := (Rat.lt_iff x y).mp hxy
  unfold SimilarlyOrdered
  rw [not_le, mul_neg_iff]
  constructor
  · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    · exfalso
      have h₃ : (y.den : ℤ) ≥ x.den := by omega
      have h₄ : x.num ≥ y.num := by omega
      have h₅ : y.num * x.den ≤ x.num * y.den :=
        mul_le_mul h₄ h₃ (by exact_mod_cast x.den.zero_le) hxnum
      exact (not_le_of_gt hprod) h₅
    · exact ⟨by omega, by omega⟩
  · rintro ⟨h₁, h₂⟩
    exact Or.inr ⟨by omega, by omega⟩

theorem badlyOrdered_get_iff {n : ℕ} {i j : Fin (fareyList n).length} (hij : i < j) :
    BadlyOrdered n ((fareyList n).get i) ((fareyList n).get j) ↔
      ¬ SimilarlyOrdered ((fareyList n).get i) ((fareyList n).get j) := by
  have hi := mem_fareyList.mp (List.get_mem (fareyList n) i)
  have hj := mem_fareyList.mp (List.get_mem (fareyList n) j)
  have hlt := fareyList_get_lt hij
  simp only [BadlyOrdered, hi, hj, hlt, true_and, not_similarlyOrdered_iff hi.1 hj.1 hlt]

private def validGaps (n : ℕ) : Set ℕ :=
  {m : ℕ | ∀ k l : ℕ, (hk : k < l) → (hl : l < (fareyList n).length) → l - k ≤ m →
    SimilarlyOrdered ((fareyList n)[k]) ((fareyList n)[l])}

theorem validGaps_iff {n m : ℕ} :
    m ∈ validGaps n ↔ ∀ x y, BadlyOrdered n x y → m ≤ betweenCount n x y := by
  constructor
  · intro hm x y hbad
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp (mem_fareyList.mpr hbad.1)
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp (mem_fareyList.mpr hbad.2.1)
    have hij : i < j := (strictMono_fareyList_get n).lt_iff_lt.mp (by
      rw [hi, hj]
      exact hbad.2.2.1)
    subst x
    subst y
    rw [betweenCount_get]
    by_contra! h
    exact badlyOrdered_get_iff hij |>.mp hbad
      (hm i.val j.val hij j.isLt (by omega))
  · intro hm k l hk hl hg
    by_contra h
    let i : Fin (fareyList n).length := ⟨k, hk.trans hl⟩
    let j : Fin (fareyList n).length := ⟨l, hl⟩
    have hij : i < j := hk
    have hb := badlyOrdered_get_iff hij |>.mpr h
    have hgap := hm _ _ hb
    rw [betweenCount_get] at hgap
    change m ≤ l - k - 1 at hgap
    omega

theorem a_eq_of_minimum {n m : ℕ}
    (lower : ∀ x y, BadlyOrdered n x y → m ≤ betweenCount n x y)
    (witness : ∃ x y, BadlyOrdered n x y ∧ betweenCount n x y ≤ m) :
    a n = m := by
  obtain ⟨x, y, hxy, hcount⟩ := witness
  have hmem := validGaps_iff.mpr lower
  have hupper : m ∈ upperBounds (validGaps n) :=
    fun b hb => ((validGaps_iff.mp hb) x y hxy).trans hcount
  change sSup (validGaps n) = m
  exact le_antisymm (csSup_le ⟨m, hmem⟩ hupper) (le_csSup ⟨m, hupper⟩ hmem)

theorem a_eq_sInf {n : ℕ} (h : ∃ x y, BadlyOrdered n x y) :
    a n = sInf {m | ∃ x y, BadlyOrdered n x y ∧ betweenCount n x y = m} := by
  let gaps : Set ℕ := {m | ∃ x y, BadlyOrdered n x y ∧ betweenCount n x y = m}
  have hn : gaps.Nonempty := by
    obtain ⟨x, y, hxy⟩ := h
    exact ⟨betweenCount n x y, x, y, hxy, rfl⟩
  have hmin : sInf gaps ∈ gaps := Nat.sInf_mem hn
  apply a_eq_of_minimum
  · intro x y hxy
    exact Nat.sInf_le ⟨x, y, hxy, rfl⟩
  · obtain ⟨x, y, hxy, he⟩ := hmin
    exact ⟨x, y, hxy, he.le⟩

private def lowerHalf (s : ℕ) : ℚ := (s : ℚ) / (2 * (s : ℚ) + 1)

private def upperHalf (s : ℕ) : ℚ := ((s : ℚ) + 1) / (2 * (s : ℚ) + 1)

private def belowHalfEndpoint (m : ℕ) : ℚ := (2 * (m : ℚ) - 1) / (4 * (m : ℚ))

private def aboveHalfEndpoint (m : ℕ) : ℚ := (2 * (m : ℚ) + 1) / (4 * (m : ℚ))

private lemma rat_normal {p q : ℤ} (hq : 0 < q) (hc : p.natAbs.Coprime q.natAbs) :
    ((p : ℚ) / q).num = p ∧ (((p : ℚ) / q).den : ℤ) = q :=
  ⟨Rat.num_div_eq_of_coprime hq hc, Rat.den_div_eq_of_coprime hq hc⟩

private lemma coprime_of_half_det {p q : ℤ} (h : 2 * p - q = 1 ∨ 2 * p - q = -1) :
    p.natAbs.Coprime q.natAbs := by
  rw [Nat.coprime_iff_gcd_eq_one]
  let g := Nat.gcd p.natAbs q.natAbs
  have hp : (g : ℤ) ∣ p := Int.natCast_dvd.mpr (Nat.gcd_dvd_left ..)
  have hq : (g : ℤ) ∣ q := Int.natCast_dvd.mpr (Nat.gcd_dvd_right ..)
  have hd := dvd_sub (dvd_mul_of_dvd_right hp 2) hq
  rcases h with h | h
  · rw [h] at hd
    have hnat : g ∣ 1 := by exact_mod_cast hd
    exact Nat.dvd_one.mp hnat
  · rw [h] at hd
    have h₁ : (g : ℤ) ∣ 1 := by simpa using (dvd_neg.mpr hd)
    have hnat : g ∣ 1 := by exact_mod_cast h₁
    exact Nat.dvd_one.mp hnat

private lemma coprime_of_half_det_two {p q : ℤ}
    (hp : p % 2 = 1) (h : 2 * p - q = 2 ∨ 2 * p - q = -2) :
    p.natAbs.Coprime q.natAbs := by
  rw [Nat.coprime_iff_gcd_eq_one]
  let g := Nat.gcd p.natAbs q.natAbs
  have hp' : (g : ℤ) ∣ p := Int.natCast_dvd.mpr (Nat.gcd_dvd_left ..)
  have hq : (g : ℤ) ∣ q := Int.natCast_dvd.mpr (Nat.gcd_dvd_right ..)
  have hd := dvd_sub (dvd_mul_of_dvd_right hp' 2) hq
  have h₂ : (g : ℤ) ∣ 2 := by
    rcases h with h | h
    · rwa [h] at hd
    · rw [h] at hd
      simpa using (dvd_neg.mpr hd)
  have hg₁ : g ∣ 2 := by exact_mod_cast h₂
  have hgle := Nat.le_of_dvd (by decide : 0 < 2) hg₁
  have hgpos : g ≠ 0 := fun hz => by simp [hz] at hg₁
  have hgne : g ≠ 2 := by
    intro he
    rw [he] at hp'
    change (2 : ℤ) ∣ p at hp'
    exact (by omega : ¬ (2 : ℤ) ∣ p) hp'
  omega

private lemma normal_lowerHalf (s : ℕ) :
    (lowerHalf s).num = s ∧ (lowerHalf s).den = 2 * s + 1 := by
  have h := rat_normal (p := (s : ℤ)) (q := 2 * (s : ℤ) + 1) (by omega)
    (coprime_of_half_det (Or.inr (by ring)))
  exact ⟨by simpa [lowerHalf] using h.1, by
    apply Int.ofNat.inj
    simpa [lowerHalf] using h.2⟩

private lemma normal_upperHalf (s : ℕ) :
    (upperHalf s).num = (s : ℤ) + 1 ∧ (upperHalf s).den = 2 * s + 1 := by
  have h := rat_normal (p := (s : ℤ) + 1) (q := 2 * (s : ℤ) + 1) (by omega)
    (coprime_of_half_det (Or.inl (by ring)))
  exact ⟨by simpa [upperHalf] using h.1, by
    apply Int.ofNat.inj
    simpa [upperHalf] using h.2⟩

private lemma normal_endpoint (m : ℕ) (hm : 0 < m) :
    (belowHalfEndpoint m).num = 2 * (m : ℤ) - 1 ∧ (belowHalfEndpoint m).den = 4 * m ∧
    (aboveHalfEndpoint m).num = 2 * (m : ℤ) + 1 ∧ (aboveHalfEndpoint m).den = 4 * m := by
  have h₁ := rat_normal (p := 2 * (m : ℤ) - 1) (q := 4 * (m : ℤ)) (by omega)
    (coprime_of_half_det_two (by omega) (Or.inr (by ring)))
  have h₂ := rat_normal (p := 2 * (m : ℤ) + 1) (q := 4 * (m : ℤ)) (by omega)
    (coprime_of_half_det_two (by omega) (Or.inl (by ring)))
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [belowHalfEndpoint] using h₁.1
  · apply Int.ofNat.inj
    simpa [belowHalfEndpoint] using h₁.2
  · simpa [aboveHalfEndpoint] using h₂.1
  · apply Int.ofNat.inj
    simpa [aboveHalfEndpoint] using h₂.2

private lemma half_line (x : ℚ) : 2 * x - 1 = ((2 * x.num - x.den : ℤ) : ℚ) / x.den := by
  conv_lhs => rw [← x.num_div_den]
  push_cast
  field_simp

private lemma lowerHalf_line (s : ℕ) :
    2 * lowerHalf s - 1 = -1 / (2 * (s : ℚ) + 1) := by
  unfold lowerHalf
  field_simp
  ring

private lemma upperHalf_line (s : ℕ) :
    2 * upperHalf s - 1 = 1 / (2 * (s : ℚ) + 1) := by
  unfold upperHalf
  field_simp
  ring

private lemma belowHalfEndpoint_line {m : ℕ} (hm : 0 < m) :
    2 * belowHalfEndpoint m - 1 = -1 / (2 * (m : ℚ)) := by
  have hm' : (0 : ℚ) < m := by exact_mod_cast hm
  unfold belowHalfEndpoint
  field_simp
  ring

private lemma aboveHalfEndpoint_line {m : ℕ} (hm : 0 < m) :
    2 * aboveHalfEndpoint m - 1 = 1 / (2 * (m : ℚ)) := by
  have hm' : (0 : ℚ) < m := by exact_mod_cast hm
  unfold aboveHalfEndpoint
  field_simp
  ring

private lemma eq_lowerHalf_of_det {x : ℚ} (h : 2 * x.num - x.den = -1) :
    x = lowerHalf x.num.toNat ∧ x.den = 2 * x.num.toNat + 1 := by
  have hpos : 0 ≤ x.num := by omega
  have hd : x.den = 2 * x.num.toNat + 1 := by omega
  refine ⟨?_, hd⟩
  conv_lhs => rw [← x.num_div_den]
  rw [hd]
  unfold lowerHalf
  push_cast
  rw [← Int.cast_natCast, Int.toNat_of_nonneg hpos]

private lemma eq_upperHalf_of_det {x : ℚ} (h : 2 * x.num - x.den = 1) :
    x = upperHalf (x.num.toNat - 1) ∧ x.den = 2 * (x.num.toNat - 1) + 1 := by
  have hpos : 1 ≤ x.num := by omega
  have hd : x.den = 2 * (x.num.toNat - 1) + 1 := by omega
  have hnum : ((x.num.toNat - 1 : ℕ) : ℤ) + 1 = x.num := by omega
  refine ⟨?_, hd⟩
  conv_lhs => rw [← x.num_div_den]
  rw [hd]
  unfold upperHalf
  push_cast
  congr 1
  exact_mod_cast hnum.symm

private lemma eq_half_of_det {x : ℚ} (h : 2 * x.num - x.den = 0) :
    x = 1 / 2 := by
  have hz := half_line x
  rw [h] at hz
  simp at hz
  linarith

private lemma half_det_ne_two (x : ℚ) (h : 2 * x.num - x.den = 2)
    (hd : x.den % 4 = 2) : False := by
  have h₁ : (2 : ℤ) ∣ x.num := by omega
  have h₂ : (2 : ℕ) ∣ x.den := by omega
  have ht : (2 : ℕ) ∣ x.num.natAbs := Int.natCast_dvd.mp h₁
  have hh := Nat.dvd_gcd ht h₂
  rw [x.reduced.gcd_eq_one] at hh
  omega

private lemma reduced_fraction_farey (n : ℕ) (x : ℚ)
    (hl : 0 ≤ x) (hr : x ≤ 1) (hd : x.den ≤ n) : IsFarey n x :=
  ⟨hl, hr, hd⟩

private lemma lowerHalf_farey {n s : ℕ} (h : 2 * s + 1 ≤ n) :
    IsFarey n (lowerHalf s) := by
  refine ⟨?_, ?_, (normal_lowerHalf s).2.le.trans h⟩
  · unfold lowerHalf
    positivity
  · unfold lowerHalf
    rw [div_le_iff₀ (by positivity)]
    linarith [show (0 : ℚ) ≤ s by positivity]

private lemma upperHalf_farey {n s : ℕ} (h : 2 * s + 1 ≤ n) :
    IsFarey n (upperHalf s) := by
  refine ⟨?_, ?_, (normal_upperHalf s).2.le.trans h⟩
  · unfold upperHalf
    positivity
  · unfold upperHalf
    rw [div_le_iff₀ (by positivity)]
    linarith [show (0 : ℚ) ≤ s by positivity]

private lemma endpoint_farey {m n : ℕ} (hm : 1 ≤ m) (hn : 4 * m ≤ n) :
    IsFarey n (belowHalfEndpoint m) ∧ IsFarey n (aboveHalfEndpoint m) := by
  have hm' : (1 : ℚ) ≤ m := by exact_mod_cast hm
  obtain ⟨_, h₁, _, h₂⟩ := normal_endpoint m hm
  constructor
  · refine ⟨?_, ?_, h₁.le.trans hn⟩
    · unfold belowHalfEndpoint
      exact div_nonneg (by linarith) (by positivity)
    · unfold belowHalfEndpoint
      rw [div_le_iff₀ (by positivity)]
      linarith
  · refine ⟨?_, ?_, h₂.le.trans hn⟩
    · unfold aboveHalfEndpoint
      positivity
    · unfold aboveHalfEndpoint
      rw [div_le_iff₀ (by positivity)]
      linarith

def proposedGap (n : ℕ) : ℕ :=
  n / 4 + (if n % 4 = 0 then 1 else if n % 4 = 3 then 4 else 2)

private lemma lowerHalf_lt_half (s : ℕ) : lowerHalf s < 1 / 2 := by
  have h := lowerHalf_line s
  have hneg : (-1 : ℚ) / (2 * (s : ℚ) + 1) < 0 := by
    exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
  linarith

private lemma half_lt_upperHalf (s : ℕ) : 1 / 2 < upperHalf s := by
  have h := upperHalf_line s
  have hpos : (0 : ℚ) < 1 / (2 * (s : ℚ) + 1) := by positivity
  linarith

private lemma count_of_families_le {n : ℕ} {x y : ℚ} {base extras : Finset ℚ}
    (h : ∀ q ∈ betweenFinset n x y, q ∈ base ∪ extras) :
    betweenCount n x y ≤ base.card + extras.card :=
  (Finset.card_le_card h).trans (Finset.card_union_le base extras)

private lemma half_interval_det {x L R u v : ℚ} (hu : 0 < u) (hv : 0 < v)
    (hL : 2 * L - 1 = -1 / u) (hR : 2 * R - 1 = 1 / v)
    (hxL : L < x) (hxR : x < R) :
    -(x.den : ℚ) < ((2 * x.num - x.den : ℤ) : ℚ) * u ∧
    ((2 * x.num - x.den : ℤ) : ℚ) * v < x.den := by
  have hden : (0 : ℚ) < x.den := by exact_mod_cast x.pos
  have hleft : 2 * L - 1 < 2 * x - 1 := by linarith
  have hright : 2 * x - 1 < 2 * R - 1 := by linarith
  rw [hL, half_line x] at hleft
  rw [hR, half_line x] at hright
  have h₁ := (div_lt_div_iff₀ hu hden).mp hleft
  have h₂ := (div_lt_div_iff₀ hden hv).mp hright
  simpa only [neg_one_mul, one_mul] using And.intro h₁ h₂

private lemma upper_bound_zero (m : ℕ) (hm : 2 ≤ m) :
    ∃ x y, BadlyOrdered (4 * m) x y ∧ betweenCount (4 * m) x y ≤ m + 1 := by
  let x := belowHalfEndpoint m
  let y := upperHalf (2 * m - 1)
  have h₁ := (endpoint_farey (show 1 ≤ m by omega) (le_refl (4 * m))).1
  have h₂ : IsFarey (4*m) y := upperHalf_farey (by omega)
  have hmy : (2 : ℚ) * ((2 * m - 1 : ℕ) : ℚ) + 1 = 4 * (m : ℚ) - 1 := by
    exact_mod_cast (show (2 : ℤ) * ((2 * m - 1 : ℕ) : ℤ) + 1 = 4 * m - 1 by omega)
  have hyline : 2 * y - 1 = 1 / (4 * (m : ℚ) - 1) := by
    change 2 * upperHalf (2 * m - 1) - 1 = _
    rw [upperHalf_line, hmy]
  have hm' : (2 : ℚ) ≤ m := by exact_mod_cast hm
  have hxline := belowHalfEndpoint_line (show 0 < m by omega)
  have hxy : x < y := by
    have hneg : (-1 : ℚ) / (2 * (m : ℚ)) < 0 :=
      div_neg_of_neg_of_pos (by norm_num) (by positivity)
    have hy := half_lt_upperHalf (2 * m - 1)
    change 1 / 2 < y at hy
    change 2 * x - 1 = _ at hxline
    linarith
  obtain ⟨hxn, hxd, _, _⟩ := normal_endpoint m (by omega)
  obtain ⟨hyn, hyd⟩ := normal_upperHalf (2 * m - 1)
  refine ⟨x, y, ⟨h₁, h₂, hxy, ?_, ?_⟩, ?_⟩
  · change (belowHalfEndpoint m).num < (upperHalf (2 * m - 1)).num
    rw [hxn, hyn]
    omega
  · change (upperHalf (2 * m - 1)).den < (belowHalfEndpoint m).den
    rw [hyd, hxd]
    omega
  let base := (Finset.Icc m (2 * m - 1)).image lowerHalf
  have hbase : base.card ≤ m := by
    have h := Finset.card_image_le (s := Finset.Icc m (2 * m - 1)) (f := lowerHalf)
    rw [Nat.card_Icc] at h
    exact h.trans (by omega)
  have hcount := count_of_families_le (base := base) (extras := {1/2}) (n := 4 * m)
    (x := x) (y := y) ?_
  · exact hcount.trans (by simp only [Finset.card_singleton]; omega)
  · intro q hq
    obtain ⟨hq, hxq, hqy⟩ := mem_betweenFinset.mp hq
    let e : ℤ := 2 * q.num - q.den
    obtain ⟨hL, hR⟩ := half_interval_det (by positivity)
      (by linarith : (0 : ℚ) < 4 * m - 1) hxline hyline hxq hqy
    have left : -(q.den : ℤ) < e * (2 * (m : ℤ)) := by exact_mod_cast hL
    have right : e * (4 * (m : ℤ) - 1) < q.den := by exact_mod_cast hR
    have hb : q.den ≤ 4 * m := hq.2.2
    have he : e = -1 ∨ e = 0 := by
      have hlo : -1 ≤ e := by
        by_contra! hn
        have hmul := mul_le_mul_of_nonneg_right (show e ≤ -2 by omega)
          (show (0 : ℤ) ≤ 2 * m by omega)
        omega
      have hhi : e ≤ 0 := by
        by_contra! hp
        have hmul := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ e by omega)
          (show (0 : ℤ) ≤ 4 * m - 1 by omega)
        have hqeq : q.den = 4 * m := by omega
        have hone : e = 1 := by
          by_contra! hne
          have hmul' := mul_le_mul_of_nonneg_right (show (2 : ℤ) ≤ e by omega)
            (show (0 : ℤ) ≤ 4 * m - 1 by omega)
          omega
        dsimp [e] at hone
        omega
      omega
    rcases he with h | h
    · obtain ⟨heq, hd⟩ := eq_lowerHalf_of_det h
      apply Finset.mem_union_left
      apply Finset.mem_image.mpr
      refine ⟨q.num.toNat, Finset.mem_Icc.mpr ⟨?_, ?_⟩, heq.symm⟩
      · rw [h, neg_one_mul] at left
        omega
      · omega
    · exact Finset.mem_union_right base (Finset.mem_singleton.mpr (eq_half_of_det h))

private lemma upper_bound_nonzero (m r : ℕ) (hm : 2 ≤ m) (hr : 0 < r) (hr' : r < 4) :
    ∃ x y, BadlyOrdered (4 * m + r) x y ∧
      betweenCount (4 * m + r) x y ≤ m + (if r = 3 then 4 else 2) := by
  let x := lowerHalf (2 * m)
  let y := aboveHalfEndpoint m
  have h₁ : IsFarey (4 * m + r) x := lowerHalf_farey (by omega)
  have h₂ : IsFarey (4 * m + r) y :=
    (endpoint_farey (show 1 ≤ m by omega) (show 4 * m ≤ 4 * m + r by omega)).2
  have hxline : 2 * x - 1 = -1 / (4 * (m : ℚ) + 1) := by
    change 2 * lowerHalf (2 * m) - 1 = _
    rw [lowerHalf_line]
    push_cast
    ring_nf
  have hyline := aboveHalfEndpoint_line (show 0 < m by omega)
  have hxy : x < y := by
    have h := lowerHalf_lt_half (2 * m)
    have hy : (0 : ℚ) < 1 / (2 * (m : ℚ)) := by positivity
    change 2 * y - 1 = _ at hyline
    change x < 1/2 at h
    linarith
  obtain ⟨hxn, hxd⟩ := normal_lowerHalf (2 * m)
  obtain ⟨_, _, hyn, hyd⟩ := normal_endpoint m (by omega)
  refine ⟨x, y, ⟨h₁, h₂, hxy, ?_, ?_⟩, ?_⟩
  · change (lowerHalf (2 * m)).num < (aboveHalfEndpoint m).num
    rw [hxn, hyn]
    omega
  · change (aboveHalfEndpoint m).den < (lowerHalf (2 * m)).den
    rw [hyd, hxd]
    omega
  let base := (Finset.Icc m ((4 * m + r - 1) / 2)).image upperHalf
  let extras : Finset ℚ := if r = 3 then {1/2, lowerHalf (2 * m + 1)} else {1/2}
  have hbase : base.card ≤ m + (if r = 3 then 2 else 1) := by
    dsimp [base]
    have h := Finset.card_image_le (s := Finset.Icc m ((4 * m + r - 1) / 2)) (f := upperHalf)
    rw [Nat.card_Icc] at h
    split_ifs <;> omega
  have hextras : extras.card ≤ if r = 3 then 2 else 1 := by
    dsimp [extras]
    split_ifs
    · simpa only [Finset.card_singleton] using Finset.card_insert_le (s := {lowerHalf (2 * m + 1)}) (1/2)
    · simp
  have hcount := count_of_families_le (base := base) (extras := extras) (n := 4 * m + r)
    (x := x) (y := y) ?_
  · exact hcount.trans (by split_ifs at * <;> omega)
  · intro q hq
    obtain ⟨hq, hxq, hqy⟩ := mem_betweenFinset.mp hq
    let e : ℤ := 2 * q.num - q.den
    obtain ⟨hL, hR⟩ := half_interval_det (by positivity) (by positivity) hxline hyline hxq hqy
    have left : -(q.den : ℤ) < e * (4 * (m : ℤ) + 1) := by exact_mod_cast hL
    have right : e * (2 * (m : ℤ)) < q.den := by exact_mod_cast hR
    have hb : q.den ≤ 4 * m + r := hq.2.2
    have hlo : -1 ≤ e := by
      by_contra! hn
      have hmul := mul_le_mul_of_nonneg_right (show e ≤ -2 by omega)
        (show (0 : ℤ) ≤ 4 * m + 1 by omega)
      omega
    have hhi : e ≤ 2 := by
      by_contra! hp
      have hmul := mul_le_mul_of_nonneg_right (show (3 : ℤ) ≤ e by omega)
        (show (0 : ℤ) ≤ 2 * m by omega)
      omega
    have hne : e ≠ 2 := by
      intro h
      rw [h] at right
      have heven : q.den % 2 = 0 := by dsimp [e] at h; omega
      exact half_det_ne_two q h (by omega)
    rcases (show e = -1 ∨ e = 0 ∨ e = 1 by omega) with h | h | h
    · obtain ⟨heq, hd⟩ := eq_lowerHalf_of_det h
      rw [h, neg_one_mul] at left
      have hd' : q.num.toNat = 2 * m + 1 := by omega
      have hr3 : r = 3 := by omega
      rw [hd'] at heq
      exact Finset.mem_union_right base (by simp [extras, hr3, heq])
    · exact Finset.mem_union_right base (by
        have heq := eq_half_of_det h
        by_cases hr3 : r = 3 <;> simp [extras, hr3, heq])
    · obtain ⟨heq, hd⟩ := eq_upperHalf_of_det h
      rw [h, one_mul] at right
      exact Finset.mem_union_left extras
        (Finset.mem_image.mpr ⟨q.num.toNat - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, heq.symm⟩)

theorem exact_upper_bound {n : ℕ} (hn : 8 ≤ n) :
    ∃ x y, BadlyOrdered n x y ∧ betweenCount n x y ≤ proposedGap n := by
  let m := n / 4
  let r := n % 4
  have hm : 2 ≤ m := by dsimp [m]; omega
  have hr : r < 4 := by dsimp [r]; omega
  have he : n = 4 * m + r := by dsimp [m, r]; omega
  unfold proposedGap
  change ∃ x y, BadlyOrdered n x y ∧
    betweenCount n x y ≤ m + (if r = 0 then 1 else if r = 3 then 4 else 2)
  by_cases h : r = 0
  · rw [he, h, add_zero, if_pos rfl]
    exact upper_bound_zero m hm
  · rw [he, if_neg h]
    exact upper_bound_nonzero m r hm (by omega) hr

def elementaryEnd (x : ℚ) : ℚ :=
  ((x.num + 1 : ℤ) : ℚ) / (((x.den : ℤ) - 1 : ℤ) : ℚ)

theorem elementaryEnd_le {n : ℕ} {x y : ℚ} (h : BadlyOrdered n x y) :
    elementaryEnd x ≤ y := by
  obtain ⟨hx, hy, _, hnum, hden⟩ := h
  have hp : (0 : ℚ) ≤ ((x.num + 1 : ℤ) : ℚ) := by
    exact_mod_cast (show 0 ≤ x.num + 1 from by linarith [Rat.num_nonneg.mpr hx.1])
  have hd : (0 : ℚ) < (((x.den : ℤ) - 1 : ℤ) : ℚ) := by
    have hypos := y.pos
    exact_mod_cast (show (0 : ℤ) < (x.den : ℤ) - 1 from by omega)
  have hdy : (0 : ℚ) < y.den := by exact_mod_cast y.pos
  unfold elementaryEnd
  conv_rhs => rw [← y.num_div_den]
  rw [div_le_div_iff₀ hd hdy]
  have hn : ((x.num + 1 : ℤ) : ℚ) ≤ (y.num : ℚ) := by
    exact_mod_cast (show x.num + 1 ≤ y.num by omega)
  have hd' : (y.den : ℚ) ≤ (((x.den : ℤ) - 1 : ℤ) : ℚ) := by
    exact_mod_cast (show (y.den : ℤ) ≤ (x.den : ℤ) - 1 by omega)
  exact mul_le_mul hn hd' hdy.le (hp.trans hn)

theorem betweenCount_mono_right {n : ℕ} {x y z : ℚ} (h : y ≤ z) :
    betweenCount n x y ≤ betweenCount n x z := by
  apply Finset.card_le_card
  intro q hq
  obtain ⟨hq, h₁, h₂⟩ := mem_betweenFinset.mp hq
  exact mem_betweenFinset.mpr ⟨hq, h₁, h₂.trans_le h⟩

private lemma bad_left_num_pos {n : ℕ} {x y : ℚ} (h : BadlyOrdered n x y) :
    0 < x.num := by
  have hn := Rat.num_nonneg.mpr h.1.1
  by_contra! hz
  have hx := Rat.zero_of_num_zero (le_antisymm hz hn)
  have h₂ := h.2.2.2.2
  rw [hx, Rat.den_zero] at h₂
  exact (Nat.not_lt_of_ge y.pos) h₂

private lemma lower_half_line_compare {x y u v : ℚ}
    (hu : 0 < u) (hv : 0 < v)
    (hx : 2 * x - 1 = -1 / u) (hy : 2 * y - 1 = -1 / v) (h : u < v) :
    x < y := by
  have h' : (-1 : ℚ) / u < -1 / v :=
    (div_lt_div_iff₀ hu hv).mpr (by linarith)
  linarith

private lemma upper_half_line_compare {x y u v : ℚ}
    (hu : 0 < u) (hv : 0 < v)
    (hx : 2 * x - 1 = 1 / u) (hy : 2 * y - 1 = 1 / v) (h : v < u) :
    x < y := by
  have h' : (1 : ℚ) / u < 1 / v :=
    (div_lt_div_iff₀ hu hv).mpr (by linarith)
  linarith

private lemma lowerHalf_mono : StrictMono lowerHalf := by
  intro i j hij
  exact lower_half_line_compare (by positivity) (by positivity)
    (lowerHalf_line i) (lowerHalf_line j) (by exact_mod_cast (show 2*i+1 < 2*j+1 by omega))

private lemma upperHalf_anti : StrictAnti upperHalf := by
  intro i j hij
  exact upper_half_line_compare (by positivity) (by positivity)
    (upperHalf_line j) (upperHalf_line i) (by exact_mod_cast (show 2*i+1 < 2*j+1 by omega))

private lemma belowHalfEndpoint_lt_half {t : ℕ} (ht : 0 < t) : belowHalfEndpoint t < 1/2 := by
  have h := belowHalfEndpoint_line ht
  have hneg : (-1 : ℚ) / (2 * (t : ℚ)) < 0 := div_neg_of_neg_of_pos (by norm_num) (by positivity)
  linarith

private lemma half_lt_aboveHalfEndpoint {t : ℕ} (ht : 0 < t) : 1/2 < aboveHalfEndpoint t := by
  have h := aboveHalfEndpoint_line ht
  have hpos : (0 : ℚ) < 1 / (2 * (t : ℚ)) := by positivity
  linarith

private lemma half_farey {n : ℕ} (hn : 2 ≤ n) : IsFarey n (1/2) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  have h := (rat_normal (p := 1) (q := 2) (by norm_num) (by decide)).2
  have he : (1 / 2 : ℚ).den = 2 := by
    apply Int.ofNat.inj
    simp at h ⊢
  rwa [he]

private lemma card_image_Icc_of_injective {f : ℕ → ℚ} (h : Function.Injective f) (i j : ℕ) :
    ((Finset.Icc i j).image f).card = j + 1 - i := by
  rw [Finset.card_image_of_injective _ h, Nat.card_Icc]

private lemma half_not_mem_lower (S : Finset ℕ) : (1/2 : ℚ) ∉ S.image lowerHalf := by
  intro h
  obtain ⟨s, _, hs⟩ := Finset.mem_image.mp h
  exact (lowerHalf_lt_half s).ne hs

private lemma half_not_mem_upper (S : Finset ℕ) : (1/2 : ℚ) ∉ S.image upperHalf := by
  intro h
  obtain ⟨s, _, hs⟩ := Finset.mem_image.mp h
  exact (half_lt_upperHalf s).ne' hs

private lemma lower_not_mem_upper (S : Finset ℕ) (s : ℕ) :
    lowerHalf s ∉ S.image upperHalf := by
  intro h
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
  exact ((lowerHalf_lt_half s).trans (half_lt_upperHalf i)).ne' hi

private lemma upper_not_mem_lower (S : Finset ℕ) (s : ℕ) :
    upperHalf s ∉ S.image lowerHalf := by
  intro h
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
  exact ((lowerHalf_lt_half i).trans (half_lt_upperHalf s)).ne hi

private lemma count_ge_of_subset {n : ℕ} {x y : ℚ} {S : Finset ℚ}
    (hs : ∀ z ∈ S, IsFarey n z ∧ x < z ∧ z < y) :
    S.card ≤ betweenCount n x y :=
  Finset.card_le_card fun z hz => mem_betweenFinset.mpr (hs z hz)

private lemma lower_count_det_two {m r t : ℕ} (hm : 2 ≤ m) (hr : r < 4)
    (ht : 1 ≤ t) (htm : t ≤ m) :
    proposedGap (4*m+r) ≤ betweenCount (4*m+r) (belowHalfEndpoint t) (upperHalf (2*t-1)) := by
  let n := 4*m+r
  let S := Finset.Icc m ((n-1)/2)
  let base := S.image lowerHalf
  let withHalf := insert (1/2 : ℚ) base
  have hCount0 : base.card = (n-1)/2+1-m :=
    card_image_Icc_of_injective lowerHalf_mono.injective _ _
  have hCount1 : withHalf.card = (n-1)/2+1-m+1 := by
    rw [Finset.card_insert_of_notMem (half_not_mem_lower S), hCount0]
  have ht' : (1 : ℚ) ≤ t := by exact_mod_cast ht
  have hxhalf := belowHalfEndpoint_lt_half ht
  have hyhalf := half_lt_upperHalf (2*t-1)
  have hxline := belowHalfEndpoint_line (m := t) ht
  have hwith : ∀ z ∈ withHalf, IsFarey n z ∧ belowHalfEndpoint t < z ∧ z < upperHalf (2*t-1) := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact ⟨half_farey (by dsimp [n]; omega), hxhalf, hyhalf⟩
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨hsm, hsn⟩ := Finset.mem_Icc.mp hs
      refine ⟨lowerHalf_farey (by omega), ?_, (lowerHalf_lt_half s).trans hyhalf⟩
      exact lower_half_line_compare (by positivity) (by positivity) hxline (lowerHalf_line s)
        (by exact_mod_cast (show 2*t < 2*s+1 by omega))
  have hTarget : proposedGap n = m + (if r = 0 then 1 else if r = 3 then 4 else 2) := by
    unfold proposedGap
    have hnd : n / 4 = m := by dsimp [n]; omega
    have hnr : n % 4 = r := by dsimp [n]; omega
    rw [hnd, hnr]
  change proposedGap n ≤ _
  by_cases h3 : r = 3
  · let extra := upperHalf (2*m)
    have hextra : extra ∉ withHalf := by
      rw [Finset.mem_insert, not_or]
      exact ⟨(half_lt_upperHalf (2*m)).ne', upper_not_mem_lower S (2*m)⟩
    have hc : (insert extra withHalf).card ≤
        betweenCount n (belowHalfEndpoint t) (upperHalf (2*t-1)) := by
      apply count_ge_of_subset
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · refine ⟨upperHalf_farey (by dsimp [n]; omega),
          hxhalf.trans (half_lt_upperHalf (2*m)), ?_⟩
        exact upperHalf_anti (by omega)
      · exact hwith z hz
    rw [Finset.card_insert_of_notMem hextra, hCount1] at hc
    rw [hTarget]
    dsimp [n] at hc ⊢
    subst r
    simp at *
    omega
  · have hc := count_ge_of_subset hwith
    rw [hCount1] at hc
    rw [hTarget]
    dsimp [n] at hc
    split_ifs <;> omega

private lemma lower_count_det_one_chain {m r k : ℕ} {x y : ℚ}
    (hm : 2 ≤ m) (hr : r < 4)
    (hxhalf : x < 1/2) (hyhalf : 1/2 < y)
    (hupper : ∀ s ≥ k, upperHalf s < y)
    (hk : k = m ∨ (r = 0 ∧ k = m-1))
    (hextra : r = 3 → ∃ z, IsFarey (4*m+r) z ∧ x < z ∧ z < y ∧ z ≠ 1/2 ∧
        (∀ s ≥ k, z ≠ upperHalf s)) :
    proposedGap (4*m+r) ≤ betweenCount (4*m+r) x y := by
  let n := 4*m+r
  let S := Finset.Icc k ((n-1)/2)
  let base := S.image upperHalf
  let withHalf := insert (1/2 : ℚ) base
  have hCount0 : base.card = (n-1)/2+1-k :=
    card_image_Icc_of_injective upperHalf_anti.injective _ _
  have hCount1 : withHalf.card = (n-1)/2+1-k+1 := by
    rw [Finset.card_insert_of_notMem (half_not_mem_upper S), hCount0]
  have hbase : ∀ z ∈ base, IsFarey n z ∧ x < z ∧ z < y := by
    intro z hz
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hsk, hsn⟩ := Finset.mem_Icc.mp hs
    exact ⟨upperHalf_farey (by omega), hxhalf.trans (half_lt_upperHalf s), hupper s hsk⟩
  have hwith : ∀ z ∈ withHalf, IsFarey n z ∧ x < z ∧ z < y := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact ⟨half_farey (by dsimp [n]; omega), hxhalf, hyhalf⟩
    · exact hbase z hz
  change proposedGap n ≤ _
  have hTarget : proposedGap n = m + (if r = 0 then 1 else if r = 3 then 4 else 2) := by
    unfold proposedGap
    have hnd : n/4 = m := by dsimp [n]; omega
    have hnr : n%4 = r := by dsimp [n]; omega
    rw [hnd, hnr]
  rw [hTarget]
  by_cases h3 : r = 3
  · obtain ⟨z, hz, hzx, hzy, hzh, hzu⟩ := hextra h3
    have hnot : z ∉ withHalf := by
      rw [Finset.mem_insert, not_or]
      refine ⟨hzh, ?_⟩
      intro hw
      obtain ⟨s, hs, he⟩ := Finset.mem_image.mp hw
      exact hzu s (Finset.mem_Icc.mp hs).1 he.symm
    have hc : (insert z withHalf).card ≤ betweenCount n x y := by
      apply count_ge_of_subset
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact ⟨hz, hzx, hzy⟩
      · exact hwith w hw
    rw [Finset.card_insert_of_notMem hnot, hCount1] at hc
    dsimp [n] at hc ⊢
    subst r
    simp at *
    omega
  · have hc := count_ge_of_subset hwith
    rw [hCount1] at hc
    dsimp [n] at hc
    split_ifs <;> omega

private lemma endpoint_det_two_form {x : ℚ} (hx : 0 < x.num)
    (he : 2 * x.num - x.den = -2) :
    ∃ t : ℕ, 1 ≤ t ∧ x = belowHalfEndpoint t ∧ x.den = 4 * t ∧
      elementaryEnd x = upperHalf (2*t-1) := by
  have hodd : x.num % 2 = 1 := by
    by_contra! h
    have hnum : (2 : ℕ) ∣ x.num.natAbs := Int.natCast_dvd.mp (by omega : (2 : ℤ) ∣ x.num)
    have hden : 2 ∣ x.den := by omega
    have hh := Nat.dvd_gcd hnum hden
    rw [x.reduced.gcd_eq_one] at hh
    omega
  let t := (x.num.toNat+1)/2
  have ht : 1 ≤ t := by dsimp [t]; omega
  have hnum : x.num = 2 * (t : ℤ) - 1 := by dsimp [t]; omega
  have hden : x.den = 4 * t := by omega
  refine ⟨t, ht, ?_, hden, ?_⟩
  · conv_lhs => rw [← x.num_div_den]
    rw [hnum, hden]
    unfold belowHalfEndpoint
    push_cast
    ring_nf
  · rw [elementaryEnd, upperHalf, hnum, hden]
    have hcast : ((2*t-1 : ℕ) : ℚ) = 2 * (t : ℚ) - 1 := by
      exact_mod_cast (show ((2*t-1 : ℕ) : ℤ) = 2 * (t : ℤ) - 1 by omega)
    rw [hcast]
    push_cast
    ring_nf

private lemma endpoint_det_one_even_form {x : ℚ} (hx : 0 < x.num)
    (he : 2 * x.num - x.den = -1) (hp : x.num % 2 = 0) :
    ∃ t : ℕ, 1 ≤ t ∧ x = lowerHalf (2*t) ∧ x.den = 4*t+1 ∧
      elementaryEnd x = aboveHalfEndpoint t := by
  let t := x.num.toNat / 2
  have ht : 1 ≤ t := by dsimp [t]; omega
  have hnum : x.num = 2 * (t : ℤ) := by dsimp [t]; omega
  have hden : x.den = 4*t+1 := by omega
  refine ⟨t, ht, ?_, hden, ?_⟩
  · obtain ⟨heq, _⟩ := eq_lowerHalf_of_det he
    have hc : x.num.toNat = 2*t := by omega
    simpa [hc] using heq
  · rw [elementaryEnd, aboveHalfEndpoint, hnum, hden]
    push_cast
    ring_nf

private lemma endpoint_det_one_odd_form {x : ℚ} (hx : 0 < x.num)
    (he : 2 * x.num - x.den = -1) (hp : x.num % 2 ≠ 0) :
    ∃ t : ℕ, x = lowerHalf (2*t+1) ∧ x.den = 4*t+3 ∧ elementaryEnd x = upperHalf t := by
  let t := x.num.toNat / 2
  have hnum : x.num = 2*(t : ℤ)+1 := by dsimp [t]; omega
  have hden : x.den = 4*t+3 := by omega
  refine ⟨t, ?_, hden, ?_⟩
  · obtain ⟨heq, _⟩ := eq_lowerHalf_of_det he
    have hc : x.num.toNat = 2*t+1 := by omega
    simpa [hc] using heq
  · rw [elementaryEnd, upperHalf, hnum, hden]
    push_cast
    have ht : (0 : ℚ) ≤ t := by positivity
    apply (div_eq_div_iff
      (show ((4 : ℚ) * t + 3 - 1) ≠ 0 by linarith)
      (show ((2 : ℚ) * t + 1) ≠ 0 by linarith)).2
    ring

private lemma corner_y_gt {m : ℕ} {y : ℚ} (hm : 2 ≤ m)
    (hnum : (2 : ℤ)*m+2 ≤ y.num) (hden : y.den ≤ 4*m+2) :
    aboveHalfEndpoint m < y := by
  have hn : (2 : ℤ)*m+3 ≤ y.num ∨ y.den ≤ 4*m+1 := by
    by_contra! hn
    have h₁ : y.num = 2*(m : ℤ)+2 := by omega
    have h₂ : y.den = 4*m+2 := by omega
    have hp : (2 : ℤ) ∣ y.num := by omega
    have hq : 2 ∣ y.den := by omega
    have hh := Nat.dvd_gcd (Int.natCast_dvd.mp hp) hq
    rw [y.reduced.gcd_eq_one] at hh
    exact (by decide : ¬ (2 : ℕ) ∣ 1) hh
  have hm' : (2 : ℚ) ≤ m := by exact_mod_cast hm
  have hyq : (0 : ℚ) < y.den := by exact_mod_cast y.pos
  unfold aboveHalfEndpoint
  conv_rhs => rw [← y.num_div_den]
  rw [div_lt_div_iff₀ (by positivity) hyq]
  rcases hn with he | he
  · have h₁ : (2 : ℚ)*m+3 ≤ (y.num : ℚ) := by exact_mod_cast he
    have h₂ : (y.den : ℚ) ≤ 4*m+2 := by exact_mod_cast hden
    calc
      (2*(m : ℚ)+1)*y.den ≤ (2*(m : ℚ)+1)*(4*m+2) :=
        mul_le_mul_of_nonneg_left h₂ (by positivity)
      _ < (2*(m : ℚ)+3)*(4*m) := by nlinarith
      _ ≤ (y.num : ℚ)*(4*m) := mul_le_mul_of_nonneg_right h₁ (by positivity)
  · have h₁ : (2 : ℚ)*m+2 ≤ (y.num : ℚ) := by exact_mod_cast hnum
    have h₂ : (y.den : ℚ) ≤ 4*m+1 := by exact_mod_cast he
    calc
      (2*(m : ℚ)+1)*y.den ≤ (2*(m : ℚ)+1)*(4*m+1) :=
        mul_le_mul_of_nonneg_left h₂ (by positivity)
      _ < (2*(m : ℚ)+2)*(4*m) := by nlinarith
      _ ≤ (y.num : ℚ)*(4*m) := mul_le_mul_of_nonneg_right h₁ (by positivity)

private lemma upperHalf_lt_endpoint {t s : ℕ} (ht : 0 < t) (h : t ≤ s) :
    upperHalf s < aboveHalfEndpoint t :=
  upper_half_line_compare (by positivity) (by positivity) (upperHalf_line s)
    (aboveHalfEndpoint_line ht) (by exact_mod_cast (show 2*t < 2*s+1 by omega))

theorem central_lower_bound {n : ℕ} {x y : ℚ} (hn : 8 ≤ n) (h : BadlyOrdered n x y)
    (hc : 2 * x.num - x.den = -1 ∨ 2 * x.num - x.den = -2) :
    proposedGap n ≤ betweenCount n x y := by
  let m := n/4
  let r := n%4
  have hm : 2 ≤ m := by dsimp [m]; omega
  have hr : r < 4 := by dsimp [r]; omega
  have he : n = 4*m+r := by dsimp [m, r]; omega
  have hE := elementaryEnd_le h
  have hxpos := bad_left_num_pos h
  have hxd := h.1.2.2
  rcases hc with h₁ | h₂
  · by_cases hp : x.num % 2 = 0
    · obtain ⟨t, ht, hxt, hnden, hEt⟩ := endpoint_det_one_even_form hxpos h₁ hp
      rw [hEt] at hE
      refine le_trans ?_ (betweenCount_mono_right hE)
      rw [hxt, he]
      let k := if r = 0 then m - 1 else m
      have hk : k = m ∨ (r = 0 ∧ k = m - 1) := by dsimp [k]; split_ifs <;> tauto
      have htk : t ≤ k := by dsimp [k]; split_ifs <;> omega
      apply lower_count_det_one_chain hm hr (lowerHalf_lt_half (2*t))
        (half_lt_aboveHalfEndpoint ht) (fun s hs => upperHalf_lt_endpoint ht (htk.trans hs)) hk
      intro h3
      refine ⟨lowerHalf (2*m+1), lowerHalf_farey (by omega), lowerHalf_mono (by omega),
        (lowerHalf_lt_half _).trans (half_lt_aboveHalfEndpoint ht), (lowerHalf_lt_half _).ne, ?_⟩
      intro s _
      exact ((lowerHalf_lt_half _).trans (half_lt_upperHalf s)).ne
    · obtain ⟨t, hxt, hnden, hEt⟩ := endpoint_det_one_odd_form hxpos h₁ hp
      by_cases ht : t < m
      · rw [hEt] at hE
        refine le_trans ?_ (betweenCount_mono_right hE)
        rw [hxt, he]
        apply lower_count_det_one_chain hm hr (lowerHalf_lt_half (2*t+1))
          (half_lt_upperHalf t) (fun s hs => upperHalf_anti (show t < s by omega))
          (Or.inl rfl)
        intro h3
        refine ⟨lowerHalf (2*m+1), lowerHalf_farey (by omega), lowerHalf_mono (by omega),
          (lowerHalf_lt_half _).trans (half_lt_upperHalf t), (lowerHalf_lt_half _).ne, ?_⟩
        intro s _
        exact ((lowerHalf_lt_half _).trans (half_lt_upperHalf s)).ne
      · have htm : t = m := by omega
        have hr3 : r = 3 := by omega
        have hNum := (normal_lowerHalf (2*t+1)).1
        rw [← hxt] at hNum
        have hright : aboveHalfEndpoint m < y := by
          apply corner_y_gt hm
          · have hh := h.2.2.2.1
            omega
          · have hh := h.2.2.2.2
            omega
        have hxhalf : x < 1/2 := by rw [hxt]; exact lowerHalf_lt_half _
        have hyhalf := (half_lt_aboveHalfEndpoint (show 0 < m by omega)).trans hright
        rw [he]
        apply lower_count_det_one_chain hm hr hxhalf hyhalf
          (fun s hs => (upperHalf_lt_endpoint (show 0 < m by omega) hs).trans hright) (Or.inl rfl)
        intro _
        refine ⟨aboveHalfEndpoint m, (endpoint_farey (show 1 ≤ m by omega) (by omega)).2,
          hxhalf.trans (half_lt_aboveHalfEndpoint (by omega)), hright,
          (half_lt_aboveHalfEndpoint (by omega)).ne', ?_⟩
        intro s hs
        exact (upperHalf_lt_endpoint (show 0 < m by omega) hs).ne'
  · obtain ⟨t, ht, hxt, hnden, hEt⟩ := endpoint_det_two_form hxpos h₂
    rw [hEt] at hE
    refine le_trans ?_ (betweenCount_mono_right hE)
    rw [hxt, he]
    exact lower_count_det_two hm hr ht (by omega)

theorem exact_of_noncentral_bound
    (h : ∀ n : ℕ, 92 ≤ n → ∀ x y, BadlyOrdered n x y →
      2 * x.num - x.den ≠ -1 → 2 * x.num - x.den ≠ -2 →
      proposedGap n ≤ betweenCount n x y) :
    ∀ n : ℕ, 92 ≤ n → a n = proposedGap n := by
  intro n hn
  apply a_eq_of_minimum _ (exact_upper_bound (by omega))
  intro x y hxy
  by_cases hc : 2 * x.num - x.den = -1 ∨ 2 * x.num - x.den = -2
  · exact central_lower_bound (by omega) hxy hc
  · exact h n hn x y hxy (fun he => hc (Or.inl he)) (fun he => hc (Or.inr he))

private def scaledSlope (n : ℕ) (z x : ℚ) : ℚ :=
  (n : ℚ) * ((z.den : ℚ) * x - z.num)

private lemma scaledSlope_strictMono {n : ℕ} (hn : 0 < n) (z : ℚ) :
    StrictMono (scaledSlope n z) := by
  intro x y h
  unfold scaledSlope
  exact mul_lt_mul_of_pos_left
    (sub_lt_sub_right (mul_lt_mul_of_pos_left h (by exact_mod_cast z.pos)) _)
    (by exact_mod_cast hn)

private lemma dirichlet_farey {x : ℚ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) {R : ℕ}
    (hR : 0 < R) :
    ∃ z : ℚ, IsFarey R z ∧ |(z.den : ℚ)*x-z.num| ≤ 1/(R : ℚ) := by
  obtain ⟨z, he, hd⟩ := Real.exists_rat_abs_sub_le_and_den_le (x : ℝ) hR
  have her : |x - z| ≤ 1 / (((R : ℚ) + 1) * z.den) := by
    apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    exact he
  have hzden : (0 : ℚ) < z.den := by exact_mod_cast z.pos
  have hR' : (0 : ℚ) < R := by exact_mod_cast hR
  have hzEq : (z.den : ℚ) * z = z.num := by
    rw [mul_comm]
    exact Rat.mul_den_eq_num z
  have hδ : |(z.den : ℚ)*x-z.num| ≤ 1/((R : ℚ) + 1) := by
    rw [← hzEq, ← mul_sub, abs_mul, abs_of_pos hzden]
    calc
      (z.den : ℚ) * |x-z| ≤ z.den * (1/(((R : ℚ)+1)*z.den)) :=
        mul_le_mul_of_nonneg_left her hzden.le
      _ = 1/((R : ℚ)+1) := by field_simp
  have hsmall : (1 : ℚ)/((R : ℚ)+1) < 1 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have hAbs := abs_le.mp (hδ.trans hsmall.le)
  have hznum0 : 0 ≤ z.num := by
    by_contra! hz
    have hh : (z.num : ℚ) ≤ -1 := by exact_mod_cast (show z.num ≤ -1 by omega)
    have hprod : (0 : ℚ) ≤ z.den * x := mul_nonneg hzden.le hx₀
    linarith [hδ.trans_lt hsmall, le_abs_self ((z.den : ℚ)*x-z.num)]
  have hznum1 : z.num ≤ z.den := by
    by_contra! hz
    have hh : (z.den : ℚ) + 1 ≤ z.num := by exact_mod_cast (show (z.den : ℤ)+1 ≤ z.num by omega)
    have hprod : (z.den : ℚ)*x ≤ z.den := by
      simpa using mul_le_mul_of_nonneg_left hx₁ hzden.le
    linarith [hδ.trans_lt hsmall, neg_le_abs ((z.den : ℚ)*x-z.num)]
  exact ⟨z, ⟨Rat.num_nonneg.mp hznum0, by simpa [Rat.le_iff] using hznum1, hd⟩,
    hδ.trans ((div_le_div_iff₀ (by positivity) hR').mpr (by linarith))⟩

private lemma least_dirichlet_farey {x : ℚ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) {R : ℕ}
    (hR : 0 < R) :
    ∃ z : ℚ, IsFarey R z ∧ |(z.den : ℚ)*x-z.num| ≤ 1/(R : ℚ) ∧
      ∀ w : ℚ, IsFarey R w → |(w.den : ℚ)*x-w.num| ≤ 1/(R : ℚ) → z.den ≤ w.den := by
  let eligible (k : ℕ) : Prop :=
    ∃ z : ℚ, z.den = k ∧ IsFarey R z ∧ |(z.den : ℚ)*x-z.num| ≤ 1/(R : ℚ)
  have he : ∃ k, eligible k := by
    obtain ⟨z, hz₁, hz₂⟩ := dirichlet_farey hx₀ hx₁ hR
    exact ⟨z.den, z, rfl, hz₁, hz₂⟩
  classical
  obtain ⟨z, hz, hz₁, hz₂⟩ := Nat.find_spec he
  refine ⟨z, hz₁, hz₂, ?_⟩
  intro w hw₁ hw₂
  rw [hz]
  exact Nat.find_min' he ⟨w, rfl, hw₁, hw₂⟩

private lemma bezout_fraction (z : ℚ) :
    ∃ r s : ℤ, (z.den : ℤ) * r - z.num * s = 1 := by
  have hcop : IsCoprime (z.den : ℤ) z.num := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd, Int.natAbs_natCast, Nat.gcd_comm]
    exact z.reduced.gcd_eq_one
  obtain ⟨r, s, hs⟩ := hcop
  exact ⟨r, -s, by linear_combination hs⟩

private lemma bezout_inverse {p q r s h j : ℤ} (hBez : q*r-p*s=1) :
    q*(r*h+p*j)-p*(s*h+q*j)=h ∧ -s*(r*h+p*j)+r*(s*h+q*j)=j := by
  constructor
  · linear_combination h*hBez
  · linear_combination j*hBez

private lemma coprime_transform {p q r s h j : ℤ} (hBez : q*r-p*s=1)
    (hc : h.natAbs.Coprime j.natAbs) :
    (r*h+p*j).natAbs.Coprime (s*h+q*j).natAbs := by
  have hg : IsCoprime h j := Int.isCoprime_iff_gcd_eq_one.mpr hc.gcd_eq_one
  obtain ⟨a, b, hab⟩ := hg
  have hi := bezout_inverse (h := h) (j := j) hBez
  rw [Nat.coprime_iff_gcd_eq_one, ← Int.gcd, ← Int.isCoprime_iff_gcd_eq_one]
  exact ⟨a*q-b*s, b*r-a*p, by linear_combination hab + a*hi.1 + b*hi.2⟩

private def wedgeDen (z : ℚ) (s h j : ℤ) : ℤ :=
  s*h+(z.den : ℤ)*j

private def wedgeNum (z : ℚ) (r h j : ℤ) : ℤ :=
  r*h+z.num*j

private def wedgeFrac (z : ℚ) (r s h j : ℤ) : ℚ :=
  (wedgeNum z r h j : ℚ) / (wedgeDen z s h j : ℚ)

private lemma scaledSlope_wedgeFrac (n : ℕ) {z : ℚ} {r s h j : ℤ}
    (hBez : (z.den : ℤ)*r-z.num*s=1) (hd : 0 < wedgeDen z s h j) :
    scaledSlope n z (wedgeFrac z r s h j) = (n : ℚ)*h/(wedgeDen z s h j : ℚ) := by
  have hi := (bezout_inverse (h := h) (j := j) hBez).1
  have hd₀ : (0 : ℚ) < (wedgeDen z s h j : ℚ) := by exact_mod_cast hd
  have he : (z.den : ℚ) * (wedgeNum z r h j : ℚ) -
      (z.num : ℚ) * (wedgeDen z s h j : ℚ) = h := by
    exact_mod_cast (show (z.den : ℤ)*wedgeNum z r h j-z.num*wedgeDen z s h j=h from hi)
  unfold scaledSlope wedgeFrac
  field_simp [hd₀.ne']
  linear_combination (n : ℚ)*he

private lemma wedgeFrac_normal {z : ℚ} {r s h j : ℤ}
    (hBez : (z.den : ℤ)*r-z.num*s=1) (hd : 0 < wedgeDen z s h j)
    (hc : h.natAbs.Coprime j.natAbs) :
    (wedgeFrac z r s h j).num = wedgeNum z r h j ∧
    ((wedgeFrac z r s h j).den : ℤ) = wedgeDen z s h j := by
  exact rat_normal hd (coprime_transform hBez hc)

private lemma wedgeFrac_inj {z : ℚ} {r s h₁ h₂ j₁ j₂ : ℤ}
    (hBez : (z.den : ℤ)*r-z.num*s=1)
    (hd₁ : 0 < wedgeDen z s h₁ j₁) (hd₂ : 0 < wedgeDen z s h₂ j₂)
    (hc₁ : h₁.natAbs.Coprime j₁.natAbs) (hc₂ : h₂.natAbs.Coprime j₂.natAbs)
    (he : wedgeFrac z r s h₁ j₁ = wedgeFrac z r s h₂ j₂) :
    h₁ = h₂ ∧ j₁ = j₂ := by
  obtain ⟨hn₁, hh₁⟩ := wedgeFrac_normal hBez hd₁ hc₁
  obtain ⟨hn₂, hh₂⟩ := wedgeFrac_normal hBez hd₂ hc₂
  have hnum : wedgeNum z r h₁ j₁ = wedgeNum z r h₂ j₂ := by rw [← hn₁, he, hn₂]
  have hden : wedgeDen z s h₁ j₁ = wedgeDen z s h₂ j₂ := by rw [← hh₁, he, hh₂]
  have hi₁ := bezout_inverse (h := h₁) (j := j₁) hBez
  have hi₂ := bezout_inverse (h := h₂) (j := j₂) hBez
  change (z.den : ℤ)*wedgeNum z r h₁ j₁-z.num*wedgeDen z s h₁ j₁=h₁ ∧
    -s*wedgeNum z r h₁ j₁+r*wedgeDen z s h₁ j₁=j₁ at hi₁
  rw [hnum, hden] at hi₁
  exact ⟨hi₁.1.symm.trans hi₂.1, hi₁.2.symm.trans hi₂.2⟩

private lemma lattice_count {n : ℕ} (hn : 0 < n) {x y z : ℚ}
    (hx : 0 ≤ x) (hy : y ≤ 1) {r s : ℤ} (hBez : (z.den : ℤ)*r-z.num*s = 1)
    (H : Finset ℤ) (J : ℤ → Finset ℤ)
    (hvalid : ∀ h ∈ H, ∀ j ∈ J h, h.natAbs.Coprime j.natAbs ∧
      0 < wedgeDen z s h j ∧ wedgeDen z s h j ≤ n ∧
      scaledSlope n z x < (n : ℚ)*h/(wedgeDen z s h j : ℚ) ∧
      (n : ℚ)*h/(wedgeDen z s h j : ℚ) < scaledSlope n z y) :
    (∑ h ∈ H, (J h).card) ≤ betweenCount n x y := by
  let f : (Σ _ : ℤ, ℤ) → ℚ := fun u => wedgeFrac z r s u.1 u.2
  have hsub : (H.sigma J).image f ⊆ betweenFinset n x y := by
    intro a ha
    obtain ⟨⟨h,j⟩, hm, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hh, hj⟩ := Finset.mem_sigma.mp hm
    obtain ⟨hc, hd, hdN, hleft, hright⟩ := hvalid h hh j hj
    have hslope := scaledSlope_wedgeFrac n hBez hd
    have hmono := scaledSlope_strictMono hn z
    have hl : x < f ⟨h,j⟩ := hmono.lt_iff_lt.mp (hslope ▸ hleft)
    have hr : f ⟨h,j⟩ < y := hmono.lt_iff_lt.mp (hslope ▸ hright)
    have hden := (wedgeFrac_normal hBez hd hc).2
    have hden' : (f ⟨h,j⟩).den ≤ n := by
      change (wedgeFrac z r s h j).den ≤ n
      exact_mod_cast (hden.le.trans hdN)
    exact mem_betweenFinset.mpr ⟨⟨hx.trans hl.le, hr.le.trans hy, hden'⟩, hl, hr⟩
  have hf : Set.InjOn f (H.sigma J : Set (Σ _ : ℤ, ℤ)) := by
    rintro ⟨h₁,j₁⟩ hm₁ ⟨h₂,j₂⟩ hm₂ he
    obtain ⟨hh₁,hj₁⟩ := Finset.mem_sigma.mp (Finset.mem_coe.mp hm₁)
    obtain ⟨hh₂,hj₂⟩ := Finset.mem_sigma.mp (Finset.mem_coe.mp hm₂)
    obtain ⟨hc₁,hd₁,_⟩ := hvalid h₁ hh₁ j₁ hj₁
    obtain ⟨hc₂,hd₂,_⟩ := hvalid h₂ hh₂ j₂ hj₂
    obtain ⟨rfl,rfl⟩ := wedgeFrac_inj hBez hd₁ hd₂ hc₁ hc₂ he
    rfl
  have hcount := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hf, Finset.card_sigma] at hcount
  exact hcount

private def primitiveWindow (h : ℕ) (A B : ℚ) : Finset ℤ :=
  ((Finset.range (B.ceil - A.floor - 1).toNat).image (fun k : ℕ => A.floor + 1 + (k : ℤ))).filter
    (fun j => h.Coprime j.natAbs)

private lemma mem_primitiveWindow {h : ℕ} {A B : ℚ} {j : ℤ} :
    j ∈ primitiveWindow h A B ↔ A < (j : ℚ) ∧ (j : ℚ) < B ∧ h.Coprime j.natAbs := by
  have hA : A.floor = ⌊A⌋ := rfl
  have hB : B.ceil = ⌈B⌉ := by
    rw [Rat.ceil_eq_neg_floor_neg]
    change -⌊-B⌋ = ⌈B⌉
    rw [← Int.ceil_neg, neg_neg]
  simp only [primitiveWindow, Finset.mem_filter, Finset.mem_image, Finset.mem_range, hA, hB]
  rw [← Int.floor_lt, ← Int.lt_ceil]
  constructor
  · rintro ⟨⟨k, hk, rfl⟩, hc⟩
    exact ⟨by omega, by omega, hc⟩
  · rintro ⟨ha, hb, hc⟩
    exact ⟨⟨(j-⌊A⌋-1).toNat, by omega, by omega⟩, hc⟩

private def slopeLayerUpper (n e : ℕ) (X : ℚ) : ℚ :=
  if X = 0 then (n : ℚ)+1 else min ((n : ℚ)+1) ((n : ℚ)*e/X)

private def slopeLayer (n : ℕ) (q : ℕ) (s : ℤ) (ε : ℤ) (e : ℕ) (X Y : ℚ) : Finset ℤ :=
  let shift : ℤ := s*(ε*(e : ℤ))
  primitiveWindow e (((n : ℚ)*e/Y-shift)/q) ((slopeLayerUpper n e X-shift)/q)

private lemma slopeLayer_bounds {n : ℕ} (hn : 0 < n) {z : ℚ} {s ε : ℤ} {e : ℕ}
    (he : 0 < e) {X Y : ℚ} (hX : 0 ≤ X) (hXY : X < Y)
    {j : ℤ} (hj : j ∈ slopeLayer n z.den s ε e X Y) :
    let d := wedgeDen z s (ε*e) j
    0 < d ∧ d ≤ n ∧ X < (n : ℚ)*e/(d : ℚ) ∧ (n : ℚ)*e/(d : ℚ) < Y ∧
      e.Coprime j.natAbs := by
  have hnQ : (0 : ℚ) < n := by exact_mod_cast hn
  have heQ : (0 : ℚ) < e := by exact_mod_cast he
  have hqd : (0 : ℚ) < z.den := by exact_mod_cast z.pos
  have hY := hX.trans_lt hXY
  unfold slopeLayer at hj
  obtain ⟨hlo, hup, hc⟩ := mem_primitiveWindow.mp hj
  rw [div_lt_iff₀ hqd] at hlo
  rw [lt_div_iff₀ hqd] at hup
  let d := wedgeDen z s (ε*e) j
  have hdEq : (d : ℚ) = ((s*(ε*(e : ℤ)) : ℤ) : ℚ) + (j : ℚ)*z.den := by
    dsimp [d, wedgeDen]
    push_cast
    ring
  have hDl : (n : ℚ)*e/Y < d := by rw [hdEq]; linarith
  have hDu : (d : ℚ) < slopeLayerUpper n e X := by rw [hdEq]; linarith
  have hd : (0 : ℚ) < d := (div_pos (mul_pos hnQ heQ) hY).trans hDl
  have hD : (d : ℚ) < (n : ℚ)+1 := by
    apply hDu.trans_le
    unfold slopeLayerUpper
    split_ifs <;> simp
  have hDi : d ≤ n := by
    have hh : (d : ℤ) < (n : ℤ)+1 := by exact_mod_cast hD
    omega
  refine ⟨by exact_mod_cast hd, hDi, ?_, ?_, hc⟩
  · by_cases hx : X = 0
    · simpa [hx] using div_pos (mul_pos hnQ heQ) hd
    · have hXP : 0 < X := hX.lt_of_ne (Ne.symm hx)
      rw [lt_div_iff₀ hd]
      have hD' : (d : ℚ) < (n : ℚ)*e/X :=
        hDu.trans_le (by simp [slopeLayerUpper, hx])
      rw [lt_div_iff₀ hXP] at hD'
      simpa only [mul_comm X] using hD'
  · rw [div_lt_iff₀ hd]
    rw [div_lt_iff₀ hY] at hDl
    simpa only [mul_comm Y] using hDl

private def signedEmbedding (ε : ℤ) (hε : ε = 1 ∨ ε = -1) : ℕ ↪ ℤ where
  toFun := fun e => ε*(e : ℤ)
  inj' := by
    intro a b h
    have he : ε ≠ 0 := by omega
    exact Int.ofNat.inj (mul_left_cancel₀ he h)

private lemma slopeLayers_lower {n : ℕ} (hn : 0 < n) {x y z : ℚ} (hx : 0 ≤ x) (hy : y ≤ 1)
    {r s ε : ℤ} (hBez : (z.den : ℤ)*r-z.num*s=1) (hε : ε = 1 ∨ ε = -1)
    {X Y : ℚ} (hX : 0 ≤ X) (hXY : X < Y)
    (hXL : scaledSlope n z x ≤ (if ε = 1 then X else -Y))
    (hYR : (if ε = 1 then Y else -X) ≤ scaledSlope n z y) (E : Finset ℕ)
    (hE : ∀ e ∈ E, 0 < e) :
    (∑ e ∈ E, (slopeLayer n z.den s ε e X Y).card) ≤ betweenCount n x y := by
  let emb := signedEmbedding ε hε
  let J := fun h : ℤ => slopeLayer n z.den s ε h.natAbs X Y
  have hb := lattice_count hn hx hy hBez (E.map emb) J ?_
  · rw [Finset.sum_map] at hb
    convert hb using 1
    apply Finset.sum_congr rfl
    intro e _
    have he : (emb e).natAbs = e := by
      change (ε*(e : ℤ)).natAbs = e
      rcases hε with rfl | rfl <;> simp
    simp [J, he]
  · intro h hh j hj
    obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp hh
    change (ε*(e : ℤ)).natAbs.Coprime j.natAbs ∧
      0 < wedgeDen z s (ε*e) j ∧ wedgeDen z s (ε*e) j ≤ n ∧
      scaledSlope n z x < (n : ℚ)*((ε*(e : ℤ) : ℤ) : ℚ)/(wedgeDen z s (ε*e) j : ℚ) ∧
      (n : ℚ)*((ε*(e : ℤ) : ℤ) : ℚ)/(wedgeDen z s (ε*e) j : ℚ) < scaledSlope n z y
    have he' : (ε*(e : ℤ)).natAbs = e := by
      rcases hε with rfl | rfl <;> simp
    change j ∈ slopeLayer n z.den s ε (ε*(e : ℤ)).natAbs X Y at hj
    rw [he'] at hj ⊢
    obtain ⟨hd, hdn, hA, hB, hc⟩ := slopeLayer_bounds hn (hE e he) hX hXY hj
    refine ⟨hc, hd, hdn, ?_, ?_⟩
    all_goals
      rcases hε with rfl | rfl
      · simp only [one_mul, Int.cast_natCast] at *
        first | exact hXL.trans_lt hA | exact hB.trans_le hYR
      · norm_num at hXL hYR ⊢
        first
        | calc
            scaledSlope n z x ≤ -Y := hXL
            _ < -((n : ℚ)*e/(wedgeDen z s (-1 * (e : ℤ)) j : ℚ)) := neg_lt_neg hB
            _ = _ := by simp [neg_div]
        | calc
            _ = -((n : ℚ)*e/(wedgeDen z s (-1 * (e : ℤ)) j : ℚ)) := by simp [neg_div]
            _ < -X := neg_lt_neg hA
            _ ≤ scaledSlope n z y := hYR

private lemma parent_vectors {z : ℚ} (hP : 0 < z.num) (hQ : z.num < z.den) :
    ∃ u v : ℤ, 0 < v ∧ v < z.den ∧ (z.den : ℤ)*u-z.num*v = 1 := by
  obtain ⟨r,s,h⟩ := bezout_fraction z
  let v := s % (z.den : ℤ)
  let u := r-z.num*(s/(z.den : ℤ))
  have hden : (0 : ℤ) < z.den := by exact_mod_cast z.pos
  have hv₀ : 0 ≤ v := Int.emod_nonneg _ hden.ne'
  have hvQ : v < z.den := Int.emod_lt_of_pos _ hden
  have hvec : (z.den : ℤ)*u-z.num*v = 1 := by
    dsimp [u,v]
    linear_combination h-z.num*(Int.emod_add_mul_ediv s (z.den : ℤ))
  have hvPos : 0 < v := by
    by_contra! hn
    have hv : v = 0 := by omega
    have hd : (z.den : ℤ) ∣ 1 := ⟨u,by simpa [hv] using hvec.symm⟩
    have hd' : z.den ∣ 1 := by exact_mod_cast hd
    have hq := Nat.dvd_one.mp hd'
    omega
  exact ⟨u,v,hvPos,hvQ,hvec⟩

private lemma parent_fraction_bounds {z : ℚ} (hP : 0 < z.num) (hQ : z.num < z.den)
    {u v : ℤ} (hv : 0 < v) (hvq : v < z.den)
    (hd : (z.den : ℤ)*u-z.num*v = 1 ∨ (z.den : ℤ)*u-z.num*v = -1) :
    ∀ R ≥ z.den, IsFarey R ((u : ℚ)/v) ∧ (((u : ℚ)/v).den : ℤ) = v ∧ ((u : ℚ)/v).num = u := by
  have hpq : (0 : ℤ) < z.den := by exact_mod_cast z.pos
  have hprod : 1 ≤ z.num*v := by
    have h := Int.mul_pos hP hv
    omega
  have hcprod : 1 ≤ ((z.den : ℤ)-z.num)*v := by
    have h := Int.mul_pos (show 0 < (z.den : ℤ)-z.num by omega) hv
    omega
  have hu : 0 ≤ u := by
    by_contra! hn
    have he := mul_neg_of_pos_of_neg hpq hn
    rcases hd with hd | hd <;> linarith
  have huv : u ≤ v := by
    by_contra! hn
    have he := mul_pos hpq (show 0 < u-v by omega)
    have he' : (z.den : ℤ)*u-(z.den : ℤ)*v > 0 := by nlinarith
    rcases hd with hd | hd <;> linarith
  have hg : IsCoprime u v := by
    rcases hd with h | h
    · refine ⟨z.den,-z.num,?_⟩
      linear_combination h
    · refine ⟨-(z.den : ℤ),z.num,?_⟩
      linear_combination -h
  have hc : u.natAbs.Coprime v.natAbs :=
    Nat.coprime_iff_gcd_eq_one.mpr (Int.isCoprime_iff_gcd_eq_one.mp hg)
  obtain ⟨hnum,hden⟩ := rat_normal hv hc
  intro R hR
  have hvQ : (0 : ℚ) < v := by exact_mod_cast hv
  have hnum0 : (0 : ℚ) ≤ u := by exact_mod_cast hu
  have huvQ : (u : ℚ) ≤ v := by exact_mod_cast huv
  refine ⟨⟨div_nonneg hnum0 hvQ.le, (div_le_iff₀ hvQ).mpr (by simpa using huvQ), ?_⟩, hden,hnum⟩
  have hh : (((u : ℚ)/v).den : ℤ) ≤ R := by rw [hden]; omega
  exact_mod_cast hh

private lemma least_dirichlet_parent_bounds {R : ℕ} (hR : 0 < R) {x z : ℚ}
    (hz : IsFarey R z) (hP : 0 < z.num) (hQ : z.num < z.den)
    (he : |(z.den : ℚ)*x-z.num| ≤ 1/(R : ℚ))
    (hmin : ∀ w : ℚ, IsFarey R w → |(w.den : ℚ)*x-w.num| ≤ 1/(R : ℚ) → z.den ≤ w.den) :
    ∃ u v : ℤ, 0 < v ∧ v < z.den ∧ (z.den : ℤ)*u-z.num*v = 1 ∧
      (0 < (z.den : ℚ)*x-z.num →
        (z.den : ℚ)*x-z.num < ((R : ℚ)-z.den)/((R : ℚ)*(v : ℚ))) ∧
      (0 < (z.num : ℚ)-(z.den : ℚ)*x →
        (z.num : ℚ)-(z.den : ℚ)*x < ((R : ℚ)-z.den)/
          ((R : ℚ)*((z.den : ℚ)-(v : ℚ)))) := by
  obtain ⟨u,v,hv,hvq,hd⟩ := parent_vectors hP hQ
  let vL := (z.den : ℤ)-v
  let uL := z.num-u
  have hvL : 0 < vL := by dsimp [vL]; omega
  have hvLq : vL < z.den := by dsimp [vL]; omega
  have hdL : (z.den : ℤ)*uL-z.num*vL = -1 := by
    dsimp [uL,vL]
    linear_combination -hd
  obtain ⟨hw,hwD,hwN⟩ := parent_fraction_bounds hP hQ hv hvq (Or.inl hd) R hz.2.2
  obtain ⟨hwL,hwLD,hwLN⟩ := parent_fraction_bounds hP hQ hvL hvLq (Or.inr hdL) R hz.2.2
  have hR' : (0 : ℚ) < R := by exact_mod_cast hR
  have hq' : (0 : ℚ) < z.den := by exact_mod_cast z.pos
  have hv' : (0 : ℚ) < v := by exact_mod_cast hv
  have hvL' : (0 : ℚ) < vL := by exact_mod_cast hvL
  have hvR : (v : ℚ) < R := by exact_mod_cast (show v < (R : ℤ) by have hh := hz.2.2; omega)
  have hvLR : (vL : ℚ) < R := by exact_mod_cast (show vL < (R : ℤ) by have hh := hz.2.2; omega)
  let δ : ℚ := (z.den : ℚ)*x-z.num
  have hδ : δ ≤ 1/(R : ℚ) := (abs_le.mp he).2
  have hδL : -δ ≤ 1/(R : ℚ) := by linarith [(abs_le.mp he).1]
  have hdu : (z.den : ℚ)*(u : ℚ)-(z.num : ℚ)*(v : ℚ) = 1 := by exact_mod_cast hd
  have hduL : (z.den : ℚ)*(uL : ℚ)-(z.num : ℚ)*(vL : ℚ) = -1 := by exact_mod_cast hdL
  refine ⟨u,v,hv,hvq,hd,?_,?_⟩
  · intro _
    change δ < _
    by_contra! hbad
    have hb := (div_le_iff₀ (mul_pos hR' hv')).mp hbad
    have herr : (u : ℚ)-(v : ℚ)*x = (1-(v : ℚ)*δ)/(z.den : ℚ) := by
      field_simp
      dsimp [δ]
      linear_combination hdu
    have hRpos : 0 < (u : ℚ)-(v : ℚ)*x := by
      have hh := (mul_le_mul_of_nonneg_left hδ hv'.le).trans_lt
        (show (v : ℚ)*(1/(R : ℚ)) < 1 by rw [mul_one_div]; exact (div_lt_iff₀ hR').mpr (by linarith))
      rw [herr]
      exact div_pos (by linarith) hq'
    have hRle : (u : ℚ)-(v : ℚ)*x ≤ 1/(R : ℚ) := by
      rw [herr]
      refine (div_le_div_iff₀ hq' hR').mpr ?_
      nlinarith
    have heR : |((u : ℚ)/v).den * x - ((u : ℚ)/v).num| ≤ 1/(R : ℚ) := by
      have hcast : (((u : ℚ)/v).den : ℚ) = (v : ℚ) := by exact_mod_cast hwD
      rw [hcast,hwN,abs_sub_comm,abs_of_pos hRpos]
      exact hRle
    have hh := hmin _ hw heR
    omega
  · intro _
    have heV : ((vL : ℤ) : ℚ) = (z.den : ℚ)-(v : ℚ) := by dsimp [vL]; push_cast; rfl
    change (z.num : ℚ)-(z.den : ℚ)*x < _
    rw [← heV]
    have heδ : (z.num : ℚ)-(z.den : ℚ)*x = -δ := by dsimp [δ]; ring
    rw [heδ]
    by_contra! hbad
    have hb := (div_le_iff₀ (mul_pos hR' hvL')).mp hbad
    have herr : (vL : ℚ)*x-(uL : ℚ) = (1-(vL : ℚ)*(-δ))/(z.den : ℚ) := by
      field_simp
      dsimp [δ]
      linear_combination -hduL
    have hLpos : 0 < (vL : ℚ)*x-(uL : ℚ) := by
      have hh := (mul_le_mul_of_nonneg_left hδL hvL'.le).trans_lt
        (show (vL : ℚ)*(1/(R : ℚ)) < 1 by rw [mul_one_div]; exact (div_lt_iff₀ hR').mpr (by linarith))
      rw [herr]
      exact div_pos (by linarith) hq'
    have hLle : (vL : ℚ)*x-(uL : ℚ) ≤ 1/(R : ℚ) := by
      rw [herr]
      refine (div_le_div_iff₀ hq' hR').mpr ?_
      nlinarith
    have heL : |((uL : ℚ)/vL).den*x-((uL : ℚ)/vL).num| ≤ 1/(R : ℚ) := by
      have hcast : (((uL : ℚ)/vL).den : ℚ) = (vL : ℚ) := by exact_mod_cast hwLD
      rw [hcast,hwLN,abs_of_pos hLpos]
      exact hLle
    have hh := hmin _ hwL heL
    omega

private def phiTotal (m : ℕ) : ℕ :=
  ∑ i ∈ Finset.Icc 1 m, Nat.totient i

private lemma phiTotal_succ (m : ℕ) :
    phiTotal (m+1) = phiTotal m + Nat.totient (m+1) := by
  unfold phiTotal
  rw [show Finset.Icc 1 (m+1) = insert (m+1) (Finset.Icc 1 m) by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega]
  rw [Finset.sum_insert (by simp), add_comm]

private lemma divisor_antidiagonal_sum {R : Type*} [AddCommMonoid R]
    (m : ℕ) (F : ℕ → ℕ → R) :
    (∑ k ∈ Finset.Icc 1 m, ∑ p ∈ k.divisorsAntidiagonal, F p.1 p.2) =
      ∑ d ∈ Finset.Icc 1 m, ∑ j ∈ Finset.Icc 1 (m/d), F d j := by
  rw [Finset.sum_sigma' (Finset.Icc 1 m) Nat.divisorsAntidiagonal (fun _ p => F p.1 p.2),
    Finset.sum_sigma' (Finset.Icc 1 m) (fun d => Finset.Icc 1 (m/d)) F]
  refine Finset.sum_bij' (fun a _ => ⟨a.2.1, a.2.2⟩)
    (fun b _ => ⟨b.1 * b.2, (b.1,b.2)⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨k, d, j⟩ ha
    obtain ⟨hk, hp⟩ := Finset.mem_sigma.mp ha
    change k ∈ Finset.Icc 1 m at hk
    change (d,j) ∈ k.divisorsAntidiagonal at hp
    obtain ⟨hk₁, hkm⟩ := Finset.mem_Icc.mp hk
    obtain ⟨hp, _⟩ := Nat.mem_divisorsAntidiagonal.mp hp
    have hd : 0 < d := by
      by_contra! hz
      have : d = 0 := by omega
      simp [this] at hp
      omega
    have hj : 0 < j := by
      by_contra! hz
      have : j = 0 := by omega
      simp [this] at hp
      omega
    apply Finset.mem_sigma.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨hd, ?_⟩, Finset.mem_Icc.mpr ⟨hj, ?_⟩⟩
    · exact (Nat.le_mul_of_pos_right d hj).trans (hp.le.trans hkm)
    · exact (Nat.le_div_iff_mul_le hd).mpr (by simpa [Nat.mul_comm] using hp.le.trans hkm)
  · rintro ⟨d,j⟩ hb
    obtain ⟨hd,hj⟩ := Finset.mem_sigma.mp hb
    obtain ⟨hd₁, hdm⟩ := Finset.mem_Icc.mp hd
    obtain ⟨hj₁, hjm⟩ := Finset.mem_Icc.mp hj
    have hpos : 0 < d*j := Nat.mul_pos hd₁ hj₁
    refine Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, ?_⟩,
      Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, hpos.ne'⟩⟩
    simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hd₁).mp hjm
  · rintro ⟨k,d,j⟩ ha
    obtain ⟨_,hp⟩ := Finset.mem_sigma.mp ha
    change (d,j) ∈ k.divisorsAntidiagonal at hp
    obtain ⟨hp,_⟩ := Nat.mem_divisorsAntidiagonal.mp hp
    change d*j = k at hp
    subst k
    rfl
  · rintro ⟨d,j⟩ _
    rfl
  · rintro ⟨k,d,j⟩ _
    rfl

private lemma sum_pos_integers (t : ℕ) :
    (∑ j ∈ Finset.Icc 1 t, (j : ℚ)) * 2 = (t : ℚ) * ((t : ℚ)+1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show Finset.Icc 1 (t+1) = insert (t+1) (Finset.Icc 1 t) by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega]
    rw [Finset.sum_insert (by simp)]
    push_cast
    linarith [show (t : ℚ) + 1 + 1 = (t : ℚ) + 2 by ring,
      show ((t : ℚ)+1)*((t : ℚ)+2) = (t : ℚ)*((t : ℚ)+1) + 2*((t : ℚ)+1) by ring]

private lemma phiTotal_formula (m : ℕ) :
    2 * (phiTotal m : ℚ) =
      ∑ d ∈ Finset.Icc 1 m, (ArithmeticFunction.moebius d : ℚ) *
        ((m/d : ℕ) : ℚ) * (((m/d : ℕ) : ℚ)+1) := by
  have hf : ∀ k : ℕ, 0 < k → ∑ j ∈ k.divisors, (Nat.totient j : ℚ) = (k : ℚ) := by
    intro k _
    exact_mod_cast Nat.sum_totient k
  have ht := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (f := fun k => (Nat.totient k : ℚ)) (g := fun k => (k : ℚ))).mp hf
  have hsum : (phiTotal m : ℚ) =
      ∑ k ∈ Finset.Icc 1 m, ∑ p ∈ k.divisorsAntidiagonal,
        (ArithmeticFunction.moebius p.1 : ℚ) * (p.2 : ℚ) := by
    unfold phiTotal
    push_cast
    refine Finset.sum_congr rfl fun k hk => ?_
    exact (ht k (Finset.mem_Icc.mp hk).1).symm
  rw [hsum, divisor_antidiagonal_sum m (fun i j => (ArithmeticFunction.moebius i : ℚ) * (j : ℚ)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← Finset.mul_sum]
  have ih := sum_pos_integers (m/d)
  linear_combination (ArithmeticFunction.moebius d : ℚ) * ih

private def totientFast : ℕ → ℕ → ℕ
  | 0, n => n
  | k+1, n =>
    if n ≤ 1 then n
    else
      let p := n.minFac
      let q := n/p
      (if p ∣ q then p else p-1) * totientFast k q

private lemma totientFast_eq {fuel n : ℕ} (hn : n ≤ fuel+1) :
    totientFast fuel n = Nat.totient n := by
  induction fuel generalizing n with
  | zero =>
    interval_cases n <;> decide
  | succ fuel ih =>
    unfold totientFast
    split_ifs with hn'
    · interval_cases n <;> decide
    let p := n.minFac
    let q := n/p
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have h₁ : p*q = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
    have h₂ : q < n := Nat.div_lt_self (by omega) hp.one_lt
    change (if p ∣ q then p else p-1)*totientFast fuel q = _
    rw [ih (by omega), ← h₁]
    split_ifs with h
    · exact (Nat.totient_mul_of_prime_of_dvd hp h).symm
    · exact (Nat.totient_mul_of_prime_of_not_dvd hp h).symm

private def fastPhiCheck : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | fuel + 1, m, prev =>
    let v := prev + totientFast m m
    decide (2*m*(m+1) ≤ 7*v) && fastPhiCheck fuel (m+1) v

private lemma fastPhiCheck_sound {fuel m k : ℕ} (hm : 1 ≤ m)
    (h : fastPhiCheck fuel m (phiTotal (m-1)) = true)
    (hk : m ≤ k) (hkm : k < m + fuel) :
    2*k*(k+1) ≤ 7 * phiTotal k := by
  induction fuel generalizing m with
  | zero => omega
  | succ fuel ih =>
    have hm' : phiTotal (m-1) + Nat.totient m = phiTotal m := by
      convert (phiTotal_succ (m-1)).symm using 1 <;> congr <;> omega
    rw [fastPhiCheck, totientFast_eq (by omega : m ≤ m+1), hm', Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hk' : k = m
    · simpa [hk'] using h.1
    · exact ih (m := m+1) (by omega) (by simpa using h.2) (by omega) (by omega)

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 12000 in
private lemma phiTotal_small_check : fastPhiCheck 329 1 0 = true := by decide +kernel

private lemma moebius_lower128 :
    (607 : ℚ)/1000 ≤ ∑ d ∈ Finset.Icc 1 128, (ArithmeticFunction.moebius d : ℚ)/(d : ℚ)^2 := by
  decide +kernel

private lemma harmonic_upper128 :
    (∑ d ∈ Finset.Icc (1 : ℕ) 128, (1 : ℚ)/(d : ℚ)) ≤ 6 := by
  decide +kernel

private lemma reciprocal_square_tail {m : ℕ} (hm : 128 ≤ m) :
    (∑ d ∈ Finset.Icc (129 : ℕ) m, (1 : ℚ)/(d : ℚ)^2) ≤ 1/128 - 1/(m : ℚ) := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ t ht ih =>
    have hte : Finset.Icc (129 : ℕ) (t+1) = insert (t+1) (Finset.Icc 129 t) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hte, Finset.sum_insert (by simp)]
    have htq : (0 : ℚ) < t := by exact_mod_cast (by omega : 0 < t)
    have hs : (0 : ℚ) < (t : ℚ)+1 := by positivity
    have hstep : (1 : ℚ)/((t : ℚ)+1)^2 ≤ 1/(t : ℚ) - 1/((t : ℚ)+1) := by
      field_simp [htq.ne', hs.ne']
      nlinarith
    push_cast
    linarith

private lemma floor_triangle_bounds {m d : ℕ} (hd : 1 ≤ d) (hdm : d ≤ m) :
    let x := (m : ℚ)/d
    let k := ((m/d : ℕ) : ℚ)
    x^2-x ≤ k*(k+1) ∧ k*(k+1) ≤ x^2+x ∧ 1 ≤ x := by
  let x := (m : ℚ)/d
  let k := ((m/d : ℕ) : ℚ)
  have hd' : (0 : ℚ) < d := by exact_mod_cast hd
  have h₁ : 1 ≤ x := by
    dsimp [x]
    apply (le_div_iff₀ hd').mpr
    exact_mod_cast (by simpa using hdm : 1*d ≤ m)
  have hk₀ : k ≤ x := by
    dsimp [x,k]
    apply (le_div_iff₀ hd').mpr
    exact_mod_cast Nat.div_mul_le_self m d
  have hk₁ : x ≤ k+1 := by
    dsimp [x,k]
    apply (div_le_iff₀ hd').mpr
    exact_mod_cast (by simpa [Nat.mul_comm] using (Nat.lt_mul_div_succ m hd).le : m ≤ (m/d+1)*d)
  have hkl : 0 ≤ k := by dsimp [k]; positivity
  have hlow := mul_le_mul (show x-1 ≤ k by linarith) hk₁ (by linarith : 0 ≤ x) hkl
  have hupp := mul_le_mul hk₀ (show k+1 ≤ x+1 by linarith) (by positivity : 0 ≤ k+1)
    (by linarith : 0 ≤ x)
  exact ⟨by nlinarith, by nlinarith, h₁⟩

private lemma phiTotal_bound_with_margin (m : ℕ) (hm : 1 ≤ m) :
    2*m*(m+1) ≤ 7 * phiTotal m ∧
      (330 ≤ m → (2 : ℚ)/7*(m : ℚ)*((m : ℚ)+1)+1/14 ≤ (phiTotal m : ℚ)) := by
  by_cases hs : m < 330
  · have h0 : phiTotal (1-1) = 0 := by simp [phiTotal]
    exact ⟨fastPhiCheck_sound (m := 1) (by decide) (by rw [h0]; exact phiTotal_small_check)
      hm (by omega), fun h => False.elim (by omega)⟩
  have h128 : 128 ≤ m := by omega
  have hMR : (330 : ℚ) ≤ m := by exact_mod_cast (show 330 ≤ m by omega)
  have hmp : (0 : ℚ) ≤ m := by positivity
  let term : ℕ → ℚ := fun d => (ArithmeticFunction.moebius d : ℚ) *
      ((m/d : ℕ) : ℚ) * (((m/d : ℕ) : ℚ)+1)
  have hsplit : Finset.Icc (1 : ℕ) m = Finset.Icc 1 128 ∪ Finset.Icc 129 m := by
    ext d
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdis : Disjoint (Finset.Icc (1 : ℕ) 128) (Finset.Icc 129 m) := by
    rw [Finset.disjoint_left]
    intro d h₁ h₂
    have h₁ := (Finset.mem_Icc.mp h₁).2
    have h₂ := (Finset.mem_Icc.mp h₂).1
    omega
  have hlo : ∑ d ∈ Finset.Icc (1 : ℕ) 128,
      ((m : ℚ)^2 * ((ArithmeticFunction.moebius d : ℚ)/(d : ℚ)^2) - (m : ℚ)*(1/(d : ℚ)))
      ≤ ∑ d ∈ Finset.Icc (1 : ℕ) 128, term d := by
    apply Finset.sum_le_sum
    intro d hd
    obtain ⟨hd, hdm⟩ := Finset.mem_Icc.mp hd
    obtain ⟨hlo,hupp,h₁⟩ := floor_triangle_bounds hd (hdm.trans h128)
    have hcoef : (m : ℚ)^2 * ((ArithmeticFunction.moebius d : ℚ)/(d : ℚ)^2) =
        (ArithmeticFunction.moebius d : ℚ) * ((m : ℚ)/d)^2 := by
      rw [div_pow]
      ring
    rw [hcoef, show (m : ℚ)*(1/(d : ℚ)) = (m : ℚ)/d by ring]
    dsimp [term]
    rcases ArithmeticFunction.moebius_eq_or d with h | h | h <;>
      simp only [h, Int.cast_zero, Int.cast_one, Int.cast_neg, zero_mul, one_mul, neg_mul] <;>
      linarith
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hlo
  have hlo' : (m : ℚ)^2 * (607/1000) - (m : ℚ)*6 ≤ ∑ d ∈ Finset.Icc (1 : ℕ) 128, term d := by
    have h₁ := mul_le_mul_of_nonneg_left moebius_lower128 (sq_nonneg (m : ℚ))
    have h₂ := mul_le_mul_of_nonneg_left harmonic_upper128 hmp
    linarith
  have hhi : ∑ d ∈ Finset.Icc (129 : ℕ) m, (-2*(m : ℚ)^2)*(1/(d : ℚ)^2)
      ≤ ∑ d ∈ Finset.Icc (129 : ℕ) m, term d := by
    apply Finset.sum_le_sum
    intro d hd
    obtain ⟨hd, hdm⟩ := Finset.mem_Icc.mp hd
    obtain ⟨_,hupp,h₁⟩ := floor_triangle_bounds (show 1 ≤ d by omega) hdm
    have h₂ := mul_nonneg (show (0 : ℚ) ≤ (m : ℚ)/d by positivity)
      (show (0 : ℚ) ≤ (m : ℚ)/d-1 by linarith)
    rw [show (-2*(m : ℚ)^2)*(1/(d : ℚ)^2) = -2*((m : ℚ)/d)^2 by rw [div_pow]; ring]
    dsimp [term]
    rcases ArithmeticFunction.moebius_eq_or d with h | h | h <;>
      simp only [h, Int.cast_zero, Int.cast_one, Int.cast_neg, zero_mul, one_mul, neg_mul] <;>
      nlinarith
  rw [← Finset.mul_sum] at hhi
  have hhi' : (-2*(m : ℚ)^2)*(1/128) ≤ ∑ d ∈ Finset.Icc (129 : ℕ) m, term d := by
    have hd : (∑ d ∈ Finset.Icc (129 : ℕ) m, (1 : ℚ)/(d : ℚ)^2) ≤ 1/128 := by
      linarith [reciprocal_square_tail h128, show (0 : ℚ) ≤ 1/(m : ℚ) by positivity]
    have hneg : (-2 : ℚ)*(m : ℚ)^2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)
    exact (mul_le_mul_of_nonpos_left hd hneg).trans hhi
  have hf := phiTotal_formula m
  change 2 * (phiTotal m : ℚ) = ∑ d ∈ Finset.Icc 1 m, term d at hf
  rw [hsplit, Finset.sum_union hdis] at hf
  have hquad : (4 : ℚ)/7 * (m : ℚ)*((m : ℚ)+1)+1/7 ≤
      (m : ℚ)^2*(607/1000) - (m : ℚ)*6 + (-2*(m : ℚ)^2)*(1/128) := by
    have hx := mul_nonneg hmp (sub_nonneg.mpr hMR)
    nlinarith
  have hfinal : (2 : ℚ)*m*((m : ℚ)+1) ≤ 7*(phiTotal m : ℚ) := by linarith
  exact ⟨by exact_mod_cast hfinal, fun _ => by linarith⟩

private lemma phiTotal_bound (m : ℕ) (hm : 1 ≤ m) :
    2*m*(m+1) ≤ 7 * phiTotal m :=
  (phiTotal_bound_with_margin m hm).1

private def totientWeight (m : ℕ) : ℚ :=
  (Nat.totient m : ℚ)/(m : ℚ)

private def totientWeightedPrefix (m : ℕ) : ℚ :=
  ∑ d ∈ Finset.Icc 1 m, totientWeight d

private def profile (x : ℚ) : ℚ :=
  ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, totientWeight d * (1-(d : ℚ)/x)

private lemma profile_on_unit {m : ℕ} {x : ℚ} (hx0 : 0 < x)
    (hml : (m : ℚ) ≤ x) (hmr : x ≤ (m : ℚ)+1) :
    profile x = totientWeightedPrefix m - (phiTotal m : ℚ)/x := by
  have hsum : (∑ d ∈ Finset.Icc 1 ⌊x⌋₊, totientWeight d * (1-(d : ℚ)/x)) =
      ∑ d ∈ Finset.Icc 1 m, totientWeight d * (1-(d : ℚ)/x) := by
    by_cases he : x = (m : ℚ)+1
    · have he' : x = ((m+1 : ℕ) : ℚ) := by push_cast; exact he
      rw [he', Nat.floor_natCast]
      rw [show Finset.Icc 1 (m+1) = insert (m+1) (Finset.Icc 1 m) by
        ext i
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega, Finset.sum_insert (by simp)]
      simp [show ((m : ℚ)+1) ≠ 0 by positivity]
    · rw [(Nat.floor_eq_iff hx0.le).mpr ⟨hml, hmr.lt_of_ne he⟩]
  rw [profile, hsum, totientWeightedPrefix, phiTotal, Nat.cast_sum, Finset.sum_div,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd0 : (d : ℚ) ≠ 0 := by exact_mod_cast (show d ≠ 0 from Nat.ne_of_gt (Finset.mem_Icc.mp hd).1)
  unfold totientWeight
  field_simp

private lemma profile_monotone {x y : ℚ} (hx : 0 < x) (hxy : x ≤ y) :
    profile x ≤ profile y := by
  have hy := hx.trans_le hxy
  unfold profile
  let f := fun (d : ℕ) (z : ℚ) => totientWeight d * (1-(d : ℚ)/z)
  change (∑ d ∈ Finset.Icc 1 ⌊x⌋₊, f d x) ≤ ∑ d ∈ Finset.Icc 1 ⌊y⌋₊, f d y
  have hsub : Finset.Icc 1 ⌊x⌋₊ ⊆ Finset.Icc 1 ⌊y⌋₊ :=
    fun d hd => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hd).1,
      (Finset.mem_Icc.mp hd).2.trans (Nat.floor_mono hxy)⟩
  refine (Finset.sum_le_sum fun d _ => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun d hd _ => ?_)
  · dsimp [f]
    have hw : 0 ≤ totientWeight d := by unfold totientWeight; positivity
    have ht : (d : ℚ)/y ≤ (d : ℚ)/x := (div_le_div_iff₀ hy hx).mpr
      (mul_le_mul_of_nonneg_left hxy (by positivity))
    exact mul_le_mul_of_nonneg_left (by linarith) hw
  · dsimp [f,totientWeight]
    have hd' : (d : ℚ) ≤ y := (Nat.le_floor_iff hy.le).mp (Finset.mem_Icc.mp hd).2
    have hdiv : (d : ℚ)/y ≤ 1 := (div_le_iff₀ hy).mpr (by simpa using hd')
    exact mul_nonneg (by positivity) (by linarith)

private lemma profile_diff_unit {x : ℚ} {m : ℕ} (hx0 : 0 < x)
    (hml : (m : ℚ) ≤ x) (hmr : x ≤ (m : ℚ)+1) :
    profile (x+1) - profile x =
      (phiTotal m : ℚ)*(1/x - 1/((m : ℚ)+1)) +
      (phiTotal (m+1) : ℚ)*(1/((m : ℚ)+1) - 1/(x+1)) := by
  let v : ℚ := (m : ℚ)+1
  have hv : 0 < v := by dsimp [v]; positivity
  have hv' : v = ((m+1 : ℕ) : ℚ) := by push_cast; rfl
  have h1 : profile v - profile x = (phiTotal m : ℚ)*(1/x - 1/v) := by
    rw [profile_on_unit hv (by dsimp [v]; linarith) le_rfl, profile_on_unit hx0 hml hmr]
    ring
  have h2 : profile (x+1) - profile v = (phiTotal (m+1) : ℚ)*(1/v - 1/(x+1)) := by
    rw [profile_on_unit (m := m+1) (by positivity) (by rw [← hv']; dsimp [v]; linarith)
      (by rw [← hv']; dsimp [v]; linarith),
      profile_on_unit hv (m := m+1) (by rw [hv']) (by rw [hv']; linarith)]
    ring
  linarith

private lemma profile_int_step {m : ℕ} (hm : 1 ≤ m) :
    (2 : ℚ)/7 ≤ profile ((m : ℚ)+1) - profile m := by
  have hm' : (0 : ℚ) < m := by exact_mod_cast hm
  have hp : (2 : ℚ)*(m : ℚ)*((m : ℚ)+1) ≤ 7*(phiTotal m : ℚ) := by
    exact_mod_cast phiTotal_bound m hm
  have hpos := (div_pos (show (0 : ℚ) < 1 by norm_num) (mul_pos hm' (by positivity))).le
  rw [profile_diff_unit hm' le_rfl (by linarith)]
  rw [sub_self, mul_zero, add_zero]
  have h : (1 : ℚ)/(m : ℚ) - 1/((m : ℚ)+1) = 1/((m : ℚ)*((m : ℚ)+1)) := by
    field_simp
    ring
  rw [h, mul_one_div]
  apply (le_div_iff₀ (mul_pos hm' (by positivity))).mpr
  linarith

private lemma profile_one : profile 1 = 0 := by decide +kernel
private lemma profile_two : profile 2 = 1/2 := by decide +kernel
private lemma profile_three : profile 3 = 5/6 := by decide +kernel
private lemma profile_four : profile 4 = 7/6 := by decide +kernel

private lemma profile_int_lower {m : ℕ} (hm : 1 ≤ m) :
    (2 : ℚ)/7*((m : ℚ)-1) ≤ profile m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num [profile_one]
  | succ k hk ih =>
    push_cast
    linarith [profile_int_step hk]

private lemma profile_large_int_lower {m : ℕ} (hm : 4 ≤ m) :
    (2 : ℚ)/7*(m : ℚ) ≤ profile m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num [profile_four]
  | succ k hk ih =>
    push_cast
    linarith [profile_int_step (show 1 ≤ k by omega)]

private lemma profile_step {x : ℚ} (hx : 1 ≤ x) :
    (5 : ℚ)/18 ≤ profile (x+1)-profile x := by
  have hx0 : (0 : ℚ) < x := by linarith
  have hx1 : (0 : ℚ) < x+1 := by linarith
  by_cases hs : x ≤ 2
  · rw [profile_diff_unit (m := 1) hx0 (by simpa using hx) (by norm_num; exact hs)]
    have h₁ : phiTotal 1 = 1 := by decide
    have h₂ : phiTotal 2 = 2 := by decide
    rw [h₁,h₂]
    push_cast
    have hv : (1 : ℚ)/x+1/2-2/(x+1) =
        (1:ℚ)*(1/x-1/((1 : ℚ)+1))+(2:ℚ)*(1/((1 : ℚ)+1)-1/(x+1)) := by ring
    rw [← hv]
    field_simp [hx0.ne',hx1.ne']
    nlinarith [sq_nonneg (x - (7 : ℚ)/4)]
  by_cases hs' : x ≤ 3
  · rw [profile_diff_unit (m := 2) hx0 (by simpa using (not_le.mp hs).le) (by norm_num; exact hs')]
    have h₁ : phiTotal 2 = 2 := by decide
    have h₂ : phiTotal 3 = 4 := by decide
    rw [h₁,h₂]
    push_cast
    have hv : (2 : ℚ)/x+2/3-4/(x+1) =
        (2:ℚ)*(1/x-1/((2 : ℚ)+1))+(4:ℚ)*(1/((2 : ℚ)+1)-1/(x+1)) := by ring
    rw [← hv]
    field_simp [hx0.ne',hx1.ne']
    nlinarith [sq_nonneg (x - (29 : ℚ)/14)]
  let m := ⌊x⌋₊
  have hml : (m : ℚ) ≤ x := Nat.floor_le hx0.le
  have hmr : x ≤ (m : ℚ)+1 := (Nat.lt_floor_add_one x).le
  have hm : 1 ≤ m := (Nat.le_floor_iff hx0.le).mpr (by simpa using hx)
  have hmQ : (1 : ℚ) ≤ m := by exact_mod_cast hm
  rw [profile_diff_unit hx0 hml hmr]
  let a := (1 : ℚ)/x - 1/((m : ℚ)+1)
  let b := (1 : ℚ)/((m : ℚ)+1) - 1/(x+1)
  have hv : (0 : ℚ) < (m : ℚ)+1 := by positivity
  have ha : 0 ≤ a := by
    dsimp [a]
    apply sub_nonneg.mpr
    exact (div_le_div_iff₀ hv hx0).mpr (by linarith)
  have hb : 0 ≤ b := by
    dsimp [b]
    apply sub_nonneg.mpr
    exact (div_le_div_iff₀ hx1 hv).mpr (by linarith)
  have h₁ : (2 : ℚ)/7*(m : ℚ)*((m : ℚ)+1) ≤ phiTotal m := by
    have hh : (2 : ℚ)*(m : ℚ)*((m : ℚ)+1) ≤ 7*(phiTotal m : ℚ) := by
      exact_mod_cast phiTotal_bound m hm
    linarith
  have h₂ : (2 : ℚ)/7*((m : ℚ)+1)*((m : ℚ)+2) ≤ phiTotal (m+1) := by
    have hh : (2 : ℚ)*((m : ℚ)+1)*((m : ℚ)+1+1) ≤ 7*(phiTotal (m+1) : ℚ) := by
      exact_mod_cast phiTotal_bound (m+1) (by omega)
    linarith
  change (5 : ℚ)/18 ≤ (phiTotal m : ℚ)*a + (phiTotal (m+1) : ℚ)*b
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right h₁ ha) (mul_le_mul_of_nonneg_right h₂ hb))
  have he : (2 : ℚ)/7*(m : ℚ)*((m : ℚ)+1)*a + (2 : ℚ)/7*((m : ℚ)+1)*((m : ℚ)+2)*b =
      (2 : ℚ)/7*(1-(x-(m : ℚ))*((m : ℚ)+1-x)/(x*(x+1))) := by
    dsimp [a,b]
    field_simp
    ring
  rw [he]
  have hbig : (12 : ℚ) ≤ x*(x+1) := by nlinarith [sq_nonneg (x-3)]
  have hsmall : (x-(m : ℚ))*((m : ℚ)+1-x) ≤ 1/4 := by
    nlinarith [sq_nonneg (x-(m : ℚ)-1/2)]
  have hr : (x-(m : ℚ))*((m : ℚ)+1-x)/(x*(x+1)) ≤ 1/48 :=
    (div_le_iff₀ (mul_pos hx0 hx1)).mpr (by linarith)
  linarith

private lemma profile_shift {x : ℚ} (hx : 1 ≤ x) (d : ℕ) :
    (5 : ℚ)/18*(d : ℚ) ≤ profile (x+d)-profile x := by
  induction d with
  | zero => push_cast; simp
  | succ d ih =>
    have hxd : (1 : ℚ) ≤ x+(d : ℚ) := by
      linarith [show (0 : ℚ) ≤ (d : ℚ) by positivity]
    have h := profile_step hxd
    push_cast
    rw [← add_assoc]
    linarith

private lemma profile_step_with_margin {x c : ℚ} {m : ℕ}
    (hc : 0 ≤ c) (hx : 0 < x) (hml : (m : ℚ) ≤ x) (hmr : x ≤ (m : ℚ)+1)
    (hp : c*(m : ℚ)*((m : ℚ)+1)+c/4 ≤ phiTotal m)
    (hp' : c*((m : ℚ)+1)*((m : ℚ)+2)+c/4 ≤ phiTotal (m+1)) :
    c ≤ profile (x+1)-profile x := by
  let a : ℚ := 1/x-1/((m : ℚ)+1)
  let b : ℚ := 1/((m : ℚ)+1)-1/(x+1)
  have hv : (0 : ℚ) < (m : ℚ)+1 := by positivity
  have hv' : (0 : ℚ) < x+1 := by positivity
  have ha : 0 ≤ a := by
    exact sub_nonneg.mpr ((div_le_div_iff₀ hv hx).mpr (by linarith))
  have hb : 0 ≤ b := by
    exact sub_nonneg.mpr ((div_le_div_iff₀ hv' hv).mpr (by linarith))
  rw [profile_diff_unit hx hml hmr]
  change c ≤ (phiTotal m : ℚ)*a+(phiTotal (m+1) : ℚ)*b
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right hp ha) (mul_le_mul_of_nonneg_right hp' hb))
  have he : (c*(m : ℚ)*((m : ℚ)+1)+c/4)*a+(c*((m : ℚ)+1)*((m : ℚ)+2)+c/4)*b =
      c+c*(1/4-(x-(m : ℚ))*((m : ℚ)+1-x))/(x*(x+1)) := by
    dsimp [a,b]
    field_simp [hx.ne',hv.ne',hv'.ne']
    ring
  rw [he]
  have hnum : 0 ≤ (1 : ℚ)/4-(x-(m : ℚ))*((m : ℚ)+1-x) := by
    nlinarith [sq_nonneg (x-(m : ℚ)-1/2)]
  exact le_add_of_nonneg_right (by positivity)

private def GoodQuadratic (a b c : ℤ) : Prop :=
  0 ≤ c ∧ 0 ≤ c+b+a ∧ (0 < a → b < 0 → -b < 2*a → b*b ≤ 4*a*c)

private instance goodQuadraticDecidable (a b c : ℤ) : Decidable (GoodQuadratic a b c) := by
  unfold GoodQuadratic
  infer_instance

private lemma goodQuadratic_sound {a b c : ℤ} (h : GoodQuadratic a b c)
    {t : ℚ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    (0 : ℚ) ≤ (a : ℚ)*t^2+(b : ℚ)*t+c := by
  obtain ⟨hc,he,hm⟩ := h
  have hc' : (0 : ℚ) ≤ c := by exact_mod_cast hc
  have he' : (0 : ℚ) ≤ (c : ℚ)+(b : ℚ)+(a : ℚ) := by exact_mod_cast he
  by_cases ha : a ≤ 0
  · have ha' : (a : ℚ) ≤ 0 := by exact_mod_cast ha
    have hA := mul_nonneg_of_nonpos_of_nonpos ha' (sub_nonpos.mpr h1)
    have hB := mul_nonneg hA h0
    have hC := mul_nonneg hc' (sub_nonneg.mpr h1)
    have hD := mul_nonneg he' h0
    nlinarith
  have ha' : (0 : ℚ) < a := by exact_mod_cast not_le.mp ha
  by_cases hb : 0 ≤ b
  · have hb' : (0 : ℚ) ≤ b := by exact_mod_cast hb
    positivity
  by_cases hmax : 2*a ≤ -b
  · have hmax' : (2 : ℚ)*(a : ℚ) ≤ -(b : ℚ) := by exact_mod_cast hmax
    have hloc := mul_le_mul_of_nonneg_left (show t+1 ≤ 2 by linarith) ha'.le
    have hpos : 0 ≤ -(b : ℚ)-(a : ℚ)*(t+1) := by linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) hpos]
  · have hmid := hm (not_le.mp ha) (not_le.mp hb) (not_le.mp hmax)
    have hmid' : (b : ℚ)*(b : ℚ) ≤ 4*(a : ℚ)*(c : ℚ) := by exact_mod_cast hmid
    have hs : 0 ≤ (4*(a : ℚ))*((a : ℚ)*t^2+(b : ℚ)*t+c) := by
      nlinarith [sq_nonneg (2*(a : ℚ)*t+(b : ℚ))]
    by_contra! hneg
    exact (mul_neg_of_pos_of_neg (show (0 : ℚ) < 4*(a : ℚ) by positivity) hneg).not_ge hs

private def checkProfileQuadratics : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | fuel+1, m, tot =>
    let k := m+1
    let φ := totientFast k k
    let a : ℤ := 7*(φ : ℤ)-2*(k : ℤ)
    let b : ℤ := 7*(φ : ℤ)*(m : ℤ)-2*(k : ℤ)*(2*(m : ℤ)+1)
    let c : ℤ := 7*(k : ℤ)*(tot : ℤ)-2*(k : ℤ)*(m : ℤ)*((m : ℤ)+1)
    decide (GoodQuadratic a b c) && checkProfileQuadratics fuel k (tot+φ)

private lemma checkProfileQuadratics_sound {fuel m k : ℕ}
    (hc : checkProfileQuadratics fuel m (phiTotal m) = true) (hk : m ≤ k) (hK : k < m+fuel) :
    let p := Nat.totient (k+1)
    let q : ℤ := (k : ℤ)+1
    GoodQuadratic (7*(p : ℤ)-2*q)
      (7*(p : ℤ)*(k : ℤ)-2*q*(2*(k : ℤ)+1))
      (7*q*(phiTotal k : ℤ)-2*q*(k : ℤ)*((k : ℤ)+1)) := by
  induction fuel generalizing m with
  | zero => omega
  | succ f ih =>
    rw [checkProfileQuadratics, totientFast_eq (by omega : m+1 ≤ (m+1)+1), Bool.and_eq_true,
      decide_eq_true_eq, ← phiTotal_succ] at hc
    by_cases he : k = m
    · subst k
      push_cast at hc
      exact hc.1
    · exact ih (m := m+1) hc.2 (by omega) (by omega)

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 12000 in
private lemma profileQuadratics_checked : checkProfileQuadratics 329 1 1 = true := by decide +kernel

private lemma profile_step_strong {x : ℚ} (hx : 1 ≤ x) :
    (2 : ℚ)/7 ≤ profile (x+1)-profile x := by
  let m := ⌊x⌋₊
  have hx0 : 0 < x := by linarith
  have hm : 1 ≤ m := (Nat.le_floor_iff hx0.le).mpr (by simpa using hx)
  have hml : (m : ℚ) ≤ x := Nat.floor_le hx0.le
  have hmr : x ≤ (m : ℚ)+1 := (Nat.lt_floor_add_one x).le
  by_cases hbig : 330 ≤ m
  · refine profile_step_with_margin (by norm_num) hx0 hml hmr ?_ ?_
    · norm_num
      exact (phiTotal_bound_with_margin m hm).2 hbig
    · have h := (phiTotal_bound_with_margin (m+1) (by omega)).2 (by omega)
      push_cast at h
      norm_num
      linarith
  have hbase : phiTotal 1 = 1 := by decide
  have hG := checkProfileQuadratics_sound (m := 1) (by rw [hbase]; exact profileQuadratics_checked)
    hm (by omega)
  have hq0 := goodQuadratic_sound hG (show 0 ≤ x-(m : ℚ) by linarith)
    (show x-(m : ℚ) ≤ 1 by linarith)
  have hpos : (0 : ℚ) < (m : ℚ)+1 := by positivity
  have hx1 : (0 : ℚ) < x+1 := by positivity
  rw [profile_diff_unit hx0 hml hmr, phiTotal_succ, Nat.cast_add]
  have he :
      (phiTotal m : ℚ)*(1/x-1/((m : ℚ)+1)) +
          ((phiTotal m : ℚ)+(Nat.totient (m+1) : ℚ))*(1/((m : ℚ)+1)-1/(x+1)) -
          (2 : ℚ)/7 =
      ((7*((m : ℚ)+1)*(phiTotal m : ℚ)+7*(Nat.totient (m+1) : ℚ)*x*(x-(m : ℚ)) -
        2*((m : ℚ)+1)*x*(x+1)) / (7*((m : ℚ)+1)*x*(x+1))) := by
    field_simp [hpos.ne',hx0.ne',hx1.ne']
    ring
  apply sub_nonneg.mp
  rw [he]
  apply div_nonneg _ (by positivity)
  push_cast at hq0
  nlinarith

private lemma profile_shift_strong {x : ℚ} (hx : 1 ≤ x) (d : ℕ) :
    (2 : ℚ)/7*(d : ℚ) ≤ profile (x+d)-profile x := by
  induction d with
  | zero => push_cast; simp
  | succ d ih =>
    have hd : (0 : ℚ) ≤ d := by positivity
    have h := profile_step_strong (x := x+(d : ℚ)) (by linarith)
    push_cast
    rw [← add_assoc]
    linarith

private def checkThirtyPercent : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | fuel+1, m, last =>
    let tot := last + totientFast m m
    decide (m < 41 ∨ 12*m*(m+1)+3 ≤ 40*tot) && checkThirtyPercent fuel (m+1) tot

private lemma checkThirtyPercent_sound {fuel m k : ℕ} (hm : 1 ≤ m)
    (hc : checkThirtyPercent fuel m (phiTotal (m-1)) = true)
    (h41 : 41 ≤ k) (hk : m ≤ k) (hK : k < m+fuel) :
    12*k*(k+1)+3 ≤ 40*phiTotal k := by
  induction fuel generalizing m with
  | zero => omega
  | succ F ih =>
    have he : phiTotal (m-1)+Nat.totient m = phiTotal m := by
      convert (phiTotal_succ (m-1)).symm using 1 <;> congr <;> omega
    rw [checkThirtyPercent, totientFast_eq (by omega : m ≤ m+1), he,
      Bool.and_eq_true,decide_eq_true_eq] at hc
    by_cases hs : k = m
    · subst k
      exact hc.1.resolve_left (by omega)
    · exact ih (m := m+1) (by omega) (by simpa using hc.2) (by omega) (by omega)

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 12000 in
private lemma thirtyPercent_checked : checkThirtyPercent 400 1 0 = true := by decide +kernel

private lemma phi_thirtyPercent {m : ℕ} (hlo : 41 ≤ m) (hhi : m ≤ 400) :
    (3 : ℚ)/10*(m : ℚ)*((m : ℚ)+1)+(3 : ℚ)/40 ≤ (phiTotal m : ℚ) := by
  have h0 : phiTotal (1-1) = 0 := by simp [phiTotal]
  have h := checkThirtyPercent_sound (m := 1) (by decide)
    (by rw [h0]; exact thirtyPercent_checked) hlo (by omega) (by omega)
  have h' : (12 : ℚ)*(m : ℚ)*((m : ℚ)+1)+3 ≤ 40*(phiTotal m : ℚ) := by exact_mod_cast h
  linarith

private lemma profile_step_thirtyPercent {x : ℚ} (hx : 41 ≤ x) (hy : x < 400) :
    (3 : ℚ)/10 ≤ profile (x+1)-profile x := by
  let m := ⌊x⌋₊
  have hx0 : 0 < x := by linarith
  have hm : 41 ≤ m := (Nat.le_floor_iff hx0.le).mpr (by simpa using hx)
  have hml : (m : ℚ) ≤ x := Nat.floor_le hx0.le
  have hmr : x ≤ (m : ℚ)+1 := (Nat.lt_floor_add_one x).le
  have mh : m < 400 := by
    have h : (m : ℚ) < (400 : ℕ) := hml.trans_lt (by simpa using hy)
    exact_mod_cast h
  refine profile_step_with_margin (by norm_num) hx0 hml hmr ?_ ?_
  · norm_num
    exact phi_thirtyPercent hm mh.le
  · have h := phi_thirtyPercent (m := m+1) (by omega) (by omega)
    push_cast at h
    norm_num
    linarith

private lemma profile_shift_thirtyPercent {x : ℚ} (hx : 41 ≤ x) (d : ℕ) (hmax : x+(d : ℚ) ≤ 400) :
    (3 : ℚ)/10*(d : ℚ) ≤ profile (x+d)-profile x := by
  induction d with
  | zero => push_cast; simp
  | succ d ih =>
    have hd : (0 : ℚ) ≤ d := by positivity
    have h := profile_step_thirtyPercent (x := x+(d : ℚ)) (by linarith) (by push_cast at hmax; linarith)
    have ih := ih (by push_cast at hmax; linarith)
    push_cast
    rw [← add_assoc]
    linarith

private def integerWindow (A B : ℚ) : Finset ℤ :=
  (Finset.range (B.ceil - A.floor - 1).toNat).image (fun k : ℕ => A.floor + 1 + (k : ℤ))

private lemma mem_integerWindow {A B : ℚ} {j : ℤ} :
    j ∈ integerWindow A B ↔ A < (j : ℚ) ∧ (j : ℚ) < B := by
  simpa [primitiveWindow, integerWindow] using (mem_primitiveWindow (h := 1) (A := A) (B := B) (j := j))

private lemma integerWindow_card (A B : ℚ) :
    (integerWindow A B).card = (⌈B⌉-⌊A⌋-1).toNat := by
  have hB : B.ceil = ⌈B⌉ := by
    rw [Rat.ceil_eq_neg_floor_neg]
    change -⌊-B⌋ = ⌈B⌉
    rw [← Int.ceil_neg, neg_neg]
  have hf : A.floor = ⌊A⌋ := rfl
  have hi : Function.Injective (fun k : ℕ => A.floor + 1 + (k : ℤ)) := by
    intro k t h
    exact Int.ofNat.inj (add_left_cancel h)
  rw [integerWindow, Finset.card_image_of_injective _ hi, Finset.card_range, hB, hf]

private lemma window_discrepancy {A B : ℚ} (hAB : A ≤ B) :
    |((integerWindow A B).card : ℚ) - (B-A)| ≤ 1 := by
  let C : ℤ := ⌈B⌉-⌊A⌋-1
  have h₁ := Int.floor_le A
  have h₂ := Int.lt_floor_add_one A
  have h₃ := Int.le_ceil B
  have h₄ := Int.ceil_lt_add_one B
  rw [integerWindow_card]
  change |(C.toNat : ℚ) - (B-A)| ≤ 1
  rw [abs_le]
  by_cases hc : 0 ≤ C
  · have he : (C.toNat : ℚ) = (C : ℚ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hc]
    rw [he]
    simp only [C, Int.cast_sub, Int.cast_one]
    constructor <;> linarith
  · have he : C.toNat = 0 := by omega
    have hc' : (C : ℚ) < 0 := by exact_mod_cast lt_of_not_ge hc
    rw [he]
    dsimp [C] at hc'
    push_cast at hc' ⊢
    constructor <;> linarith

private def divisibleWindow (d : ℕ) (A B : ℚ) : Finset ℤ :=
  (integerWindow A B).filter (fun j => (d : ℤ) ∣ j)

private lemma divisibleWindow_card {d : ℕ} (hd : 0 < d) (A B : ℚ) :
    (divisibleWindow d A B).card = (integerWindow (A/d) (B/d)).card := by
  have hQ : (0 : ℚ) < d := by exact_mod_cast hd
  have hZ : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
  symm
  apply Finset.card_bij (fun j _ => (d : ℤ)*j)
  · intro j hj
    obtain ⟨h₁,h₂⟩ := mem_integerWindow.mp hj
    rw [div_lt_iff₀ hQ] at h₁
    rw [lt_div_iff₀ hQ] at h₂
    refine Finset.mem_filter.mpr ⟨mem_integerWindow.mpr ?_, dvd_mul_right _ _⟩
    push_cast
    rw [mul_comm (d : ℚ)]
    exact ⟨h₁,h₂⟩
  · intro j _ t _ h
    exact mul_left_cancel₀ hZ h
  · intro j hj
    obtain ⟨hj, k, rfl⟩ := Finset.mem_filter.mp hj
    obtain ⟨h₁,h₂⟩ := mem_integerWindow.mp hj
    refine ⟨k, mem_integerWindow.mpr ⟨(div_lt_iff₀ hQ).mpr ?_, (lt_div_iff₀ hQ).mpr ?_⟩, rfl⟩
    · simpa [mul_comm] using h₁
    · simpa [mul_comm] using h₂

private lemma divisibleWindow_discrepancy {d : ℕ} (hd : 0 < d) {A B : ℚ} (hAB : A ≤ B) :
    |((divisibleWindow d A B).card : ℚ) - (B-A)/(d : ℚ)| ≤ 1 := by
  rw [divisibleWindow_card hd, sub_div]
  apply window_discrepancy
  gcongr

private lemma sum_moebius_eq_indicator (h : ℕ) :
    (∑ d ∈ h.divisors, (ArithmeticFunction.moebius d : ℚ)) = if h = 1 then 1 else 0 := by
  have hh : (∑ d ∈ h.divisors, ArithmeticFunction.moebius d) = (1 : ArithmeticFunction ℤ) h := by
    rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta]
  have hh' : (∑ d ∈ h.divisors, ArithmeticFunction.moebius d) = if h = 1 then 1 else 0 := by
    simpa [ArithmeticFunction.one_apply] using hh
  exact_mod_cast hh'

private lemma sum_moebius_weight {h : ℕ} (hh : 0 < h) :
    (∑ d ∈ h.divisors, (ArithmeticFunction.moebius d : ℚ)/(d : ℚ)) = totientWeight h := by
  have hf : ∀ n : ℕ, 0 < n → ∑ j ∈ n.divisors, (Nat.totient j : ℚ) = (n : ℚ) := by
    intro n _
    exact_mod_cast Nat.sum_totient n
  have hf := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (f := fun n => (Nat.totient n : ℚ)) (g := fun n => (n : ℚ))).mp hf h hh
  have ht : ∑ d ∈ h.divisors, (ArithmeticFunction.moebius d : ℚ)*((h/d : ℕ) : ℚ) =
      (Nat.totient h : ℚ) := by
    rw [← Nat.sum_divisorsAntidiagonal (f := fun d j => (ArithmeticFunction.moebius d : ℚ)*(j : ℚ))]
    exact hf
  have htotal := congrArg (fun u : ℚ => u/h) ht
  change (∑ d ∈ h.divisors, (ArithmeticFunction.moebius d : ℚ)*((h/d : ℕ) : ℚ))/(h : ℚ)
      = totientWeight h at htotal
  rw [Finset.sum_div] at htotal
  rw [← htotal]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdn : (d : ℚ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
  have hhn : (h : ℚ) ≠ 0 := by exact_mod_cast hh.ne'
  rw [Nat.cast_div (Nat.dvd_of_mem_divisors hd) hdn]
  field_simp

private lemma window_moebius {h : ℕ} (hh : 0 < h) (A B : ℚ) :
    ((primitiveWindow h A B).card : ℚ) =
      ∑ d ∈ h.divisors, (ArithmeticFunction.moebius d : ℚ)*((divisibleWindow d A B).card : ℚ) := by
  change (((integerWindow A B).filter fun j => h.Coprime j.natAbs).card : ℚ) = _
  simp only [divisibleWindow, Finset.natCast_card_filter, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  let g := Nat.gcd h j.natAbs
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hh
  have he : h.divisors.filter (fun d : ℕ => (d : ℤ) ∣ j) = g.divisors := by
    ext d
    have h₁ : h ≠ 0 := hh.ne'
    have h₂ : h.gcd j.natAbs ≠ 0 := hg.ne'
    simp only [Finset.mem_filter, Nat.mem_divisors, Int.natCast_dvd, g, Nat.dvd_gcd_iff]
    tauto
  have hsum :
      (∑ d ∈ h.divisors, (ArithmeticFunction.moebius d : ℚ) * (if (d : ℤ) ∣ j then 1 else 0)) =
      ∑ d ∈ h.divisors, if (d : ℤ) ∣ j then (ArithmeticFunction.moebius d : ℚ) else 0 := by
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs <;> simp
  rw [hsum, ← Finset.sum_filter, he, sum_moebius_eq_indicator]

private lemma primitiveWindow_lower {h : ℕ} (hh : 0 < h) {A B : ℚ} (hAB : A ≤ B) :
    totientWeight h * (B-A) - (h.divisors.card : ℚ) ≤ ((primitiveWindow h A B).card : ℚ) := by
  have hone : (∑ d ∈ h.divisors, (1 : ℚ)) = (h.divisors.card : ℚ) := by simp
  rw [window_moebius hh, ← sum_moebius_weight hh, Finset.sum_mul,
    ← hone, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun d hd => ?_
  have hd' := Nat.pos_of_mem_divisors hd
  have he := abs_le.mp (divisibleWindow_discrepancy hd' hAB)
  have haux : (ArithmeticFunction.moebius d : ℚ)/(d : ℚ)*(B-A) =
    (ArithmeticFunction.moebius d : ℚ)*((B-A)/(d : ℚ)) := by ring
  rw [haux]
  rcases ArithmeticFunction.moebius_eq_or d with h | h | h <;>
    simp only [h, Int.cast_zero, Int.cast_one, Int.cast_neg, zero_mul, one_mul, neg_mul] <;> linarith

private def layerCredit (e : ℕ) (x : ℚ) : ℚ :=
  if (e : ℚ) ≤ x then totientWeight e * (1-(e : ℚ)/x) else 0

private lemma sum_layerCredit {x Y : ℚ} (hx : 0 ≤ x) (hxy : x ≤ Y) :
    (∑ e ∈ Finset.Icc 1 ⌊Y⌋₊, layerCredit e x) = profile x := by
  have hsub : Finset.Icc 1 ⌊x⌋₊ ⊆ Finset.Icc 1 ⌊Y⌋₊ := by
    intro e he
    have he := Finset.mem_Icc.mp he
    exact Finset.mem_Icc.mpr ⟨he.1, he.2.trans (Nat.floor_mono hxy)⟩
  rw [← Finset.sum_subset hsub (f := fun e => layerCredit e x) (fun e he hx' => ?_)]
  · unfold profile
    refine Finset.sum_congr rfl fun e he => ?_
    unfold layerCredit
    rw [if_pos ((Nat.le_floor_iff hx).mp (Finset.mem_Icc.mp he).2)]
  · have he₁ := (Finset.mem_Icc.mp he).1
    have hlt : ⌊x⌋₊ < e := by
      by_contra! hle
      exact hx' (Finset.mem_Icc.mpr ⟨he₁,hle⟩)
    unfold layerCredit
    rw [if_neg (fun hh => (not_le.mpr hlt) ((Nat.le_floor_iff hx).mpr hh))]

private lemma layer_discrepancy_from_bound {n q e : ℕ} (hq : 0 < q) (he : 0 < e)
    {Err : ℚ} (hWin : ∀ A B : ℚ, A ≤ B →
      totientWeight e*(B-A)-Err ≤ ((primitiveWindow e A B).card : ℚ))
    {s ε : ℤ} {X Y : ℚ} (hX : 0 ≤ X) (hXY : X < Y) (hEY : (e : ℚ) ≤ Y) :
    (n : ℚ)/(q : ℚ)*(layerCredit e Y-layerCredit e X) - Err
      ≤ ((slopeLayer n q s ε e X Y).card : ℚ) := by
  have hY := hX.trans_lt hXY
  have hqQ : (0 : ℚ) < q := by exact_mod_cast hq
  have heQ : (0 : ℚ) < e := by exact_mod_cast he
  unfold layerCredit
  rw [if_pos hEY]
  rcases hEY.lt_or_eq with hlt | hEq
  swap
  · rw [← hEq] at hXY
    rw [if_neg hXY.not_ge, ← hEq, div_self heQ.ne']
    simp only [sub_self, mul_zero, zero_sub]
    have hempty : primitiveWindow e 0 0 = ∅ := by
      ext j
      simp only [mem_primitiveWindow,Finset.notMem_empty,iff_false]
      exact fun h => (h.1.trans h.2.1).false
    have hErr := hWin 0 0 le_rfl
    rw [hempty, Finset.card_empty] at hErr
    exact (by simpa using hErr : -Err ≤ 0).trans (by positivity)
  let shift : ℤ := s*(ε*(e : ℤ))
  let lower := ((n : ℚ)*e/Y-(shift : ℚ))/(q : ℚ)
  let upper := (slopeLayerUpper n e X-(shift : ℚ))/(q : ℚ)
  have hLOW : (n : ℚ)*e/Y ≤ n := by
    rw [div_le_iff₀ hY]
    exact mul_le_mul_of_nonneg_left hlt.le (by positivity)
  have hUP : (n : ℚ)*e/Y ≤ slopeLayerUpper n e X := by
    unfold slopeLayerUpper
    split_ifs with hx
    · linarith
    · apply le_min (by linarith)
      rw [div_le_div_iff₀ hY (hX.lt_of_ne (Ne.symm hx))]
      exact mul_le_mul_of_nonneg_left hXY.le (by positivity)
  have hLU : lower ≤ upper := by
    dsimp [lower,upper]
    gcongr
  have hC := hWin lower upper hLU
  change _ ≤ ((slopeLayer n q s ε e X Y).card : ℚ) at hC
  apply le_trans ?_ hC
  have hw : 0 ≤ totientWeight e := by unfold totientWeight; positivity
  by_cases hEX : (e : ℚ) ≤ X
  · have hXP := heQ.trans_le hEX
    have hU : slopeLayerUpper n e X = (n : ℚ)*e/X := by
      unfold slopeLayerUpper
      rw [if_neg hXP.ne', min_eq_right]
      have hh : (n : ℚ)*e/X ≤ n := by
        rw [div_le_iff₀ hXP]
        exact mul_le_mul_of_nonneg_left hEX (by positivity)
      linarith
    rw [if_pos hEX]
    dsimp [lower,upper]
    rw [hU]
    ring_nf
    exact le_refl _
  · have hU : (n : ℚ) ≤ slopeLayerUpper n e X := by
      unfold slopeLayerUpper
      split_ifs with hx
      · linarith
      · refine le_min (by linarith) ?_
        rw [le_div_iff₀ (hX.lt_of_ne (Ne.symm hx))]
        exact mul_le_mul_of_nonneg_left (not_le.mp hEX).le (by positivity)
    rw [if_neg hEX, sub_zero]
    have hh : ((n : ℚ)-(n : ℚ)*e/Y)/(q : ℚ) ≤ upper-lower := by
      dsimp [upper,lower]
      rw [← sub_div]
      exact div_le_div_of_nonneg_right (by linarith) hqQ.le
    have hh := mul_le_mul_of_nonneg_left hh hw
    have heq : (n : ℚ)/(q : ℚ)*(totientWeight e*(1-(e : ℚ)/Y)) =
        totientWeight e*(((n : ℚ)-(n : ℚ)*e/Y)/(q : ℚ)) := by ring
    rw [heq]
    exact sub_le_sub_right hh _

private def divisorPrefix (t : ℕ) : ℕ :=
  ∑ h ∈ Finset.Icc 1 t, h.divisors.card

private lemma wedge_main_lower_from_bound {n : ℕ} (hn : 0 < n) {x y z : ℚ} (hx : 0 ≤ x) (hy : y ≤ 1)
    (err : ℕ → ℚ) (hWin : ∀ e : ℕ, 0 < e → ∀ A B : ℚ, A ≤ B →
      totientWeight e*(B-A)-err e ≤ ((primitiveWindow e A B).card : ℚ))
    {r s ε : ℤ} (hBez : (z.den : ℤ)*r-z.num*s=1) (hε : ε = 1 ∨ ε = -1)
    {X Y : ℚ} (hX : 0 ≤ X) (hXY : X < Y)
    (hXL : scaledSlope n z x ≤ (if ε = 1 then X else -Y))
    (hYR : (if ε = 1 then Y else -X) ≤ scaledSlope n z y) :
    ((n : ℚ)/(z.den : ℚ))*(profile Y-profile X) - (∑ e ∈ Finset.Icc 1 ⌊Y⌋₊, err e) ≤
      (betweenCount n x y : ℚ) := by
  let E := Finset.Icc 1 ⌊Y⌋₊
  have hE : ∀ e ∈ E, 0 < e := fun _ he => (Finset.mem_Icc.mp he).1
  have h := slopeLayers_lower hn hx hy hBez hε hX hXY hXL hYR E hE
  have hs : ((∑ e ∈ E, (slopeLayer n z.den s ε e X Y).card : ℕ) : ℚ) ≤
      (betweenCount n x y : ℚ) := by exact_mod_cast h
  push_cast at hs
  refine le_trans ?_ hs
  have hl : (∑ e ∈ E, ((n : ℚ)/(z.den : ℚ)*(layerCredit e Y-layerCredit e X) -
      err e)) ≤ ∑ e ∈ E, ((slopeLayer n z.den s ε e X Y).card : ℚ) := by
    apply Finset.sum_le_sum
    intro e he
    exact layer_discrepancy_from_bound z.pos (hE e he) (hWin e (hE e he)) hX hXY
      ((Nat.le_floor_iff (hX.trans hXY.le)).mp (Finset.mem_Icc.mp he).2)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib] at hl
  change ((n : ℚ)/(z.den : ℚ)) *
      ((∑ e ∈ Finset.Icc 1 ⌊Y⌋₊, layerCredit e Y) -
       (∑ e ∈ Finset.Icc 1 ⌊Y⌋₊, layerCredit e X)) -
      (∑ e ∈ Finset.Icc 1 ⌊Y⌋₊, err e) ≤ _ at hl
  rw [sum_layerCredit (hX.trans hXY.le) le_rfl, sum_layerCredit hX hXY.le] at hl
  exact hl

private lemma wedge_main_lower {n : ℕ} (hn : 0 < n) {x y z : ℚ} (hx : 0 ≤ x) (hy : y ≤ 1)
    {r s ε : ℤ} (hBez : (z.den : ℤ)*r-z.num*s=1) (hε : ε = 1 ∨ ε = -1)
    {X Y : ℚ} (hX : 0 ≤ X) (hXY : X < Y)
    (hXL : scaledSlope n z x ≤ (if ε = 1 then X else -Y))
    (hYR : (if ε = 1 then Y else -X) ≤ scaledSlope n z y) :
    ((n : ℚ)/(z.den : ℚ))*(profile Y-profile X) - (divisorPrefix ⌊Y⌋₊ : ℚ) ≤
      (betweenCount n x y : ℚ) := by
  have hWin (e : ℕ) (he : 0 < e) (A B : ℚ) (hAB : A ≤ B) :=
    primitiveWindow_lower he hAB
  simpa [divisorPrefix] using wedge_main_lower_from_bound hn hx hy
    (fun e => (e.divisors.card : ℚ)) hWin hBez hε hX hXY hXL hYR

private lemma betweenCount_split {n : ℕ} {l x r : ℚ} (hl : l ≤ x) (hr : x ≤ r) :
    betweenCount n l x + betweenCount n x r ≤ betweenCount n l r := by
  unfold betweenCount
  have hd : Disjoint (betweenFinset n l x) (betweenFinset n x r) := by
    rw [Finset.disjoint_left]
    intro q hq₁ hq₂
    exact (mem_betweenFinset.mp hq₂).2.1.not_ge (mem_betweenFinset.mp hq₁).2.2.le
  rw [← Finset.card_union_of_disjoint hd]
  apply Finset.card_le_card
  intro q hq
  rcases Finset.mem_union.mp hq with ha | hb
  · obtain ⟨hq, hlq, hqr⟩ := mem_betweenFinset.mp ha
    exact mem_betweenFinset.mpr ⟨hq,hlq,hqr.trans_le hr⟩
  · obtain ⟨hq, hlq, hqr⟩ := mem_betweenFinset.mp hb
    exact mem_betweenFinset.mpr ⟨hq,hl.trans_lt hlq,hqr⟩

private lemma divisorPrefix_formula (M : ℕ) :
    divisorPrefix M = ∑ d ∈ Finset.Icc 1 M, M/d := by
  unfold divisorPrefix
  have he : ∀ h : ℕ, h.divisors.card =
      ∑ p ∈ h.divisorsAntidiagonal, (1 : ℕ) := by
    intro h
    rw [Nat.sum_divisorsAntidiagonal (f := fun _ _ => (1 : ℕ))]
    simp
  simp_rw [he]
  rw [divisor_antidiagonal_sum M (fun _ _ => (1 : ℕ))]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp [Nat.card_Icc]

private def harmonicPrefix (t : ℕ) : ℚ :=
  ∑ d ∈ Finset.Icc 1 t, (1 : ℚ)/(d : ℚ)

private lemma harmonic_monotone {x y : ℕ} (h : x ≤ y) :
    harmonicPrefix x ≤ harmonicPrefix y := by
  unfold harmonicPrefix
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl h)
    (fun d _ _ => by positivity)

private lemma harmonic_dyadic (k : ℕ) :
    harmonicPrefix (2^k) ≤ (k : ℚ)+1 := by
  induction k with
  | zero => norm_num [harmonicPrefix]
  | succ k ih =>
    let P := 2^k
    have hp : 0 < P := by positivity
    have hP : (0 : ℚ) < P := by exact_mod_cast hp
    have he : Finset.Icc 1 (P*2) = Finset.Icc 1 P ∪ Finset.Icc (P+1) (P*2) := by
      ext d
      simp only [Finset.mem_Icc, Finset.mem_union]
      omega
    have hdis : Disjoint (Finset.Icc 1 P) (Finset.Icc (P+1) (P*2)) := by
      rw [Finset.disjoint_left]
      intro d h₁ h₂
      have h₁ := (Finset.mem_Icc.mp h₁).2
      have h₂ := (Finset.mem_Icc.mp h₂).1
      omega
    have htail : (∑ d ∈ Finset.Icc (P+1) (P*2), (1 : ℚ)/(d : ℚ)) ≤ 1 := by
      calc
        _ ≤ ∑ d ∈ Finset.Icc (P+1) (P*2), (1 : ℚ)/(P : ℚ) := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hPd : P ≤ d := by have hh := (Finset.mem_Icc.mp hd).1; omega
          have hdQ : (0 : ℚ) < d := by exact_mod_cast hp.trans_le hPd
          apply (div_le_div_iff₀ hdQ hP).mpr
          simpa using (show (P : ℚ) ≤ d by exact_mod_cast hPd)
        _ = 1 := by
          rw [Finset.sum_const, Nat.card_Icc]
          have he : P*2+1-(P+1) = P := by omega
          rw [he, nsmul_eq_mul, mul_one_div, div_self hP.ne']
    change harmonicPrefix P ≤ (k : ℚ)+1 at ih
    rw [pow_succ]
    change harmonicPrefix (P*2) ≤ ((k+1 : ℕ) : ℚ)+1
    rw [harmonicPrefix, he, Finset.sum_union hdis]
    change harmonicPrefix P + _ ≤ _
    push_cast
    linarith

private lemma divisorPrefix_dyadic {M k : ℕ} (hM : M ≤ 2^k) :
    (divisorPrefix M : ℚ) ≤ (M : ℚ)*((k : ℚ)+1) := by
  rw [divisorPrefix_formula, Nat.cast_sum]
  have hsum : (∑ d ∈ Finset.Icc 1 M, ((M/d : ℕ) : ℚ)) ≤
      (M : ℚ)*harmonicPrefix M := by
    rw [harmonicPrefix, Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd => ?_
    have hd : 0 < d := (Finset.mem_Icc.mp hd).1
    rw [mul_one_div]
    apply (le_div_iff₀ (by exact_mod_cast hd)).mpr
    exact_mod_cast Nat.div_mul_le_self M d
  exact hsum.trans (mul_le_mul_of_nonneg_left
    ((harmonic_monotone hM).trans (harmonic_dyadic k)) (by positivity))

private lemma pow_log_linear {k : ℕ} (hk : 11 ≤ k) : 128*(k+4) ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ t ht ih =>
    rw [pow_succ]
    omega

private lemma dyadic_envelope {n R : ℕ} (hR : 2048 ≤ R) (hRn : R^2 ≤ n) :
    ∃ k : ℕ, 3*R+2 ≤ 2^k ∧
      (4 : ℚ) + ((3*R+2 : ℕ) : ℚ)*((k : ℚ)+1) ≤ (n : ℚ)/36 := by
  let j := Nat.log 2 R
  have hj : 11 ≤ j := Nat.le_log_of_pow_le (by decide) hR
  have hlow : 2^j ≤ R := Nat.pow_log_le_self 2 (by omega)
  have hupp : R < 2^(j+1) := Nat.lt_pow_succ_log_self (by decide) R
  have hlarge : 128*(j+4) ≤ R := (pow_log_linear hj).trans hlow
  refine ⟨j+3, ?_, ?_⟩
  · rw [show j+3 = (j+1)+2 by omega, pow_add]
    norm_num
    omega
  · have hn' : (R : ℚ)^2 ≤ n := by exact_mod_cast hRn
    have hR' : (2048 : ℚ) ≤ R := by exact_mod_cast hR
    have hj' : (11 : ℚ) ≤ j := by exact_mod_cast hj
    have hbound : (128 : ℚ)*((j : ℚ)+4) ≤ R := by exact_mod_cast hlarge
    have hmul := mul_le_mul_of_nonneg_left hbound (show (0 : ℚ) ≤ R by positivity)
    have hRm : (0 : ℚ) ≤ (R : ℚ)-4 := by linarith
    have hjm : (0 : ℚ) ≤ (j : ℚ)+4 := by positivity
    have hh := mul_nonneg hRm hjm
    push_cast
    nlinarith

private lemma profile_zero : profile 0 = 0 := by decide +kernel

private lemma profile_at_least_three {m : ℕ} (hm : 3 ≤ m) :
    (5 : ℚ)/18*(m : ℚ) ≤ profile m := by
  by_cases ht : m = 3
  · subst m
    norm_num [profile_three]
  · have h := profile_large_int_lower (m := m) (by omega)
    linarith [show (0 : ℚ) ≤ m by positivity]

private lemma profile_cross_lower {q L P : ℕ} (hq : 3 ≤ q) (hL : 0 < L) (hP : 0 < P)
    (hsize : q+1 ≤ L+P) :
    (5 : ℚ)/18*(q : ℚ) ≤ profile L+profile P := by
  have hOrdered : ∀ u v : ℕ, 0 < u → u ≤ v → q+1 ≤ u+v →
      (5 : ℚ)/18*(q : ℚ) ≤ profile u+profile v := by
    intro u v hu huv hsize
    have hs : (q : ℚ)+1 ≤ (u : ℚ)+(v : ℚ) := by exact_mod_cast hsize
    by_cases hs : u = 1
    · subst u
      have hvq : q ≤ v := by omega
      have hvq' : (q : ℚ) ≤ v := by exact_mod_cast hvq
      have h := profile_at_least_three (m := v) (hq.trans hvq)
      rw [Nat.cast_one, profile_one, zero_add]
      linarith
    by_cases ht : u = 2
    · subst u
      rw [Nat.cast_ofNat, profile_two]
      by_cases hw : v = 2
      · subst v
        have he : q = 3 := by omega
        subst q
        norm_num [profile_two]
      · have h := profile_at_least_three (m := v) (by omega)
        have hh : (q : ℚ) ≤ (v : ℚ)+1 := by exact_mod_cast (show q ≤ v+1 by omega)
        linarith
    · have h₁ := profile_at_least_three (m := u) (by omega)
      have h₂ := profile_at_least_three (m := v) (by omega)
      have hh : (q : ℚ) ≤ (u : ℚ)+(v : ℚ) := by exact_mod_cast (show q ≤ u+v by omega)
      linarith
  rcases le_total L P with h | h
  · exact hOrdered L P hL h hsize
  · simpa [add_comm] using hOrdered P L hP h (by omega)

private lemma profile_scale {n q : ℕ} (hq : 0 < q) {T : ℚ}
    (h : (5 : ℚ)/18*(q : ℚ) ≤ T) :
    (5 : ℚ)/18*(n : ℚ) ≤ ((n : ℚ)/(q : ℚ))*T := by
  have hq' : (0 : ℚ) < q := by exact_mod_cast hq
  calc
    _ = ((n : ℚ)/(q : ℚ))*((5 : ℚ)/18*(q : ℚ)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

private lemma scaledSlope_self (n : ℕ) (z : ℚ) : scaledSlope n z z = 0 := by
  unfold scaledSlope
  rw [mul_comm (z.den : ℚ), Rat.mul_den_eq_num, sub_self, mul_zero]

private lemma bad_left_elem_facts {n : ℕ} {x y : ℚ} (h : BadlyOrdered n x y) :
    0 < x.num ∧ x.num ≤ (x.den : ℤ)-2 ∧ elementaryEnd x ≤ 1 := by
  have hp := bad_left_num_pos h
  have hden := h.2.2.2.2
  have hnum := h.2.2.2.1
  have hy : y.num ≤ y.den := by simpa [Rat.le_iff] using h.2.1.2.1
  have hb : x.num ≤ (x.den : ℤ)-2 := by omega
  exact ⟨hp,hb,(elementaryEnd_le h).trans h.2.1.2.1⟩

private lemma noncentral_wedge_lower {n R k : ℕ} (hn : 0 < n) (hR : 2 ≤ R)
    (hnR : n ≤ R^2+2*R) (hk : 3*R+2 ≤ 2^k)
    {x y : ℚ} (h : BadlyOrdered n x y)
    (hc₁ : 2*x.num-x.den ≠ -1) (hc₂ : 2*x.num-x.den ≠ -2) :
    (5 : ℚ)/18*(n : ℚ) - ((3*R+2 : ℕ) : ℚ)*((k : ℚ)+1) ≤ (betweenCount n x y : ℚ) := by
  have hy' := elementaryEnd_le h
  suffices (5 : ℚ)/18*(n : ℚ) - ((3*R+2 : ℕ) : ℚ)*((k : ℚ)+1) ≤
      (betweenCount n x (elementaryEnd x) : ℚ) from
    this.trans (by exact_mod_cast betweenCount_mono_right (n := n) (x := x) hy')
  obtain ⟨hax,hbx,hy⟩ := bad_left_elem_facts h
  obtain ⟨z,hz,hδ⟩ := dirichlet_farey h.1.1 h.1.2.1 (by omega : 0 < R)
  obtain ⟨r,s,hBez⟩ := bezout_fraction z
  let d := z.num.toNat+z.den
  let A : ℤ := x.num*z.den-(x.den : ℤ)*z.num
  let B : ℤ := A+(d : ℤ)
  let T : ℚ := (n : ℚ)/(x.den : ℚ)
  let T' : ℚ := (n : ℚ)/((x.den : ℚ)-1)
  let U := scaledSlope n z x
  let V := scaledSlope n z (elementaryEnd x)
  have hP0 : 0 ≤ z.num := Rat.num_nonneg.mpr hz.1
  have hPQ : z.num ≤ z.den := by simpa [Rat.le_iff] using hz.2.1
  have hQ : 0 < z.den := z.pos
  have hdLo : z.den ≤ d := Nat.le_add_left _ _
  have hdHi : d ≤ 2*R := by have hh := hz.2.2; dsimp [d]; omega
  have hb : (1 : ℚ) < x.den := by exact_mod_cast (show 1 < x.den by omega)
  have hb₀ : (0 : ℚ) < x.den := by linarith
  have hb₁ : (0 : ℚ) < (x.den : ℚ)-1 := by linarith
  have hnQ : (0 : ℚ) < n := by exact_mod_cast hn
  have hbxn : (x.den : ℚ) ≤ n := by exact_mod_cast h.1.2.2
  have hT : 1 ≤ T := (le_div_iff₀ hb₀).mpr (by simpa using hbxn)
  have hT' : 1 ≤ T' := (le_div_iff₀ hb₁).mpr (by linarith)
  have hU : U = T*(A : ℚ) := by
    unfold U scaledSlope T A
    conv_lhs => rw [← x.num_div_den]
    push_cast
    field_simp
  have hV : V = T'*(B : ℚ) := by
    have hnump : ((z.num.toNat : ℕ) : ℚ) = (z.num : ℚ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hP0]
    unfold V scaledSlope elementaryEnd T' B A d
    push_cast
    rw [hnump]
    field_simp [hb₁.ne']
    ring
  have hR' : (0 : ℚ) < R := by exact_mod_cast (by omega : 0 < R)
  have habs : |U| ≤ (n : ℚ)/(R : ℚ) := by
    dsimp [U,scaledSlope]
    rw [abs_mul, abs_of_pos hnQ]
    calc
      _ ≤ (n : ℚ)*(1/(R : ℚ)) := mul_le_mul_of_nonneg_left hδ hnQ.le
      _ = _ := by ring
  have hUR : (n : ℚ)/(R : ℚ) ≤ (R : ℚ)+2 := by
    apply (div_le_iff₀ hR').mpr
    have hh : (n : ℚ) ≤ (R : ℚ)^2+2*(R : ℚ) := by exact_mod_cast hnR
    linarith
  have hbound : ∀ E : ℕ, E ≤ 3*R+2 → (divisorPrefix E : ℚ) ≤ (E : ℚ)*((k : ℚ)+1) :=
    fun _ he => divisorPrefix_dyadic (he.trans hk)
  have hFin : ∀ E : ℕ, E ≤ 3*R+2 →
      (divisorPrefix E : ℚ) ≤ ((3*R+2 : ℕ) : ℚ)*((k : ℚ)+1) := by
    intro E hE
    exact (hbound E hE).trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast hE) (by positivity))
  by_cases hA0 : A = 0
  · have hXZ : x = z := by
      apply (scaledSlope_strictMono hn z).injective
      change U = _
      rw [hU,hA0,Int.cast_zero,mul_zero,scaledSlope_self]
    have hp : 1 ≤ z.num.toNat := by rw [← hXZ]; omega
    have hbig : z.den+1 ≤ d := by dsimp [d]; omega
    have hBV : d ≤ V := by
      have he : B = (d : ℤ) := by dsimp [B]; omega
      rw [hV,he,Int.cast_natCast]
      exact le_mul_of_one_le_left (by positivity) hT'
    have hY : (0 : ℚ) < (z.den+1 : ℕ) := by positivity
    have hL : U ≤ 0 := by rw [hU,hA0]; simp
    have hw := wedge_main_lower hn h.1.1 hy hBez (r := r) (s := s)
      (ε := 1) (Or.inl rfl) (X := 0) (Y := ((z.den+1 : ℕ) : ℚ)) le_rfl hY
      (by simpa using hL) (by simpa using (show ((z.den+1 : ℕ) : ℚ) ≤ V from
        (show ((z.den+1 : ℕ) : ℚ) ≤ (d : ℚ) by exact_mod_cast hbig).trans hBV))
    rw [profile_zero, sub_zero, Nat.floor_natCast] at hw
    have hG := profile_int_lower (m := z.den+1) (by omega)
    have hG' : (5 : ℚ)/18*(z.den : ℚ) ≤ profile ((z.den+1 : ℕ) : ℚ) := by
      push_cast at hG ⊢
      linarith [show (0 : ℚ) ≤ z.den by positivity]
    have hE := hFin (z.den+1) (by have hh := hz.2.2; omega)
    linarith [profile_scale (n := n) hQ hG']
  by_cases hAP : 0 < A
  · have hA1 : (1 : ℚ) ≤ (A : ℚ) := by exact_mod_cast (show 1 ≤ A by omega)
    have hU1 : 1 ≤ U := by
      rw [hU]
      simpa using mul_le_mul hT hA1 (by norm_num : (0 : ℚ) ≤ 1) (by linarith : 0 ≤ T)
    have hTle : T ≤ T' := (div_le_div_iff₀ hb₀ hb₁).mpr (by nlinarith)
    have hB : (B : ℚ) = (A : ℚ)+(d : ℚ) := by dsimp [B]; push_cast; rfl
    have hVbig : U+(d : ℚ) ≤ V := by
      have ha0 : (0 : ℚ) ≤ A := (by norm_num : (0 : ℚ) ≤ 1).trans hA1
      have hd0 : (0 : ℚ) ≤ d := by positivity
      have hmul := mul_le_mul_of_nonneg_right hTle (add_nonneg ha0 hd0)
      have hmul' := le_mul_of_one_le_left hd0 hT
      rw [hU,hV,hB]
      linarith [mul_add T (A : ℚ) (d : ℚ)]
    have hdp : (0 : ℚ) < d := by exact_mod_cast hQ.trans_le hdLo
    have hw := wedge_main_lower hn h.1.1 hy hBez (ε := 1) (Or.inl rfl)
      (X := U) (Y := U+(d : ℚ)) (by linarith) (by linarith)
      (by simp [U]) (by simpa using hVbig)
    have hTop : U+(d : ℚ) ≤ ((3*R+2 : ℕ) : ℚ) := by
      have h₁ := (le_abs_self U).trans (habs.trans hUR)
      have h₂ : (d : ℚ) ≤ 2*(R : ℚ) := by exact_mod_cast hdHi
      push_cast
      linarith
    have hE' : ⌊U+(d : ℚ)⌋₊ ≤ 3*R+2 := by
      exact (Nat.floor_mono hTop).trans_eq (Nat.floor_natCast (3*R+2))
    have hE := hFin _ hE'
    have hG := profile_shift hU1 d
    have hQd : (z.den : ℚ) ≤ d := by exact_mod_cast hdLo
    have hG' : (5 : ℚ)/18*(z.den : ℚ) ≤ profile (U+(d : ℚ))-profile U := by linarith
    linarith [profile_scale (n := n) hQ hG']
  have hAN : A < 0 := by omega
  have hp1 : 1 ≤ z.num.toNat := by
    by_contra! hh
    have hz0 : z.num = 0 := by omega
    have hAP : 0 < A := by
      dsimp [A]
      rw [hz0, mul_zero, sub_zero]
      exact mul_pos hax (by exact_mod_cast hQ)
    omega
  have hB : (B : ℚ) = (A : ℚ)+(d : ℚ) := by dsimp [B]; push_cast; rfl
  by_cases hBN : B ≤ 0
  · let w := d-1
    have hwq : z.den ≤ w := by dsimp [w,d]; omega
    have hWd : (w : ℚ) = (d : ℚ)-1 := by exact_mod_cast (show ((w : ℤ)) = (d : ℤ)-1 by
      dsimp [w]; omega)
    have haQ : (A : ℚ) ≤ -(d : ℚ) := by
      have hB' : (B : ℚ) ≤ 0 := by exact_mod_cast hBN
      linarith
    have hAU : U ≤ -(d : ℚ) := by
      rw [hU]
      have hnon := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ T-1) (haQ.trans (neg_nonpos.mpr (by positivity)))
      nlinarith
    have hAV : V-U = T*((d : ℚ) + (B : ℚ)/((x.den : ℚ)-1)) := by
      rw [hU,hV,hB]
      dsimp [T,T']
      field_simp [hb₁.ne',hb₀.ne']
      ring
    have hAL : -(x.den : ℚ) ≤ A := by
      have hR₁ : (1 : ℚ)/(R : ℚ) ≤ 1 := by
        apply (div_le_iff₀ hR').mpr
        have hr' : (2 : ℚ) ≤ R := by exact_mod_cast hR
        linarith
      have hUn : -(n : ℚ) ≤ U := by
        have h₁ : (n : ℚ)/(R : ℚ) ≤ n := by
          calc
            _ = (n : ℚ)*(1/(R : ℚ)) := by ring
            _ ≤ (n : ℚ)*1 := mul_le_mul_of_nonneg_left hR₁ hnQ.le
            _ = _ := by ring
        linarith [neg_le_abs U, habs]
      rw [hU] at hUn
      have hTpos : 0 < T := by linarith
      have hnEq : T * (x.den : ℚ) = n := by dsimp [T]; field_simp
      rw [← hnEq, ← mul_neg] at hUn
      exact le_of_mul_le_mul_left hUn hTpos
    have hBdiv : (-1 : ℚ) < (B : ℚ)/((x.den : ℚ)-1) := by
      apply (lt_div_iff₀ hb₁).mpr
      have hd2 : (2 : ℚ) ≤ d := by exact_mod_cast (show 2 ≤ d by dsimp [d]; omega)
      linarith
    have hWV : U+(w : ℚ) ≤ V := by
      have hk₁ : (w : ℚ) ≤ (d : ℚ)+(B : ℚ)/((x.den : ℚ)-1) := by linarith
      have hk₂ := le_mul_of_one_le_left
        (show (0 : ℚ) ≤ (d : ℚ)+(B : ℚ)/((x.den : ℚ)-1) from (by positivity : (0 : ℚ) ≤ w).trans hk₁)
        hT
      linarith
    have hX : (1 : ℚ) ≤ -U-(w : ℚ) := by linarith
    have hWpos : (0 : ℚ) < w := by exact_mod_cast hQ.trans_le hwq
    have hw := wedge_main_lower hn h.1.1 hy hBez (ε := -1) (Or.inr rfl)
      (X := -U-(w : ℚ)) (Y := -U) (by linarith) (by linarith)
      (by norm_num; exact le_rfl) (by
        norm_num
        linarith)
    have hTop : -U ≤ ((3*R+2 : ℕ) : ℚ) := by
      have ht := (neg_le_abs U).trans (habs.trans hUR)
      push_cast
      linarith [show (0 : ℚ) ≤ R by positivity]
    have hE' : ⌊-U⌋₊ ≤ 3*R+2 := by
      exact (Nat.floor_mono hTop).trans_eq (Nat.floor_natCast (3*R+2))
    have hE := hFin _ hE'
    have hG := profile_shift hX w
    rw [show -U-(w : ℚ)+(w : ℚ) = -U by ring] at hG
    have hQd : (z.den : ℚ) ≤ w := by exact_mod_cast hwq
    have hG' : (5 : ℚ)/18*(z.den : ℚ) ≤ profile (-U)-profile (-U-(w : ℚ)) := by linarith
    linarith [profile_scale (n := n) hQ hG']
  have hBP : 0 < B := by omega
  let L := (-A).toNat
  let P := B.toNat
  have hL : 0 < L := by dsimp [L]; omega
  have hP : 0 < P := by dsimp [P]; omega
  have hLQ : (L : ℚ) = -(A : ℚ) := by exact_mod_cast (show (L : ℤ) = -A by dsimp [L]; omega)
  have hPQ' : (P : ℚ) = (B : ℚ) := by exact_mod_cast (show (P : ℤ) = B by dsimp [P]; omega)
  have hD : L+P = d := by dsimp [L,P,B]; omega
  have hPq : z.num < z.den := by
    by_contra! h''
    have hEq : z.num = z.den := le_antisymm hPQ h''
    have hzEq : z = 1 := by
      conv_lhs => rw [← z.num_div_den]
      rw [hEq, Int.cast_natCast, div_self (by exact_mod_cast hQ.ne')]
    have hh : A = x.num-(x.den : ℤ) := by dsimp [A]; simp [hzEq]
    have hd2 : d = 2 := by dsimp [d]; simp [hzEq]
    dsimp [B] at hBP
    omega
  have hq3 : 3 ≤ z.den := by
    by_contra! h''
    have hq2 : z.den = 2 := by omega
    have hz1 : z.num = 1 := by omega
    have hd3 : d = 3 := by dsimp [d]; omega
    have hA12 : A = -1 ∨ A = -2 := by dsimp [B] at hBP; omega
    have hh : A = 2*x.num-(x.den : ℤ) := by dsimp [A]; rw [hq2,hz1]; push_cast; ring
    omega
  have hLU : U ≤ -(L : ℚ) := by
    have hAq : (A : ℚ) < 0 := by exact_mod_cast hAN
    rw [hU,hLQ,neg_neg]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ T-1 by linarith) hAq.le]
  have hVP : (P : ℚ) ≤ V := by
    rw [hV,hPQ']
    exact le_mul_of_one_le_left (by exact_mod_cast hBP.le) hT'
  have hXZ : x < z := by
    apply (scaledSlope_strictMono hn z).lt_iff_lt.mp
    rw [scaledSlope_self]
    exact hLU.trans_lt (by exact_mod_cast (show -(L : ℤ) < 0 by omega))
  have hZY : z < elementaryEnd x := by
    apply (scaledSlope_strictMono hn z).lt_iff_lt.mp
    rw [scaledSlope_self]
    exact (show (0 : ℚ) < P by exact_mod_cast hP).trans_le hVP
  have hLeft := wedge_main_lower hn h.1.1 hz.2.1 hBez (ε := -1) (Or.inr rfl)
    (X := 0) (Y := (L : ℚ)) le_rfl (by exact_mod_cast hL)
    (by norm_num; exact hLU) (by norm_num [scaledSlope_self])
  have hRight := wedge_main_lower hn hz.1 hy hBez (ε := 1) (Or.inl rfl)
    (X := 0) (Y := (P : ℚ)) le_rfl (by exact_mod_cast hP)
    (by norm_num [scaledSlope_self]) (by simpa using hVP)
  rw [profile_zero,sub_zero,Nat.floor_natCast] at hLeft hRight
  have hSplit : (betweenCount n x z : ℚ)+(betweenCount n z (elementaryEnd x) : ℚ) ≤
      (betweenCount n x (elementaryEnd x) : ℚ) := by
    exact_mod_cast betweenCount_split (n := n) hXZ.le hZY.le
  have hLerr := hbound L (by omega)
  have hPerr := hbound P (by omega)
  have hM : (L : ℚ)+(P : ℚ) ≤ ((3*R+2 : ℕ) : ℚ) := by
    exact_mod_cast (show L+P ≤ 3*R+2 by omega)
  have hErr := mul_le_mul_of_nonneg_right hM (by positivity : (0 : ℚ) ≤ (k : ℚ)+1)
  have hCG := profile_cross_lower hq3 hL hP (by dsimp [d] at hD; omega)
  have hTG := profile_scale (n := n) hQ hCG
  rw [mul_add] at hTG
  rw [add_mul] at hErr
  linarith

private lemma proposedGap_le (n : ℕ) : (proposedGap n : ℚ) ≤ (n : ℚ)/4+4 := by
  have hh : ((n/4 : ℕ) : ℚ)*4 ≤ n := by exact_mod_cast Nat.div_mul_le_self n 4
  unfold proposedGap
  split_ifs <;> push_cast <;> linarith

theorem noncentral_lower_large {n : ℕ} (hn : 4194304 ≤ n) {x y : ℚ} (h : BadlyOrdered n x y)
    (hc₁ : 2*x.num-x.den ≠ -1) (hc₂ : 2*x.num-x.den ≠ -2) :
    proposedGap n ≤ betweenCount n x y := by
  let R := Nat.sqrt n
  have hR : 2048 ≤ R := (Nat.le_sqrt').2 hn
  have hRn : R^2 ≤ n := Nat.sqrt_le' n
  have hnR : n ≤ R^2+2*R := by
    have ht := Nat.sqrt_le_add n
    change n ≤ R*R+R+R at ht
    nlinarith
  obtain ⟨k,hk,herr⟩ := dyadic_envelope hR hRn
  have hl := noncentral_wedge_lower (by omega) (show 2 ≤ R by omega) hnR hk h hc₁ hc₂
  have hfin : (proposedGap n : ℚ) ≤ (betweenCount n x y : ℚ) := by
    linarith [proposedGap_le n]
  exact_mod_cast hfin

theorem exact_large {n : ℕ} (hn : 4194304 ≤ n) : a n = proposedGap n := by
  apply a_eq_of_minimum _ (exact_upper_bound (by omega))
  intro x y h
  by_cases hc : 2*x.num-x.den = -1 ∨ 2*x.num-x.den = -2
  · exact central_lower_bound (by omega) h hc
  · exact noncentral_lower_large hn h (fun he => hc (Or.inl he)) (fun he => hc (Or.inr he))

private def residueCount (h start length : ℕ) : ℕ :=
  ((Finset.Ico start (start+length)).filter (fun j => h.Coprime j)).card

private lemma primeCoprime_period_int (h : ℕ) (j t : ℤ) :
    h.Coprime (j+(h : ℤ)*t).natAbs ↔ h.Coprime j.natAbs := by
  change (h : ℤ).gcd (j+(h : ℤ)*t) = 1 ↔ (h : ℤ).gcd j = 1
  rw [Int.gcd_add_mul_left_right]

private lemma residueCount_shift (h start length k : ℕ) :
    residueCount h (start+h*k) length = residueCount h start length := by
  unfold residueCount
  symm
  refine Finset.card_bij (fun j _ => j+h*k) ?_ ?_ ?_
  · intro j hj
    obtain ⟨hi,hc⟩ := Finset.mem_filter.mp hj
    obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega,by omega⟩,
      (Nat.coprime_add_mul_left_right ..).mpr hc⟩
  · intro j _ t _ he
    omega
  · intro j hj
    obtain ⟨hi,hc⟩ := Finset.mem_filter.mp hj
    obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp hi
    have he : j-h*k+h*k = j := by omega
    refine ⟨j-h*k, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩,he⟩
    exact (Nat.coprime_add_mul_left_right h (j-h*k) k).mp (by rwa [he])

private lemma residueCount_add (h start l m : ℕ) :
    residueCount h start (l+m) = residueCount h start l + residueCount h (start+l) m := by
  unfold residueCount
  have hsplit : Finset.Ico start (start+(l+m)) =
      Finset.Ico start (start+l) ∪ Finset.Ico (start+l) (start+l+m) := by
    rw [Finset.Ico_union_Ico_eq_Ico (by omega) (by omega), Nat.add_assoc]
  rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint]
  exact (Finset.Ico_disjoint_Ico_consecutive _ _ _).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

private lemma residueCount_periods (h start k r : ℕ) :
    residueCount h start (h*k+r) = k*Nat.totient h + residueCount h start r := by
  induction k generalizing start with
  | zero => simp
  | succ k ih =>
    rw [show h*(k+1)+r = h+(h*k+r) by ring, residueCount_add, ih]
    have hs := residueCount_shift h start r 1
    simp only [mul_one] at hs
    rw [hs]
    unfold residueCount
    rw [Nat.filter_coprime_Ico_eq_totient]
    ring

private lemma residueCount_mod_div {h : ℕ} (start length : ℕ) :
    residueCount h start length = (length/h)*Nat.totient h + residueCount h start (length%h) := by
  conv_lhs => rw [← Nat.mod_add_div length h, Nat.add_comm]
  exact residueCount_periods h start (length/h) (length%h)

private def windowPhase (h : ℕ) (A : ℚ) : ℕ :=
  ((⌊A⌋+1) % (h : ℤ)).toNat

private lemma windowPhase_lt {h : ℕ} (hh : 0 < h) (A : ℚ) :
    windowPhase h A < h := by
  unfold windowPhase
  have hq : (0 : ℤ) < h := by exact_mod_cast hh
  have hmod := Int.emod_nonneg (⌊A⌋+1) hq.ne'
  have hmod' := Int.emod_lt_of_pos (⌊A⌋+1) hq
  omega

private lemma primitiveWindow_residues {h : ℕ} (hh : 0 < h) (A B : ℚ) :
    (primitiveWindow h A B).card =
      residueCount h (windowPhase h A) (⌈B⌉-⌊A⌋-1).toNat := by
  let a : ℤ := ⌊A⌋+1
  let u : ℕ := windowPhase h A
  let L : ℕ := (⌈B⌉-a).toNat
  have hq : (h : ℤ) ≠ 0 := by exact_mod_cast hh.ne'
  have hu : (u : ℤ) = a%(h : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg a hq)
  have hcast : ∀ i : ℕ, a+(i : ℤ) = ((u+i : ℕ) : ℤ)+(h : ℤ)*(a/(h : ℤ)) := by
    intro i
    rw [Int.natCast_add, hu]
    linarith [Int.emod_add_mul_ediv a (h : ℤ)]
  have hcop : ∀ i : ℕ, h.Coprime (a+(i : ℤ)).natAbs ↔ h.Coprime (u+i) := by
    intro i
    rw [hcast, primeCoprime_period_int, Int.natAbs_natCast]
  have hLe : (⌈B⌉-⌊A⌋-1).toNat = L := by dsimp [L,a]; congr 1; omega
  rw [hLe]
  change (primitiveWindow h A B).card = residueCount h u L
  unfold residueCount
  symm
  refine Finset.card_bij (fun j _ => a+((j-u : ℕ) : ℤ)) ?_ ?_ ?_
  · intro j hj
    obtain ⟨hi,hj⟩ := Finset.mem_filter.mp hj
    obtain ⟨hl,hr⟩ := Finset.mem_Ico.mp hi
    refine mem_primitiveWindow.mpr ⟨Int.floor_lt.mp ?_, Int.lt_ceil.mp ?_, ?_⟩
    · dsimp [a]
      omega
    · dsimp [L] at hr
      omega
    · exact (hcop (j-u)).mpr (by rwa [Nat.add_sub_of_le hl])
  · intro j hj t ht he
    have h₁ := (Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1).1
    have h₂ := (Finset.mem_Ico.mp (Finset.mem_filter.mp ht).1).1
    omega
  · intro j hj
    obtain ⟨hl,hr,hc⟩ := mem_primitiveWindow.mp hj
    have hl' := Int.floor_lt.mpr hl
    have hr' := Int.lt_ceil.mpr hr
    let i := (j-a).toNat
    have hEq : a+(i : ℤ) = j := by dsimp [i,a]; omega
    have hI : i < L := by dsimp [i,L,a]; omega
    refine ⟨u+i, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩, ?_⟩
    · exact (hcop i).mp (hEq ▸ hc)
    · simpa using hEq

private def residualMin (h d : ℕ) : ℕ :=
  (List.range h).foldl (fun best start => min best (residueCount h start d)) d

private lemma foldl_min_le_element {α : Type*} (xs : List α) (f : α → ℕ) (v : ℕ) {x : α}
    (hx : x ∈ xs) : xs.foldl (fun best y => min best (f y)) v ≤ f x := by
  have hg : ∀ (l : List α) (b : ℕ), l.foldl (fun best y => min best (f y)) b ≤ b := by
    intro l
    induction l with
    | nil => intro b; rfl
    | cons y l ih =>
      intro b
      exact (ih (min b (f y))).trans (min_le_left ..)
  induction xs generalizing v with
  | nil => simp at hx
  | cons y l ih =>
    rcases List.mem_cons.mp hx with rfl | hm
    · exact (hg l (min v (f x))).trans (min_le_right ..)
    · exact ih _ hm

private def guaranteedResidues (h D : ℕ) : ℕ :=
  (D/h)*totientFast h h + residualMin h (D%h)

private lemma guaranteedResidues_le {h : ℕ} {start : ℕ} (hs : start < h) (D : ℕ) :
    guaranteedResidues h D ≤ residueCount h start D := by
  rw [guaranteedResidues, totientFast_eq (by omega : h ≤ h+1), residueCount_mod_div]
  apply Nat.add_le_add_left
  unfold residualMin
  exact foldl_min_le_element _ _ _ (List.mem_range.mpr hs)

private lemma residueCount_mono {h a v w : ℕ} (hv : v ≤ w) :
    residueCount h a v ≤ residueCount h a w := by
  unfold residueCount
  apply Finset.card_le_card
  intro x hx
  obtain ⟨hi,hcop⟩ := Finset.mem_filter.mp hx
  obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨h₁,by omega⟩, hcop⟩

private lemma guaranteedResidues_window_lower {h D : ℕ} (hh : 0 < h) {A B : ℚ}
    (hD : (D : ℚ) < B-A) : guaranteedResidues h D ≤ (primitiveWindow h A B).card := by
  have hCeil : (D : ℤ) ≤ ⌈B⌉-⌊A⌋-1 := by
    have hh' : (D : ℚ) < (⌈B⌉ : ℚ)-(⌊A⌋ : ℚ) := by linarith [Int.le_ceil B, Int.floor_le A]
    have hh' : (D : ℤ) < ⌈B⌉-⌊A⌋ := by exact_mod_cast hh'
    omega
  have hD' : D ≤ (⌈B⌉-⌊A⌋-1).toNat := by omega
  rw [primitiveWindow_residues hh]
  exact (guaranteedResidues_le (windowPhase_lt hh A) D).trans (residueCount_mono hD')

private def residueDrift (h d : ℕ) : ℤ :=
  (h : ℤ)*(residueCount h 0 d : ℤ) - (totientFast h h : ℤ)*(d : ℤ)

private lemma residueDrift_periodic (h d : ℕ) :
    residueDrift h d = residueDrift h (d%h) := by
  unfold residueDrift
  rw [residueCount_mod_div 0 d, totientFast_eq (by omega : h ≤ h+1)]
  have ht : ((d%h : ℕ) : ℤ)+(h : ℤ)*(d/h : ℕ) = d := by exact_mod_cast Nat.mod_add_div d h
  push_cast only [Nat.cast_add, Nat.cast_mul]
  linear_combination (Nat.totient h : ℤ)*ht

private lemma residueDrift_sub (h s t : ℕ) :
    (h : ℤ)*(residueCount h s t : ℤ)-(Nat.totient h : ℤ)*(t : ℤ) =
      residueDrift h (s+t)-residueDrift h s := by
  unfold residueDrift
  have he := residueCount_add h 0 s t
  simp only [zero_add] at he
  rw [he, totientFast_eq (by omega : h ≤ h+1)]
  push_cast
  ring

private def extendIntBounds (f : ℕ → ℤ) (b : ℤ × ℤ) (t : ℕ) : ℤ × ℤ :=
  (min b.1 (f t), max b.2 (f t))

private lemma foldl_int_bounds_widen (xs : List ℕ) (f : ℕ → ℤ) (b : ℤ × ℤ) :
    (xs.foldl (extendIntBounds f) b).1 ≤ b.1 ∧ b.2 ≤ (xs.foldl (extendIntBounds f) b).2 := by
  induction xs generalizing b with
  | nil => exact ⟨le_rfl,le_rfl⟩
  | cons x xs ih =>
    change (xs.foldl (extendIntBounds f) (extendIntBounds f b x)).1 ≤ b.1 ∧
      b.2 ≤ (xs.foldl (extendIntBounds f) (extendIntBounds f b x)).2
    exact ⟨(ih _).1.trans (min_le_left ..), (le_max_left ..).trans (ih _).2⟩

private lemma foldl_int_bounds_of_mem (xs : List ℕ) (f : ℕ → ℤ) (b : ℤ × ℤ) {t : ℕ}
    (ht : t ∈ xs) :
    (xs.foldl (extendIntBounds f) b).1 ≤ f t ∧ f t ≤ (xs.foldl (extendIntBounds f) b).2 := by
  induction xs generalizing b with
  | nil => simp at ht
  | cons x xs ih =>
    rcases List.mem_cons.mp ht with rfl | hm
    · have h := foldl_int_bounds_widen xs f (extendIntBounds f b t)
      exact ⟨h.1.trans (min_le_right ..), (le_max_right ..).trans h.2⟩
    · exact ih _ hm

private def driftRange (h : ℕ) : ℤ × ℤ :=
  (List.range h).foldl (extendIntBounds (residueDrift h)) (0,0)

private lemma driftRange_bounds {h : ℕ} (hh : 0 < h) (d : ℕ) :
    (driftRange h).1 ≤ residueDrift h d ∧ residueDrift h d ≤ (driftRange h).2 := by
  rw [residueDrift_periodic]
  exact foldl_int_bounds_of_mem _ _ _ (List.mem_range.mpr (Nat.mod_lt _ hh))

private def fastDriftStats (h tot : ℕ) : ℕ → ℕ × ℤ × ℤ
  | 0 => (0,0,0)
  | m+1 =>
    let prev := fastDriftStats h tot m
    let p := (h : ℤ)*(prev.1 : ℤ) - (tot : ℤ)*(m : ℤ)
    (prev.1+(if h.Coprime m then 1 else 0), min prev.2.1 p, max prev.2.2 p)

private lemma fastDriftStats_spec (h m : ℕ) :
    (fastDriftStats h (totientFast h h) m).1 = residueCount h 0 m ∧
    (fastDriftStats h (totientFast h h) m).2 =
      (List.range m).foldl (extendIntBounds (residueDrift h)) (0,0) := by
  induction m with
  | zero => simp [fastDriftStats,residueCount]
  | succ m ih =>
    have hc : residueCount h 0 (m+1) = residueCount h 0 m + (if h.Coprime m then 1 else 0) := by
      rw [residueCount_add,zero_add]
      unfold residueCount
      have he : Finset.Ico m (m+1) = {m} := by
        ext i
        simp only [Finset.mem_Ico, Finset.mem_singleton]
        omega
      rw [he]
      by_cases hm : h.Coprime m
      · rw [if_pos hm, Finset.filter_singleton, if_pos hm, Finset.card_singleton]
      · rw [if_neg hm, Finset.filter_singleton, if_neg hm, Finset.card_empty]
    simp only [fastDriftStats, ih.1, ih.2, hc, List.range_succ, List.foldl_append,
      List.foldl_cons, List.foldl_nil, extendIntBounds, residueDrift, true_and]

private def smallErrorNumerator (h : ℕ) : ℕ :=
  let t := totientFast h h
  let stats := fastDriftStats h t h
  (stats.2.2-stats.2.1).toNat+t

private lemma smallErrorNumerator_eq (h : ℕ) :
    smallErrorNumerator h = ((driftRange h).2-(driftRange h).1).toNat+totientFast h h := by
  dsimp only [smallErrorNumerator, driftRange]
  rw [(fastDriftStats_spec h h).2]

private def DiscrepancyBound (h : ℕ) (E : ℚ) : Prop :=
  ∀ A B : ℚ, A ≤ B →
    |((primitiveWindow h A B).card : ℚ)-totientWeight h*(B-A)| ≤ E

private lemma residueCount_drift_bound {h : ℕ} (hh : 0 < h) (s t : ℕ) :
    |(residueCount h s t : ℚ)-totientWeight h*(t : ℚ)| ≤
      (((driftRange h).2-(driftRange h).1).toNat : ℚ)/(h : ℚ) := by
  have hhq : (0 : ℚ) < h := by exact_mod_cast hh
  have h₁ := driftRange_bounds hh (s+t)
  have h₂ := driftRange_bounds hh s
  have hd0 : 0 ≤ (driftRange h).2-(driftRange h).1 := by omega
  have hhi :
      |(h : ℤ)*(residueCount h s t : ℤ)-(Nat.totient h : ℤ)*(t : ℤ)| ≤
      (driftRange h).2-(driftRange h).1 := by
    rw [residueDrift_sub, abs_le]
    omega
  have hhi' : |(h : ℚ)*(residueCount h s t : ℚ)-(Nat.totient h : ℚ)*(t : ℚ)| ≤
      (((driftRange h).2-(driftRange h).1).toNat : ℚ) := by
    have hh' : (((driftRange h).2-(driftRange h).1).toNat : ℤ) =
        (driftRange h).2-(driftRange h).1 := Int.toNat_of_nonneg hd0
    exact_mod_cast (show |(h : ℤ)*(residueCount h s t : ℤ)-(Nat.totient h : ℤ)*(t : ℤ)| ≤
        (((driftRange h).2-(driftRange h).1).toNat : ℤ) by rwa [hh'])
  apply (le_div_iff₀ hhq).mpr
  have hrew : ((residueCount h s t : ℚ)-totientWeight h*(t : ℚ))*(h : ℚ) =
      (h : ℚ)*(residueCount h s t : ℚ)-(Nat.totient h : ℚ)*(t : ℚ) := by
    unfold totientWeight
    field_simp
  calc
    _ = |((residueCount h s t : ℚ)-totientWeight h*(t : ℚ))*(h : ℚ)| := by
      rw [abs_mul, abs_of_pos hhq]
    _ ≤ _ := by rwa [hrew]

private lemma smallError_discrepancy {h : ℕ} (hh : 0 < h) :
    DiscrepancyBound h ((smallErrorNumerator h : ℚ)/(h : ℚ)) := by
  intro A B hAB
  let D := (⌈B⌉-⌊A⌋-1).toNat
  let s := windowPhase h A
  have hD : |(D : ℚ)-(B-A)| ≤ 1 := by
    change |((⌈B⌉-⌊A⌋-1).toNat : ℚ)-(B-A)| ≤ 1
    rw [← integerWindow_card]
    exact window_discrepancy hAB
  rw [primitiveWindow_residues hh]
  change |(residueCount h s D : ℚ)-totientWeight h*(B-A)| ≤ _
  have hr := residueCount_drift_bound hh s D
  have hw : 0 ≤ totientWeight h := by unfold totientWeight; positivity
  calc
    _ = |((residueCount h s D : ℚ)-totientWeight h*(D : ℚ))+
          totientWeight h*((D : ℚ)-(B-A))| := by congr 1; ring
    _ ≤ |(residueCount h s D : ℚ)-totientWeight h*(D : ℚ)|+
          |totientWeight h*((D : ℚ)-(B-A))| := abs_add_le ..
    _ ≤ (((driftRange h).2-(driftRange h).1).toNat : ℚ)/(h : ℚ) + totientWeight h := by
      apply add_le_add hr
      rw [abs_mul, abs_of_nonneg hw]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hD hw
    _ = _ := by
      unfold totientWeight
      rw [smallErrorNumerator_eq, totientFast_eq (by omega : h ≤ h+1)]
      push_cast
      ring

private lemma totientWeight_mul_prime {p h : ℕ} (hp : p.Prime) (hh : 0 < h) :
    totientWeight (p*h) =
      (if p ∣ h then 1 else 1-1/(p : ℚ))*totientWeight h := by
  unfold totientWeight
  have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp.pos.ne'
  have hh' : (h : ℚ) ≠ 0 := by exact_mod_cast hh.ne'
  split_ifs with hd
  · rw [Nat.totient_mul_of_prime_of_dvd hp hd]
    push_cast
    field_simp
  · rw [Nat.totient_mul_of_prime_of_not_dvd hp hd, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_sub hp.one_lt.le]
    norm_num only [Nat.cast_one]
    field_simp

private lemma primitive_dvd_prime_card {p h : ℕ} (hp : p.Prime) (hd : ¬p ∣ h) (A B : ℚ) :
    ((primitiveWindow h A B).filter (fun j => (p : ℤ) ∣ j)).card =
      (primitiveWindow h (A/p) (B/p)).card := by
  have hQ : (0 : ℚ) < p := by exact_mod_cast hp.pos
  have hZ : (p : ℤ) ≠ 0 := by exact_mod_cast hp.pos.ne'
  have hcop : h.Coprime p := (hp.coprime_iff_not_dvd.mpr hd).symm
  have hcp : ∀ j : ℤ, h.Coprime ((p : ℤ)*j).natAbs ↔ h.Coprime j.natAbs := by
    intro j
    rw [Int.natAbs_mul, Int.natAbs_natCast, Nat.coprime_mul_iff_right]
    exact ⟨And.right, fun he => ⟨hcop,he⟩⟩
  symm
  refine Finset.card_bij (fun j _ => (p : ℤ)*j) ?_ ?_ ?_
  · intro j hj
    obtain ⟨h₁,h₂,hc⟩ := mem_primitiveWindow.mp hj
    rw [div_lt_iff₀ hQ] at h₁
    rw [lt_div_iff₀ hQ] at h₂
    refine Finset.mem_filter.mpr ⟨mem_primitiveWindow.mpr ⟨?_,?_,(hcp j).mpr hc⟩, dvd_mul_right _ _⟩
    · simpa [mul_comm] using h₁
    · simpa [mul_comm] using h₂
  · intro j _ t _ he
    exact mul_left_cancel₀ hZ he
  · intro j hj
    obtain ⟨hj,k,rfl⟩ := Finset.mem_filter.mp hj
    obtain ⟨ha,hb,hc⟩ := mem_primitiveWindow.mp hj
    refine ⟨k,mem_primitiveWindow.mpr ⟨(div_lt_iff₀ hQ).mpr ?_,(lt_div_iff₀ hQ).mpr ?_,
      (hcp k).mp hc⟩,rfl⟩
    · simpa [mul_comm] using ha
    · simpa [mul_comm] using hb

private lemma prime_mul_discrepancy {p h : ℕ} (hp : p.Prime) (hh : 0 < h)
    {E : ℚ} (hE : DiscrepancyBound h E) :
    DiscrepancyBound (p*h) (if p ∣ h then E else 2*E) := by
  intro A B hAB
  rw [totientWeight_mul_prime hp hh]
  by_cases hd : p ∣ h
  · rw [if_pos hd, if_pos hd,one_mul]
    have he : primitiveWindow (p*h) A B = primitiveWindow h A B := by
      ext j
      simp only [mem_primitiveWindow, Nat.coprime_mul_iff_left]
      exact ⟨fun hh => ⟨hh.1,hh.2.1,hh.2.2.2⟩,
        fun hh => ⟨hh.1,hh.2.1,hh.2.2.coprime_dvd_left hd,hh.2.2⟩⟩
    rw [he]
    exact hE A B hAB
  · rw [if_neg hd, if_neg hd]
    have hset : primitiveWindow (p*h) A B =
        (primitiveWindow h A B).filter (fun j => ¬(p : ℤ) ∣ j) := by
      ext j
      simp only [Finset.mem_filter, mem_primitiveWindow, Nat.coprime_mul_iff_left,
        hp.coprime_iff_not_dvd, Int.natCast_dvd]
      tauto
    have hpart := Finset.card_filter_add_card_filter_not
      (s := primitiveWindow h A B) (p := fun j => (p : ℤ) ∣ j)
    rw [← hset, primitive_dvd_prime_card hp hd] at hpart
    have hpart' : ((primitiveWindow (p*h) A B).card : ℚ) =
        ((primitiveWindow h A B).card : ℚ)-((primitiveWindow h (A/p) (B/p)).card : ℚ) := by
      have hp'' : ((primitiveWindow h (A/p) (B/p)).card : ℚ)+
        ((primitiveWindow (p*h) A B).card : ℚ) = ((primitiveWindow h A B).card : ℚ) := by
        exact_mod_cast hpart
      linarith
    have hD := hE A B hAB
    have hD' := hE (A/p) (B/p) (by gcongr)
    rw [hpart']
    have hEq : (((primitiveWindow h A B).card : ℚ)-((primitiveWindow h (A/p) (B/p)).card : ℚ)) -
        (1-1/(p : ℚ))*totientWeight h*(B-A) =
        (((primitiveWindow h A B).card : ℚ)-totientWeight h*(B-A)) -
        (((primitiveWindow h (A/p) (B/p)).card : ℚ)-totientWeight h*(B/(p : ℚ)-A/(p : ℚ))) := by ring
    rw [hEq]
    exact (abs_sub _ _).trans (by linarith)

private def roundedSmallError (h : ℕ) : ℕ :=
  (100*smallErrorNumerator h+h-1)/h

private lemma roundedSmallError_bound {h : ℕ} (hh : 0 < h) :
    DiscrepancyBound h ((roundedSmallError h : ℚ)/100) := by
  intro A B hAB
  refine (smallError_discrepancy hh A B hAB).trans ?_
  have hb : 100*smallErrorNumerator h ≤ h*roundedSmallError h := by
    have hL := Nat.lt_mul_div_succ (100*smallErrorNumerator h+h-1) hh
    change _ ≤ h*((100*smallErrorNumerator h+h-1)/h)
    rw [Nat.mul_add, Nat.mul_one] at hL
    omega
  apply (div_le_div_iff₀ (by exact_mod_cast hh) (by norm_num)).mpr
  exact_mod_cast (by simpa [Nat.mul_comm] using hb : smallErrorNumerator h*100 ≤ roundedSmallError h*h)

private def smallErrorTable : List ℕ :=
  [0, 100, 100, 134, 100, 160, 134, 172, 100, 134, 160, 182, 134, 185, 172, 187, 100, 189, 134, 190, 160, 229, 182, 192, 134, 160, 185, 134, 172, 194, 187, 194, 100, 231, 189, 252, 134, 195, 190, 247, 160, 196, 229, 196, 182, 187, 192, 196, 134, 172, 160, 244, 185, 197, 134, 291, 172, 253, 194, 197, 187, 197, 194, 229, 100]

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 12000 in
private lemma smallErrorTable_checked :
    (List.range 65).all
      (fun h => decide (smallErrorTable.getD h 0 = roundedSmallError h)) = true := by
  decide +kernel

private lemma smallErrorTable_bound {h : ℕ} (hh : 0 < h) (hu : h ≤ 64) :
    DiscrepancyBound h ((smallErrorTable.getD h 0 : ℚ)/100) := by
  have hm : h ∈ List.range 65 := List.mem_range.mpr (by omega)
  have h := List.all_eq_true.mp smallErrorTable_checked h hm
  rw [decide_eq_true_eq] at h
  rw [h]
  exact roundedSmallError_bound hh

private def peelState (state : ℕ × ℕ) (p : ℕ) : ℕ × ℕ :=
  let m := state.1*p
  (m, if m ≤ 64 then smallErrorTable.getD m 0
      else if p ∣ state.1 then state.2 else 2*state.2)

private lemma peelState_bound (state : ℕ × ℕ) {p : ℕ} (hp : p.Prime)
    (hh : 0 < state.1) (hE : DiscrepancyBound state.1 ((state.2 : ℚ)/100)) :
    0 < (peelState state p).1 ∧
      DiscrepancyBound (peelState state p).1 (((peelState state p).2 : ℚ)/100) := by
  have hpos := Nat.mul_pos hh hp.pos
  refine ⟨hpos, ?_⟩
  by_cases hs : state.1*p ≤ 64
  · simp only [peelState, if_pos hs]
    exact smallErrorTable_bound hpos hs
  · simp only [peelState, if_neg hs]
    have he := prime_mul_discrepancy hp hh hE
    rw [mul_comm] at he
    split_ifs with hd
    · simpa [hd] using he
    · rw [if_neg hd] at he
      convert he using 1
      push_cast
      ring

private lemma fold_peel_state_sound (ps : List ℕ) (state : ℕ × ℕ)
    (hp : ∀ p ∈ ps, Nat.Prime p)
    (hh : 0 < state.1) (hE : DiscrepancyBound state.1 ((state.2 : ℚ)/100)) :
    (ps.foldl peelState state).1 = state.1*ps.prod ∧
      DiscrepancyBound (ps.foldl peelState state).1 (((ps.foldl peelState state).2 : ℚ)/100) := by
  induction ps generalizing state with
  | nil => simpa using hE
  | cons p ps ih =>
    have h := peelState_bound state (hp p List.mem_cons_self) hh hE
    have h' := ih (peelState state p) (fun q hq => hp q (List.mem_cons_of_mem _ hq)) h.1 h.2
    refine ⟨?_,h'.2⟩
    change (ps.foldl peelState (peelState state p)).1 = state.1*(p*ps.prod)
    rw [h'.1]
    exact mul_assoc _ _ _

private def certifiedError (h : ℕ) : ℕ :=
  (h.primeFactorsList.foldl peelState (1,100)).2

private lemma certifiedError_bound {h : ℕ} (hh : 0 < h) :
    DiscrepancyBound h ((certifiedError h : ℚ)/100) := by
  have h100 : (smallErrorTable.getD 1 0 : ℚ)/100 = 1 := by decide +kernel
  have h1 := smallErrorTable_bound (h := 1) (by decide) (by decide)
  rw [h100] at h1
  have hstart : DiscrepancyBound 1 ((100 : ℚ)/100) := by simpa using h1
  obtain ⟨hprod,herr⟩ := fold_peel_state_sound h.primeFactorsList (1,100)
    (fun _ hp => Nat.prime_of_mem_primeFactorsList hp) (by decide) hstart
  simp only [one_mul, Nat.prod_primeFactorsList hh.ne'] at hprod
  rw [hprod] at herr
  exact herr

private def errorUnitsPrefix (h : ℕ) : ℕ :=
  ∑ i ∈ Finset.Icc 1 h, certifiedError i

private def ErrorEnvelopeCondition (h total : ℕ) : Prop :=
  4*total ≤ 1300*h ∧ (h ≤ 400 → 5*total ≤ 1200*h) ∧
    (h ≤ 150 → 10*total ≤ 2100*h) ∧ (h ≤ 200 → 5*total ≤ 1100*h)

private instance errorEnvelopeConditionDecidable (h total : ℕ) :
    Decidable (ErrorEnvelopeCondition h total) := by
  unfold ErrorEnvelopeCondition
  infer_instance

private def checkErrorEnvelope : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | fuel+1, h, total =>
      let next := total+certifiedError h
      decide (ErrorEnvelopeCondition h next) && checkErrorEnvelope fuel (h+1) next

private lemma errorUnitsPrefix_succ (m : ℕ) :
    errorUnitsPrefix (m+1) = errorUnitsPrefix m + certifiedError (m+1) := by
  unfold errorUnitsPrefix
  rw [show Finset.Icc 1 (m+1) = insert (m+1) (Finset.Icc 1 m) by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega, Finset.sum_insert (by simp), add_comm]

private lemma checkErrorEnvelope_sound {fuel m k : ℕ} (hm : 1 ≤ m)
    (h : checkErrorEnvelope fuel m (errorUnitsPrefix (m-1)) = true)
    (hk : m ≤ k) (hkm : k < m+fuel) :
    ErrorEnvelopeCondition k (errorUnitsPrefix k) := by
  induction fuel generalizing m with
  | zero => omega
  | succ fuel ih =>
    have hm' : errorUnitsPrefix (m-1)+certifiedError m = errorUnitsPrefix m := by
      convert (errorUnitsPrefix_succ (m-1)).symm using 1 <;> congr <;> omega
    rw [checkErrorEnvelope, hm', Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases he : k = m
    · subst k
      exact h.1
    · exact ih (m := m+1) (by omega) (by simpa using h.2) (by omega) (by omega)

private def errorEnvelopeChunk : ℕ → ℕ → ℕ → ℕ × Bool
  | 0, _, total => (total,true)
  | fuel+1, h, total =>
      let next := total+certifiedError h
      let tail := errorEnvelopeChunk fuel (h+1) next
      (tail.1, decide (ErrorEnvelopeCondition h next) && tail.2)

private lemma errorEnvelopeChunk_check (fuel m total : ℕ) :
    (errorEnvelopeChunk fuel m total).2 = checkErrorEnvelope fuel m total := by
  induction fuel generalizing m total with
  | zero => rfl
  | succ fuel ih =>
    simp only [errorEnvelopeChunk,checkErrorEnvelope,ih]

private lemma errorEnvelopeChunk_total (fuel m : ℕ) (hm : 1 ≤ m) :
    (errorEnvelopeChunk fuel m (errorUnitsPrefix (m-1))).1 = errorUnitsPrefix (m+fuel-1) := by
  induction fuel generalizing m with
  | zero => simp [errorEnvelopeChunk]
  | succ fuel ih =>
    simp only [errorEnvelopeChunk]
    have he : errorUnitsPrefix (m-1)+certifiedError m = errorUnitsPrefix m := by
      convert (errorUnitsPrefix_succ (m-1)).symm using 1 <;> congr <;> omega
    rw [he]
    have h := ih (m := m+1) (by omega)
    rw [show m+1-1 = m by omega] at h
    rw [show m+(fuel+1)-1 = m+1+fuel-1 by omega]
    exact h

private lemma errorEnvelopeChunk_sound {fuel start total finish : ℕ} (hm : 1 ≤ start)
    (ht : total = errorUnitsPrefix (start-1))
    (h : errorEnvelopeChunk fuel start total = (finish,true)) :
    finish = errorUnitsPrefix (start+fuel-1) ∧
      ∀ k : ℕ, start ≤ k → k < start+fuel →
        ErrorEnvelopeCondition k (errorUnitsPrefix k) := by
  subst total
  have hf := congrArg Prod.fst h
  have hc := congrArg Prod.snd h
  rw [errorEnvelopeChunk_total fuel start hm] at hf
  rw [errorEnvelopeChunk_check] at hc
  exact ⟨hf.symm,fun _ h₁ h₂ => checkErrorEnvelope_sound hm hc h₁ h₂⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 24000 in
private lemma errorEnvelope_finite {k : ℕ} (hk : 1 ≤ k) (hK : k ≤ 4098) :
    ErrorEnvelopeCondition k (errorUnitsPrefix k) := by
  have hzero : 0 = errorUnitsPrefix (1-1) := by simp [errorUnitsPrefix]
  have c1 := errorEnvelopeChunk_sound (fuel := 128) (start := 1)
    (total := 0) (finish := 25915) (by decide) hzero (by decide +kernel)
  have c2 := errorEnvelopeChunk_sound (fuel := 128) (start := 129)
    (total := 25915) (finish := 57623) (by decide) c1.1 (by decide +kernel)
  have c3 := errorEnvelopeChunk_sound (fuel := 128) (start := 257)
    (total := 57623) (finish := 90769) (by decide) c2.1 (by decide +kernel)
  have c4 := errorEnvelopeChunk_sound (fuel := 128) (start := 385)
    (total := 90769) (finish := 125599) (by decide) c3.1 (by decide +kernel)
  have c5 := errorEnvelopeChunk_sound (fuel := 128) (start := 513)
    (total := 125599) (finish := 161209) (by decide) c4.1 (by decide +kernel)
  have c6 := errorEnvelopeChunk_sound (fuel := 128) (start := 641)
    (total := 161209) (finish := 197321) (by decide) c5.1 (by decide +kernel)
  have c7 := errorEnvelopeChunk_sound (fuel := 128) (start := 769)
    (total := 197321) (finish := 234147) (by decide) c6.1 (by decide +kernel)
  have c8 := errorEnvelopeChunk_sound (fuel := 128) (start := 897)
    (total := 234147) (finish := 272237) (by decide) c7.1 (by decide +kernel)
  have c9 := errorEnvelopeChunk_sound (fuel := 128) (start := 1025)
    (total := 272237) (finish := 309976) (by decide) c8.1 (by decide +kernel)
  have c10 := errorEnvelopeChunk_sound (fuel := 128) (start := 1153)
    (total := 309976) (finish := 348962) (by decide) c9.1 (by decide +kernel)
  have c11 := errorEnvelopeChunk_sound (fuel := 128) (start := 1281)
    (total := 348962) (finish := 387997) (by decide) c10.1 (by decide +kernel)
  have c12 := errorEnvelopeChunk_sound (fuel := 128) (start := 1409)
    (total := 387997) (finish := 427230) (by decide) c11.1 (by decide +kernel)
  have c13 := errorEnvelopeChunk_sound (fuel := 128) (start := 1537)
    (total := 427230) (finish := 467052) (by decide) c12.1 (by decide +kernel)
  have c14 := errorEnvelopeChunk_sound (fuel := 128) (start := 1665)
    (total := 467052) (finish := 506608) (by decide) c13.1 (by decide +kernel)
  have c15 := errorEnvelopeChunk_sound (fuel := 128) (start := 1793)
    (total := 506608) (finish := 546815) (by decide) c14.1 (by decide +kernel)
  have c16 := errorEnvelopeChunk_sound (fuel := 128) (start := 1921)
    (total := 546815) (finish := 587801) (by decide) c15.1 (by decide +kernel)
  have c17 := errorEnvelopeChunk_sound (fuel := 128) (start := 2049)
    (total := 587801) (finish := 628372) (by decide) c16.1 (by decide +kernel)
  have c18 := errorEnvelopeChunk_sound (fuel := 128) (start := 2177)
    (total := 628372) (finish := 669477) (by decide) c17.1 (by decide +kernel)
  have c19 := errorEnvelopeChunk_sound (fuel := 128) (start := 2305)
    (total := 669477) (finish := 710715) (by decide) c18.1 (by decide +kernel)
  have c20 := errorEnvelopeChunk_sound (fuel := 128) (start := 2433)
    (total := 710715) (finish := 751503) (by decide) c19.1 (by decide +kernel)
  have c21 := errorEnvelopeChunk_sound (fuel := 128) (start := 2561)
    (total := 751503) (finish := 793383) (by decide) c20.1 (by decide +kernel)
  have c22 := errorEnvelopeChunk_sound (fuel := 128) (start := 2689)
    (total := 793383) (finish := 835224) (by decide) c21.1 (by decide +kernel)
  have c23 := errorEnvelopeChunk_sound (fuel := 128) (start := 2817)
    (total := 835224) (finish := 876758) (by decide) c22.1 (by decide +kernel)
  have c24 := errorEnvelopeChunk_sound (fuel := 128) (start := 2945)
    (total := 876758) (finish := 919620) (by decide) c23.1 (by decide +kernel)
  have c25 := errorEnvelopeChunk_sound (fuel := 128) (start := 3073)
    (total := 919620) (finish := 962139) (by decide) c24.1 (by decide +kernel)
  have c26 := errorEnvelopeChunk_sound (fuel := 128) (start := 3201)
    (total := 962139) (finish := 1004305) (by decide) c25.1 (by decide +kernel)
  have c27 := errorEnvelopeChunk_sound (fuel := 128) (start := 3329)
    (total := 1004305) (finish := 1047189) (by decide) c26.1 (by decide +kernel)
  have c28 := errorEnvelopeChunk_sound (fuel := 128) (start := 3457)
    (total := 1047189) (finish := 1089586) (by decide) c27.1 (by decide +kernel)
  have c29 := errorEnvelopeChunk_sound (fuel := 128) (start := 3585)
    (total := 1089586) (finish := 1132710) (by decide) c28.1 (by decide +kernel)
  have c30 := errorEnvelopeChunk_sound (fuel := 128) (start := 3713)
    (total := 1132710) (finish := 1175460) (by decide) c29.1 (by decide +kernel)
  have c31 := errorEnvelopeChunk_sound (fuel := 128) (start := 3841)
    (total := 1175460) (finish := 1218980) (by decide) c30.1 (by decide +kernel)
  have c32 := errorEnvelopeChunk_sound (fuel := 128) (start := 3969)
    (total := 1218980) (finish := 1262903) (by decide) c31.1 (by decide +kernel)
  have c33 := errorEnvelopeChunk_sound (fuel := 2) (start := 4097)
    (total := 1262903) (finish := 1263549) (by decide) c32.1 (by decide +kernel)
  by_cases h1 : k < 129
  · exact c1.2 _ (by omega) (by omega)
  by_cases h2 : k < 257
  · exact c2.2 _ (by omega) (by omega)
  by_cases h3 : k < 385
  · exact c3.2 _ (by omega) (by omega)
  by_cases h4 : k < 513
  · exact c4.2 _ (by omega) (by omega)
  by_cases h5 : k < 641
  · exact c5.2 _ (by omega) (by omega)
  by_cases h6 : k < 769
  · exact c6.2 _ (by omega) (by omega)
  by_cases h7 : k < 897
  · exact c7.2 _ (by omega) (by omega)
  by_cases h8 : k < 1025
  · exact c8.2 _ (by omega) (by omega)
  by_cases h9 : k < 1153
  · exact c9.2 _ (by omega) (by omega)
  by_cases h10 : k < 1281
  · exact c10.2 _ (by omega) (by omega)
  by_cases h11 : k < 1409
  · exact c11.2 _ (by omega) (by omega)
  by_cases h12 : k < 1537
  · exact c12.2 _ (by omega) (by omega)
  by_cases h13 : k < 1665
  · exact c13.2 _ (by omega) (by omega)
  by_cases h14 : k < 1793
  · exact c14.2 _ (by omega) (by omega)
  by_cases h15 : k < 1921
  · exact c15.2 _ (by omega) (by omega)
  by_cases h16 : k < 2049
  · exact c16.2 _ (by omega) (by omega)
  by_cases h17 : k < 2177
  · exact c17.2 _ (by omega) (by omega)
  by_cases h18 : k < 2305
  · exact c18.2 _ (by omega) (by omega)
  by_cases h19 : k < 2433
  · exact c19.2 _ (by omega) (by omega)
  by_cases h20 : k < 2561
  · exact c20.2 _ (by omega) (by omega)
  by_cases h21 : k < 2689
  · exact c21.2 _ (by omega) (by omega)
  by_cases h22 : k < 2817
  · exact c22.2 _ (by omega) (by omega)
  by_cases h23 : k < 2945
  · exact c23.2 _ (by omega) (by omega)
  by_cases h24 : k < 3073
  · exact c24.2 _ (by omega) (by omega)
  by_cases h25 : k < 3201
  · exact c25.2 _ (by omega) (by omega)
  by_cases h26 : k < 3329
  · exact c26.2 _ (by omega) (by omega)
  by_cases h27 : k < 3457
  · exact c27.2 _ (by omega) (by omega)
  by_cases h28 : k < 3585
  · exact c28.2 _ (by omega) (by omega)
  by_cases h29 : k < 3713
  · exact c29.2 _ (by omega) (by omega)
  by_cases h30 : k < 3841
  · exact c30.2 _ (by omega) (by omega)
  by_cases h31 : k < 3969
  · exact c31.2 _ (by omega) (by omega)
  by_cases h32 : k < 4097
  · exact c32.2 _ (by omega) (by omega)
  exact c33.2 _ (by omega) (by omega)

private lemma errorEnvelope {h : ℕ} (hh : 0 < h) (hH : h ≤ 4098) :
    (errorUnitsPrefix h : ℚ)/100 ≤ (13 : ℚ)/4*(h : ℚ) ∧
      (h ≤ 400 → (errorUnitsPrefix h : ℚ)/100 ≤ (12 : ℚ)/5*(h : ℚ)) := by
  have he := errorEnvelope_finite hh hH
  constructor
  · have h : (4 : ℚ)*(errorUnitsPrefix h : ℚ) ≤ 1300*(h : ℚ) := by exact_mod_cast he.1
    linarith
  · intro h400
    have h : (5 : ℚ)*(errorUnitsPrefix h : ℚ) ≤ 1200*(h : ℚ) := by exact_mod_cast he.2.1 h400
    linarith

private lemma errorEnvelope_small {h : ℕ} (hl : 0 < h) (hh : h ≤ 150) :
    (errorUnitsPrefix h : ℚ)/100 ≤ (21 : ℚ)/10*(h : ℚ) := by
  have he := (errorEnvelope_finite (k := h) hl (by omega)).2.2.1 hh
  have h : (10 : ℚ)*(errorUnitsPrefix h : ℚ) ≤ 2100*(h : ℚ) := by exact_mod_cast he
  linarith

private lemma errorEnvelope_medium {h : ℕ} (hl : 0 < h) (hh : h ≤ 200) :
    (errorUnitsPrefix h : ℚ)/100 ≤ (11 : ℚ)/5*(h : ℚ) := by
  have he := (errorEnvelope_finite (k := h) hl (by omega)).2.2.2 hh
  have h : (5 : ℚ)*(errorUnitsPrefix h : ℚ) ≤ 1100*(h : ℚ) := by exact_mod_cast he
  linarith

private lemma wedge_rounded_lower {n : ℕ} (hn : 0 < n) {x y z : ℚ} (hx : 0 ≤ x) (hy : y ≤ 1)
    {r s ε : ℤ} (hBez : (z.den : ℤ)*r-z.num*s=1) (hε : ε = 1 ∨ ε = -1)
    {X Y : ℚ} (hX : 0 ≤ X) (hXY : X < Y)
    (hXL : scaledSlope n z x ≤ (if ε = 1 then X else -Y))
    (hYR : (if ε = 1 then Y else -X) ≤ scaledSlope n z y) :
    ((n : ℚ)/(z.den : ℚ))*(profile Y-profile X) - (errorUnitsPrefix ⌊Y⌋₊ : ℚ)/100 ≤
      (betweenCount n x y : ℚ) := by
  have hWin (e : ℕ) (he : 0 < e) (A B : ℚ) (hAB : A ≤ B) :
      totientWeight e*(B-A)-(certifiedError e : ℚ)/100 ≤ ((primitiveWindow e A B).card : ℚ) := by
    have he := (abs_le.mp (certifiedError_bound he A B hAB)).1
    linarith
  simpa [errorUnitsPrefix,Finset.sum_div] using wedge_main_lower_from_bound hn hx hy
    (fun e => (certifiedError e : ℚ)/100) hWin hBez hε hX hXY hXL hYR
private lemma profile_cross_strong {q L P : ℕ} (hq : 4 ≤ q) (hL : 0 < L) (hP : 0 < P)
    (hsize : q+1 ≤ L+P) :
    (2 : ℚ)/7*(q : ℚ) ≤ profile L+profile P := by
  have hs : (q : ℚ)+1 ≤ (L : ℚ)+(P : ℚ) := by exact_mod_cast hsize
  by_cases hLine : 4 ≤ L
  · linarith [profile_large_int_lower hLine, profile_int_lower hP]
  by_cases hPine : 4 ≤ P
  · linarith [profile_int_lower hL, profile_large_int_lower hPine]
  have hL' : L ≤ 3 := by omega
  have hP' : P ≤ 3 := by omega
  interval_cases L <;> interval_cases P <;>
    norm_num [profile_one,profile_two,profile_three] at * <;> linarith

private lemma profile_scale_strong {n q : ℕ} (hq : 0 < q) {T : ℚ}
    (h : (2 : ℚ)/7*(q : ℚ) ≤ T) :
    (2 : ℚ)/7*(n : ℚ) ≤ ((n : ℚ)/(q : ℚ))*T := by
  have hq' : (0 : ℚ) < q := by exact_mod_cast hq
  calc
    _ = ((n : ℚ)/(q : ℚ))*((2 : ℚ)/7*(q : ℚ)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

private lemma noncentral_wedge_rounded_lower {n R : ℕ} (hn : 0 < n) (hR : 2 ≤ R)
    (hnR : n ≤ R^2+2*R) (C target : ℚ) (hC : 0 ≤ C)
    (hbound : ∀ E : ℕ, E ≤ 2*R+2 → (errorUnitsPrefix E : ℚ)/100 ≤ (E : ℚ)*C)
    (hBudget : target ≤ (2 : ℚ)/7*(n : ℚ)-((2*R+2 : ℕ) : ℚ)*C)
    (hSmall : target ≤ (5 : ℚ)/18*(n : ℚ)-5*C)
    {x y : ℚ} (h : BadlyOrdered n x y)
    (hc₁ : 2*x.num-x.den ≠ -1) (hc₂ : 2*x.num-x.den ≠ -2) :
    target ≤ (betweenCount n x y : ℚ) := by
  have hy' := elementaryEnd_le h
  suffices target ≤ (betweenCount n x (elementaryEnd x) : ℚ) from
    this.trans (by exact_mod_cast betweenCount_mono_right (n := n) (x := x) hy')
  obtain ⟨hax,hbx,hy⟩ := bad_left_elem_facts h
  obtain ⟨z,hz,hδ⟩ := dirichlet_farey h.1.1 h.1.2.1 (by omega : 0 < R)
  obtain ⟨r,s,hBez⟩ := bezout_fraction z
  let d := z.num.toNat+z.den
  let A : ℤ := x.num*z.den-(x.den : ℤ)*z.num
  let B : ℤ := A+(d : ℤ)
  let T : ℚ := (n : ℚ)/(x.den : ℚ)
  let T' : ℚ := (n : ℚ)/((x.den : ℚ)-1)
  let U := scaledSlope n z x
  let V := scaledSlope n z (elementaryEnd x)
  have hP0 : 0 ≤ z.num := Rat.num_nonneg.mpr hz.1
  have hPQ : z.num ≤ z.den := by simpa [Rat.le_iff] using hz.2.1
  have hQ : 0 < z.den := z.pos
  have hdLo : z.den ≤ d := Nat.le_add_left _ _
  have hdHi : d ≤ 2*R := by have hh := hz.2.2; dsimp [d]; omega
  have hb : (1 : ℚ) < x.den := by exact_mod_cast (show 1 < x.den by omega)
  have hb₀ : (0 : ℚ) < x.den := by linarith
  have hb₁ : (0 : ℚ) < (x.den : ℚ)-1 := by linarith
  have hnQ : (0 : ℚ) < n := by exact_mod_cast hn
  have hbxn : (x.den : ℚ) ≤ n := by exact_mod_cast h.1.2.2
  have hT : 1 ≤ T := (le_div_iff₀ hb₀).mpr (by simpa using hbxn)
  have hT' : 1 ≤ T' := (le_div_iff₀ hb₁).mpr (by linarith)
  have hU : U = T*(A : ℚ) := by
    unfold U scaledSlope T A
    conv_lhs => rw [← x.num_div_den]
    push_cast
    field_simp
  have hV : V = T'*(B : ℚ) := by
    have hnump : ((z.num.toNat : ℕ) : ℚ) = (z.num : ℚ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hP0]
    unfold V scaledSlope elementaryEnd T' B A d
    push_cast
    rw [hnump]
    field_simp [hb₁.ne']
    ring
  have hR' : (0 : ℚ) < R := by exact_mod_cast (by omega : 0 < R)
  have habs : |U| ≤ (n : ℚ)/(R : ℚ) := by
    dsimp [U,scaledSlope]
    rw [abs_mul, abs_of_pos hnQ]
    calc
      _ ≤ (n : ℚ)*(1/(R : ℚ)) := mul_le_mul_of_nonneg_left hδ hnQ.le
      _ = _ := by ring
  have hUR : (n : ℚ)/(R : ℚ) ≤ (R : ℚ)+2 := by
    apply (div_le_iff₀ hR').mpr
    have hh : (n : ℚ) ≤ (R : ℚ)^2+2*(R : ℚ) := by exact_mod_cast hnR
    linarith
  have hFin : ∀ E : ℕ, E ≤ 2*R+2 →
      (errorUnitsPrefix E : ℚ)/100 ≤ ((2*R+2 : ℕ) : ℚ)*C := by
    intro E hE
    exact (hbound E hE).trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast hE) hC)
  by_cases hA0 : A = 0
  · have hXZ : x = z := by
      apply (scaledSlope_strictMono hn z).injective
      change U = _
      rw [hU,hA0,Int.cast_zero,mul_zero,scaledSlope_self]
    have hp : 1 ≤ z.num.toNat := by rw [← hXZ]; omega
    have hbig : z.den+1 ≤ d := by dsimp [d]; omega
    have hBV : d ≤ V := by
      have he : B = (d : ℤ) := by dsimp [B]; omega
      rw [hV,he,Int.cast_natCast]
      exact le_mul_of_one_le_left (by positivity) hT'
    have hY : (0 : ℚ) < (z.den+1 : ℕ) := by positivity
    have hL : U ≤ 0 := by rw [hU,hA0]; simp
    have hw := wedge_rounded_lower hn h.1.1 hy hBez (r := r) (s := s)
      (ε := 1) (Or.inl rfl) (X := 0) (Y := ((z.den+1 : ℕ) : ℚ)) le_rfl hY
      (by simpa using hL) (by simpa using (show ((z.den+1 : ℕ) : ℚ) ≤ V from
        (show ((z.den+1 : ℕ) : ℚ) ≤ (d : ℚ) by exact_mod_cast hbig).trans hBV))
    rw [profile_zero, sub_zero, Nat.floor_natCast] at hw
    have hG := profile_int_lower (m := z.den+1) (by omega)
    have hG' : (2 : ℚ)/7*(z.den : ℚ) ≤ profile ((z.den+1 : ℕ) : ℚ) := by
      push_cast at hG ⊢
      linarith [show (0 : ℚ) ≤ z.den by positivity]
    have hE := hFin (z.den+1) (by have hh := hz.2.2; omega)
    linarith [profile_scale_strong (n := n) hQ hG']
  by_cases hAP : 0 < A
  · have hA1 : (1 : ℚ) ≤ (A : ℚ) := by exact_mod_cast (show 1 ≤ A by omega)
    have hU1 : 1 ≤ U := by
      rw [hU]
      simpa using mul_le_mul hT hA1 (by norm_num : (0 : ℚ) ≤ 1) (by linarith : 0 ≤ T)
    have hTle : T ≤ T' := (div_le_div_iff₀ hb₀ hb₁).mpr (by nlinarith)
    have hB : (B : ℚ) = (A : ℚ)+(d : ℚ) := by dsimp [B]; push_cast; rfl
    have hVbig : U+(d : ℚ) ≤ V := by
      have ha0 : (0 : ℚ) ≤ A := (by norm_num : (0 : ℚ) ≤ 1).trans hA1
      have hd0 : (0 : ℚ) ≤ d := by positivity
      have hmul := mul_le_mul_of_nonneg_right hTle (add_nonneg ha0 hd0)
      have hmul' := le_mul_of_one_le_left hd0 hT
      rw [hU,hV,hB]
      linarith [mul_add T (A : ℚ) (d : ℚ)]
    have hdp : (0 : ℚ) < z.den := by exact_mod_cast hQ
    have hQd : (z.den : ℚ) ≤ d := by exact_mod_cast hdLo
    have hRight : U+(z.den : ℚ) ≤ V := by linarith
    have hw := wedge_rounded_lower hn h.1.1 hy hBez (ε := 1) (Or.inl rfl)
      (X := U) (Y := U+(z.den : ℚ)) (by linarith) (by linarith)
      (by simp [U]) (by simpa using hRight)
    have hTop : U+(z.den : ℚ) ≤ ((2*R+2 : ℕ) : ℚ) := by
      have h₁ := (le_abs_self U).trans (habs.trans hUR)
      have h₂ : (z.den : ℚ) ≤ (R : ℚ) := by exact_mod_cast hz.2.2
      push_cast
      linarith
    have hE' : ⌊U+(z.den : ℚ)⌋₊ ≤ 2*R+2 := by
      exact (Nat.floor_mono hTop).trans_eq (Nat.floor_natCast (2*R+2))
    have hE := hFin _ hE'
    have hG := profile_shift_strong hU1 z.den
    linarith [profile_scale_strong (n := n) hQ hG]
  have hAN : A < 0 := by omega
  have hp1 : 1 ≤ z.num.toNat := by
    by_contra! hh
    have hz0 : z.num = 0 := by omega
    have hAP : 0 < A := by
      dsimp [A]
      rw [hz0, mul_zero, sub_zero]
      exact mul_pos hax (by exact_mod_cast hQ)
    omega
  have hB : (B : ℚ) = (A : ℚ)+(d : ℚ) := by dsimp [B]; push_cast; rfl
  by_cases hBN : B ≤ 0
  · let w := d-1
    have hwq : z.den ≤ w := by dsimp [w,d]; omega
    have hWd : (w : ℚ) = (d : ℚ)-1 := by exact_mod_cast (show ((w : ℤ)) = (d : ℤ)-1 by
      dsimp [w]; omega)
    have haQ : (A : ℚ) ≤ -(d : ℚ) := by
      have hB' : (B : ℚ) ≤ 0 := by exact_mod_cast hBN
      linarith
    have hAU : U ≤ -(d : ℚ) := by
      rw [hU]
      have hnon := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ T-1) (haQ.trans (neg_nonpos.mpr (by positivity)))
      nlinarith
    have hAV : V-U = T*((d : ℚ) + (B : ℚ)/((x.den : ℚ)-1)) := by
      rw [hU,hV,hB]
      dsimp [T,T']
      field_simp [hb₁.ne',hb₀.ne']
      ring
    have hAL : -(x.den : ℚ) ≤ A := by
      have hR₁ : (1 : ℚ)/(R : ℚ) ≤ 1 := by
        apply (div_le_iff₀ hR').mpr
        have hr' : (2 : ℚ) ≤ R := by exact_mod_cast hR
        linarith
      have hUn : -(n : ℚ) ≤ U := by
        have h₁ : (n : ℚ)/(R : ℚ) ≤ n := by
          calc
            _ = (n : ℚ)*(1/(R : ℚ)) := by ring
            _ ≤ (n : ℚ)*1 := mul_le_mul_of_nonneg_left hR₁ hnQ.le
            _ = _ := by ring
        linarith [neg_le_abs U, habs]
      rw [hU] at hUn
      have hTpos : 0 < T := by linarith
      have hnEq : T * (x.den : ℚ) = n := by dsimp [T]; field_simp
      rw [← hnEq, ← mul_neg] at hUn
      exact le_of_mul_le_mul_left hUn hTpos
    have hBdiv : (-1 : ℚ) < (B : ℚ)/((x.den : ℚ)-1) := by
      apply (lt_div_iff₀ hb₁).mpr
      have hd2 : (2 : ℚ) ≤ d := by exact_mod_cast (show 2 ≤ d by dsimp [d]; omega)
      linarith
    have hWV : U+(w : ℚ) ≤ V := by
      have hk₁ : (w : ℚ) ≤ (d : ℚ)+(B : ℚ)/((x.den : ℚ)-1) := by linarith
      have hk₂ := le_mul_of_one_le_left
        (show (0 : ℚ) ≤ (d : ℚ)+(B : ℚ)/((x.den : ℚ)-1) from (by positivity : (0 : ℚ) ≤ w).trans hk₁)
        hT
      linarith
    have hX : (1 : ℚ) ≤ -U-(w : ℚ) := by linarith
    have hWpos : (0 : ℚ) < w := by exact_mod_cast hQ.trans_le hwq
    have hw := wedge_rounded_lower hn h.1.1 hy hBez (ε := -1) (Or.inr rfl)
      (X := -U-(w : ℚ)) (Y := -U) (by linarith) (by linarith)
      (by norm_num; exact le_rfl) (by
        norm_num
        linarith)
    have hTop : -U ≤ ((2*R+2 : ℕ) : ℚ) := by
      have ht := (neg_le_abs U).trans (habs.trans hUR)
      push_cast
      linarith [show (0 : ℚ) ≤ R by positivity]
    have hE' : ⌊-U⌋₊ ≤ 2*R+2 := by
      exact (Nat.floor_mono hTop).trans_eq (Nat.floor_natCast (2*R+2))
    have hE := hFin _ hE'
    have hG := profile_shift_strong hX w
    rw [show -U-(w : ℚ)+(w : ℚ) = -U by ring] at hG
    have hQd : (z.den : ℚ) ≤ w := by exact_mod_cast hwq
    have hG' : (2 : ℚ)/7*(z.den : ℚ) ≤ profile (-U)-profile (-U-(w : ℚ)) := by linarith
    linarith [profile_scale_strong (n := n) hQ hG']
  have hBP : 0 < B := by omega
  let L := (-A).toNat
  let P := B.toNat
  have hL : 0 < L := by dsimp [L]; omega
  have hP : 0 < P := by dsimp [P]; omega
  have hLQ : (L : ℚ) = -(A : ℚ) := by exact_mod_cast (show (L : ℤ) = -A by dsimp [L]; omega)
  have hPQ' : (P : ℚ) = (B : ℚ) := by exact_mod_cast (show (P : ℤ) = B by dsimp [P]; omega)
  have hD : L+P = d := by dsimp [L,P,B]; omega
  have hPq : z.num < z.den := by
    by_contra! h''
    have hEq : z.num = z.den := le_antisymm hPQ h''
    have hzEq : z = 1 := by
      conv_lhs => rw [← z.num_div_den]
      rw [hEq, Int.cast_natCast, div_self (by exact_mod_cast hQ.ne')]
    have hh : A = x.num-(x.den : ℤ) := by dsimp [A]; simp [hzEq]
    have hd2 : d = 2 := by dsimp [d]; simp [hzEq]
    dsimp [B] at hBP
    omega
  have hq3 : 3 ≤ z.den := by
    by_contra! h''
    have hq2 : z.den = 2 := by omega
    have hz1 : z.num = 1 := by omega
    have hd3 : d = 3 := by dsimp [d]; omega
    have hA12 : A = -1 ∨ A = -2 := by dsimp [B] at hBP; omega
    have hh : A = 2*x.num-(x.den : ℤ) := by dsimp [A]; rw [hq2,hz1]; push_cast; ring
    omega
  have hLU : U ≤ -(L : ℚ) := by
    have hAq : (A : ℚ) < 0 := by exact_mod_cast hAN
    rw [hU,hLQ,neg_neg]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ T-1 by linarith) hAq.le]
  have hVP : (P : ℚ) ≤ V := by
    rw [hV,hPQ']
    exact le_mul_of_one_le_left (by exact_mod_cast hBP.le) hT'
  have hXZ : x < z := by
    apply (scaledSlope_strictMono hn z).lt_iff_lt.mp
    rw [scaledSlope_self]
    exact hLU.trans_lt (by exact_mod_cast (show -(L : ℤ) < 0 by omega))
  have hZY : z < elementaryEnd x := by
    apply (scaledSlope_strictMono hn z).lt_iff_lt.mp
    rw [scaledSlope_self]
    exact (show (0 : ℚ) < P by exact_mod_cast hP).trans_le hVP
  have hLeft := wedge_rounded_lower hn h.1.1 hz.2.1 hBez (ε := -1) (Or.inr rfl)
    (X := 0) (Y := (L : ℚ)) le_rfl (by exact_mod_cast hL)
    (by norm_num; exact hLU) (by norm_num [scaledSlope_self])
  have hRight := wedge_rounded_lower hn hz.1 hy hBez (ε := 1) (Or.inl rfl)
    (X := 0) (Y := (P : ℚ)) le_rfl (by exact_mod_cast hP)
    (by norm_num [scaledSlope_self]) (by simpa using hVP)
  rw [profile_zero,sub_zero,Nat.floor_natCast] at hLeft hRight
  have hSplit : (betweenCount n x z : ℚ)+(betweenCount n z (elementaryEnd x) : ℚ) ≤
      (betweenCount n x (elementaryEnd x) : ℚ) := by
    exact_mod_cast betweenCount_split (n := n) hXZ.le hZY.le
  have hLerr := hbound L (by omega)
  have hPerr := hbound P (by omega)
  have hSize : z.den+1 ≤ L+P := by dsimp [d] at hD; omega
  by_cases hSmallQ : z.den = 3
  · have hSmallD : L+P ≤ 5 := by dsimp [d] at hD; omega
    have hM : (L : ℚ)+(P : ℚ) ≤ 5 := by exact_mod_cast hSmallD
    have hErr := mul_le_mul_of_nonneg_right hM hC
    have hCG := profile_cross_lower hq3 hL hP hSize
    have hTG := profile_scale (n := n) hQ hCG
    rw [mul_add] at hTG
    rw [add_mul] at hErr
    linarith
  · have hM : (L : ℚ)+(P : ℚ) ≤ ((2*R+2 : ℕ) : ℚ) := by
      exact_mod_cast (show L+P ≤ 2*R+2 by omega)
    have hErr := mul_le_mul_of_nonneg_right hM hC
    have hCG := profile_cross_strong (show 4 ≤ z.den by omega) hL hP hSize
    have hTG := profile_scale_strong (n := n) hQ hCG
    rw [mul_add] at hTG
    rw [add_mul] at hErr
    linarith

theorem noncentral_lower_improved {n : ℕ} (hn : 18769 ≤ n) {x y : ℚ} (h : BadlyOrdered n x y)
    (hc₁ : 2*x.num-x.den ≠ -1) (hc₂ : 2*x.num-x.den ≠ -2) :
    proposedGap n ≤ betweenCount n x y := by
  by_cases hlarge : 4194304 ≤ n
  · exact noncentral_lower_large hlarge h hc₁ hc₂
  let R := Nat.sqrt n
  have hR : 137 ≤ R := (Nat.le_sqrt').2 hn
  have hRn : R^2 ≤ n := Nat.sqrt_le' n
  have hRMax : R ≤ 2048 := by
    by_contra! h'
    have hh : 2048 ≤ R := by omega
    have hs := Nat.pow_le_pow_left hh 2
    omega
  have hnR : n ≤ R^2+2*R := by
    have ht := Nat.sqrt_le_add n
    change n ≤ R*R+R+R at ht
    nlinarith
  let C : ℚ := if R ≤ 199 then 12/5 else 13/4
  have hC : 0 ≤ C := by dsimp [C]; split_ifs <;> norm_num
  have hCu : C ≤ 13/4 := by dsimp [C]; split_ifs <;> norm_num
  have hbound : ∀ E : ℕ, E ≤ 2*R+2 → (errorUnitsPrefix E : ℚ)/100 ≤ (E : ℚ)*C := by
    intro E hE
    by_cases h0 : E = 0
    · simp [h0,errorUnitsPrefix]
    have he := errorEnvelope (show 0 < E by omega) (show E ≤ 4098 by omega)
    by_cases hRsm : R ≤ 199
    · simpa [C,hRsm,mul_comm] using he.2 (by omega)
    · simpa [C,hRsm,mul_comm] using he.1
  have hBudget : (proposedGap n : ℚ) ≤ (2 : ℚ)/7*(n : ℚ)-((2*R+2 : ℕ) : ℚ)*C := by
    have hTarget := proposedGap_le n
    have hRn' : (R : ℚ)^2 ≤ n := by exact_mod_cast hRn
    dsimp [C]
    push_cast
    by_cases hRsm : R ≤ 199
    · rw [if_pos hRsm]
      have hp : (137 : ℚ) ≤ R := by exact_mod_cast hR
      have he := mul_nonneg (sub_nonneg.mpr hp) (show (0 : ℚ) ≤ (R : ℚ)+2 by linarith)
      nlinarith
    · rw [if_neg hRsm]
      have hp : (200 : ℚ) ≤ R := by exact_mod_cast (show 200 ≤ R by omega)
      have he := mul_nonneg (sub_nonneg.mpr hp) (show (0 : ℚ) ≤ (R : ℚ)+2 by linarith)
      nlinarith
  have hSmall : (proposedGap n : ℚ) ≤ (5 : ℚ)/18*(n : ℚ)-5*C := by
    have hn' : (18769 : ℚ) ≤ n := by exact_mod_cast hn
    linarith [proposedGap_le n]
  have hfin := noncentral_wedge_rounded_lower (by omega) (show 2 ≤ R by omega) hnR
    C (proposedGap n : ℚ) hC hbound hBudget hSmall h hc₁ hc₂
  exact_mod_cast hfin

theorem exact_improved_tail {n : ℕ} (hn : 18769 ≤ n) : a n = proposedGap n := by
  apply a_eq_of_minimum _ (exact_upper_bound (by omega))
  intro x y h
  by_cases hc : 2*x.num-x.den = -1 ∨ 2*x.num-x.den = -2
  · exact central_lower_bound (by omega) h hc
  · exact noncentral_lower_improved hn h (fun he => hc (Or.inl he)) (fun he => hc (Or.inr he))

set_option maxHeartbeats 1200000 in
private lemma noncentral_medium_wedge {n R : ℕ} (hn : 0 < n) (hR : 2 ≤ R)
    (hnR : n ≤ R^2+2*R) (hRMax : R ≤ 136) (C D target : ℚ) (hC : 0 ≤ C) (hD0 : 0 ≤ D)
    (hbound : ∀ E : ℕ, E ≤ R+41 → (errorUnitsPrefix E : ℚ)/100 ≤ (E : ℚ)*C)
    (hLong : ∀ E : ℕ, E ≤ 2*R+2 → (errorUnitsPrefix E : ℚ)/100 ≤ (E : ℚ)*D)
    (hBudget : target ≤ (2 : ℚ)/7*(n : ℚ)-((R+41 : ℕ) : ℚ)*C)
    (hBudgetLong : target ≤ (3 : ℚ)/10*(n : ℚ)-((2*R+2 : ℕ) : ℚ)*D)
    (hSmall : target ≤ (5 : ℚ)/18*(n : ℚ)-5*C)
    {x y : ℚ} (h : BadlyOrdered n x y)
    (hc₁ : 2*x.num-x.den ≠ -1) (hc₂ : 2*x.num-x.den ≠ -2) :
    target ≤ (betweenCount n x y : ℚ) := by
  have hy' := elementaryEnd_le h
  suffices target ≤ (betweenCount n x (elementaryEnd x) : ℚ) from
    this.trans (by exact_mod_cast betweenCount_mono_right (n := n) (x := x) hy')
  obtain ⟨hax,hbx,hy⟩ := bad_left_elem_facts h
  obtain ⟨z,hz,hδ⟩ := dirichlet_farey h.1.1 h.1.2.1 (by omega : 0 < R)
  obtain ⟨r,s,hBez⟩ := bezout_fraction z
  let d := z.num.toNat+z.den
  let A : ℤ := x.num*z.den-(x.den : ℤ)*z.num
  let B : ℤ := A+(d : ℤ)
  let T : ℚ := (n : ℚ)/(x.den : ℚ)
  let T' : ℚ := (n : ℚ)/((x.den : ℚ)-1)
  let U := scaledSlope n z x
  let V := scaledSlope n z (elementaryEnd x)
  have hP0 : 0 ≤ z.num := Rat.num_nonneg.mpr hz.1
  have hPQ : z.num ≤ z.den := by simpa [Rat.le_iff] using hz.2.1
  have hQ : 0 < z.den := z.pos
  have hdLo : z.den ≤ d := Nat.le_add_left _ _
  have hdHi : d ≤ 2*R := by have hh := hz.2.2; dsimp [d]; omega
  have hb : (1 : ℚ) < x.den := by exact_mod_cast (show 1 < x.den by omega)
  have hb₀ : (0 : ℚ) < x.den := by linarith
  have hb₁ : (0 : ℚ) < (x.den : ℚ)-1 := by linarith
  have hnQ : (0 : ℚ) < n := by exact_mod_cast hn
  have hbxn : (x.den : ℚ) ≤ n := by exact_mod_cast h.1.2.2
  have hT : 1 ≤ T := (le_div_iff₀ hb₀).mpr (by simpa using hbxn)
  have hT' : 1 ≤ T' := (le_div_iff₀ hb₁).mpr (by linarith)
  have hU : U = T*(A : ℚ) := by
    unfold U scaledSlope T A
    conv_lhs => rw [← x.num_div_den]
    push_cast
    field_simp
  have hV : V = T'*(B : ℚ) := by
    have hnump : ((z.num.toNat : ℕ) : ℚ) = (z.num : ℚ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hP0]
    unfold V scaledSlope elementaryEnd T' B A d
    push_cast
    rw [hnump]
    field_simp [hb₁.ne']
    ring
  have hR' : (0 : ℚ) < R := by exact_mod_cast (by omega : 0 < R)
  have habs : |U| ≤ (n : ℚ)/(R : ℚ) := by
    dsimp [U,scaledSlope]
    rw [abs_mul, abs_of_pos hnQ]
    calc
      _ ≤ (n : ℚ)*(1/(R : ℚ)) := mul_le_mul_of_nonneg_left hδ hnQ.le
      _ = _ := by ring
  have hUR : (n : ℚ)/(R : ℚ) ≤ (R : ℚ)+2 := by
    apply (div_le_iff₀ hR').mpr
    have hh : (n : ℚ) ≤ (R : ℚ)^2+2*(R : ℚ) := by exact_mod_cast hnR
    linarith
  have hFin : ∀ E : ℕ, E ≤ R+41 →
      (errorUnitsPrefix E : ℚ)/100 ≤ ((R+41 : ℕ) : ℚ)*C := by
    intro E hE
    exact (hbound E hE).trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast hE) hC)
  by_cases hA0 : A = 0
  · have hXZ : x = z := by
      apply (scaledSlope_strictMono hn z).injective
      change U = _
      rw [hU,hA0,Int.cast_zero,mul_zero,scaledSlope_self]
    have hp : 1 ≤ z.num.toNat := by rw [← hXZ]; omega
    have hbig : z.den+1 ≤ d := by dsimp [d]; omega
    have hBV : d ≤ V := by
      have he : B = (d : ℤ) := by dsimp [B]; omega
      rw [hV,he,Int.cast_natCast]
      exact le_mul_of_one_le_left (by positivity) hT'
    have hY : (0 : ℚ) < (z.den+1 : ℕ) := by positivity
    have hL : U ≤ 0 := by rw [hU,hA0]; simp
    have hw := wedge_rounded_lower hn h.1.1 hy hBez (r := r) (s := s)
      (ε := 1) (Or.inl rfl) (X := 0) (Y := ((z.den+1 : ℕ) : ℚ)) le_rfl hY
      (by simpa using hL) (by simpa using (show ((z.den+1 : ℕ) : ℚ) ≤ V from
        (show ((z.den+1 : ℕ) : ℚ) ≤ (d : ℚ) by exact_mod_cast hbig).trans hBV))
    rw [profile_zero, sub_zero, Nat.floor_natCast] at hw
    have hG := profile_int_lower (m := z.den+1) (by omega)
    have hG' : (2 : ℚ)/7*(z.den : ℚ) ≤ profile ((z.den+1 : ℕ) : ℚ) := by
      push_cast at hG ⊢
      linarith [show (0 : ℚ) ≤ z.den by positivity]
    have hE := hFin (z.den+1) (by have hh := hz.2.2; omega)
    linarith [profile_scale_strong (n := n) hQ hG']
  by_cases hAP : 0 < A
  · have hA1 : (1 : ℚ) ≤ (A : ℚ) := by exact_mod_cast (show 1 ≤ A by omega)
    have hU1 : 1 ≤ U := by
      rw [hU]
      simpa using mul_le_mul hT hA1 (by norm_num : (0 : ℚ) ≤ 1) (by linarith : 0 ≤ T)
    have hTle : T ≤ T' := (div_le_div_iff₀ hb₀ hb₁).mpr (by nlinarith)
    have hB : (B : ℚ) = (A : ℚ)+(d : ℚ) := by dsimp [B]; push_cast; rfl
    have hVbig : U+(d : ℚ) ≤ V := by
      have ha0 : (0 : ℚ) ≤ A := (by norm_num : (0 : ℚ) ≤ 1).trans hA1
      have hd0 : (0 : ℚ) ≤ d := by positivity
      have hmul := mul_le_mul_of_nonneg_right hTle (add_nonneg ha0 hd0)
      have hmul' := le_mul_of_one_le_left hd0 hT
      rw [hU,hV,hB]
      linarith [mul_add T (A : ℚ) (d : ℚ)]
    have hdp : (0 : ℚ) < z.den := by exact_mod_cast hQ
    have hQd : (z.den : ℚ) ≤ d := by exact_mod_cast hdLo
    have hRight : U+(z.den : ℚ) ≤ V := by linarith
    have hw := wedge_rounded_lower hn h.1.1 hy hBez (ε := 1) (Or.inl rfl)
      (X := U) (Y := U+(z.den : ℚ)) (by linarith) (by linarith)
      (by simp [U]) (by simpa using hRight)
    have hTop : U+(z.den : ℚ) ≤ ((2*R+2 : ℕ) : ℚ) := by
      have h₁ := (le_abs_self U).trans (habs.trans hUR)
      have h₂ : (z.den : ℚ) ≤ (R : ℚ) := by exact_mod_cast hz.2.2
      push_cast
      linarith
    by_cases hUSmall : U ≤ 41
    · have hWE : U+(z.den : ℚ) ≤ ((R+41 : ℕ) : ℚ) := by
        have he : (z.den : ℚ) ≤ R := by exact_mod_cast hz.2.2
        push_cast
        linarith
      have hE' : ⌊U+(z.den : ℚ)⌋₊ ≤ R+41 := by
        exact (Nat.floor_mono hWE).trans_eq (Nat.floor_natCast (R+41))
      have hE := hFin _ hE'
      have hG := profile_shift_strong hU1 z.den
      linarith [profile_scale_strong (n := n) hQ hG]
    · have hE' : ⌊U+(z.den : ℚ)⌋₊ ≤ 2*R+2 := by
        exact (Nat.floor_mono hTop).trans_eq (Nat.floor_natCast (2*R+2))
      have hCast : (⌊U+(z.den : ℚ)⌋₊ : ℚ) ≤ ((2*R+2 : ℕ) : ℚ) := by exact_mod_cast hE'
      have hE := (hLong _ hE').trans (mul_le_mul_of_nonneg_right hCast hD0)
      have hG := profile_shift_thirtyPercent (x := U) (by linarith) z.den (by
        have hRR : (R : ℚ) ≤ 136 := by exact_mod_cast hRMax
        push_cast at hTop
        linarith)
      have hl : (3 : ℚ)/10*(n : ℚ) ≤ ((n : ℚ)/(z.den : ℚ))*(profile (U+(z.den : ℚ))-profile U) := by
        calc
          _ = ((n : ℚ)/(z.den : ℚ))*((3 : ℚ)/10*(z.den : ℚ)) := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left hG (by positivity)
      linarith
  have hAN : A < 0 := by omega
  have hp1 : 1 ≤ z.num.toNat := by
    by_contra! hh
    have hz0 : z.num = 0 := by omega
    have hAP : 0 < A := by
      dsimp [A]
      rw [hz0, mul_zero, sub_zero]
      exact mul_pos hax (by exact_mod_cast hQ)
    omega
  have hB : (B : ℚ) = (A : ℚ)+(d : ℚ) := by dsimp [B]; push_cast; rfl
  by_cases hBN : B ≤ 0
  · let w := d-1
    have hwq : z.den ≤ w := by dsimp [w,d]; omega
    have hWd : (w : ℚ) = (d : ℚ)-1 := by exact_mod_cast (show ((w : ℤ)) = (d : ℤ)-1 by
      dsimp [w]; omega)
    have haQ : (A : ℚ) ≤ -(d : ℚ) := by
      have hB' : (B : ℚ) ≤ 0 := by exact_mod_cast hBN
      linarith
    have hAU : U ≤ -(d : ℚ) := by
      rw [hU]
      have hnon := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ T-1) (haQ.trans (neg_nonpos.mpr (by positivity)))
      nlinarith
    have hAV : V-U = T*((d : ℚ) + (B : ℚ)/((x.den : ℚ)-1)) := by
      rw [hU,hV,hB]
      dsimp [T,T']
      field_simp [hb₁.ne',hb₀.ne']
      ring
    have hAL : -(x.den : ℚ) ≤ A := by
      have hR₁ : (1 : ℚ)/(R : ℚ) ≤ 1 := by
        apply (div_le_iff₀ hR').mpr
        have hr' : (2 : ℚ) ≤ R := by exact_mod_cast hR
        linarith
      have hUn : -(n : ℚ) ≤ U := by
        have h₁ : (n : ℚ)/(R : ℚ) ≤ n := by
          calc
            _ = (n : ℚ)*(1/(R : ℚ)) := by ring
            _ ≤ (n : ℚ)*1 := mul_le_mul_of_nonneg_left hR₁ hnQ.le
            _ = _ := by ring
        linarith [neg_le_abs U, habs]
      rw [hU] at hUn
      have hTpos : 0 < T := by linarith
      have hnEq : T * (x.den : ℚ) = n := by dsimp [T]; field_simp
      rw [← hnEq, ← mul_neg] at hUn
      exact le_of_mul_le_mul_left hUn hTpos
    have hBdiv : (-1 : ℚ) < (B : ℚ)/((x.den : ℚ)-1) := by
      apply (lt_div_iff₀ hb₁).mpr
      have hd2 : (2 : ℚ) ≤ d := by exact_mod_cast (show 2 ≤ d by dsimp [d]; omega)
      linarith
    have hWV : U+(w : ℚ) ≤ V := by
      have hk₁ : (w : ℚ) ≤ (d : ℚ)+(B : ℚ)/((x.den : ℚ)-1) := by linarith
      have hk₂ := le_mul_of_one_le_left
        (show (0 : ℚ) ≤ (d : ℚ)+(B : ℚ)/((x.den : ℚ)-1) from (by positivity : (0 : ℚ) ≤ w).trans hk₁)
        hT
      linarith
    have hX : (1 : ℚ) ≤ -U-(w : ℚ) := by linarith
    have hWpos : (0 : ℚ) < w := by exact_mod_cast hQ.trans_le hwq
    have hw := wedge_rounded_lower hn h.1.1 hy hBez (ε := -1) (Or.inr rfl)
      (X := -U-(w : ℚ)) (Y := -U) (by linarith) (by linarith)
      (by norm_num; exact le_rfl) (by
        norm_num
        linarith)
    have hTop : -U ≤ ((R+41 : ℕ) : ℚ) := by
      have ht := (neg_le_abs U).trans (habs.trans hUR)
      push_cast
      linarith [show (0 : ℚ) ≤ R by positivity]
    have hE' : ⌊-U⌋₊ ≤ R+41 := by
      exact (Nat.floor_mono hTop).trans_eq (Nat.floor_natCast (R+41))
    have hE := hFin _ hE'
    have hG := profile_shift_strong hX w
    rw [show -U-(w : ℚ)+(w : ℚ) = -U by ring] at hG
    have hQd : (z.den : ℚ) ≤ w := by exact_mod_cast hwq
    have hG' : (2 : ℚ)/7*(z.den : ℚ) ≤ profile (-U)-profile (-U-(w : ℚ)) := by linarith
    linarith [profile_scale_strong (n := n) hQ hG']
  have hBP : 0 < B := by omega
  let L := (-A).toNat
  let P := B.toNat
  have hL : 0 < L := by dsimp [L]; omega
  have hP : 0 < P := by dsimp [P]; omega
  have hLQ : (L : ℚ) = -(A : ℚ) := by exact_mod_cast (show (L : ℤ) = -A by dsimp [L]; omega)
  have hPQ' : (P : ℚ) = (B : ℚ) := by exact_mod_cast (show (P : ℤ) = B by dsimp [P]; omega)
  have hD : L+P = d := by dsimp [L,P,B]; omega
  have hPq : z.num < z.den := by
    by_contra! h''
    have hEq : z.num = z.den := le_antisymm hPQ h''
    have hzEq : z = 1 := by
      conv_lhs => rw [← z.num_div_den]
      rw [hEq, Int.cast_natCast, div_self (by exact_mod_cast hQ.ne')]
    have hh : A = x.num-(x.den : ℤ) := by dsimp [A]; simp [hzEq]
    have hd2 : d = 2 := by dsimp [d]; simp [hzEq]
    dsimp [B] at hBP
    omega
  have hq3 : 3 ≤ z.den := by
    by_contra! h''
    have hq2 : z.den = 2 := by omega
    have hz1 : z.num = 1 := by omega
    have hd3 : d = 3 := by dsimp [d]; omega
    have hA12 : A = -1 ∨ A = -2 := by dsimp [B] at hBP; omega
    have hh : A = 2*x.num-(x.den : ℤ) := by dsimp [A]; rw [hq2,hz1]; push_cast; ring
    omega
  have hLU : U ≤ -(L : ℚ) := by
    have hAq : (A : ℚ) < 0 := by exact_mod_cast hAN
    rw [hU,hLQ,neg_neg]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ T-1 by linarith) hAq.le]
  have hVP : (P : ℚ) ≤ V := by
    rw [hV,hPQ']
    exact le_mul_of_one_le_left (by exact_mod_cast hBP.le) hT'
  have hXZ : x < z := by
    apply (scaledSlope_strictMono hn z).lt_iff_lt.mp
    rw [scaledSlope_self]
    exact hLU.trans_lt (by exact_mod_cast (show -(L : ℤ) < 0 by omega))
  have hZY : z < elementaryEnd x := by
    apply (scaledSlope_strictMono hn z).lt_iff_lt.mp
    rw [scaledSlope_self]
    exact (show (0 : ℚ) < P by exact_mod_cast hP).trans_le hVP
  let L' := min L z.den
  let P' := z.den+1-L'
  have hL' : 0 < L' := lt_min hL hQ
  have hL'L : L' ≤ L := min_le_left ..
  have hL'Q : L' ≤ z.den := min_le_right ..
  have hP' : 0 < P' := by dsimp [P']; omega
  have hP'P : P' ≤ P := by
    dsimp [P',L']
    dsimp [d] at hD
    by_cases hh : L ≤ z.den
    · rw [min_eq_left hh]; omega
    · rw [min_eq_right (by omega)]; omega
  have hSum : L'+P' = z.den+1 := by dsimp [P']; omega
  have hLeft := wedge_rounded_lower hn h.1.1 hz.2.1 hBez (ε := -1) (Or.inr rfl)
    (X := 0) (Y := (L' : ℚ)) le_rfl (by exact_mod_cast hL')
    (by norm_num; exact (show -((L' : ℕ) : ℚ) ≥ U by
      have h : (L' : ℚ) ≤ L := by exact_mod_cast hL'L
      linarith)) (by norm_num [scaledSlope_self])
  have hRight := wedge_rounded_lower hn hz.1 hy hBez (ε := 1) (Or.inl rfl)
    (X := 0) (Y := (P' : ℚ)) le_rfl (by exact_mod_cast hP')
    (by norm_num [scaledSlope_self]) (by
      have h : (P' : ℚ) ≤ P := by exact_mod_cast hP'P
      norm_num
      linarith)
  rw [profile_zero,sub_zero,Nat.floor_natCast] at hLeft hRight
  have hSplit : (betweenCount n x z : ℚ)+(betweenCount n z (elementaryEnd x) : ℚ) ≤
      (betweenCount n x (elementaryEnd x) : ℚ) := by
    exact_mod_cast betweenCount_split (n := n) hXZ.le hZY.le
  have hLerr := hbound L' (by have hh := hz.2.2; omega)
  have hPerr := hbound P' (by have hh := hz.2.2; omega)
  by_cases hSmallQ : z.den = 3
  · have hM : (L' : ℚ)+(P' : ℚ) ≤ 5 := by exact_mod_cast (show L'+P' ≤ 5 by omega)
    have hErr := mul_le_mul_of_nonneg_right hM hC
    have hCG := profile_cross_lower hq3 hL' hP' hSum.ge
    have hTG := profile_scale (n := n) hQ hCG
    rw [mul_add] at hTG
    rw [add_mul] at hErr
    linarith
  · have hM : (L' : ℚ)+(P' : ℚ) ≤ ((R+41 : ℕ) : ℚ) := by
      have hh := hz.2.2
      exact_mod_cast (show L'+P' ≤ R+41 by omega)
    have hErr := mul_le_mul_of_nonneg_right hM hC
    have hCG := profile_cross_strong (show 4 ≤ z.den by omega) hL' hP' hSum.ge
    have hTG := profile_scale_strong (n := n) hQ hCG
    rw [mul_add] at hTG
    rw [add_mul] at hErr
    linarith

set_option maxHeartbeats 1000000 in
theorem noncentral_lower_8100 {n : ℕ} (hn : 8100 ≤ n) {x y : ℚ} (h : BadlyOrdered n x y)
    (hc₁ : 2*x.num-x.den ≠ -1) (hc₂ : 2*x.num-x.den ≠ -2) :
    proposedGap n ≤ betweenCount n x y := by
  by_cases hlarge : 18769 ≤ n
  · exact noncentral_lower_improved hlarge h hc₁ hc₂
  let R := Nat.sqrt n
  have hR : 90 ≤ R := (Nat.le_sqrt').2 hn
  have hRn : R^2 ≤ n := Nat.sqrt_le' n
  have hRMax : R ≤ 136 := by
    by_contra! h'
    have hh : 137 ≤ R := by omega
    have hs := Nat.pow_le_pow_left hh 2
    omega
  have hnR : n ≤ R^2+2*R := by
    have ht := Nat.sqrt_le_add n
    change n ≤ R*R+R+R at ht
    nlinarith
  let C : ℚ := if R ≤ 109 then 21/10 else 12/5
  let D : ℚ := if R ≤ 99 then 11/5 else 12/5
  have hC : 0 ≤ C := by dsimp [C]; split_ifs <;> norm_num
  have hD : 0 ≤ D := by dsimp [D]; split_ifs <;> norm_num
  have hCU : C ≤ 12/5 := by dsimp [C]; split_ifs <;> norm_num
  have hbound : ∀ E : ℕ, E ≤ R+41 → (errorUnitsPrefix E : ℚ)/100 ≤ (E : ℚ)*C := by
    intro E hE
    by_cases h0 : E = 0
    · simp [h0,errorUnitsPrefix]
    by_cases hRsm : R ≤ 109
    · simpa [C,hRsm,mul_comm] using errorEnvelope_small (by omega : 0 < E) (by omega)
    · have h := (errorEnvelope (show 0 < E by omega) (show E ≤ 4098 by omega)).2 (show E ≤ 400 by omega)
      dsimp [C]
      rw [if_neg hRsm]
      simpa only [mul_comm] using h
  have hLong : ∀ E : ℕ, E ≤ 2*R+2 → (errorUnitsPrefix E : ℚ)/100 ≤ (E : ℚ)*D := by
    intro E hE
    by_cases h0 : E = 0
    · simp [h0,errorUnitsPrefix]
    by_cases hRsm : R ≤ 99
    · simpa [D,hRsm,mul_comm] using errorEnvelope_medium (by omega : 0 < E) (by omega)
    · have h := (errorEnvelope (show 0 < E by omega) (show E ≤ 4098 by omega)).2 (show E ≤ 400 by omega)
      dsimp [D]
      rw [if_neg hRsm]
      simpa only [mul_comm] using h
  have hBudget : (proposedGap n : ℚ) ≤ (2 : ℚ)/7*(n : ℚ)-((R+41 : ℕ) : ℚ)*C := by
    have hTarget := proposedGap_le n
    have hRn' : (R : ℚ)^2 ≤ n := by exact_mod_cast hRn
    dsimp [C]
    push_cast
    by_cases hRsm : R ≤ 109
    · rw [if_pos hRsm]
      have hp : (90 : ℚ) ≤ R := by exact_mod_cast hR
      have he := mul_nonneg (sub_nonneg.mpr hp) (show (0 : ℚ) ≤ (R : ℚ)+2 by linarith)
      nlinarith
    · rw [if_neg hRsm]
      have hp : (110 : ℚ) ≤ R := by exact_mod_cast (show 110 ≤ R by omega)
      have he := mul_nonneg (sub_nonneg.mpr hp) (show (0 : ℚ) ≤ (R : ℚ)+2 by linarith)
      nlinarith
  have hBudgetLong : (proposedGap n : ℚ) ≤ (3 : ℚ)/10*(n : ℚ)-((2*R+2 : ℕ) : ℚ)*D := by
    have hTarget := proposedGap_le n
    have hRn' : (R : ℚ)^2 ≤ n := by exact_mod_cast hRn
    dsimp [D]
    push_cast
    by_cases hRsm : R ≤ 99
    · rw [if_pos hRsm]
      have hp : (90 : ℚ) ≤ R := by exact_mod_cast hR
      have he := mul_nonneg (sub_nonneg.mpr hp) (show (0 : ℚ) ≤ (R : ℚ)+2 by linarith)
      nlinarith
    · rw [if_neg hRsm]
      have hp : (100 : ℚ) ≤ R := by exact_mod_cast (show 100 ≤ R by omega)
      have he := mul_nonneg (sub_nonneg.mpr hp) (show (0 : ℚ) ≤ (R : ℚ)+2 by linarith)
      nlinarith
  have hSmall : (proposedGap n : ℚ) ≤ (5 : ℚ)/18*(n : ℚ)-5*C := by
    have hn' : (8100 : ℚ) ≤ n := by exact_mod_cast hn
    linarith [proposedGap_le n]
  have hfin := noncentral_medium_wedge (by omega) (show 2 ≤ R by omega) hnR hRMax
    C D (proposedGap n : ℚ) hC hD hbound hLong hBudget hBudgetLong hSmall h hc₁ hc₂
  exact_mod_cast hfin

theorem exact_from_8100 {n : ℕ} (hn : 8100 ≤ n) : a n = proposedGap n := by
  apply a_eq_of_minimum _ (exact_upper_bound (by omega))
  intro x y h
  by_cases hc : 2*x.num-x.den = -1 ∨ 2*x.num-x.den = -2
  · exact central_lower_bound (by omega) h hc
  · exact noncentral_lower_8100 hn h (fun he => hc (Or.inl he)) (fun he => hc (Or.inr he))

private def packedErrorPrefix : ℕ :=
  22354950113645362186026189962757176264890246309491123848842165487777885383323832589631490555784485870550121011800823770395480207184033856638049699341494056696450068461837125586097722267834412133123933286729228995861383840455055332794740823266412796434571557773722350015071741763488424227037647798904446506996836258949868210213474111483897553180441261637770320708265379590754977973942194024601392598258501006066027881364599279793447807300695811535967127075696633262724846049190412988672148513366291429475061120240760656913063886978997714313508758070752515841601289236161798797098959808100063279844762967282732082113239621066327282562064456440984477649442349717743513099629899152341990225370651056938154037157063091844115424582701754995468166592687311522346097689652361358221026884484112241030410885700412928256296101941389090232151261935409395758724202112645326389128339800037858868805796021098250218570443372009463184156613210616536571129636865572297240145269676580641439582477591981471753451585060893177909373553311717114590677173136670059122076539179961196254568930001021511604951289291190463919616240227269241711602435998915523113027020310675102330729533127647577684770694531959818551614536152523039368872459294284447358566378870063556531650569437490206975028725844051641959650332415509678674239089606823447751870986719184337419440397534858155988656408898978977012144495604473902392561632619159842342161600244293335104599339136032012849460941182645478223611076852043110107030091576534059840669307407743306978428419716769477780734901642332451307852711188081930309205149013955959023200473159086899380819147141858486252294551633920

private def smallErrorPrefixLookup (h : ℕ) : ℕ :=
  (packedErrorPrefix >>> (20*h)) % 1048576

private def checkPrefixLookup : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | fuel+1, h, last =>
    let tot := last+certifiedError h
    decide (smallErrorPrefixLookup h = tot) && checkPrefixLookup fuel (h+1) tot

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 16000 in
private lemma check_prefix_lookup : checkPrefixLookup 270 1 0 = true := by decide +kernel

private lemma checkPrefixLookup_sound {fuel m k : ℕ} (hm : 1 ≤ m)
    (hc : checkPrefixLookup fuel m (errorUnitsPrefix (m-1)) = true)
    (hk : m ≤ k) (hK : k < m+fuel) :
    smallErrorPrefixLookup k = errorUnitsPrefix k := by
  induction fuel generalizing m with
  | zero => omega
  | succ F ih =>
    have hstep : errorUnitsPrefix (m-1)+certifiedError m = errorUnitsPrefix m := by
      convert (errorUnitsPrefix_succ (m-1)).symm using 1 <;> congr <;> omega
    rw [checkPrefixLookup,hstep,Bool.and_eq_true,decide_eq_true_eq] at hc
    by_cases he : m = k
    · simpa [he] using hc.1
    · exact ih (m := m+1) (by omega) (by simpa using hc.2) (by omega) (by omega)

private lemma smallErrorPrefixLookup_correct {h : ℕ} (hl : 0 < h) (hu : h ≤ 270) :
    smallErrorPrefixLookup h = errorUnitsPrefix h := by
  have hzero : errorUnitsPrefix (1-1) = 0 := by simp [errorUnitsPrefix]
  exact checkPrefixLookup_sound (m := 1) (by decide)
    (by rw [hzero]; exact check_prefix_lookup) hl (by omega)

private def positiveBlockCap (R p q : ℕ) : ℕ :=
  let top := R^2+2*R
  if p = 0 then top/R else min (top/R) ((top*p*(R-q))/(R*(q-1)))

private def sideBudget (R q w h num den : ℕ) : Prop :=
  den*q*(25*(R^2+13)+smallErrorPrefixLookup h) ≤ 100*num*w*R^2

private instance sideBudget_decidable (R q w h num den : ℕ) :
    Decidable (sideBudget R q w h num den) := by
  unfold sideBudget
  infer_instance

private def positiveBlockCheck (R p q : ℕ) : Bool :=
  let cap := positiveBlockCap R p q
  let w := p+q
  (if cap = 0 then true else decide (sideBudget R q w (min 41 cap+w) 2 7)) &&
  (if cap < 41 then true else decide (sideBudget R q w (cap+w) 3 10))

private def negativeBlockCheck (R p q : ℕ) : Bool :=
  let cap := (R^2+2*R)/R
  let w := p+q-1
  (if cap ≤ w then true else decide (sideBudget R q w (min (41+w) cap) 2 7)) &&
  (if cap < 41+w then true else decide (sideBudget R q w cap 3 10))

private def blockCheck (R : ℕ) : Bool :=
  positiveBlockCheck R 0 1 && negativeBlockCheck R 1 1 &&
  ((List.range R).all fun j =>
    let q := j+1
    (List.range q).all fun p =>
      if p = 0 then true else positiveBlockCheck R p q && negativeBlockCheck R p q)

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 32000 in
private lemma blockCheck_range {R : ℕ} (hlo : 59 ≤ R) (hhi : R ≤ 89) : blockCheck R = true := by
  interval_cases R <;> decide +kernel

private lemma blockChecks {R p q : ℕ} (hlo : 59 ≤ R) (hhi : R ≤ 89)
    (hq₀ : 1 ≤ q) (hqR : q ≤ R) (hp₀ : 0 < p) (hpq : p < q) :
    positiveBlockCheck R p q = true ∧ negativeBlockCheck R p q = true := by
  have hb := blockCheck_range hlo hhi
  unfold blockCheck at hb
  rw [Bool.and_eq_true] at hb
  have hb := List.all_eq_true.mp hb.2 (q-1) (List.mem_range.mpr (by omega))
  have hq : q-1+1 = q := by omega
  rw [hq] at hb
  have hb := List.all_eq_true.mp hb p (List.mem_range.mpr hpq)
  rw [if_neg hp₀.ne',Bool.and_eq_true] at hb
  exact hb

private lemma proposedGap_le_precise (n : ℕ) :
    (proposedGap n : ℚ) ≤ ((n : ℚ)+13)/4 := by
  have h := Nat.div_add_mod n 4
  have hh : (4 : ℚ)*((n/4 : ℕ) : ℚ)+((n%4 : ℕ) : ℚ) = n := by exact_mod_cast h
  have hm := Nat.mod_lt n (by decide : 0 < 4)
  unfold proposedGap
  split_ifs with h0 h3 <;> push_cast
  · rw [h0] at hh
    push_cast at hh
    linarith
  · rw [h3] at hh
    push_cast at hh
    linarith
  · have h' : (0 : ℚ) ≤ ((n%4 : ℕ) : ℚ) := by positivity
    linarith

private lemma sideBudget_sound {n R q w h num den : ℕ} (hn : R^2 ≤ n)
    (hq : 0 < q) (hd : 0 < den) (hw : q ≤ w) (hc : den ≤ 4*num)
    (hH : h ≤ 270) (hh : 0 < h) (hb : sideBudget R q w h num den) :
    (proposedGap n : ℚ) ≤
      ((num : ℚ)/(den : ℚ))*((n : ℚ)/(q : ℚ))*(w : ℚ)-(errorUnitsPrefix h : ℚ)/100 := by
  rw [sideBudget,smallErrorPrefixLookup_correct hh hH] at hb
  let coef : ℚ := ((num : ℚ)/(den : ℚ))*((w : ℚ)/(q : ℚ))
  have hd' : (0 : ℚ) < den := by exact_mod_cast hd
  have hq' : (0 : ℚ) < q := by exact_mod_cast hq
  have h0 : ((R : ℚ)^2 + 13)/4 + (errorUnitsPrefix h : ℚ)/100 ≤ coef*(R : ℚ)^2 := by
    dsimp [coef]
    have hq : (den : ℚ)*(q : ℚ)*(25*((R : ℚ)^2+13)+(errorUnitsPrefix h : ℚ)) ≤
        100*(num : ℚ)*(w : ℚ)*(R : ℚ)^2 := by exact_mod_cast hb
    apply (mul_le_mul_iff_right₀ (show (0 : ℚ) < 100*(den : ℚ)*(q : ℚ) by positivity)).mp
    calc
      _ = (den : ℚ)*(q : ℚ)*(25*((R : ℚ)^2+13)+(errorUnitsPrefix h : ℚ)) := by ring
      _ ≤ 100*(num : ℚ)*(w : ℚ)*(R : ℚ)^2 := hq
      _ = _ := by field_simp
  have hcoef : (1 : ℚ)/4 ≤ coef := by
    dsimp [coef]
    have hn' : (den : ℚ) ≤ 4*(num : ℚ) := by exact_mod_cast hc
    have hw' : (1 : ℚ) ≤ (w : ℚ)/(q : ℚ) := (le_div_iff₀ hq').mpr (by exact_mod_cast (by simpa using hw : 1*q ≤ w))
    have hnum : (1 : ℚ)/4 ≤ (num : ℚ)/(den : ℚ) := (le_div_iff₀ hd').mpr (by linarith)
    simpa only [mul_one] using mul_le_mul hnum hw' (by norm_num : (0 : ℚ) ≤ 1)
      (show (0 : ℚ) ≤ (num : ℚ)/(den : ℚ) by positivity)
  have hn' : (R : ℚ)^2 ≤ n := by exact_mod_cast hn
  have hm := mul_nonneg (sub_nonneg.mpr hcoef) (sub_nonneg.mpr hn')
  have ht := proposedGap_le_precise n
  have ht' : (proposedGap n : ℚ) ≤ coef*(n : ℚ)-(errorUnitsPrefix h : ℚ)/100 := by nlinarith
  convert ht' using 1
  dsimp [coef]
  ring

private lemma errorPrefix_monotone {n m : ℕ} (hn : n ≤ m) :
    errorUnitsPrefix n ≤ errorUnitsPrefix m := by
  unfold errorUnitsPrefix
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc le_rfl hn) (fun _ _ _ => Nat.zero_le _)

private lemma floor_le_natDiv_bound {x : ℚ} (hx : 0 ≤ x) {a b : ℕ} (hb : 0 < b)
    (h : x ≤ (a : ℚ)/(b : ℚ)) : ⌊x⌋₊ ≤ a/b := by
  rw [Nat.le_div_iff_mul_le hb]
  have hb' : (0 : ℚ) < b := by exact_mod_cast hb
  have hFloor := (Nat.floor_le hx).trans h
  exact_mod_cast (le_div_iff₀ hb').mp hFloor

private lemma rootBlockRawCap {R : ℕ} (hR : 0 < R) :
    (R^2+2*R)/R = R+2 := by
  rw [show R^2+2*R = (R+2)*R by ring, Nat.mul_div_cancel _ hR]

private lemma positiveBlockCap_le_raw {R p q : ℕ} (hR : 0 < R) :
    positiveBlockCap R p q ≤ R+2 := by
  unfold positiveBlockCap
  simp only [rootBlockRawCap hR]
  split_ifs
  · exact le_rfl
  · exact min_le_left ..

private lemma normalized_pos_floor_cap {n R : ℕ} (hn : 0 < n) (hR : 0 < R)
    (hnR : n ≤ R^2+2*R) {x z : ℚ} (hx : x ≤ 1) (hz : IsFarey R z)
    (he : |(z.den : ℚ)*x-z.num| ≤ 1/(R : ℚ))
    (hmin : ∀ w : ℚ, IsFarey R w → |(w.den : ℚ)*x-w.num| ≤ 1/(R : ℚ) → z.den ≤ w.den)
    (hU : 0 < scaledSlope n z x) :
    ⌊scaledSlope n z x⌋₊ ≤ positiveBlockCap R z.num.toNat z.den := by
  let U := scaledSlope n z x
  let t := R^2+2*R
  let δ := (z.den : ℚ)*x-z.num
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  have hR' : (0 : ℚ) < R := by exact_mod_cast hR
  have ht : (n : ℚ) ≤ t := by exact_mod_cast hnR
  have hδ : 0 < δ := by
    by_contra! h'
    exact (mul_nonpos_of_nonneg_of_nonpos hn'.le h').not_gt hU
  have heR : U ≤ (t : ℚ)/(R : ℚ) := by
    change (n : ℚ)*δ ≤ _
    rw [div_eq_mul_inv, ← one_div]
    exact mul_le_mul ht (abs_le.mp he).2 hδ.le (by positivity)
  have hRaw := floor_le_natDiv_bound hU.le hR heR
  have hp := Rat.num_nonneg.mpr hz.1
  have hqQ : z.num ≤ z.den := by simpa [Rat.le_iff] using hz.2.1
  have hq : z.num < z.den := by
    by_contra! h'
    have heq : z.num = z.den := hqQ.antisymm h'
    have hh : (z.num : ℚ) = z.den := by exact_mod_cast heq
    have hprod : (z.den : ℚ)*x ≤ (z.den : ℚ)*1 :=
      mul_le_mul_of_nonneg_left hx (by positivity)
    dsimp [δ] at hδ
    linarith
  by_cases hp₀ : z.num.toNat = 0
  · simpa [positiveBlockCap, hp₀] using hRaw
  have hpPos : 0 < z.num := by omega
  obtain ⟨u,v,hv,hvq,hd,hP,_⟩ := least_dirichlet_parent_bounds hR hz hpPos hq he hmin
  have hP := hP hδ
  let p := z.num.toNat
  let q := z.den
  have hv' : (0 : ℚ) < v := by exact_mod_cast hv
  have hp' : (0 : ℚ) < p := by exact_mod_cast (show 0 < p by dsimp[p]; omega)
  have hpEq : (p : ℚ) = (z.num : ℚ) := by dsimp [p]; rw [← Int.cast_natCast, Int.toNat_of_nonneg hp]
  have hdq : (1 : ℚ) < q := by exact_mod_cast (show 1 < q by dsimp[q]; omega)
  have hqd : q ≤ R := hz.2.2
  have hUpos : 1 ≤ u := by
    have ht := mul_pos hpPos hv
    by_contra! h'
    have he := mul_nonpos_of_nonneg_of_nonpos (show (0 : ℤ) ≤ z.den by positivity)
      (show u ≤ 0 by omega)
    linarith
  have hcap : (q : ℚ)-1 ≤ (p : ℚ)*(v : ℚ) := by
    rw [hpEq]
    have hμ := mul_le_mul_of_nonneg_left hUpos (show (0 : ℤ) ≤ z.den by positivity)
    have hi : (q : ℤ)-1 ≤ z.num*v := by dsimp [q]; linarith
    exact_mod_cast hi
  have hP₁ := (lt_div_iff₀ (mul_pos hR' hv')).mp hP
  have hP₂ := mul_lt_mul_of_pos_left hP₁ hp'
  have hP₃ := mul_le_mul_of_nonneg_left hcap (mul_nonneg hδ.le hR'.le)
  have hDiv : δ ≤ ((p : ℚ)*((R : ℚ)-(q : ℚ)))/((R : ℚ)*((q : ℚ)-1)) := by
    refine (le_div_iff₀ (mul_pos hR' (by linarith))).mpr ?_
    have h₁ : δ*((R : ℚ)*((q : ℚ)-1)) ≤
        (p : ℚ)*(δ*((R : ℚ)*(v : ℚ))) := by
      calc
        _ = δ*(R : ℚ)*((q : ℚ)-1) := by ring
        _ ≤ δ*(R : ℚ)*((p : ℚ)*(v : ℚ)) := hP₃
        _ = _ := by ring
    linarith only [h₁, hP₂]
  have hNumEq : ((t*p*(R-q) : ℕ) : ℚ) = (t : ℚ)*(p : ℚ)*((R : ℚ)-(q : ℚ)) := by
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hqd]
  have hDenEq : ((R*(q-1) : ℕ) : ℚ) = (R : ℚ)*((q : ℚ)-1) := by
    rw [Nat.cast_mul,Nat.cast_sub (show 1 ≤ q by exact z.pos),Nat.cast_one]
  have hRat : U ≤ ((t*p*(R-q) : ℕ) : ℚ)/((R*(q-1) : ℕ) : ℚ) := by
    rw [hNumEq,hDenEq, mul_assoc, mul_div_assoc (t : ℚ)]
    change (n : ℚ)*δ ≤ _
    have hnn : (0 : ℚ) ≤ δ := hδ.le
    have hnon : 0 ≤ ((p : ℚ)*((R : ℚ)-(q : ℚ)))/((R : ℚ)*((q : ℚ)-1)) := hnn.trans hDiv
    exact mul_le_mul ht hDiv hnn (by positivity)
  have hDenNat : 0 < R*(q-1) := Nat.mul_pos hR (by dsimp [q]; omega)
  have hTight := floor_le_natDiv_bound hU.le hDenNat hRat
  exact (show ⌊U⌋₊ ≤ positiveBlockCap R p q by
    unfold positiveBlockCap
    rw [if_neg hp₀]
    exact le_min hRaw hTight)

private lemma side_profile_budget {n R q w J₁ J₂ : ℕ} {X : ℚ} (hn : R^2 ≤ n)
    (hq : 0 < q) (hw : q ≤ w) (hX : 1 ≤ X) (hTop : X+(w : ℚ) ≤ 400)
    (hJ₁ : 0 < J₁) (hJ₂ : 0 < J₂) (hJu₁ : J₁ ≤ 270) (hJu₂ : J₂ ≤ 270)
    (hShort : X ≤ 41 → sideBudget R q w J₁ 2 7 ∧ ⌊X+(w : ℚ)⌋₊ ≤ J₁)
    (hLong : 41 < X → sideBudget R q w J₂ 3 10 ∧ ⌊X+(w : ℚ)⌋₊ ≤ J₂) :
    (proposedGap n : ℚ) ≤
      ((n : ℚ)/(q : ℚ))*(profile (X+(w : ℚ))-profile X) -
        (errorUnitsPrefix ⌊X+(w : ℚ)⌋₊ : ℚ)/100 := by
  have hm : (0 : ℚ) ≤ (n : ℚ)/(q : ℚ) := by positivity
  by_cases hsm : X ≤ 41
  · obtain ⟨hb,hJ⟩ := hShort hsm
    have h₁ := sideBudget_sound hn hq (by decide : 0 < 7) hw
      (by decide : 7 ≤ 4*2) hJu₁ hJ₁ hb
    have hG := mul_le_mul_of_nonneg_left (profile_shift_strong hX w) hm
    have hE : (errorUnitsPrefix ⌊X+(w : ℚ)⌋₊ : ℚ) ≤ (errorUnitsPrefix J₁ : ℚ) := by
      exact_mod_cast errorPrefix_monotone hJ
    linarith
  · obtain ⟨hb,hJ⟩ := hLong (not_le.mp hsm)
    have h₂ := sideBudget_sound hn hq (by decide : 0 < 10) hw
      (by decide : 10 ≤ 4*3) hJu₂ hJ₂ hb
    have hG := mul_le_mul_of_nonneg_left (profile_shift_thirtyPercent (not_le.mp hsm).le w hTop) hm
    have hE : (errorUnitsPrefix ⌊X+(w : ℚ)⌋₊ : ℚ) ≤ (errorUnitsPrefix J₂ : ℚ) := by
      exact_mod_cast errorPrefix_monotone hJ
    linarith

private lemma positive_block_profile {n R p q : ℕ} (hn : R^2 ≤ n) (hR : 59 ≤ R) (hRH : R ≤ 89)
    (hq : 0 < q) (hqR : q ≤ R) (hpq : p < q) (hp₀ : p = 0 → q = 1)
    {X : ℚ} (hX : 1 ≤ X) (hCap : ⌊X⌋₊ ≤ positiveBlockCap R p q) :
    (proposedGap n : ℚ) ≤
      ((n : ℚ)/(q : ℚ))*(profile (X+((p+q : ℕ) : ℚ))-profile X) -
        (errorUnitsPrefix ⌊X+((p+q : ℕ) : ℚ)⌋₊ : ℚ)/100 := by
  let cap := positiveBlockCap R p q
  let w := p+q
  have hc : positiveBlockCheck R p q = true := by
    by_cases h0 : p = 0
    · obtain rfl := hp₀ h0
      subst p
      have hb := blockCheck_range hR hRH
      unfold blockCheck at hb
      simp only [Bool.and_eq_true] at hb
      exact hb.1.1
    · exact (blockChecks hR hRH hq hqR (by omega) hpq).1
  have hC1 : 1 ≤ cap := ((Nat.le_floor_iff (by linarith : 0 ≤ X)).mpr (by simpa using hX)).trans hCap
  have hC2 : cap ≤ R+2 := positiveBlockCap_le_raw (by omega)
  have hW : w ≤ 2*R := by dsimp [w]; omega
  unfold positiveBlockCheck at hc
  rw [Bool.and_eq_true] at hc
  have hCcap : (⌊X⌋₊ : ℚ) ≤ (cap : ℚ) := by exact_mod_cast hCap
  have hML : X < (cap : ℚ)+1 := by linarith [Nat.lt_floor_add_one X]
  have hTop : X+(w : ℚ) ≤ 400 := by
    have h1 : (cap : ℚ) ≤ 91 := by exact_mod_cast (show cap ≤ 91 by omega)
    have h2 : (w : ℚ) ≤ 178 := by exact_mod_cast (show w ≤ 178 by omega)
    linarith
  have hf : ⌊X+(w : ℚ)⌋₊ = ⌊X⌋₊+w := Nat.floor_add_natCast (by linarith) w
  have hWq : q ≤ w := Nat.le_add_left ..
  apply side_profile_budget (J₁ := min 41 cap+w) (J₂ := cap+w) hn hq hWq hX hTop
    (by omega) (by omega) (by omega) (by omega)
  · intro h41
    have hc₁ := hc.1
    change (if cap = 0 then true else decide (sideBudget R q w (min 41 cap+w) 2 7)) = true at hc₁
    rw [if_neg (by omega : cap ≠ 0),decide_eq_true_eq] at hc₁
    have hF41 : ⌊X⌋₊ ≤ 41 := by
      have h : X ≤ ((41 : ℕ) : ℚ) := by simpa using h41
      simpa using Nat.floor_mono h
    exact ⟨hc₁,by rw [hf]; exact Nat.add_le_add_right (le_min hF41 hCap) _⟩
  · intro h41
    have hF41 : 41 ≤ ⌊X⌋₊ := (Nat.le_floor_iff (by linarith : 0 ≤ X)).mpr (by simpa using h41.le)
    have hcap : ¬cap < 41 := by omega
    have hc₂ := hc.2
    change (if cap < 41 then true else decide (sideBudget R q w (cap+w) 3 10)) = true at hc₂
    rw [if_neg hcap,decide_eq_true_eq] at hc₂
    exact ⟨hc₂,by rw [hf]; exact Nat.add_le_add_right hCap _⟩

private lemma negative_block_profile {n R p q : ℕ} (hn : R^2 ≤ n) (hR : 59 ≤ R) (hRH : R ≤ 89)
    (hq : 0 < q) (hqR : q ≤ R) (hp₀ : 0 < p) (hpq : p ≤ q) (hpEq : p = q → q = 1)
    {X : ℚ} (hX : 1 ≤ X) (hCap : ⌊X+((p+q-1 : ℕ) : ℚ)⌋₊ ≤ (R^2+2*R)/R) :
    (proposedGap n : ℚ) ≤
      ((n : ℚ)/(q : ℚ))*(profile (X+((p+q-1 : ℕ) : ℚ))-profile X) -
        (errorUnitsPrefix ⌊X+((p+q-1 : ℕ) : ℚ)⌋₊ : ℚ)/100 := by
  let cap := (R^2+2*R)/R
  let w := p+q-1
  change ⌊X+(w : ℚ)⌋₊ ≤ cap at hCap
  have hc : negativeBlockCheck R p q = true := by
    by_cases h0 : p = q
    · obtain rfl := hpEq h0
      subst p
      have hb := blockCheck_range hR hRH
      unfold blockCheck at hb
      simp only [Bool.and_eq_true] at hb
      exact hb.1.2
    · exact (blockChecks hR hRH hq hqR hp₀ (lt_of_le_of_ne hpq h0)).2
  have hC2 : cap ≤ R+2 := (rootBlockRawCap (by omega : 0 < R)).le
  have hWq : q ≤ w := by dsimp [w]; omega
  unfold negativeBlockCheck at hc
  rw [Bool.and_eq_true] at hc
  have hWL : w+1 ≤ cap := by
    have hf := Nat.floor_add_natCast (show 0 ≤ X by linarith) w
    have hF1 : 1 ≤ ⌊X⌋₊ := (Nat.le_floor_iff (by linarith : 0 ≤ X)).mpr (by simpa using hX)
    change ⌊X+(w : ℚ)⌋₊ ≤ cap at hCap
    rw [hf] at hCap
    omega
  have hTop : X+(w : ℚ) ≤ 400 := by
    have h₁ := Nat.lt_floor_add_one (X+(w : ℚ))
    have h₂ : (⌊X+(w : ℚ)⌋₊ : ℚ) ≤ 91 := by exact_mod_cast (show ⌊X+(w : ℚ)⌋₊ ≤ 91 by omega)
    linarith
  apply side_profile_budget (J₁ := min (41+w) cap) (J₂ := cap) hn hq hWq hX hTop
    (by omega) (by omega) (by omega) (by omega)
  · intro h41
    have hc₁ := hc.1
    change (if cap ≤ w then true else decide (sideBudget R q w (min (41+w) cap) 2 7)) = true at hc₁
    rw [if_neg (by omega : ¬cap ≤ w),decide_eq_true_eq] at hc₁
    have hF41 : ⌊X+(w : ℚ)⌋₊ ≤ 41+w := by
      have h : X+(w : ℚ) ≤ ((41+w : ℕ) : ℚ) := by push_cast; linarith
      exact (Nat.floor_mono h).trans_eq (Nat.floor_natCast (41+w))
    exact ⟨hc₁,le_min hF41 hCap⟩
  · intro h41
    have hF41 : 41+w ≤ ⌊X+(w : ℚ)⌋₊ := by
      have h : ((41+w : ℕ) : ℚ) ≤ X+(w : ℚ) := by push_cast; linarith
      exact (Nat.le_floor_iff (by linarith)).mpr h
    have hcap : ¬cap < 41+w := by omega
    have hc₂ := hc.2
    change (if cap < 41+w then true else decide (sideBudget R q w cap 3 10)) = true at hc₂
    rw [if_neg hcap,decide_eq_true_eq] at hc₂
    exact ⟨hc₂,hCap⟩

private lemma prefixLookup_le_two_all :
    (List.range 101).all (fun h => decide (smallErrorPrefixLookup h ≤ 200*h)) = true := by
  decide +kernel

private lemma errorPrefix_le_two {H : ℕ} (hH : H ≤ 100) :
    (errorUnitsPrefix H : ℚ)/100 ≤ 2*(H : ℚ) := by
  by_cases he : H = 0
  · simp [he,errorUnitsPrefix]
  have hb := List.all_eq_true.mp prefixLookup_le_two_all H (List.mem_range.mpr (by omega))
  rw [decide_eq_true_eq,smallErrorPrefixLookup_correct (by omega : 0 < H) (by omega)] at hb
  have hh : (errorUnitsPrefix H : ℚ) ≤ 200*(H : ℚ) := by exact_mod_cast hb
  linarith

private lemma block_common_budget {n R : ℕ} (hR : 59 ≤ R) (hn : R^2 ≤ n) :
    (proposedGap n : ℚ) ≤ (2 : ℚ)/7*(n : ℚ)-2*((R+1 : ℕ) : ℚ) := by
  have H := proposedGap_le_precise n
  have hn' : (R : ℚ)^2 ≤ n := by exact_mod_cast hn
  have hR' : (59 : ℚ) ≤ R := by exact_mod_cast hR
  have h := mul_nonneg (sub_nonneg.mpr hR') (show (0 : ℚ) ≤ (R : ℚ)+3 by linarith)
  push_cast
  nlinarith
set_option maxHeartbeats 1200000 in
private lemma noncentral_block_lower {n R : ℕ} (hn : 0 < n) (hR : 59 ≤ R) (hRH : R ≤ 89)
    (hnR : n ≤ R^2+2*R) (hRn : R^2 ≤ n)
    {x y : ℚ} (h : BadlyOrdered n x y)
    (hc₁ : 2*x.num-x.den ≠ -1) (hc₂ : 2*x.num-x.den ≠ -2) :
    (proposedGap n : ℚ) ≤ (betweenCount n x y : ℚ) := by
  let target := (proposedGap n : ℚ)
  have hBudget := block_common_budget hR hRn
  have hy' := elementaryEnd_le h
  suffices target ≤ (betweenCount n x (elementaryEnd x) : ℚ) from
    this.trans (by exact_mod_cast betweenCount_mono_right (n := n) (x := x) hy')
  obtain ⟨hax,hbx,hy⟩ := bad_left_elem_facts h
  obtain ⟨z,hz,hδ,hmin⟩ := least_dirichlet_farey h.1.1 h.1.2.1 (by omega : 0 < R)
  obtain ⟨r,s,hBez⟩ := bezout_fraction z
  let d := z.num.toNat+z.den
  let A : ℤ := x.num*z.den-(x.den : ℤ)*z.num
  let B : ℤ := A+(d : ℤ)
  let T : ℚ := (n : ℚ)/(x.den : ℚ)
  let T' : ℚ := (n : ℚ)/((x.den : ℚ)-1)
  let U := scaledSlope n z x
  let V := scaledSlope n z (elementaryEnd x)
  have hP0 : 0 ≤ z.num := Rat.num_nonneg.mpr hz.1
  have hPQ : z.num ≤ z.den := by simpa [Rat.le_iff] using hz.2.1
  have hQ : 0 < z.den := z.pos
  have hdLo : z.den ≤ d := Nat.le_add_left _ _
  have hdHi : d ≤ 2*R := by have hh := hz.2.2; dsimp [d]; omega
  have hb : (1 : ℚ) < x.den := by exact_mod_cast (show 1 < x.den by omega)
  have hb₀ : (0 : ℚ) < x.den := by linarith
  have hb₁ : (0 : ℚ) < (x.den : ℚ)-1 := by linarith
  have hnQ : (0 : ℚ) < n := by exact_mod_cast hn
  have hbxn : (x.den : ℚ) ≤ n := by exact_mod_cast h.1.2.2
  have hT : 1 ≤ T := (le_div_iff₀ hb₀).mpr (by simpa using hbxn)
  have hT' : 1 ≤ T' := (le_div_iff₀ hb₁).mpr (by linarith)
  have hU : U = T*(A : ℚ) := by
    unfold U scaledSlope T A
    conv_lhs => rw [← x.num_div_den]
    push_cast
    field_simp
  have hV : V = T'*(B : ℚ) := by
    have hnump : ((z.num.toNat : ℕ) : ℚ) = (z.num : ℚ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hP0]
    unfold V scaledSlope elementaryEnd T' B A d
    push_cast
    rw [hnump]
    field_simp [hb₁.ne']
    ring
  have hR' : (0 : ℚ) < R := by exact_mod_cast (by omega : 0 < R)
  have habs : |U| ≤ (n : ℚ)/(R : ℚ) := by
    dsimp [U,scaledSlope]
    rw [abs_mul, abs_of_pos hnQ]
    calc
      _ ≤ (n : ℚ)*(1/(R : ℚ)) := mul_le_mul_of_nonneg_left hδ hnQ.le
      _ = _ := by ring
  have hUR : (n : ℚ)/(R : ℚ) ≤ (R : ℚ)+2 := by
    apply (div_le_iff₀ hR').mpr
    have hh : (n : ℚ) ≤ (R : ℚ)^2+2*(R : ℚ) := by exact_mod_cast hnR
    linarith
  have hFin : ∀ E : ℕ, E ≤ R+1 →
      (errorUnitsPrefix E : ℚ)/100 ≤ 2*((R+1 : ℕ) : ℚ) := by
    intro E hE
    have he := errorPrefix_le_two (show E ≤ 100 by omega)
    have hh : (E : ℚ) ≤ ((R+1 : ℕ) : ℚ) := by exact_mod_cast hE
    linarith
  by_cases hA0 : A = 0
  · have hXZ : x = z := by
      apply (scaledSlope_strictMono hn z).injective
      change U = _
      rw [hU,hA0,Int.cast_zero,mul_zero,scaledSlope_self]
    have hp : 1 ≤ z.num.toNat := by rw [← hXZ]; omega
    have hbig : z.den+1 ≤ d := by dsimp [d]; omega
    have hBV : d ≤ V := by
      have he : B = (d : ℤ) := by dsimp [B]; omega
      rw [hV,he,Int.cast_natCast]
      exact le_mul_of_one_le_left (by positivity) hT'
    have hY : (0 : ℚ) < (z.den+1 : ℕ) := by positivity
    have hL : U ≤ 0 := by rw [hU,hA0]; simp
    have hw := wedge_rounded_lower hn h.1.1 hy hBez (r := r) (s := s)
      (ε := 1) (Or.inl rfl) (X := 0) (Y := ((z.den+1 : ℕ) : ℚ)) le_rfl hY
      (by simpa using hL) (by simpa using (show ((z.den+1 : ℕ) : ℚ) ≤ V from
        (show ((z.den+1 : ℕ) : ℚ) ≤ (d : ℚ) by exact_mod_cast hbig).trans hBV))
    rw [profile_zero, sub_zero, Nat.floor_natCast] at hw
    have hG := profile_int_lower (m := z.den+1) (by omega)
    have hG' : (2 : ℚ)/7*(z.den : ℚ) ≤ profile ((z.den+1 : ℕ) : ℚ) := by
      push_cast at hG ⊢
      linarith [show (0 : ℚ) ≤ z.den by positivity]
    have hE := hFin (z.den+1) (by have hh := hz.2.2; omega)
    linarith [profile_scale_strong (n := n) hQ hG']
  by_cases hAP : 0 < A
  · have hA1 : (1 : ℚ) ≤ (A : ℚ) := by exact_mod_cast (show 1 ≤ A by omega)
    have hU1 : 1 ≤ U := by
      rw [hU]
      simpa using mul_le_mul hT hA1 (by norm_num : (0 : ℚ) ≤ 1) (by linarith : 0 ≤ T)
    have hTle : T ≤ T' := (div_le_div_iff₀ hb₀ hb₁).mpr (by nlinarith)
    have hB : (B : ℚ) = (A : ℚ)+(d : ℚ) := by dsimp [B]; push_cast; rfl
    have hVbig : U+(d : ℚ) ≤ V := by
      have ha0 : (0 : ℚ) ≤ A := (by norm_num : (0 : ℚ) ≤ 1).trans hA1
      have hd0 : (0 : ℚ) ≤ d := by positivity
      have hmul := mul_le_mul_of_nonneg_right hTle (add_nonneg ha0 hd0)
      have hmul' := le_mul_of_one_le_left hd0 hT
      rw [hU,hV,hB]
      linarith [mul_add T (A : ℚ) (d : ℚ)]
    have hpq : z.num.toNat < z.den := by
      by_contra! hp
      have heq : (z.num : ℚ) = (z.den : ℚ) := by exact_mod_cast (show z.num=(z.den : ℤ) by omega)
      have hmult := mul_le_mul_of_nonneg_left h.1.2.1 (show (0 : ℚ) ≤ z.den by positivity)
      change 1 ≤ scaledSlope n z x at hU1
      unfold scaledSlope at hU1
      rw [heq] at hU1
      have hNeg : (z.den : ℚ)*x-(z.den : ℚ) ≤ 0 := by linarith
      have hMul := mul_nonpos_of_nonneg_of_nonpos hnQ.le hNeg
      linarith
    have hzero : z.num.toNat = 0 → z.den = 1 := by
      intro hz0
      have he : z.num = 0 := by omega
      rw [Rat.zero_of_num_zero he, Rat.den_zero]
    have hCap : ⌊U⌋₊ ≤ positiveBlockCap R z.num.toNat z.den :=
      normalized_pos_floor_cap hn (by omega) hnR h.1.2.1 hz hδ hmin (by linarith)
    have hprofile := positive_block_profile hRn hR hRH hQ hz.2.2 hpq hzero hU1 hCap
    have hdp : (0 : ℚ) < d := by exact_mod_cast hQ.trans_le hdLo
    have hw := wedge_rounded_lower hn h.1.1 hy hBez (ε := 1) (Or.inl rfl)
      (X := U) (Y := U+(d : ℚ)) (by linarith) (by linarith) (by simp [U]) (by simpa using hVbig)
    exact hprofile.trans hw
  have hAN : A < 0 := by omega
  have hp1 : 1 ≤ z.num.toNat := by
    by_contra! hh
    have hz0 : z.num = 0 := by omega
    have hAP : 0 < A := by
      dsimp [A]
      rw [hz0, mul_zero, sub_zero]
      exact mul_pos hax (by exact_mod_cast hQ)
    omega
  have hB : (B : ℚ) = (A : ℚ)+(d : ℚ) := by dsimp [B]; push_cast; rfl
  by_cases hBN : B ≤ 0
  · let w := d-1
    have hwq : z.den ≤ w := by dsimp [w,d]; omega
    have hWd : (w : ℚ) = (d : ℚ)-1 := by exact_mod_cast (show ((w : ℤ)) = (d : ℤ)-1 by
      dsimp [w]; omega)
    have haQ : (A : ℚ) ≤ -(d : ℚ) := by
      have hB' : (B : ℚ) ≤ 0 := by exact_mod_cast hBN
      linarith
    have hAU : U ≤ -(d : ℚ) := by
      rw [hU]
      have hnon := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ T-1) (haQ.trans (neg_nonpos.mpr (by positivity)))
      nlinarith
    have hAV : V-U = T*((d : ℚ) + (B : ℚ)/((x.den : ℚ)-1)) := by
      rw [hU,hV,hB]
      dsimp [T,T']
      field_simp [hb₁.ne',hb₀.ne']
      ring
    have hAL : -(x.den : ℚ) ≤ A := by
      have hR₁ : (1 : ℚ)/(R : ℚ) ≤ 1 := by
        apply (div_le_iff₀ hR').mpr
        have hr' : (2 : ℚ) ≤ R := by exact_mod_cast (show 2 ≤ R by omega)
        linarith
      have hUn : -(n : ℚ) ≤ U := by
        have h₁ : (n : ℚ)/(R : ℚ) ≤ n := by
          calc
            _ = (n : ℚ)*(1/(R : ℚ)) := by ring
            _ ≤ (n : ℚ)*1 := mul_le_mul_of_nonneg_left hR₁ hnQ.le
            _ = _ := by ring
        linarith [neg_le_abs U, habs]
      rw [hU] at hUn
      have hTpos : 0 < T := by linarith
      have hnEq : T * (x.den : ℚ) = n := by dsimp [T]; field_simp
      rw [← hnEq, ← mul_neg] at hUn
      exact le_of_mul_le_mul_left hUn hTpos
    have hBdiv : (-1 : ℚ) < (B : ℚ)/((x.den : ℚ)-1) := by
      apply (lt_div_iff₀ hb₁).mpr
      have hd2 : (2 : ℚ) ≤ d := by exact_mod_cast (show 2 ≤ d by dsimp [d]; omega)
      linarith
    have hWV : U+(w : ℚ) ≤ V := by
      have hk₁ : (w : ℚ) ≤ (d : ℚ)+(B : ℚ)/((x.den : ℚ)-1) := by linarith
      have hk₂ := le_mul_of_one_le_left
        (show (0 : ℚ) ≤ (d : ℚ)+(B : ℚ)/((x.den : ℚ)-1) from (by positivity : (0 : ℚ) ≤ w).trans hk₁)
        hT
      linarith
    have hX : (1 : ℚ) ≤ -U-(w : ℚ) := by linarith
    have hWpos : (0 : ℚ) < w := by exact_mod_cast hQ.trans_le hwq
    have hw := wedge_rounded_lower hn h.1.1 hy hBez (ε := -1) (Or.inr rfl)
      (X := -U-(w : ℚ)) (Y := -U) (by linarith) (by linarith)
      (by norm_num; exact le_rfl) (by
        norm_num
        linarith)
    have hCap : ⌊-U⌋₊ ≤ (R^2+2*R)/R := by
      have hh : -U ≤ ((R^2+2*R : ℕ) : ℚ)/(R : ℚ) := by
        have hnn : (n : ℚ) ≤ ((R^2+2*R : ℕ) : ℚ) := by exact_mod_cast hnR
        exact (neg_le_abs U).trans (habs.trans (div_le_div_of_nonneg_right hnn hR'.le))
      exact floor_le_natDiv_bound (by linarith) (by omega) hh
    have hpEq : z.num.toNat = z.den → z.den = 1 := by
      intro heq
      have he : (z.num : ℚ) = (z.den : ℚ) := by exact_mod_cast
        (show z.num=(z.den : ℤ) by omega)
      have hz1 : z = 1 := by
        conv_lhs => rw [← z.num_div_den]
        rw [he,div_self (by exact_mod_cast hQ.ne')]
      rw [hz1,Rat.den_one]
    have hY : -U-(w : ℚ)+(w : ℚ) = -U := by ring
    have hprof := negative_block_profile (p := z.num.toNat) (q := z.den) hRn hR hRH hQ hz.2.2
      hp1 (by omega) hpEq hX (by change ⌊-U-(w : ℚ)+(w : ℚ)⌋₊ ≤ _; rwa [hY])
    change (proposedGap n : ℚ) ≤ _ at hprof
    change (proposedGap n : ℚ) ≤
      ((n : ℚ)/(z.den : ℚ))*(profile (-U-(w : ℚ)+(w : ℚ))-profile (-U-(w : ℚ))) -
      (errorUnitsPrefix ⌊-U-(w : ℚ)+(w : ℚ)⌋₊ : ℚ)/100 at hprof
    rw [hY] at hprof
    exact hprof.trans hw
  have hBP : 0 < B := by omega
  let L := (-A).toNat
  let P := B.toNat
  have hL : 0 < L := by dsimp [L]; omega
  have hP : 0 < P := by dsimp [P]; omega
  have hLQ : (L : ℚ) = -(A : ℚ) := by exact_mod_cast (show (L : ℤ) = -A by dsimp [L]; omega)
  have hPQ' : (P : ℚ) = (B : ℚ) := by exact_mod_cast (show (P : ℤ) = B by dsimp [P]; omega)
  have hD : L+P = d := by dsimp [L,P,B]; omega
  have hPq : z.num < z.den := by
    by_contra! h''
    have hEq : z.num = z.den := le_antisymm hPQ h''
    have hzEq : z = 1 := by
      conv_lhs => rw [← z.num_div_den]
      rw [hEq, Int.cast_natCast, div_self (by exact_mod_cast hQ.ne')]
    have hh : A = x.num-(x.den : ℤ) := by dsimp [A]; simp [hzEq]
    have hd2 : d = 2 := by dsimp [d]; simp [hzEq]
    dsimp [B] at hBP
    omega
  have hq3 : 3 ≤ z.den := by
    by_contra! h''
    have hq2 : z.den = 2 := by omega
    have hz1 : z.num = 1 := by omega
    have hd3 : d = 3 := by dsimp [d]; omega
    have hA12 : A = -1 ∨ A = -2 := by dsimp [B] at hBP; omega
    have hh : A = 2*x.num-(x.den : ℤ) := by dsimp [A]; rw [hq2,hz1]; push_cast; ring
    omega
  have hLU : U ≤ -(L : ℚ) := by
    have hAq : (A : ℚ) < 0 := by exact_mod_cast hAN
    rw [hU,hLQ,neg_neg]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ T-1 by linarith) hAq.le]
  have hVP : (P : ℚ) ≤ V := by
    rw [hV,hPQ']
    exact le_mul_of_one_le_left (by exact_mod_cast hBP.le) hT'
  have hXZ : x < z := by
    apply (scaledSlope_strictMono hn z).lt_iff_lt.mp
    rw [scaledSlope_self]
    exact hLU.trans_lt (by exact_mod_cast (show -(L : ℤ) < 0 by omega))
  have hZY : z < elementaryEnd x := by
    apply (scaledSlope_strictMono hn z).lt_iff_lt.mp
    rw [scaledSlope_self]
    exact (show (0 : ℚ) < P by exact_mod_cast hP).trans_le hVP
  let L' := min L z.den
  let P' := z.den+1-L'
  have hL' : 0 < L' := lt_min hL hQ
  have hL'L : L' ≤ L := min_le_left ..
  have hL'Q : L' ≤ z.den := min_le_right ..
  have hP' : 0 < P' := by dsimp [P']; omega
  have hP'P : P' ≤ P := by
    dsimp [P',L']
    dsimp [d] at hD
    by_cases hh : L ≤ z.den
    · rw [min_eq_left hh]; omega
    · rw [min_eq_right (by omega)]; omega
  have hSum : L'+P' = z.den+1 := by dsimp [P']; omega
  have hLeft := wedge_rounded_lower hn h.1.1 hz.2.1 hBez (ε := -1) (Or.inr rfl)
    (X := 0) (Y := (L' : ℚ)) le_rfl (by exact_mod_cast hL')
    (by norm_num; exact (show -((L' : ℕ) : ℚ) ≥ U by
      have h : (L' : ℚ) ≤ L := by exact_mod_cast hL'L
      linarith)) (by norm_num [scaledSlope_self])
  have hRight := wedge_rounded_lower hn hz.1 hy hBez (ε := 1) (Or.inl rfl)
    (X := 0) (Y := (P' : ℚ)) le_rfl (by exact_mod_cast hP')
    (by norm_num [scaledSlope_self]) (by
      have h : (P' : ℚ) ≤ P := by exact_mod_cast hP'P
      norm_num
      linarith)
  rw [profile_zero,sub_zero,Nat.floor_natCast] at hLeft hRight
  have hSplit : (betweenCount n x z : ℚ)+(betweenCount n z (elementaryEnd x) : ℚ) ≤
      (betweenCount n x (elementaryEnd x) : ℚ) := by
    exact_mod_cast betweenCount_split (n := n) hXZ.le hZY.le
  have hBoundL : L' ≤ R+1 := by have hh := hz.2.2; omega
  have hBoundP : P' ≤ R+1 := by have hh := hz.2.2; omega
  have hLerr := errorPrefix_le_two (show L' ≤ 100 by omega)
  have hPerr := errorPrefix_le_two (show P' ≤ 100 by omega)
  by_cases hSmallQ : z.den = 3
  · have hM : (L' : ℚ)+(P' : ℚ) ≤ 4 := by exact_mod_cast (show L'+P' ≤ 4 by omega)
    have hCG := profile_cross_lower hq3 hL' hP' hSum.ge
    have hTG := profile_scale (n := n) hQ hCG
    rw [mul_add] at hTG
    have hnn : (3481 : ℚ) ≤ n := by
      exact_mod_cast (show 3481 ≤ n from (Nat.pow_le_pow_left hR 2).trans hRn)
    linarith [proposedGap_le_precise n]
  · have hM : (L' : ℚ)+(P' : ℚ) ≤ ((R+1 : ℕ) : ℚ) := by
      have hh := hz.2.2
      exact_mod_cast (show L'+P' ≤ R+1 by omega)
    have hCG := profile_cross_strong (show 4 ≤ z.den by omega) hL' hP' hSum.ge
    have hTG := profile_scale_strong (n := n) hQ hCG
    rw [mul_add] at hTG
    linarith

theorem noncentral_lower_3481 {n : ℕ} (hn : 3481 ≤ n) {x y : ℚ} (h : BadlyOrdered n x y)
    (hc₁ : 2*x.num-x.den ≠ -1) (hc₂ : 2*x.num-x.den ≠ -2) :
    proposedGap n ≤ betweenCount n x y := by
  by_cases hlarge : 8100 ≤ n
  · exact noncentral_lower_8100 hlarge h hc₁ hc₂
  let R := Nat.sqrt n
  have hR : 59 ≤ R := (Nat.le_sqrt').2 hn
  have hRn : R^2 ≤ n := Nat.sqrt_le' n
  have hRH : R ≤ 89 := by
    by_contra! h'
    have hh : 90 ≤ R := by omega
    have hs := Nat.pow_le_pow_left hh 2
    omega
  have hnR : n ≤ R^2+2*R := by
    have ht := Nat.sqrt_le_add n
    change n ≤ R*R+R+R at ht
    nlinarith
  exact_mod_cast (noncentral_block_lower (by omega) hR hRH hnR hRn h hc₁ hc₂)

theorem exact_from_3481 {n : ℕ} (hn : 3481 ≤ n) : a n = proposedGap n := by
  apply a_eq_of_minimum _ (exact_upper_bound (by omega))
  intro x y h
  by_cases hc : 2*x.num-x.den = -1 ∨ 2*x.num-x.den = -2
  · exact central_lower_bound (by omega) h hc
  · exact noncentral_lower_3481 hn h (fun he => hc (Or.inl he)) (fun he => hc (Or.inr he))

private structure FareyCoord where
  numerator : ℕ
  denominator : ℕ
  deriving DecidableEq

private def FareyCoord.value (u : FareyCoord) : ℚ :=
  (u.numerator : ℚ)/(u.denominator : ℚ)

private def FareyCoord.within (n : ℕ) (u : FareyCoord) : Prop :=
  0 < u.denominator ∧ u.denominator ≤ n ∧ u.numerator ≤ u.denominator

private def FareyAdjacent (n : ℕ) (u v : FareyCoord) : Prop :=
  u.within n ∧ v.within n ∧
    v.numerator*u.denominator = u.numerator*v.denominator+1 ∧
    n < u.denominator+v.denominator

private lemma coord_farey {n : ℕ} {u : FareyCoord} (hu : u.within n) :
    IsFarey n u.value := by
  apply mem_fareyFinset.mp
  simp only [fareyFinset, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image,
    Finset.mem_range, Nat.lt_succ_iff]
  exact ⟨u.denominator,⟨hu.1,hu.2.1⟩,u.numerator,hu.2.2,rfl⟩

private lemma adjacent_value_lt_of_det {u v : FareyCoord}
    (hu : 0 < u.denominator) (hv : 0 < v.denominator)
    (h : v.numerator*u.denominator = u.numerator*v.denominator+1) :
    u.value < v.value := by
  unfold FareyCoord.value
  rw [div_lt_div_iff₀ (by exact_mod_cast hu) (by exact_mod_cast hv)]
  have hh : (v.numerator : ℚ)*u.denominator = (u.numerator : ℚ)*v.denominator+1 := by exact_mod_cast h
  linarith

private lemma adjacent_den_bound {u v : FareyCoord}
    (hu : 0 < u.denominator) (hv : 0 < v.denominator)
    (h : v.numerator*u.denominator = u.numerator*v.denominator+1)
    {x : ℚ} (hL : u.value < x) (hR : x < v.value) :
    u.denominator + v.denominator ≤ x.den := by
  rw [← x.num_div_den, FareyCoord.value, div_lt_div_iff₀ (by exact_mod_cast hu)
    (by exact_mod_cast x.pos)] at hL
  rw [← x.num_div_den, FareyCoord.value, div_lt_div_iff₀ (by exact_mod_cast x.pos)
    (by exact_mod_cast hv)] at hR
  have ha : (u.numerator : ℤ)*x.den < x.num*u.denominator := by exact_mod_cast hL
  have hb : x.num*v.denominator < (v.numerator : ℤ)*x.den := by exact_mod_cast hR
  have hda : (1 : ℤ) ≤ x.num*u.denominator - (u.numerator : ℤ)*x.den := by omega
  have hdb : (1 : ℤ) ≤ (v.numerator : ℤ)*x.den-x.num*v.denominator := by omega
  have hEq : (v.numerator : ℤ)*u.denominator = (u.numerator : ℤ)*v.denominator+1 := by exact_mod_cast h
  have hmul₁ := mul_le_mul_of_nonneg_right hda (show (0 : ℤ) ≤ v.denominator by positivity)
  have hmul₂ := mul_le_mul_of_nonneg_right hdb (show (0 : ℤ) ≤ u.denominator by positivity)
  have hsum := add_le_add hmul₁ hmul₂
  have he : (x.num*u.denominator-(u.numerator : ℤ)*x.den)*(v.denominator : ℤ) +
      ((v.numerator : ℤ)*x.den-x.num*v.denominator)*(u.denominator : ℤ) = x.den := by
    linear_combination (x.den : ℤ)*hEq
  rw [he,one_mul,one_mul,add_comm] at hsum
  exact_mod_cast hsum

private lemma adjacent_no_between {n : ℕ} {u v : FareyCoord}
    (h : FareyAdjacent n u v) {x : ℚ} (hx : IsFarey n x) :
    ¬ (u.value < x ∧ x < v.value) := by
  rintro ⟨hl,hr⟩
  have hb := adjacent_den_bound h.1.1 h.2.1.1 h.2.2.1 hl hr
  exact h.2.2.2.not_ge (hb.trans hx.2.2)

private def successorCoord (n : ℕ) (u v : FareyCoord) : FareyCoord :=
  let k := (n+u.denominator)/v.denominator
  ⟨k*v.numerator-u.numerator,k*v.denominator-u.denominator⟩

private lemma successor_adjacent {n : ℕ} {u v : FareyCoord}
    (h : FareyAdjacent n u v) (hEnd : v.value < 1) :
    FareyAdjacent n v (successorCoord n u v) := by
  obtain ⟨hu,hv,hD,hs⟩ := h
  let k := (n+u.denominator)/v.denominator
  let w := successorCoord n u v
  have hf1 : k*v.denominator ≤ n+u.denominator := Nat.div_mul_le_self _ _
  have hf2 : n+u.denominator < (k+1)*v.denominator := by
    exact (Nat.div_lt_iff_lt_mul hv.1).mp (Nat.lt_succ_self _)
  have hf3 : u.denominator < k*v.denominator := by
    have h := hv.2.1
    rw [Nat.add_mul, one_mul] at hf2
    omega
  have hwDen : w.denominator = k*v.denominator-u.denominator := rfl
  have hwPos : 0 < w.denominator := by omega
  have hwLe : w.denominator ≤ n := by omega
  have hwSum : n < v.denominator+w.denominator := by
    rw [Nat.add_mul,one_mul] at hf2
    omega
  have hDZ : (v.numerator : ℤ)*u.denominator = (u.numerator : ℤ)*v.denominator+1 := by exact_mod_cast hD
  have he : ((k : ℤ)*v.numerator-(u.numerator : ℤ))*(v.denominator : ℤ) =
      (v.numerator : ℤ)*((k : ℤ)*v.denominator-(u.denominator : ℤ))+1 := by
    linear_combination hDZ
  have hfd : 0 ≤ (k : ℤ)*v.denominator-(u.denominator : ℤ) := by
    have ht : (u.denominator : ℤ) < (k : ℤ)*v.denominator := by exact_mod_cast hf3
    linarith
  have hEP : 0 ≤ (k : ℤ)*v.numerator-(u.numerator : ℤ) := by
    by_contra! hneg
    have hd : (0 : ℤ) < v.denominator := by exact_mod_cast hv.1
    have hh := mul_neg_of_neg_of_pos hneg hd
    have hp := mul_nonneg (show (0 : ℤ) ≤ v.numerator by positivity) hfd
    linarith
  have hEpos : u.numerator ≤ k*v.numerator := by
    exact_mod_cast (sub_nonneg.mp hEP)
  have hwNum : w.numerator = k*v.numerator-u.numerator := rfl
  have hwDZ : (w.numerator : ℤ)*v.denominator = (v.numerator : ℤ)*w.denominator+1 := by
    rw [hwNum,hwDen, Nat.cast_sub hEpos, Nat.cast_sub hf3.le]
    push_cast
    exact he
  have hwD : w.numerator*v.denominator = v.numerator*w.denominator+1 := by exact_mod_cast hwDZ
  have hwValue : w.value ≤ 1 := by
    by_contra! hgre
    have hbound := adjacent_den_bound hv.1 hwPos hwD hEnd hgre
    have hw0 : n ≥ 1 := hv.1.trans_le hv.2.1
    have hd1 : (1 : ℚ).den = 1 := Rat.den_one
    rw [hd1] at hbound
    omega
  have hwWithin : w.within n := by
    refine ⟨hwPos,hwLe,?_⟩
    unfold FareyCoord.value at hwValue
    rw [div_le_iff₀ (by exact_mod_cast hwPos),one_mul] at hwValue
    exact_mod_cast hwValue
  exact ⟨hv,hwWithin,hwD,hwSum⟩

private lemma initial_adjacent {n : ℕ} (hn : 1 ≤ n) :
    FareyAdjacent n ⟨0,1⟩ ⟨1,n⟩ := by
  unfold FareyAdjacent FareyCoord.within
  norm_num
  omega

private lemma coord_strict_lt {u v : FareyCoord} (hu : 0 < u.denominator)
    (hv : 0 < v.denominator) :
    u.value < v.value ↔ u.numerator*v.denominator < v.numerator*u.denominator := by
  unfold FareyCoord.value
  rw [div_lt_div_iff₀ (by exact_mod_cast hu) (by exact_mod_cast hv)]
  exact_mod_cast Iff.rfl

private lemma coord_weak_le {u v : FareyCoord} (hu : 0 < u.denominator)
    (hv : 0 < v.denominator) :
    u.value ≤ v.value ↔ u.numerator*v.denominator ≤ v.numerator*u.denominator := by
  rw [← not_lt, ← not_lt, coord_strict_lt hv hu]

private lemma index_successor {lo : ℕ} {u v : FareyCoord}
    (h : FareyAdjacent lo u v) {i : Fin (fareyList lo).length}
    (hi : (fareyList lo).get i = u.value) :
    ∃ j : Fin (fareyList lo).length, (fareyList lo).get j = v.value ∧ j.val = i.val+1 := by
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp (mem_fareyList.mpr (coord_farey h.2.1))
  have huv := adjacent_value_lt_of_det h.1.1 h.2.1.1 h.2.2.1
  have hij : i < j := (strictMono_fareyList_get lo).lt_iff_lt.mp (by rwa [hi,hj])
  refine ⟨j,hj,?_⟩
  change i.val < j.val at hij
  by_contra! hbad
  let k : Fin (fareyList lo).length := ⟨i.val+1,by have hh := j.isLt; omega⟩
  have hL : u.value < (fareyList lo).get k := by
    rw [← hi]
    exact fareyList_get_lt (show i.val < k.val by dsimp [k]; omega)
  have hR : (fareyList lo).get k < v.value := by
    rw [← hj]
    exact fareyList_get_lt (show k.val < j.val by dsimp [k]; omega)
  exact adjacent_no_between h (mem_fareyList.mp (List.get_mem ..)) ⟨hL,hR⟩

private structure BandState where
  left : FareyCoord
  nextLeft : FareyCoord
  right : FareyCoord
  nextRight : FareyCoord
  deriving DecidableEq

private def BandState.invariant (lo k : ℕ) (s : BandState) : Prop :=
  FareyAdjacent lo s.left s.nextLeft ∧ FareyAdjacent lo s.right s.nextRight ∧
  ∃ i j : Fin (fareyList lo).length, (fareyList lo).get i = s.left.value ∧
    (fareyList lo).get j = s.right.value ∧ j.val = i.val+k

private def BandState.advance (lo : ℕ) (s : BandState) : BandState :=
  ⟨s.nextLeft, successorCoord lo s.left s.nextLeft,
    s.nextRight, successorCoord lo s.right s.nextRight⟩

private def BandState.advanceRight (lo : ℕ) (s : BandState) : BandState :=
  ⟨s.left,s.nextLeft,s.nextRight,successorCoord lo s.right s.nextRight⟩

private def BandState.canAdvance (s : BandState) : Prop :=
  s.nextLeft.numerator < s.nextLeft.denominator ∧
    s.nextRight.numerator < s.nextRight.denominator

private instance bandStateCanAdvanceDecidable (s : BandState) : Decidable s.canAdvance := by
  unfold BandState.canAdvance
  infer_instance

private lemma coord_lt_one {u : FareyCoord} (hu : 0 < u.denominator)
    (hp : u.numerator < u.denominator) : u.value < 1 := by
  unfold FareyCoord.value
  exact (div_lt_iff₀ (by exact_mod_cast hu)).mpr (by simpa using (show (u.numerator : ℚ) < u.denominator by exact_mod_cast hp))

private lemma BandState.invariant_advance {lo k : ℕ} {s : BandState}
    (hs : s.invariant lo k) (hcan : s.canAdvance) :
    (s.advance lo).invariant lo k := by
  obtain ⟨hl,hr,i,j,hi,hj,hk⟩ := hs
  obtain ⟨i',hi',hI⟩ := index_successor hl hi
  obtain ⟨j',hj',hJ⟩ := index_successor hr hj
  refine ⟨successor_adjacent hl (coord_lt_one hl.2.1.1 hcan.1),
    successor_adjacent hr (coord_lt_one hr.2.1.1 hcan.2), i',j', hi',hj',?_⟩
  omega

private def bandSeed (lo : ℕ) : ℕ → Option BandState
  | 0 => some ⟨⟨0,1⟩,⟨1,lo⟩,⟨0,1⟩,⟨1,lo⟩⟩
  | k+1 => do
    let s ← bandSeed lo k
    if s.nextRight.numerator < s.nextRight.denominator then
      some (s.advanceRight lo)
    else none

private lemma bandSeed_sound {lo k : ℕ} (hlo : 1 ≤ lo) {s : BandState}
    (hs : bandSeed lo k = some s) : s.invariant lo k ∧ s.left = ⟨0,1⟩ := by
  induction k generalizing s with
  | zero =>
    have he : s = ⟨⟨0,1⟩,⟨1,lo⟩,⟨0,1⟩,⟨1,lo⟩⟩ :=
      (Option.some.inj hs).symm
    subst s
    have ha := initial_adjacent hlo
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp (mem_fareyList.mpr (coord_farey ha.1))
    exact ⟨⟨ha,ha,i,i,hi,hi,by omega⟩,rfl⟩
  | succ k ih =>
    cases hb : bandSeed lo k with
    | none => simp [bandSeed,hb] at hs
    | some t =>
      simp only [bandSeed,hb] at hs
      change (if t.nextRight.numerator < t.nextRight.denominator then
        some (t.advanceRight lo) else none) = some s at hs
      split at hs
      · rename_i hc
        obtain ⟨⟨hl,hr,i,j,hi,hj,hJ⟩,hzero⟩ := ih hb
        obtain ⟨j',hj',hJ'⟩ := index_successor hr hj
        cases hs
        exact ⟨⟨hl, successor_adjacent hr (coord_lt_one hr.2.1.1 hc),
          i,j',hi,hj',by omega⟩,hzero⟩
      · contradiction

private lemma adj_cell_coordinates {lo : ℕ} {u v : FareyCoord}
    (h : FareyAdjacent lo u v) {x : ℚ} (hl : u.value ≤ x) (hr : x < v.value) :
    ∃ m k : ℕ, 1 ≤ m ∧ x.num = ((m*u.numerator+k*v.numerator : ℕ) : ℤ) ∧
      x.den = m*u.denominator+k*v.denominator := by
  have huQ : (0 : ℚ) < u.denominator := by exact_mod_cast h.1.1
  have hvQ : (0 : ℚ) < v.denominator := by exact_mod_cast h.2.1.1
  have hxQ : (0 : ℚ) < x.den := by exact_mod_cast x.pos
  rw [← x.num_div_den, FareyCoord.value, div_le_div_iff₀ huQ hxQ] at hl
  rw [← x.num_div_den, FareyCoord.value, div_lt_div_iff₀ hxQ hvQ] at hr
  let M : ℤ := v.numerator*(x.den : ℤ)-x.num*v.denominator
  let K : ℤ := x.num*u.denominator-u.numerator*(x.den : ℤ)
  have hL : (u.numerator : ℤ)*x.den ≤ x.num*u.denominator := by exact_mod_cast hl
  have hR : x.num*v.denominator < (v.numerator : ℤ)*x.den := by exact_mod_cast hr
  have hM : 0 < M := sub_pos.mpr hR
  have hK : 0 ≤ K := sub_nonneg.mpr hL
  have hDet : (v.numerator : ℤ)*u.denominator = (u.numerator : ℤ)*v.denominator+1 := by exact_mod_cast h.2.2.1
  refine ⟨M.toNat,K.toNat,by omega,?_,?_⟩
  · push_cast
    rw [Int.toNat_of_nonneg hM.le,Int.toNat_of_nonneg hK]
    dsimp [M,K]
    linear_combination -x.num*hDet
  · exact_mod_cast (show (x.den : ℤ) = ((M.toNat*u.denominator+K.toNat*v.denominator : ℕ) : ℤ) by
      push_cast
      rw [Int.toNat_of_nonneg hM.le,Int.toNat_of_nonneg hK]
      dsimp [M,K]
      linear_combination -(x.den : ℤ)*hDet)

private def elementaryLayer (a b d : ℕ) : ℕ :=
  let l := (a*d)/b+1
  let h := ((a+1)*d-1)/(b-1)
  ((List.range' l (h+1-l)).filter fun k => decide (k.Coprime d)).length

private def elementaryPrefix (a b : ℕ) : ℕ → ℕ
  | 0 => 0
  | d+1 => elementaryPrefix a b d + elementaryLayer a b (d+1)

private def elementaryGrid (n a b : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Finset.range n).sigma fun j => ((List.range' ((a*(j+1))/b+1)
    ((((a+1)*(j+1)-1)/(b-1))+1-((a*(j+1))/b+1))).filter
      (fun k => decide (k.Coprime (j+1)))).toFinset

private lemma elementaryGrid_card {n a b : ℕ} :
    (elementaryGrid n a b).card = elementaryPrefix a b n := by
  unfold elementaryGrid
  rw [Finset.card_sigma]
  induction n with
  | zero => simp [elementaryPrefix]
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,elementaryPrefix,elementaryLayer,List.toFinset_card_of_nodup]
    exact (List.nodup_range').filter _

private lemma elementaryPrefix_lower {a b : ℕ} (ha : 0 < a) (hab : a+2 ≤ b)
    {x : ℚ} (hnum : x.num = (a : ℤ)) (hden : x.den = b) (n : ℕ) :
    elementaryPrefix a b n ≤ betweenCount n x (elementaryEnd x) := by
  rw [← elementaryGrid_card]
  let f : (Σ _ : ℕ, ℕ) → ℚ := fun j => (j.2 : ℚ)/((j.1 : ℚ)+1)
  have hx : x = (a : ℚ)/b := by
    conv_lhs => rw [← x.num_div_den]
    rw [hnum,hden,Int.cast_natCast]
  have hey : elementaryEnd x = ((a : ℚ)+1)/((b-1 : ℕ) : ℚ) := by
    unfold elementaryEnd
    rw [hnum,hden, Int.cast_add,Int.cast_natCast,Int.cast_one,Int.cast_sub,Int.cast_natCast,Int.cast_one,
      Nat.cast_sub (by omega : 1 ≤ b),Nat.cast_one]
  have hB : (0 : ℚ) < b := by exact_mod_cast (show 0 < b by omega)
  have hB' : (0 : ℚ) < (b-1 : ℕ) := by exact_mod_cast (show 0 < b-1 by omega)
  have hE : elementaryEnd x ≤ 1 := by
    rw [hey,div_le_iff₀ hB',one_mul]
    have h : a+1 ≤ b-1 := by omega
    exact_mod_cast h
  have hnormal : ∀ t ∈ elementaryGrid n a b, (f t).num = (t.2 : ℤ) ∧ (f t).den = t.1+1 := by
    rintro ⟨j,k⟩ ht
    obtain ⟨_,hk⟩ := Finset.mem_sigma.mp ht
    have hg := (List.mem_filter.mp (List.mem_toFinset.mp hk)).2
    simp only [decide_eq_true_eq] at hg
    obtain ⟨hN,hD⟩ := rat_normal (p := (k : ℤ)) (q := (j : ℤ)+1) (by positivity)
      (by simpa only [← Int.natCast_succ,Int.natAbs_natCast] using hg)
    have he : ((k : ℤ) : ℚ)/(((j : ℤ)+1 : ℤ) : ℚ) = f ⟨j,k⟩ := by
      dsimp [f]
      push_cast
      rfl
    rw [he] at hN hD
    exact ⟨hN,by exact_mod_cast hD⟩
  apply Finset.card_le_card_of_injOn f
  · rintro ⟨j,k⟩ ht
    obtain ⟨hj,hk⟩ := Finset.mem_sigma.mp ht
    obtain ⟨hk,_⟩ := List.mem_filter.mp (List.mem_toFinset.mp hk)
    obtain ⟨hkL,hkR⟩ := List.mem_range'_1.mp hk
    set d := j+1
    let l := (a*d)/b+1
    let h := ((a+1)*d-1)/(b-1)
    change l ≤ k at hkL
    change k < l+(h+1-l) at hkR
    have hkR : k ≤ h := by omega
    have hlow : a*d < k*b := (Nat.div_lt_iff_lt_mul (by omega : 0 < b)).mp (by dsimp [l] at hkL; omega)
    have hhigh : k*(b-1) < (a+1)*d := by
      have hp := (Nat.le_div_iff_mul_le (by omega : 0 < b-1)).mp hkR
      have hpos := Nat.mul_pos (by omega : 0 < a+1) (by dsimp [d]; omega : 0 < d)
      omega
    have hd : (0 : ℚ) < ((j : ℚ)+1) := by positivity
    have hL : x < f ⟨j,k⟩ := by
      rw [hx]
      change (a : ℚ)/b < (k : ℚ)/((j : ℚ)+1)
      rw [div_lt_div_iff₀ hB hd]
      exact_mod_cast hlow
    have hR : f ⟨j,k⟩ < elementaryEnd x := by
      rw [hey]
      change (k : ℚ)/((j : ℚ)+1) < ((a : ℚ)+1)/((b-1 : ℕ) : ℚ)
      rw [div_lt_div_iff₀ hd hB']
      exact_mod_cast hhigh
    refine mem_betweenFinset.mpr ⟨⟨by dsimp [f]; positivity,hR.le.trans hE,?_⟩,hL,hR⟩
    rw [(hnormal _ ht).2]
    exact Nat.succ_le_of_lt (Finset.mem_range.mp hj)
  · intro t ht s hs he
    have h₁ := congrArg Rat.num he
    have h₂ := congrArg Rat.den he
    rw [(hnormal _ ht).1, (hnormal _ hs).1] at h₁
    rw [(hnormal _ ht).2, (hnormal _ hs).2] at h₂
    exact Sigma.ext (by omega) (heq_of_eq (by exact_mod_cast h₁))

private def testOrders (a b : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | fuel+1, n, prev =>
    let total := prev+elementaryLayer a b n
    decide (proposedGap n ≤ total) && testOrders a b fuel (n+1) total

private lemma testOrders_sound {a b m fuel n : ℕ} (hm : 0 < m)
    (hn₁ : m ≤ n) (hn₂ : n < m+fuel)
    (h : testOrders a b fuel m (elementaryPrefix a b (m-1)) = true) :
    proposedGap n ≤ elementaryPrefix a b n := by
  induction fuel generalizing m with
  | zero => omega
  | succ fuel ih =>
    have hE : elementaryPrefix a b (m-1)+elementaryLayer a b m = elementaryPrefix a b m := by
      have hm' : m-1+1 = m := by omega
      conv_rhs => rw [← hm']
      conv_rhs => rw [elementaryPrefix]
      simp only [hm']
    rw [testOrders,hE,Bool.and_eq_true,decide_eq_true_eq] at h
    by_cases he : n = m
    · simpa [he] using h.1
    · exact ih (m := m+1) (by omega) (by omega) (by omega) (by simpa using h.2)

private def testEndpoint (lo hi : ℕ) (right : FareyCoord) (a b : ℕ) : Bool :=
  if 0 < a ∧ a+2 ≤ b ∧ a.Coprime b ∧ b ≠ 2*a+1 ∧ b ≠ 2*a+2 ∧
      (a+1)*right.denominator ≤ right.numerator*(b-1) then
    let m := max lo b
    testOrders a b (hi+1-m) m (elementaryPrefix a b (m-1))
  else true

private lemma testEndpoint_sound {lo hi n : ℕ} {right : FareyCoord} (hR : 0 < right.denominator)
    (hl : lo ≤ n) (hh : n ≤ hi) {x y : ℚ} (hx : BadlyOrdered n x y)
    (hc₁ : 2*x.num-x.den ≠ -1) (hc₂ : 2*x.num-x.den ≠ -2)
    {a b : ℕ} (ha : x.num = a) (hb : x.den = b)
    (he : elementaryEnd x ≤ right.value)
    (htest : testEndpoint lo hi right a b = true) :
    proposedGap n ≤ betweenCount n x (elementaryEnd x) := by
  have ha₁ : 0 < a := by have h := bad_left_num_pos hx; omega
  have hAB : a+2 ≤ b := by
    have hY : y.num ≤ (y.den : ℤ) := by simpa [Rat.le_iff] using hx.2.1.2.1
    obtain ⟨_,_,_,hn,hd⟩ := hx
    omega
  have hg : a.Coprime b := by
    have hr := x.reduced
    simpa [ha,hb] using hr
  have hb' : (0 : ℚ) < (b-1 : ℕ) := by exact_mod_cast (show 0 < b-1 by omega)
  have hE : elementaryEnd x = ((a : ℚ)+1)/((b-1 : ℕ) : ℚ) := by
    unfold elementaryEnd
    rw [ha,hb, Int.cast_add,Int.cast_natCast,Int.cast_one,Int.cast_sub,Int.cast_natCast,Int.cast_one,
      Nat.cast_sub (by omega : 1 ≤ b),Nat.cast_one]
  rw [hE,FareyCoord.value,div_le_div_iff₀ hb' (by exact_mod_cast hR)] at he
  have hc₃ : (a+1)*right.denominator ≤ right.numerator*(b-1) := by exact_mod_cast he
  have htest0 : 0 < a ∧ a+2 ≤ b ∧ a.Coprime b ∧ b ≠ 2*a+1 ∧ b ≠ 2*a+2 ∧
      (a+1)*right.denominator ≤ right.numerator*(b-1) :=
    ⟨ha₁,hAB,hg,by omega,by omega,hc₃⟩
  rw [testEndpoint,if_pos htest0] at htest
  have hn : b ≤ n := by rw [← hb]; exact hx.1.2.2
  exact (testOrders_sound (show 0 < max lo b by omega) (by omega) (by omega) htest).trans
    (elementaryPrefix_lower ha₁ hAB ha hb n)

private def testCellCandidates (lo hi : ℕ) (u v r : FareyCoord) : Bool :=
  testEndpoint lo hi r u.numerator u.denominator &&
    ((List.range ((hi-u.denominator)/v.denominator)).all fun k0 =>
      let k := k0+1
      (List.range ((hi-k*v.denominator)/u.denominator)).all fun m0 =>
        let m := m0+1
        testEndpoint lo hi r (m*u.numerator+k*v.numerator) (m*u.denominator+k*v.denominator))

private lemma testCellCandidates_sound {lo hi n : ℕ} {u v r : FareyCoord}
    (huv : FareyAdjacent lo u v) (hR : 0 < r.denominator)
    (hl : lo ≤ n) (hh : n ≤ hi) {x y : ℚ} (hx : BadlyOrdered n x y)
    (hc₁ : 2*x.num-x.den ≠ -1) (hc₂ : 2*x.num-x.den ≠ -2)
    (hu : u.value ≤ x) (hv : x < v.value) (he : elementaryEnd x ≤ r.value)
    (htest : testCellCandidates lo hi u v r = true) :
    proposedGap n ≤ betweenCount n x (elementaryEnd x) := by
  obtain ⟨m,k,hm,ha,hb⟩ := adj_cell_coordinates huv hu hv
  have hbH := hx.1.2.2.trans hh
  rw [hb] at hbH
  unfold testCellCandidates at htest
  rw [Bool.and_eq_true] at htest
  have hu₀ := huv.1.1
  have hv₀ := huv.2.1.1
  by_cases hk : k = 0
  · subst k
    simp only [zero_mul,add_zero] at ha hb
    have hmPos : 0 < m := hm
    have hcop : (m*u.numerator).Coprime (m*u.denominator) := by
      have h := x.reduced
      rw [ha,hb,Int.natAbs_natCast] at h
      exact h
    have hd : m ∣ 1 := by
      rw [← hcop.gcd_eq_one]
      exact Nat.dvd_gcd (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _)
    have hm1 := Nat.dvd_one.mp hd
    simp only [hm1,one_mul] at ha hb
    exact testEndpoint_sound hR hl hh hx hc₁ hc₂ ha hb he htest.1
  have hkV : k ≤ (hi-u.denominator)/v.denominator := by
    apply (Nat.le_div_iff_mul_le hv₀).mpr
    have hu₁ := le_mul_of_one_le_left (show 0 ≤ u.denominator by omega) hm
    omega
  have hmU : m ≤ (hi-k*v.denominator)/u.denominator := by
    apply (Nat.le_div_iff_mul_le hu₀).mpr
    omega
  have ht := List.all_eq_true.mp htest.2 (k-1) (List.mem_range.mpr (by omega))
  have hk' : k-1+1 = k := by omega
  simp only [hk'] at ht
  have ht' := List.all_eq_true.mp ht (m-1) (List.mem_range.mpr (by omega))
  have hm' : m-1+1 = m := by omega
  simp only [hm'] at ht'
  exact testEndpoint_sound hR hl hh hx hc₁ hc₂ ha hb he ht'

private def BandState.outside (s : BandState) (hi : ℕ) : Prop :=
  (hi-2)*s.left.denominator < s.left.numerator*hi

private instance bandStateOutsideDecidable (s : BandState) (hi : ℕ) :
    Decidable (s.outside hi) := by
  unfold BandState.outside
  infer_instance

private def BandState.fastCell (s : BandState) (hi : ℕ) : Prop :=
  (hi-1)*s.right.numerator*s.left.denominator <
    ((hi-1)*s.left.numerator+s.left.numerator+s.left.denominator)*s.right.denominator

private instance bandStateFastCellDecidable (s : BandState) (hi : ℕ) :
    Decidable (s.fastCell hi) := by
  unfold BandState.fastCell
  infer_instance

private lemma left_elementary_gap {n hi : ℕ} (hHi : n ≤ hi) {x y : ℚ}
    (hx : BadlyOrdered n x y) (hH : 2 ≤ hi) :
    x+(1+x)/((hi-1 : ℕ) : ℚ) ≤ elementaryEnd x := by
  have hB := hx.2.2.2.2
  have hb : 1 ≤ x.den := x.pos
  have hd : (0 : ℚ) < ((x.den-1 : ℕ) : ℚ) := by
    exact_mod_cast (show 0 < x.den-1 by have hp := y.pos; omega)
  have hHi' : (0 : ℚ) < ((hi-1 : ℕ) : ℚ) := by exact_mod_cast (show 0 < hi-1 by omega)
  have hbH : x.den ≤ hi := hx.1.2.2.trans hHi
  have hratio : (1+x)/((hi-1 : ℕ) : ℚ) ≤ (1+x)/((x.den-1 : ℕ) : ℚ) := by
    apply div_le_div_of_nonneg_left (by linarith [hx.1.1]) hd
    exact_mod_cast (show x.den-1 ≤ hi-1 by omega)
  have he : x+(1+x)/((x.den-1 : ℕ) : ℚ) = elementaryEnd x := by
    unfold elementaryEnd
    rw [Int.cast_add,Int.cast_sub,Int.cast_natCast,Int.cast_one,Nat.cast_sub hb,Nat.cast_one]
    have hd' : (x.den : ℚ)-1 ≠ 0 := by rw [Nat.cast_sub hb,Nat.cast_one] at hd; linarith
    field_simp
    nlinarith [Rat.mul_den_eq_num x]
  rw [← he]
  linarith

private lemma fastCell_sound {lo hi k : ℕ} {s : BandState}
    (hs : s.invariant lo k) (hH : 2 ≤ hi) (hf : s.fastCell hi) :
    s.right.value < s.left.value+(1+s.left.value)/((hi-1 : ℕ) : ℚ) := by
  let U := ((s.left.denominator : ℕ) : ℚ)
  let V := ((s.right.denominator : ℕ) : ℚ)
  let H := ((hi-1 : ℕ) : ℚ)
  have hU : 0 < U := by dsimp [U]; exact_mod_cast hs.1.1.1
  have hV : 0 < V := by dsimp [V]; exact_mod_cast hs.2.1.1.1
  have hH' : 0 < H := by dsimp [H]; exact_mod_cast (show 0 < hi-1 by omega)
  have hF : H*(s.right.numerator : ℚ)*U <
      (H*(s.left.numerator : ℚ)+(s.left.numerator : ℚ)+U)*V := by
    unfold BandState.fastCell at hf
    dsimp [H,U,V]
    exact_mod_cast hf
  apply (mul_lt_mul_iff_right₀ (show 0 < U*V*H by positivity)).mp
  change (U*V*H)*((s.right.numerator : ℚ)/V) <
    (U*V*H)*((s.left.numerator : ℚ)/U+(1+(s.left.numerator : ℚ)/U)/H)
  calc
    _ = H*(s.right.numerator : ℚ)*U := by field_simp
    _ < (H*(s.left.numerator : ℚ)+(s.left.numerator : ℚ)+U)*V := hF
    _ = _ := by
      field_simp
      ring

private lemma band_count {lo k n : ℕ} (hn : lo ≤ n) {s : BandState}
    (hs : s.invariant lo k) {x e : ℚ}
    (hxr : x < s.nextLeft.value)
    (hR : s.right.value < e) : k ≤ betweenCount n x e := by
  by_cases hk : k = 0
  · omega
  obtain ⟨hl,hr,i,j,hi,hj,hK⟩ := hs
  have hij : i < j := by change i.val < j.val; omega
  have hL : s.left.value < s.right.value := by rw [← hi,← hj]; exact fareyList_get_lt hij
  have hRfarey := coord_farey hr.1
  have hJ : (insert s.right.value (betweenFinset lo s.left.value s.right.value)).card = k := by
    rw [Finset.card_insert_of_notMem (by simp [mem_betweenFinset]), ← betweenCount,
      ← hi,← hj, betweenCount_get]
    omega
  rw [← hJ]
  apply Finset.card_le_card
  intro w hw
  have h w (hW : IsFarey lo w) (hwL : s.left.value < w) (hwR : w ≤ s.right.value) :
      w ∈ betweenFinset n x e := by
    have hnxt : s.nextLeft.value ≤ w := by
      by_contra! hh
      exact adjacent_no_between hl hW ⟨hwL,hh⟩
    exact mem_betweenFinset.mpr ⟨⟨hW.1,hW.2.1,hW.2.2.trans hn⟩,hxr.trans_le hnxt,hwR.trans_lt hR⟩
  rw [Finset.mem_insert] at hw
  rcases hw with rfl | hw
  · exact h _ hRfarey hL le_rfl
  · obtain ⟨hW,hwL,hwR⟩ := mem_betweenFinset.mp hw
    exact h w hW hwL hwR.le

private def BandState.cellTest (s : BandState) (lo hi : ℕ) : Bool :=
  if s.fastCell hi then true else testCellCandidates lo hi s.left s.nextLeft s.right

private lemma cellTest_sound {lo hi k n : ℕ} {s : BandState} (hs : s.invariant lo k)
    (hH : 2 ≤ hi) (hn₁ : lo ≤ n) (hn₂ : n ≤ hi) (hK : proposedGap n ≤ k)
    {x y : ℚ} (hx : BadlyOrdered n x y)
    (hc₁ : 2*x.num-x.den ≠ -1) (hc₂ : 2*x.num-x.den ≠ -2)
    (hl : s.left.value ≤ x) (hr : x < s.nextLeft.value) (ht : s.cellTest lo hi = true) :
    proposedGap n ≤ betweenCount n x (elementaryEnd x) := by
  have hR : 0 < s.right.denominator := hs.2.1.1.1
  by_cases he : s.right.value < elementaryEnd x
  · exact hK.trans (band_count hn₁ hs hr he)
  have hN : ¬ s.fastCell hi := by
    intro hf
    apply he
    have hE := left_elementary_gap hn₂ hx hH
    have hh := fastCell_sound hs hH hf
    have hr : (0 : ℚ) ≤ ((hi-1 : ℕ) : ℚ) := by positivity
    have hdiv := div_le_div_of_nonneg_right (add_le_add (le_refl (1 : ℚ)) hl) hr
    exact hh.trans_le ((add_le_add hl hdiv).trans hE)
  rw [BandState.cellTest,if_neg hN] at ht
  exact testCellCandidates_sound hs.1 hR hn₁ hn₂ hx hc₁ hc₂ hl hr (le_of_not_gt he) ht

private def bandScan (lo hi : ℕ) : ℕ → BandState → Option BandState
  | 0, s => some s
  | fuel+1, s =>
    if s.outside hi then some s
    else if s.cellTest lo hi = true ∧ s.canAdvance then
      bandScan lo hi fuel (s.advance lo)
    else none

private lemma bandScan_invariant {lo hi k fuel : ℕ} {s t : BandState} (hs : s.invariant lo k)
    (ht : bandScan lo hi fuel s = some t) : t.invariant lo k := by
  induction fuel generalizing s with
  | zero => exact (Option.some.inj ht) ▸ hs
  | succ f ih =>
    rw [bandScan] at ht
    split at ht
    · exact (Option.some.inj ht) ▸ hs
    split at ht
    · rename_i _ hPass
      exact ih (BandState.invariant_advance hs hPass.2) ht
    · contradiction

private lemma bandScan_sound {lo hi k n fuel : ℕ} {s t : BandState} (hs : s.invariant lo k)
    (hH : 2 ≤ hi) (hn₁ : lo ≤ n) (hn₂ : n ≤ hi) (hK : proposedGap n ≤ k)
    {x y : ℚ} (hx : BadlyOrdered n x y)
    (hc₁ : 2*x.num-x.den ≠ -1) (hc₂ : 2*x.num-x.den ≠ -2)
    (ht : bandScan lo hi fuel s = some t) (hl : s.left.value ≤ x) :
    t.invariant lo k ∧ (t.left.value ≤ x ∨ proposedGap n ≤ betweenCount n x (elementaryEnd x)) := by
  induction fuel generalizing s with
  | zero =>
    have he : s = t := Option.some.inj ht
    subst t
    exact ⟨hs, Or.inl hl⟩
  | succ f ih =>
    rw [bandScan] at ht
    split at ht
    · have he : s = t := Option.some.inj ht
      subst t
      exact ⟨hs, Or.inl hl⟩
    split at ht
    · rename_i _ hPass
      have ht' := BandState.invariant_advance hs hPass.2
      by_cases hNext : s.nextLeft.value ≤ x
      · exact ih ht' ht hNext
      exact ⟨bandScan_invariant ht' ht,
        Or.inr (cellTest_sound hs hH hn₁ hn₂ hK hx hc₁ hc₂ hl (lt_of_not_ge hNext) hPass.1)⟩
    · contradiction

private lemma bandScan_append {lo hi f g : ℕ} {s t u : BandState}
    (hf : bandScan lo hi f s = some t) (hg : bandScan lo hi g t = some u) :
    bandScan lo hi (f+g) s = some u := by
  induction f generalizing s with
  | zero =>
    have hst : s = t := Option.some.inj hf
    subst t
    simpa only [zero_add] using hg
  | succ f ih =>
    rw [Nat.succ_add,bandScan]
    rw [bandScan] at hf
    split at hf
    · rename_i ho
      rw [if_pos ho]
      have hst : s = t := Option.some.inj hf
      subst t
      have hsu : s = u := by
        cases g with
        | zero => exact Option.some.inj hg
        | succ g => rw [bandScan,if_pos ho] at hg; exact Option.some.inj hg
      rw [hsu]
    · rename_i ho
      rw [if_neg ho]
      split at hf
      · rename_i ht
        rw [if_pos ht]
        exact ih hf
      · contradiction

private lemma outside_bad_left {lo k hi n : ℕ} {s : BandState}
    (hs : s.invariant lo k) (hH : 2 ≤ hi) (hn : n ≤ hi)
    {x y : ℚ} (hx : BadlyOrdered n x y) (hOut : s.outside hi) :
    x < s.left.value := by
  have hy : y.num ≤ (y.den : ℤ) := by simpa [Rat.le_iff] using hx.2.1.2.1
  have ha : (x.num : ℚ)+2 ≤ (x.den : ℚ) := by
    have hn := hx.2.2.2.1
    have hd := hx.2.2.2.2
    exact_mod_cast (show x.num+2 ≤ (x.den : ℤ) by omega)
  have hBn : (x.den : ℚ) ≤ hi := by exact_mod_cast hx.1.2.2.trans hn
  have hprod : (0 : ℚ) ≤ ((hi : ℚ) - x.den)*(1-x) :=
    mul_nonneg (sub_nonneg.mpr hBn) (sub_nonneg.mpr hx.1.2.1)
  have hh : x*(hi : ℚ) ≤ (hi : ℚ)-2 := by
    nlinarith [Rat.mul_den_eq_num x]
  let e : FareyCoord := ⟨hi-2,hi⟩
  have hl : e.value < s.left.value :=
    (coord_strict_lt (u := e) (v := s.left) (by dsimp [e]; omega) hs.1.1.1).mpr hOut
  have hU : x ≤ e.value := by
    unfold FareyCoord.value e
    rw [le_div_iff₀ (by exact_mod_cast (show 0 < hi by omega)), Nat.cast_sub hH, Nat.cast_ofNat]
    exact hh
  exact hU.trans_lt hl

private def testBandTarget (lo hi k : ℕ) : Bool :=
  (List.range' lo (hi+1-lo)).all (fun n => decide (proposedGap n ≤ k))

private lemma certified_band {lo hi k fuel : ℕ} {s t : BandState}
    (hLo : 1 ≤ lo) (hHi : 2 ≤ hi)
    (hSeed : bandSeed lo k = some s) (hScan : bandScan lo hi fuel s = some t)
    (hOut : t.outside hi) (hTarget : testBandTarget lo hi k = true)
    {n : ℕ} (hn₁ : lo ≤ n) (hn₂ : n ≤ hi) {x y : ℚ} (hb : BadlyOrdered n x y)
    (hc₁ : 2*x.num-x.den ≠ -1) (hc₂ : 2*x.num-x.den ≠ -2) :
    proposedGap n ≤ betweenCount n x y := by
  obtain ⟨hS,hL⟩ := bandSeed_sound hLo hSeed
  have hK : proposedGap n ≤ k := by
    unfold testBandTarget at hTarget
    have hN : n ∈ List.range' lo (hi+1-lo) := List.mem_range'_1.mpr ⟨hn₁,by omega⟩
    exact of_decide_eq_true (List.all_eq_true.mp hTarget n hN)
  have hL₀ : s.left.value ≤ x := by
    rw [hL]
    change (0 : ℚ)/1 ≤ x
    simpa only [zero_div] using hb.1.1
  obtain ⟨hT,hProof⟩ := bandScan_sound hS hHi hn₁ hn₂ hK hb hc₁ hc₂ hScan hL₀
  have hP := hProof.resolve_left (not_le_of_gt (outside_bad_left hT hHi hn₂ hb hOut))
  exact hP.trans (betweenCount_mono_right (elementaryEnd_le hb))

private def B (a b c d e f g h : ℕ) : BandState :=
  ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩,⟨g,h⟩⟩

private def bandChain (lo hi : ℕ) : BandState → List (ℕ × BandState) → Prop
  | _, [] => True
  | s, (f,t)::rest => bandScan lo hi f s = some t ∧ bandChain lo hi t rest

private def bandChainOut (s : BandState) : List (ℕ × BandState) → BandState
  | [] => s
  | (_,t)::rest => bandChainOut t rest

private lemma bandChain_sound {lo hi : ℕ} (s : BandState) (ch : List (ℕ × BandState))
    (hc : bandChain lo hi s ch) :
    ∃ fuel, bandScan lo hi fuel s = some (bandChainOut s ch) := by
  induction ch generalizing s with
  | nil => exact ⟨0,rfl⟩
  | cons entry rest ih =>
    obtain ⟨f,t⟩ := entry
    obtain ⟨g,hg⟩ := ih t hc.2
    exact ⟨f+g,bandScan_append hc.1 hg⟩

private lemma certified_band_chain {lo hi k : ℕ} {s : BandState} {ch : List (ℕ × BandState)}
    (hLo : 1 ≤ lo) (hHi : 2 ≤ hi) (hSeed : bandSeed lo k = some s)
    (hChain : bandChain lo hi s ch) (hOut : (bandChainOut s ch).outside hi)
    (hTarget : testBandTarget lo hi k = true)
    {n : ℕ} (hn₁ : lo ≤ n) (hn₂ : n ≤ hi) {x y : ℚ} (hb : BadlyOrdered n x y)
    (hc₁ : 2*x.num-x.den ≠ -1) (hc₂ : 2*x.num-x.den ≠ -2) :
    proposedGap n ≤ betweenCount n x y := by
  obtain ⟨_,hScan⟩ := bandChain_sound s ch hChain
  exact certified_band hLo hHi hSeed hScan hOut hTarget hn₁ hn₂ hb hc₁ hc₂

private def finitePhi (h : ℕ) : ℕ :=
  (1481470304758331573767649516511028997206578220637801291454409699853728590635025749779486564266756492840076931953305348468400762033445357859563129909265699125366284820998300886033439628213161493518385238890488378043195203383907706110432157134629301627810269235421498499021991563991612108070112295363001168881085855200564851574997144575470894081381999019010344250183904098345003704760122378270540588715743822448366079222943158830050115840 >>> (8*h)) % 256

private def finitePhiSum (h : ℕ) : ℕ :=
  (9144312335494331037035018884859511376537329295937840344643850293062582465266759878199217987096952480879026366590715106953543313958463927754895078240855265304131317931897469228917285406968305350757341651131085313195383972891607483545524842414245206345576924420721999579826071363943733500968551849701922147469724467720125691482167307341228290086456741003147989980626786779573458284317271175181809594160073429964785941208458703884096152842636504196367943878759667527516458035374848344972722348633355360085039011559414977478341460970306298291842544456167170161622309415850560608835257052736202426111645328944948406323770806593954210239823493695571449982520294552437530160379355706175091000547266237790026838341445772373456021645096286924214126137165120054157563106032824827271826496262430107703790622633164881965663220824259312674662130706336214903711301866203600678375456768 >>> (16*h)) % 65536

private def finiteWeightSum (h : ℕ) : ℕ :=
  (308595866683172639590273476886801569883939462485984976865142845524901349673214112861389684548354402047270208737714048971575781216993828269064210791845421190417064202983039675868583645093608452554135638121525495966089964587239461366009220650890040856700302639664994629892168498229187297193833459975158628089198244713286625753551993510949547467734808735468362562472356401212562527333203238830886195221037445713453237359255418032168030332626291985251865289930412735664753854798865581668150408217846940682359528621897250627196157453418564754341618008986959653329799244958219768304895945311643798990628714496592892878198420850429876872777660158863561817520605810720770980742579959178798122723521332332988358150576564362572800515817333681928363907310256081800863983924594179752733536825030482575349045283946180617786731618483476798327560207259751608165851384360050658924650112903322467023851401261797951265664054877170702581338133075652206652228094112217648806366937509532147703060457318967529384227959906668654977431693482071215385739300489649425067659930664090575091927414955624996013886188946086008456264313105600979534739501520784131331799383780390467073056713700893006904906315884816545954772112271362267424744647361996979361494535136697968232319010383851978023274592298007267690074064993064706567983671017472 >>> (24*h)) % 16777216

private def finiteDrift (h : ℕ) : ℕ :=
  (266553319799733244769815916710114185467841165735924919075163552671358118480713790615040300918933144770949016996344446555752726276007237516335294156477635865874559892829765891517291143431990403303346219409302563108040900447073909915518933061198500009720374940569700811292640317859708323507735476555692352727308436572335556427071116617261679750327861728920542375779665067987566170587763474486889229946473863969225269849906070318836727143675372732899164113275244183488407464739993017408755561094972731330688803283947420292983841607199296549492072565467325262895920187839595613713525414894272465547196797847482785574000066398473998691359888223802895535640022878180623682463918487878086476120819210586092661219297102244274979341097464080737769343867644480914602285182301885053275349778014641224784897020521159080747009527527372698992951731357170680091090936284345405278257152 >>> (16*h)) % 65536

private def finiteErrorSum (h : ℕ) : ℕ :=
  (102340570557299665026800569278648067843125325690200028922218128229826578728159513483956383426420862945068586283242354895600918886569090641145145736132421721743658437617110881668312451150290874067008053991263632197419437096773542987062982404147324561672457846881133532758098680135518231732313376844007779306213166821150410984668290983261396911488573754767960605444523407472727067617671759798389975602479322657436223899515249307502382204672600915735475621927418026125501972742044620395135758682301906207930093198370901085377934867169111982540673551868732076093044921602025098845630727118368461232876285763649955462421238952011493219295856364561405262328765157445802883656392178211950354132137040393916665011019462292250993327757262811129756124840181928314409836230139965250857390989587451622643177671864780494097519339472610312176724834776734635359931632786380349774760796946845639981583973480733640583836478530375415427005155083834741811852126536180717657353881371170355695410557338946515485903268414423363502094502990997341347395315670036845978291680381273497185089311282755311178044136794582405616378398295829294085697175234362485680735991970026348155007946364351008270761766425241424582523599483564995996913092143101126198621525988902552640067677311320091592550244578411512393609254732094826858518753050624 >>> (24*h)) % 16777216

private def finiteIncrement (h : ℕ) : ℕ :=
  (428253273181022696918983401579077963889146849458540580589094508229958191639080584566101759874167921999997903188338095313577473941101492968878533273006216832197120099486637611089973940001739896586410940218241682290926574448750513090707342178188874178894734568216413069629915498021771300546422066200827057185596789998207127914040750124520573209472821702431998718182907794133133243542220330700855519767292560140921043916977078342582295133249936994563746391945449862364764597133778858772180976899317405153539719106079560696772299659890993779449091522463422674391012291647424463565280958412810061553705755811374321588212612409693023844659137732451502555926895472252310226681546111353582842358439562616456158085254430737897673044449199079815972961194953618769506137115956121727544260074927098032732932133058245455069197262052135060142517461046855766749946017095990662987776 >>> (16*h)) % 65536

private def finiteIncrementSum (h : ℕ) : ℕ :=
  (152373368590129718330938557051966978372819226240038598022035394557281099677855372928388487996441917544835411964424203853427922685384026441226828448128553020344523962012072455513077461417544439436470599867493838814880182631536526141775346768593372437579695071160995685812220055726293833176766914562914085978570865973302815710116281867292547218904817538501569675368976175617359564691593748607487360228051053257067535670792287188859994461321950702446648124088611199717345202594899325638097404273348417903795318129115686815654867517704144181882133696138305414770067427952913441905717445728665751981979807464352536223092558092850290080943651470959772978323180588321002570393150540657267951510279733052635085134170119159628604924934501832182793581204387832907835600384590764961062378045172790962320739359629233426483659675558545407745845286469825411454252509815585035083483613480937078505223164532244963817385386668374906301116973808587633257217845297921008221322703171681939377423330967202724830160345211277550909706082178875055171308325706172495336332250353082483709784387621691882147599059643683885067289182237116775776073485329860556402904384856538775888717095969057003171521455758461663636346297414475971284610406844758452960027770316006017399496451865170450218463949267190219666681953591341457895925565358080 >>> (24*h)) % 16777216

private def directError (h : ℕ) : ℕ :=
  (10000*smallErrorNumerator h+h-1)/h

private def directErrorPrefix (H : ℕ) : ℕ :=
  ∑ h ∈ Finset.Icc 1 H, directError h

private def scaledWeightSum (H : ℕ) : ℕ :=
  ∑ h ∈ Finset.Icc 1 H, 100000*Nat.totient h/h

private def checkFiniteRow (h : ℕ) : Bool :=
  let p := totientFast h h
  let d := smallErrorNumerator h-p
  decide (finitePhi h = p ∧ finiteDrift h = d ∧
      finitePhiSum h = finitePhiSum (h-1)+p ∧
      finiteWeightSum h = finiteWeightSum (h-1)+100000*p/h ∧
      finiteErrorSum h = finiteErrorSum (h-1)+directError h)

private def unitQuadratic (m : ℕ) : Prop :=
  let c := ((100000*finitePhi (m+1)/(m+1) : ℕ) : ℤ)-(finiteIncrement m : ℤ)
  let l := (100000 : ℤ)*finitePhiSum m
  let r := (100000 : ℤ)*finitePhiSum (m+1)
  GoodQuadratic c (c*(2*(m : ℤ)+1)+l-r)
    (c*(m : ℤ)*((m : ℤ)+1)+l*((m : ℤ)+1)-r*(m : ℤ))

private instance unitQuadratic_decidable (m : ℕ) : Decidable (unitQuadratic m) := by
  unfold unitQuadratic
  infer_instance

private def checkUnitRow (m : ℕ) : Bool :=
  decide (unitQuadratic m ∧ finiteIncrementSum (m+1)=finiteIncrementSum m+finiteIncrement m)

private def finiteRowOK (h : ℕ) : Prop := checkFiniteRow h = true
private def unitRowOK (h : ℕ) : Prop := checkUnitRow h = true

private lemma directError_bound {h : ℕ} (hh : 0 < h) : DiscrepancyBound h ((directError h : ℚ)/10000) := by
  have hx : 10000*smallErrorNumerator h ≤ directError h*h := by
    unfold directError
    have hd := Nat.mod_lt (10000*smallErrorNumerator h+h-1) hh
    have ht := Nat.div_add_mod (10000*smallErrorNumerator h+h-1) h
    rw [Nat.mul_comm h] at ht
    omega
  have hq : (0 : ℚ) < h := by exact_mod_cast hh
  have hx' : (10000 : ℚ)*(smallErrorNumerator h : ℚ) ≤
      (directError h : ℚ)*(h : ℚ) := by exact_mod_cast hx
  have hbound : (smallErrorNumerator h : ℚ)/(h : ℚ) ≤ (directError h : ℚ)/10000 := by
    apply (div_le_div_iff₀ hq (by norm_num : (0 : ℚ) < 10000)).mpr
    linarith
  intro A B hAB
  exact (smallError_discrepancy hh A B hAB).trans hbound

private lemma sum_one_to_next (f : ℕ → ℕ) (h : ℕ) :
    (∑ j ∈ Finset.Icc 1 (h+1), f j) = (∑ j ∈ Finset.Icc 1 h, f j)+f (h+1) := by
  rw [show Finset.Icc 1 (h+1) = insert (h+1) (Finset.Icc 1 h) by
    ext i
    simp only [Finset.mem_Icc,Finset.mem_insert]
    omega]
  rw [Finset.sum_insert (by simp),add_comm]

private lemma finiteSums_correct {h : ℕ} (hH : h ≤ 180)
    (hAll : ∀ m : ℕ, 0 < m → m ≤ 180 → finiteRowOK m) :
    finitePhiSum h = phiTotal h ∧ finiteWeightSum h = scaledWeightSum h ∧
      finiteErrorSum h = directErrorPrefix h := by
  induction h with
  | zero => simp [finitePhiSum,finiteWeightSum,finiteErrorSum,phiTotal,scaledWeightSum,directErrorPrefix]
  | succ h ih =>
    have hw := hAll (h+1) (by omega) hH
    change checkFiniteRow (h+1) = true at hw
    unfold checkFiniteRow at hw
    simp only [Nat.add_sub_cancel, decide_eq_true_eq, totientFast_eq (by omega : h+1 ≤ h+1+1)] at hw
    obtain ⟨hφ,hW,hE⟩ := ih (by omega)
    refine ⟨?_, ?_, ?_⟩
    · rw [hw.2.2.1,hφ,phiTotal_succ]
    · rw [hw.2.2.2.1,hW]
      exact (sum_one_to_next (fun h => 100000*Nat.totient h/h) h).symm
    · rw [hw.2.2.2.2,hE]
      exact (sum_one_to_next directError h).symm

private lemma finitePhiDrift_correct {h : ℕ}
    (hGood : finiteRowOK h) :
    finitePhi h = Nat.totient h ∧
      finiteDrift h = ((driftRange h).2-(driftRange h).1).toNat := by
  change checkFiniteRow h = true at hGood
  unfold checkFiniteRow at hGood
  simp only [decide_eq_true_eq] at hGood
  refine ⟨hGood.1.trans (totientFast_eq (by omega)),?_⟩
  rw [hGood.2.1,smallErrorNumerator_eq,Nat.add_sub_cancel]

private lemma exactUnitBound {m : ℕ} {x : ℚ}
    (hm : 1 ≤ m) (hL : (m : ℚ) ≤ x) (hR : x ≤ (m : ℚ)+1)
    (hP : finitePhi (m+1) = Nat.totient (m+1))
    (hT : finitePhiSum m = phiTotal m) (hT' : finitePhiSum (m+1) = phiTotal (m+1))
    (hCheck : unitRowOK m) :
    (finiteIncrement m : ℚ)/100000 ≤ profile (x+1)-profile x := by
  have hm' : (1 : ℚ) ≤ m := by exact_mod_cast hm
  have hx : 0 < x := by linarith
  have hx' : 0 < x+1 := by linarith
  change checkUnitRow m = true at hCheck
  simp only [checkUnitRow,decide_eq_true_eq] at hCheck
  let j := 100000*finitePhi (m+1)/(m+1)
  let c : ℤ := (j : ℤ)-finiteIncrement m
  let L : ℤ := 100000*finitePhiSum m
  let U : ℤ := 100000*finitePhiSum (m+1)
  have hc : GoodQuadratic c (c*(2*(m : ℤ)+1)+L-U)
      (c*(m : ℤ)*((m : ℤ)+1)+L*((m : ℤ)+1)-U*(m : ℤ)) := hCheck.1
  have hp := goodQuadratic_sound hc (show 0 ≤ x-(m : ℚ) by linarith)
    (show x-(m : ℚ) ≤ 1 by linarith)
  push_cast at hp
  have hh : (0 : ℚ) ≤ (c : ℚ)*x*(x+1)+(L : ℚ)*(x+1)-(U : ℚ)*x := by
    nlinarith only [hp]
  have hQ : (0 : ℚ) ≤ (c : ℚ)+(L : ℚ)/x-(U : ℚ)/(x+1) := by
    apply (mul_nonneg_iff_of_pos_right (mul_pos hx hx')).mp
    calc
      _ = (c : ℚ)*x*(x+1)+(L : ℚ)*(x+1)-(U : ℚ)*x := by field_simp
      _ ≥ 0 := hh
  have hj := Nat.div_mul_le_self (100000*finitePhi (m+1)) (m+1)
  have hJ : (j : ℚ) ≤ 100000*((Nat.totient (m+1) : ℚ)/((m : ℚ)+1)) := by
    have hv : (0 : ℚ) < (m : ℚ)+1 := by positivity
    have hh : (j : ℚ)*((m : ℚ)+1) ≤ 100000*(Nat.totient (m+1) : ℚ) := by
      dsimp [j]
      rw [hP] at hj ⊢
      exact_mod_cast hj
    rw [← mul_div_assoc]
    exact (le_div_iff₀ hv).mpr hh
  dsimp [c,L,U] at hQ
  push_cast at hQ
  rw [hT,hT'] at hQ
  rw [profile_diff_unit hx hL hR]
  have he : (phiTotal (m+1) : ℚ)/((m : ℚ)+1)-(phiTotal m : ℚ)/((m : ℚ)+1) =
      (Nat.totient (m+1) : ℚ)/((m : ℚ)+1) := by
    rw [phiTotal_succ,Nat.cast_add,add_div]
    ring
  have hsub : (phiTotal m : ℚ)*(1/x-1/((m : ℚ)+1))+
      (phiTotal (m+1) : ℚ)*(1/((m : ℚ)+1)-1/(x+1)) =
      (Nat.totient (m+1) : ℚ)/((m : ℚ)+1)+(phiTotal m : ℚ)/x-(phiTotal (m+1) : ℚ)/(x+1) := by
    linarith [show (phiTotal m : ℚ)*(1/x-1/((m : ℚ)+1)) = (phiTotal m : ℚ)/x-(phiTotal m : ℚ)/((m : ℚ)+1) by ring,
      show (phiTotal (m+1) : ℚ)*(1/((m : ℚ)+1)-1/(x+1)) =
        (phiTotal (m+1) : ℚ)/((m : ℚ)+1)-(phiTotal (m+1) : ℚ)/(x+1) by ring]
  rw [hsub]
  have hQ' : (0 : ℚ) ≤ (j : ℚ)-(finiteIncrement m : ℚ)+
      100000*((phiTotal m : ℚ)/x)-100000*((phiTotal (m+1) : ℚ)/(x+1)) := by
    simpa only [mul_div_assoc] using hQ
  linarith

private def ceilQuotient (a b : ℕ) : ℕ := (a+b-1)/b

private def driftWindowCredit (h D : ℕ) : ℕ :=
  let p := finitePhi h
  max ((D/h)*p) (ceilQuotient (D*p-finiteDrift h) h)

private lemma driftWindowCredit_le {h start : ℕ} (hh : 0 < h) (hrow : finiteRowOK h) (D : ℕ) :
    driftWindowCredit h D ≤ residueCount h start D := by
  obtain ⟨hp,hd⟩ := finitePhiDrift_correct hrow
  have hbase : (D/h)*Nat.totient h ≤ residueCount h start D := by
    rw [residueCount_mod_div]
    omega
  have he := (abs_le.mp (residueCount_drift_bound hh start D)).1
  let C := residueCount h start D
  let P := Nat.totient h
  let E := ((driftRange h).2-(driftRange h).1).toNat
  change -((E : ℚ)/(h : ℚ)) ≤ (C : ℚ)-totientWeight h*(D : ℚ) at he
  have hQ : (0 : ℚ) < h := by exact_mod_cast hh
  have hM := mul_le_mul_of_nonneg_right he hQ.le
  have hT : (D : ℚ)*(P : ℚ) ≤ (C : ℚ)*(h : ℚ)+(E : ℚ) := by
    unfold totientWeight at hM
    change -(↑E / ↑h)*(h : ℚ) ≤ ((C : ℚ)-(P : ℚ)/(h : ℚ)*(D : ℚ))*(h : ℚ) at hM
    field_simp [hQ.ne'] at hM
    nlinarith only [hM]
  have ht : D*P ≤ C*h+E := by exact_mod_cast hT
  unfold driftWindowCredit
  rw [hp,hd]
  refine max_le hbase ?_
  change ceilQuotient (D*P-E) h ≤ C
  unfold ceilQuotient
  apply Nat.lt_succ_iff.mp
  apply (Nat.div_lt_iff_lt_mul hh).mpr
  rw [Nat.succ_mul]
  omega

private lemma driftWindowCredit_lower {h D : ℕ} (hh : 0 < h) (hrow : finiteRowOK h)
    {A B : ℚ} (hD : (D : ℚ) < B-A) :
    driftWindowCredit h D ≤ (primitiveWindow h A B).card := by
  have hCeil : (D : ℤ) ≤ ⌈B⌉-⌊A⌋-1 := by
    have hh' : (D : ℚ) < (⌈B⌉ : ℚ)-(⌊A⌋ : ℚ) := by linarith [Int.le_ceil B, Int.floor_le A]
    have hh' : (D : ℤ) < ⌈B⌉-⌊A⌋ := by exact_mod_cast hh'
    omega
  have hD' : D ≤ (⌈B⌉-⌊A⌋-1).toNat := by omega
  rw [primitiveWindow_residues hh]
  exact (driftWindowCredit_le hh hrow D).trans (residueCount_mono hD')

private def movingLayerWidth (h : ℕ) (X w : ℚ) : ℚ :=
  (if X ≤ (h : ℚ) then 1 else (h : ℚ)/X) - (h : ℚ)/(X+w)

private lemma movingLayerWidth_monotone_left {h : ℕ} {x y w : ℚ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hY : y ≤ h) (hw : 0 < w) :
    movingLayerWidth h x w ≤ movingLayerWidth h y w := by
  rw [movingLayerWidth, movingLayerWidth,if_pos (hxy.trans hY),if_pos hY]
  have he := div_le_div_of_nonneg_left (show (0 : ℚ) ≤ h by positivity)
    (show 0 < x+w by linarith) (show x+w ≤ y+w by linarith)
  linarith

private lemma movingLayerWidth_rhs {h : ℕ} {x w : ℚ} (hx : 0 < x) (hw : 0 < w)
    (he : (h : ℚ) ≤ x) : movingLayerWidth h x w = (h : ℚ)*w/(x*(x+w)) := by
  unfold movingLayerWidth
  rcases he.lt_or_eq with hl | heq
  · rw [if_neg (not_le_of_gt hl)]
    field_simp
    ring
  · rw [if_pos heq.ge,heq]
    field_simp
    ring

private lemma movingLayerWidth_monotone_right {h : ℕ} (hh : 0 < h) {x y w : ℚ}
    (hx : (h : ℚ) ≤ x) (hxy : x ≤ y) (hw : 0 < w) :
    movingLayerWidth h y w ≤ movingLayerWidth h x w := by
  have hH : (0 : ℚ) < h := by exact_mod_cast hh
  have hX : 0 < x := hH.trans_le hx
  have hY : 0 < y := hX.trans_le hxy
  rw [movingLayerWidth_rhs hX hw hx, movingLayerWidth_rhs hY hw (hx.trans hxy)]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul hxy (by linarith) (by positivity) hY.le)

private lemma movingLayerWidth_minimum {h : ℕ} (hh : 0 < h) {l u x w : ℚ}
    (hl : 0 ≤ l) (hlx : l ≤ x) (hxu : x ≤ u) (hw : 0 < w) :
    min (movingLayerWidth h l w) (movingLayerWidth h u w) ≤ movingLayerWidth h x w := by
  by_cases he : x ≤ (h : ℚ)
  · exact (min_le_left ..).trans (movingLayerWidth_monotone_left hl hlx he hw)
  · exact (min_le_right ..).trans (movingLayerWidth_monotone_right hh (le_of_not_ge he) hxu hw)

private lemma movingLayerWidth_positive {h : ℕ} (hh : 0 < h) {x w : ℚ}
    (hx : 0 ≤ x) (hw : 0 < w) (he : (h : ℚ) < x+w) :
    0 < movingLayerWidth h x w := by
  by_cases hL : x ≤ (h : ℚ)
  · unfold movingLayerWidth
    rw [if_pos hL]
    have hratio := (div_lt_iff₀ (show 0 < x+w by linarith)).mpr
      (by simpa using he : (h : ℚ) < 1*(x+w))
    linarith
  · have hX : 0 < x := (show (0 : ℚ) < h by exact_mod_cast hh).trans (lt_of_not_ge hL)
    rw [movingLayerWidth_rhs hX hw (le_of_not_ge hL)]
    positivity

private def integerLayerWidth (n q h t w : ℕ) : ℕ :=
  let e := t+16*w
  if e ≤ 16*h then 0
  else if t ≤ 16*h then
    (n*(e-16*h)-1)/(q*e)
  else (n*h*w*256-1)/(q*t*e)

private lemma fraction_down {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (((a-1)/b : ℕ) : ℚ) < (a : ℚ)/(b : ℚ) := by
  apply (lt_div_iff₀ (by exact_mod_cast hb)).mpr
  have ht := Nat.div_mul_le_self (a-1) b
  exact_mod_cast (show ((a-1)/b)*b < a by omega)

private lemma integerLayerWidth_lower {n q h t w : ℕ} (hn : 0 < n) (hq : 0 < q)
    (hh : 0 < h) (hw : 0 < w) (he : 16*h < t+16*w) :
    (integerLayerWidth n q h t w : ℚ) <
      ((n : ℚ)/(q : ℚ))*movingLayerWidth h ((t : ℚ)/16) w := by
  let e := t+16*w
  have he' : 16*h < e := he
  have heQ : (16 : ℚ)*(h : ℚ) < (e : ℚ) := by exact_mod_cast he'
  have hwQ : (0 : ℚ) < w := by exact_mod_cast hw
  have heP : 0 < e := by omega
  have hePos : (0 : ℚ) < (e : ℚ) := by exact_mod_cast heP
  have hq' : (0 : ℚ) < q := by exact_mod_cast hq
  have heq : (e : ℚ) = (t : ℚ)+16*(w : ℚ) := by dsimp[e]; push_cast; rfl
  unfold integerLayerWidth
  change (↑(if e ≤ 16*h then 0 else if t ≤ 16*h then (n*(e-16*h)-1)/(q*e)
      else (n*h*w*256-1)/(q*t*e)) : ℚ) <
    ((n : ℚ)/(q : ℚ))*movingLayerWidth h ((t : ℚ)/16) w
  rw [if_neg (not_le.mpr he')]
  by_cases hT : t ≤ 16*h
  · have hT' : (t : ℚ)/16 ≤ (h : ℚ) := by
      have h : (t : ℚ) ≤ 16*(h : ℚ) := by exact_mod_cast hT
      linarith
    rw [if_pos hT,movingLayerWidth,if_pos hT']
    refine (fraction_down (Nat.mul_pos hn (by omega : 0 < e-16*h)) (Nat.mul_pos hq heP)).trans_eq ?_
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub he'.le]
    push_cast
    have hf : (t : ℚ)/16+(w : ℚ) ≠ 0 := by positivity
    rw [heq]
    field_simp
  · have hT' : (h : ℚ) < (t : ℚ)/16 := by
      have h : (16 : ℚ)*(h : ℚ) < (t : ℚ) := by exact_mod_cast (not_le.mp hT)
      linarith
    have hTpos : 0 < t := by omega
    have hqT : (0 : ℚ) < (t : ℚ) := by exact_mod_cast hTpos
    rw [if_neg hT,movingLayerWidth_rhs (by positivity) hwQ hT'.le]
    refine (fraction_down (by positivity : 0 < n*h*w*256) (by positivity : 0 < q*t*e)).trans_eq ?_
    push_cast
    rw [heq]
    field_simp
    ring

private def periodSumTerm (n q w l u h : ℕ) : ℕ :=
  driftWindowCredit h (min (integerLayerWidth n q h l w) (integerLayerWidth n q h u w))

private def periodSum (n q w l u : ℕ) : ℕ → ℕ
  | 0 => 0
  | h+1 => periodSum n q w l u h + periodSumTerm n q w l u (h+1)

private lemma periodSum_eq (n q w l u H : ℕ) :
    periodSum n q w l u H = ∑ h ∈ Finset.Icc 1 H, periodSumTerm n q w l u h := by
  induction H with
  | zero => simp [periodSum]
  | succ H ih => rw [periodSum,ih,sum_one_to_next]

private lemma period_layer_lower {n m q w l u h : ℕ} (hn : 0 < n) (hnm : n ≤ m)
    (hq : 0 < q) (hw : 0 < w) (hh : 0 < h) (hr : finiteRowOK h)
    (he : 16*h < l+16*w) {X : ℚ} (hl : (l : ℚ)/16 ≤ X) (hu : X ≤ (u : ℚ)/16)
    (s ε : ℤ) :
    periodSumTerm n q w l u h ≤ (slopeLayer m q s ε h X (X+w)).card := by
  have hwQ : (0 : ℚ) < w := by exact_mod_cast hw
  have hL : (0 : ℚ) ≤ (l : ℚ)/16 := by positivity
  have hN : (0 : ℚ) ≤ n := by positivity
  have hM : (0 : ℚ) ≤ m := by positivity
  have hdQ : (0 : ℚ) < q := by exact_mod_cast hq
  have hX := hL.trans hl
  have hY : 0 < X+(w : ℚ) := by linarith
  have hE : (h : ℚ) < (l : ℚ)/16+(w : ℚ) := by
    have heQ : (16 : ℚ)*h < (l : ℚ)+16*(w : ℚ) := by exact_mod_cast he
    linarith
  have hEX : (h : ℚ) < X+(w : ℚ) := by linarith
  have hLU : l ≤ u := by
    have hLU' : (l : ℚ) ≤ u := by linarith
    exact_mod_cast hLU'
  have hEU : 16*h < u+16*w := by omega
  have hA := integerLayerWidth_lower hn hq hh hw he
  have hB := integerLayerWidth_lower hn hq hh hw hEU
  let D := min (integerLayerWidth n q h l w) (integerLayerWidth n q h u w)
  have hC := movingLayerWidth_minimum hh hL hl hu hwQ
  have hD : (D : ℚ) < ((n : ℚ)/(q : ℚ))*movingLayerWidth h X w := by
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left hC (by positivity))
    have hD₁ : (D : ℚ) ≤ integerLayerWidth n q h l w := by
      exact_mod_cast (min_le_left (integerLayerWidth n q h l w) (integerLayerWidth n q h u w))
    have hD₂ : (D : ℚ) ≤ integerLayerWidth n q h u w := by
      exact_mod_cast (min_le_right (integerLayerWidth n q h l w) (integerLayerWidth n q h u w))
    rcases le_total (movingLayerWidth h ((l : ℚ)/16) w) (movingLayerWidth h ((u : ℚ)/16) w) with hl' | hu'
    · rw [min_eq_left hl']
      exact hD₁.trans_lt hA
    · rw [min_eq_right hu']
      exact hD₂.trans_lt hB
  have hlower : (n : ℚ)/(q : ℚ) ≤ (m : ℚ)/(q : ℚ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hnm) hdQ.le
  have hW := movingLayerWidth_positive hh hX hwQ hEX
  have hU : (m : ℚ)*(if X ≤ (h : ℚ) then 1 else (h : ℚ)/X) ≤ slopeLayerUpper m h X := by
    unfold slopeLayerUpper
    by_cases h0 : X = 0
    · rw [h0,if_pos rfl,if_pos (by positivity)]
      linarith
    rw [if_neg h0]
    have hxP : 0 < X := hX.lt_of_ne (Ne.symm h0)
    by_cases hE : X ≤ (h : ℚ)
    · rw [if_pos hE,mul_one]
      apply le_min (by linarith)
      refine (le_div_iff₀ hxP).mpr ?_
      exact mul_le_mul_of_nonneg_left hE hM
    · rw [if_neg hE,← mul_div_assoc]
      refine le_min ?_ le_rfl
      exact ((div_le_iff₀ hxP).mpr (mul_le_mul_of_nonneg_left (le_of_not_ge hE) hM)).trans (by linarith)
  have hWindow : ((m : ℚ)/(q : ℚ))*movingLayerWidth h X w ≤
      (slopeLayerUpper m h X - (s*(ε*(h : ℤ)) : ℤ))/q -
        (((m : ℚ)*h/(X+(w : ℚ)) - (s*(ε*(h : ℤ)) : ℤ))/q) := by
    let Z := if X ≤ (h : ℚ) then 1 else (h : ℚ)/X
    let T := (m : ℚ)*h/(X+(w : ℚ))
    let R : ℚ := (s*(ε*(h : ℤ)) : ℤ)
    change (m : ℚ)/(q : ℚ)*(Z-(h : ℚ)/(X+(w : ℚ))) ≤
      (slopeLayerUpper m h X-R)/q-(T-R)/q
    calc
      _ = ((m : ℚ)*Z-T)/q := by dsimp [T]; ring
      _ ≤ (slopeLayerUpper m h X-T)/q :=
        div_le_div_of_nonneg_right (sub_le_sub_right hU T) hdQ.le
      _ = _ := by ring
  exact driftWindowCredit_lower hh hr
    (hD.trans_le ((mul_le_mul_of_nonneg_right hlower hW.le).trans hWindow))

private lemma period_wedge_lower {n m q w l u : ℕ} (hn : 0 < n) (hnm : n ≤ m) (hw : 0 < w)
    {x y z : ℚ} (hQ : z.den = q) (hx : 0 ≤ x) (hy : y ≤ 1)
    {r s ε : ℤ} (hBez : (z.den : ℤ)*r-z.num*s=1) (hε : ε = 1 ∨ ε = -1)
    {X : ℚ} (hl : (l : ℚ)/16 ≤ X) (hu : X ≤ (u : ℚ)/16)
    (hXL : scaledSlope m z x ≤ (if ε = 1 then X else -(X+w)))
    (hYR : (if ε = 1 then X+w else -X) ≤ scaledSlope m z y)
    (hRows : ∀ h : ℕ, 0 < h → 16*h < l+16*w → finiteRowOK h) :
    periodSum n q w l u ((l+16*w-1)/16) ≤ betweenCount m x y := by
  have hX : 0 ≤ X := (by positivity : 0 ≤ (l : ℚ)/16).trans hl
  have hwQ : (0 : ℚ) < w := by exact_mod_cast hw
  let H := (l+16*w-1)/16
  have hm : 0 < m := hn.trans_le hnm
  have hQ' : 0 < q := hQ ▸ z.pos
  rw [periodSum_eq]
  have h := slopeLayers_lower hm hx hy hBez hε hX (show X < X+(w : ℚ) by linarith)
    hXL hYR (Finset.Icc 1 H) (fun h hh => (Finset.mem_Icc.mp hh).1)
  refine le_trans (Finset.sum_le_sum fun e he => ?_) h
  obtain ⟨he₀,heH⟩ := Finset.mem_Icc.mp he
  have hePos : 16*e < l+16*w := by omega
  rw [hQ]
  exact period_layer_lower hn hnm hQ' hw he₀ (hRows e he₀ hePos) hePos hl hu s ε

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 16000 in
private lemma finiteRows_1 : (List.range' 1 24).all checkFiniteRow = true := by decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 16000 in
private lemma finiteRows_25 : (List.range' 25 24).all checkFiniteRow = true := by decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 16000 in
private lemma finiteRows_49 : (List.range' 49 24).all checkFiniteRow = true := by decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 16000 in
private lemma finiteRows_73 : (List.range' 73 24).all checkFiniteRow = true := by decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 16000 in
private lemma finiteRows_97 : (List.range' 97 24).all checkFiniteRow = true := by decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 16000 in
private lemma finiteRows_121 : (List.range' 121 24).all checkFiniteRow = true := by decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 16000 in
private lemma finiteRows_145 : (List.range' 145 24).all checkFiniteRow = true := by decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 16000 in
private lemma finiteRows_169 : (List.range' 169 12).all checkFiniteRow = true := by decide +kernel

private lemma checked_rows {h : ℕ} (hh : 0 < h) (hH : h ≤ 180) : finiteRowOK h := by
  by_cases h1 : h ≤ 24
  · exact List.all_eq_true.mp finiteRows_1 h (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h25 : h ≤ 48
  · exact List.all_eq_true.mp finiteRows_25 h (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h49 : h ≤ 72
  · exact List.all_eq_true.mp finiteRows_49 h (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h73 : h ≤ 96
  · exact List.all_eq_true.mp finiteRows_73 h (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h97 : h ≤ 120
  · exact List.all_eq_true.mp finiteRows_97 h (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h121 : h ≤ 144
  · exact List.all_eq_true.mp finiteRows_121 h (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h145 : h ≤ 168
  · exact List.all_eq_true.mp finiteRows_145 h (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  exact List.all_eq_true.mp finiteRows_169 h (List.mem_range'_1.mpr ⟨by omega,by omega⟩)

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 16000 in
private lemma unitRows_checked : (List.range' 1 179).all checkUnitRow = true := by decide +kernel

private lemma checked_unit_rows {h : ℕ} (hh : 0 < h) (hH : h < 180) : unitRowOK h :=
  List.all_eq_true.mp unitRows_checked h (List.mem_range'_1.mpr ⟨hh,by omega⟩)

private lemma finite_unit_single {m : ℕ} (hm : 1 ≤ m) (hu : m < 180) {x : ℚ}
    (hL : (m : ℚ) ≤ x) (hR : x ≤ (m : ℚ)+1) :
    (finiteIncrement m : ℚ)/100000 ≤ profile (x+1)-profile x := by
  have hP := (finitePhiDrift_correct (checked_rows (h := m+1) (by omega) (by omega))).1
  exact exactUnitBound hm hL hR hP
    (finiteSums_correct (show m ≤ 180 by omega) (fun _ => checked_rows)).1
    (finiteSums_correct (show m+1 ≤ 180 by omega) (fun _ => checked_rows)).1
    (checked_unit_rows hm hu)

private lemma finite_unit_running {m w : ℕ} (hm : 1 ≤ m) (hu : m+w ≤ 180) {x : ℚ}
    (hL : (m : ℚ) ≤ x) (hR : x ≤ (m : ℚ)+1) :
    ((finiteIncrementSum (m+w) : ℚ)-(finiteIncrementSum m : ℚ))/100000 ≤
      profile (x+(w : ℚ))-profile x := by
  induction w with
  | zero => simp
  | succ w ih =>
    have hw := ih (by omega)
    have h := finite_unit_single (m := m+w) (by omega) (by omega)
      (x := x+(w : ℚ)) (by push_cast; linarith) (by push_cast; linarith)
    have hv := checked_unit_rows (h := m+w) (by omega) (by omega)
    simp only [unitRowOK,checkUnitRow,decide_eq_true_eq] at hv
    rw [Nat.add_succ, hv.2,Nat.cast_add,Nat.cast_succ, ← add_assoc]
    linarith

private lemma finite_unit_sum_mono {m w : ℕ} (hm : 1 ≤ m) (hu : m+w ≤ 180) :
    finiteIncrementSum m ≤ finiteIncrementSum (m+w) := by
  induction w with
  | zero => simp
  | succ w ih =>
    have hs := checked_unit_rows (h := m+w) (by omega) (by omega)
    simp only [unitRowOK,checkUnitRow,decide_eq_true_eq] at hs
    rw [Nat.add_succ, hs.2]
    have hw := ih (by omega)
    omega

private lemma profile_int_data_lower {m : ℕ} (hm : 0 < m) (hM : m ≤ 180) :
    (finiteWeightSum m : ℚ)/100000-(finitePhiSum m : ℚ)/(m : ℚ) ≤ profile m := by
  have hs := finiteSums_correct hM (fun _ => checked_rows)
  have hp : (0 : ℚ) < m := by exact_mod_cast hm
  rw [hs.1,hs.2.1,profile_on_unit hp le_rfl (by linarith)]
  apply sub_le_sub_right
  unfold scaledWeightSum totientWeightedPrefix totientWeight
  rw [Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_le_sum fun h hh => ?_
  have hQ : (0 : ℚ) < h := by exact_mod_cast (Finset.mem_Icc.mp hh).1
  rw [div_le_div_iff₀ (by norm_num : (0 : ℚ) < 100000) hQ]
  have h := Nat.div_mul_le_self (100000*Nat.totient h) h
  simpa only [mul_comm (↑(Nat.totient _) : ℚ) 100000] using
    (show (((100000*Nat.totient _/_ : ℕ)) : ℚ)*(_ : ℕ) ≤ 100000*(Nat.totient _ : ℚ) by exact_mod_cast h)

private lemma finiteError_wedge_lower {n : ℕ} (hn : 0 < n) {x y z : ℚ} (hx : 0 ≤ x) (hy : y ≤ 1)
    {r s ε : ℤ} (hBez : (z.den : ℤ)*r-z.num*s=1) (hε : ε = 1 ∨ ε = -1)
    {X Y : ℚ} (hX : 0 ≤ X) (hXY : X < Y) (hF : ⌊Y⌋₊ ≤ 180)
    (hXL : scaledSlope n z x ≤ (if ε = 1 then X else -Y))
    (hYR : (if ε = 1 then Y else -X) ≤ scaledSlope n z y) :
    ((n : ℚ)/(z.den : ℚ))*(profile Y-profile X) - (finiteErrorSum ⌊Y⌋₊ : ℚ)/10000 ≤
      (betweenCount n x y : ℚ) := by
  have hWin (e : ℕ) (he : 0 < e) (A B : ℚ) (hAB : A ≤ B) :
      totientWeight e*(B-A)-(directError e : ℚ)/10000 ≤ ((primitiveWindow e A B).card : ℚ) := by
    have he := (abs_le.mp (directError_bound he A B hAB)).1
    linarith
  rw [(finiteSums_correct hF (fun _ => checked_rows)).2.2]
  simpa [directErrorPrefix,Finset.sum_div] using wedge_main_lower_from_bound hn hx hy
    (fun e => (directError e : ℚ)/10000) hWin hBez hε hX hXY hXL hYR

private lemma finiteError_mono {a b : ℕ} (hab : a ≤ b) (hb : b ≤ 180) : finiteErrorSum a ≤ finiteErrorSum b := by
  rw [(finiteSums_correct (hab.trans hb) (fun _ => checked_rows)).2.2,
    (finiteSums_correct hb (fun _ => checked_rows)).2.2]
  unfold directErrorPrefix
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl hab)
    (fun _ _ _ => Nat.zero_le _)

private def scaledProfileTest (lo q w h num den k : ℕ) : Bool :=
  decide (den*q*(10000*k+finiteErrorSum h) ≤ 10000*num*w*lo)

private def fastProfileTest (lo q w u k : ℕ) : Bool :=
  let cap := u/16
  scaledProfileTest lo q w (min 41 cap+w) 2 7 k &&
    (if cap < 41 then true else scaledProfileTest lo q w (cap+w) 3 10 k)

private def unitProfileTest (lo q w l u k : ℕ) : Bool :=
  let a := l/16
  let h := (u+16*w)/16
  decide (0 < a ∧ u ≤ 16*(a+1) ∧
    q*(100000*k+10*finiteErrorSum h) ≤
      lo*(finiteIncrementSum (a+w)-finiteIncrementSum a))

private def periodTest (lo q w l u k : ℕ) : Bool :=
  decide (k ≤ periodSum lo q w l u ((l+16*w-1)/16))

private def midCellTest (lo q w k : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, l, u => unitProfileTest lo q w l u k || periodTest lo q w l u k
  | fuel+1, l, u =>
    unitProfileTest lo q w l u k || periodTest lo q w l u k ||
      (if l+1 < u then
        let b := (l+u)/2
        midCellTest lo q w k fuel l b && midCellTest lo q w k fuel b u
      else false)

private def midSideTest (lo q w u k : ℕ) : Bool :=
  fastProfileTest lo q w u k ||
    ((List.range (u/16)).all fun j => midCellTest lo q w k 4 (16*(j+1)) (min u (16*(j+2))))

private lemma floor_div_grid {x : ℚ} {u : ℕ} (hx : 0 ≤ x) (hu : x ≤ (u : ℚ)/16) :
    ⌊x⌋₊ ≤ u/16 := by
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 16)).mpr
  have h := (Nat.floor_le hx).trans hu
  exact_mod_cast (le_div_iff₀ (by norm_num : (0 : ℚ) < 16)).mp h

private lemma scaledProfileTest_sound {lo n q w h num den k : ℕ} (hn : lo ≤ n) (hq : 0 < q)
    (hd : 0 < den) (hc : scaledProfileTest lo q w h num den k = true) :
    (k : ℚ) + (finiteErrorSum h : ℚ)/10000 ≤
      ((num : ℚ)/(den : ℚ))*((n : ℚ)/(q : ℚ))*(w : ℚ) := by
  have hi : den*q*(10000*k+finiteErrorSum h) ≤ 10000*num*w*lo :=
    of_decide_eq_true hc
  have hr : (den : ℚ)*(q : ℚ)*(10000*(k : ℚ)+(finiteErrorSum h : ℚ)) ≤
      10000*(num : ℚ)*(w : ℚ)*(lo : ℚ) := by exact_mod_cast hi
  have hN : (lo : ℚ) ≤ n := by exact_mod_cast hn
  have hm := mul_le_mul_of_nonneg_left hN (show 0 ≤ 10000*(num : ℚ)*(w : ℚ) by positivity)
  have hD : (0 : ℚ) < 10000*(den : ℚ)*(q : ℚ) := by positivity
  apply (mul_le_mul_iff_right₀ hD).mp
  calc
    _ = (den : ℚ)*(q : ℚ)*(10000*(k : ℚ)+(finiteErrorSum h : ℚ)) := by ring
    _ ≤ 10000*(num : ℚ)*(w : ℚ)*(n : ℚ) := hr.trans hm
    _ = _ := by field_simp

private lemma grid_endpoint_bound {X : ℚ} {w u : ℕ} (hx : 0 ≤ X)
    (hu : X ≤ (u : ℚ)/16) :
    ⌊X+(w : ℚ)⌋₊ ≤ (u+16*w)/16 := by
  have h : X+(w : ℚ) ≤ ((u+16*w : ℕ) : ℚ)/16 := by push_cast; linarith
  exact floor_div_grid (by positivity) h

private lemma fastProfileTest_sound {lo n q w u k : ℕ}
    (hn : lo ≤ n) (hq : 0 < q) {X : ℚ} (hX : 1 ≤ X) (hu : X ≤ (u : ℚ)/16)
    (hE : (u+16*w)/16 ≤ 180) (hc : fastProfileTest lo q w u k = true) :
    (k : ℚ) ≤ ((n : ℚ)/(q : ℚ))*(profile (X+(w : ℚ))-profile X) -
      (finiteErrorSum ⌊X+(w : ℚ)⌋₊ : ℚ)/10000 := by
  let H := u/16
  have hH : H+w ≤ 180 := by
    have hEq : (u+16*w)/16 = u/16+w := by
      rw [Nat.mul_comm 16 w, Nat.add_mul_div_right _ _ (by decide : 0 < 16)]
    omega
  have hC : ⌊X⌋₊ ≤ H := floor_div_grid (by linarith) hu
  have hm : (0 : ℚ) ≤ ((n : ℚ)/(q : ℚ)) := by positivity
  unfold fastProfileTest at hc
  rw [Bool.and_eq_true] at hc
  by_cases ht : X ≤ 41
  · have hE' : ⌊X+(w : ℚ)⌋₊ ≤ min 41 H+w := by
      rw [Nat.floor_add_natCast (by linarith) w]
      have hF : ⌊X⌋₊ ≤ 41 := by
        have h := Nat.floor_mono (show X ≤ ((41 : ℕ) : ℚ) from ht)
        simpa only [Nat.floor_natCast] using h
      exact Nat.add_le_add_right (le_min hF hC) _
    have hF : min 41 H+w ≤ 180 := by have hh := min_le_right 41 H; omega
    have hR := scaledProfileTest_sound hn hq (by decide : 0 < 7) hc.1
    have hh := mul_le_mul_of_nonneg_left (profile_shift_strong hX w) hm
    have hD : (finiteErrorSum ⌊X+(w : ℚ)⌋₊ : ℚ) ≤ (finiteErrorSum (min 41 H+w) : ℚ) := by
      exact_mod_cast finiteError_mono hE' hF
    linarith [show (2 / (7 : ℚ))*((n : ℚ)/(q : ℚ))*(w : ℚ) =
      ((n : ℚ)/(q : ℚ))*((2 : ℚ)/7*(w : ℚ)) by ring]
  · have h41 : 41 ≤ ⌊X⌋₊ := by
      exact (Nat.le_floor_iff (by linarith : 0 ≤ X)).mpr (by exact le_of_lt (not_le.mp ht))
    have hHr : ¬ u/16 < 41 := by omega
    have hc₂ := hc.2
    rw [if_neg hHr] at hc₂
    have hR := scaledProfileTest_sound hn hq (by decide : 0 < 10) hc₂
    have hXH : X+(w : ℚ) ≤ 400 := by
      have hf : ⌊X+(w : ℚ)⌋₊ ≤ 180 := (grid_endpoint_bound (by linarith) hu).trans hE
      have hn : (⌊X+(w : ℚ)⌋₊ : ℚ) ≤ 180 := by exact_mod_cast hf
      linarith [Nat.lt_floor_add_one (X+(w : ℚ))]
    have hh := mul_le_mul_of_nonneg_left (profile_shift_thirtyPercent (le_of_lt (not_le.mp ht)) w hXH) hm
    have hF : ⌊X+(w : ℚ)⌋₊ ≤ H+w := by rw [Nat.floor_add_natCast (by linarith) w]; exact Nat.add_le_add_right hC _
    have hD : (finiteErrorSum ⌊X+(w : ℚ)⌋₊ : ℚ) ≤ (finiteErrorSum (H+w) : ℚ) := by
      exact_mod_cast finiteError_mono hF hH
    linarith [show (3 / (10 : ℚ))*((n : ℚ)/(q : ℚ))*(w : ℚ) =
      ((n : ℚ)/(q : ℚ))*((3 : ℚ)/10*(w : ℚ)) by ring]

private lemma unitProfileTest_sound {lo n q w l u k : ℕ} (hn : lo ≤ n) (hq : 0 < q)
    {X : ℚ} (hL : (l : ℚ)/16 ≤ X) (hU : X ≤ (u : ℚ)/16) (hH : (u+16*w)/16 ≤ 180)
    (hc : unitProfileTest lo q w l u k = true) :
    (k : ℚ) ≤ ((n : ℚ)/(q : ℚ))*(profile (X+(w : ℚ))-profile X) -
      (finiteErrorSum ⌊X+(w : ℚ)⌋₊ : ℚ)/10000 := by
  let a := l/16
  let h := (u+16*w)/16
  obtain ⟨ha, hu, hc⟩ : 0 < a ∧ u ≤ 16*(a+1) ∧
    q*(100000*k+10*finiteErrorSum h) ≤
      lo*(finiteIncrementSum (a+w)-finiteIncrementSum a) := of_decide_eq_true hc
  have hX : 0 ≤ X := (by positivity : (0 : ℚ) ≤ (l : ℚ)/16).trans hL
  have hFloor := grid_endpoint_bound (w := w) hX hU
  have hH' : a+w ≤ h := by
    have hl : (l : ℚ) ≤ u := by linarith only [hL,hU]
    have hl' : l ≤ u := by exact_mod_cast hl
    have hA := Nat.div_mul_le_self l 16
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 16)).mpr
    rw [Nat.add_mul]
    omega
  have haL : (a : ℚ) ≤ X := by
    have hD : a*16 ≤ l := Nat.div_mul_le_self l 16
    have hD' : (a : ℚ)*16 ≤ l := by exact_mod_cast hD
    linarith
  have haR : X ≤ (a : ℚ)+1 := by
    have hU' : (u : ℚ) ≤ 16*((a : ℚ)+1) := by exact_mod_cast hu
    linarith
  have hprof := finite_unit_running ha (hH'.trans hH) haL haR
  let W := finiteIncrementSum (a+w)-finiteIncrementSum a
  have hW : (W : ℚ) = (finiteIncrementSum (a+w) : ℚ)-(finiteIncrementSum a : ℚ) :=
    Nat.cast_sub (finite_unit_sum_mono ha (hH'.trans hH))
  rw [← hW] at hprof
  have hN : (lo : ℚ) ≤ n := by exact_mod_cast hn
  have hP : (q : ℚ)*(100000*(k : ℚ)+10*(finiteErrorSum h : ℚ)) ≤ (lo : ℚ)*(W : ℚ) := by
    exact_mod_cast hc
  have hNP := hP.trans (mul_le_mul_of_nonneg_right hN (by positivity : (0 : ℚ) ≤ W))
  have hQ : (0 : ℚ) < q := by exact_mod_cast hq
  have hNom := mul_le_mul_of_nonneg_left hprof (by positivity : (0 : ℚ) ≤ (n : ℚ)/(q : ℚ))
  have hE : (finiteErrorSum ⌊X+(w : ℚ)⌋₊ : ℚ) ≤ (finiteErrorSum h : ℚ) := by
    exact_mod_cast finiteError_mono hFloor hH
  have hBudget : (k : ℚ)+(finiteErrorSum h : ℚ)/10000 ≤ ((n : ℚ)/(q : ℚ))*((W : ℚ)/100000) := by
    apply (mul_le_mul_iff_right₀ (by positivity : (0 : ℚ) < 100000*(q : ℚ))).mp
    calc
      _ = (q : ℚ)*(100000*(k : ℚ)+10*(finiteErrorSum h : ℚ)) := by ring
      _ ≤ (n : ℚ)*(W : ℚ) := hNP
      _ = _ := by field_simp
  linarith

private lemma midCellTest_sound {lo n q w l u k fuel : ℕ} (hlo : 0 < lo) (hn : lo ≤ n)
    (hw : 0 < w) (hH : (u+16*w)/16 ≤ 180)
    {x y z : ℚ} (hQ : z.den = q) (hx : 0 ≤ x) (hy : y ≤ 1)
    {r s ε : ℤ} (hBez : (z.den : ℤ)*r-z.num*s=1) (hε : ε = 1 ∨ ε = -1)
    {X : ℚ} (hL : (l : ℚ)/16 ≤ X) (hU : X ≤ (u : ℚ)/16)
    (hXL : scaledSlope n z x ≤ (if ε = 1 then X else -(X+(w : ℚ))))
    (hYR : (if ε = 1 then X+(w : ℚ) else -X) ≤ scaledSlope n z y)
    (hc : midCellTest lo q w k fuel l u = true) :
    k ≤ betweenCount n x y := by
  have hlt : X < X+(w : ℚ) := by exact lt_add_of_pos_right X (by exact_mod_cast hw)
  have hPeriod {l u : ℕ} (hH : (u+16*w)/16 ≤ 180) (hL : (l : ℚ)/16 ≤ X)
      (hU : X ≤ (u : ℚ)/16) (hp : periodTest lo q w l u k = true) :
      k ≤ betweenCount n x y := by
    have hp' : k ≤ periodSum lo q w l u ((l+16*w-1)/16) := of_decide_eq_true hp
    refine hp'.trans (period_wedge_lower hlo hn hw hQ hx hy hBez hε hL hU hXL hYR ?_)
    intro h hh hh'
    have hlU : l ≤ u := by exact_mod_cast (show (l : ℚ) ≤ u by linarith)
    exact checked_rows hh (by omega)
  have hUnit {l u : ℕ} (hH : (u+16*w)/16 ≤ 180) (hL : (l : ℚ)/16 ≤ X)
      (hU : X ≤ (u : ℚ)/16) (hp : unitProfileTest lo q w l u k = true) :
      k ≤ betweenCount n x y := by
    have hX : 0 ≤ X := (by positivity : (0 : ℚ) ≤ (l : ℚ)/16).trans hL
    have hF := grid_endpoint_bound (w := w) hX hU
    have hu := unitProfileTest_sound hn (hQ ▸ z.pos) hL hU hH hp
    have he := finiteError_wedge_lower (hlo.trans_le hn) hx hy hBez hε hX hlt
      (hF.trans hH) hXL hYR
    rw [hQ] at he
    exact_mod_cast hu.trans he
  induction fuel generalizing l u with
  | zero =>
    rw [midCellTest,Bool.or_eq_true] at hc
    exact hc.elim (hUnit hH hL hU) (hPeriod hH hL hU)
  | succ fuel ih =>
    rw [midCellTest,Bool.or_eq_true,Bool.or_eq_true] at hc
    rcases hc with (hu | hp) | ht
    · exact hUnit hH hL hU hu
    · exact hPeriod hH hL hU hp
    split at ht
    · rename_i hb
      rw [Bool.and_eq_true] at ht
      let b := (l+u)/2
      by_cases hXB : X ≤ (b : ℚ)/16
      · have hb' : (b+16*w)/16 ≤ 180 := by
          have hBU : b ≤ u := by dsimp [b]; omega
          omega
        exact ih hb' hL hXB ht.1
      · exact ih hH (le_of_not_ge hXB) hU ht.2
    · contradiction

private lemma midSideTest_sound {lo n q w u k : ℕ} (hlo : 0 < lo) (hn : lo ≤ n)
    (hw : 0 < w) (hH : (u+16*w)/16 ≤ 180)
    {x y z : ℚ} (hQ : z.den = q) (hx : 0 ≤ x) (hy : y ≤ 1)
    {r s ε : ℤ} (hBez : (z.den : ℤ)*r-z.num*s=1) (hε : ε = 1 ∨ ε = -1)
    {X : ℚ} (hX : 1 ≤ X) (hU : X ≤ (u : ℚ)/16)
    (hXL : scaledSlope n z x ≤ (if ε = 1 then X else -(X+(w : ℚ))))
    (hYR : (if ε = 1 then X+(w : ℚ) else -X) ≤ scaledSlope n z y)
    (hc : midSideTest lo q w u k = true) :
    k ≤ betweenCount n x y := by
  unfold midSideTest at hc
  rw [Bool.or_eq_true] at hc
  rcases hc with hc | hc
  · have hc' := fastProfileTest_sound hn (hQ ▸ z.pos) hX hU hH hc
    have hf := grid_endpoint_bound (w := w) (by linarith : 0 ≤ X) hU
    have hw' : (0 : ℚ) < w := by exact_mod_cast hw
    have he := finiteError_wedge_lower (hlo.trans_le hn) hx hy hBez hε
      (by linarith : 0 ≤ X) (show X < X+(w : ℚ) by linarith) (hf.trans hH) hXL hYR
    rw [hQ] at he
    exact_mod_cast hc'.trans he
  · let a := ⌊X⌋₊
    have ha : 1 ≤ a := (Nat.le_floor_iff (by linarith : 0 ≤ X)).mpr (by simpa using hX)
    have ha' : a ≤ u/16 := floor_div_grid (by linarith) hU
    have hLo : ((16*a : ℕ) : ℚ)/16 ≤ X := by
      have hf := Nat.floor_le (by linarith : 0 ≤ X)
      push_cast
      simpa [a] using hf
    let b := min u (16*(a+1))
    have hHi : X ≤ (b : ℚ)/16 := by
      have hb : X < (a : ℚ)+1 := Nat.lt_floor_add_one X
      have hh := mul_le_mul_of_nonneg_right hU (by norm_num : (0 : ℚ) ≤ 16)
      apply (le_div_iff₀ (by norm_num : (0 : ℚ) < 16)).mpr
      dsimp [b]
      rw [Nat.cast_min]
      push_cast
      refine le_min ?_ ?_
      · linarith
      · linarith
    have hb : (b+16*w)/16 ≤ 180 := by have hh : b ≤ u := min_le_left ..; omega
    have hc' := List.all_eq_true.mp hc (a-1) (List.mem_range.mpr (by omega))
    have hA : a-1+1 = a := by omega
    have hA' : a-1+2 = a+1 := by omega
    simp only [hA,hA'] at hc'
    exact midCellTest_sound hlo hn hw hb hQ hx hy hBez hε hLo hHi hXL hYR hc'

private def zeroProfileTest (lo q w k : ℕ) : Bool :=
  decide (q*w*(100000*k+10*finiteErrorSum w)+lo*100000*finitePhiSum w ≤
    lo*finiteWeightSum w*w)

private def mixedProfileTest (lo q L P k : ℕ) : Bool :=
  decide (q*L*P*(100000*k+10*(finiteErrorSum L+finiteErrorSum P)) +
      lo*100000*(finitePhiSum L*P+finitePhiSum P*L) ≤
    lo*(finiteWeightSum L+finiteWeightSum P)*L*P)

private def midZeroTest (lo q k : ℕ) : Bool :=
  scaledProfileTest lo q q (q+1) 2 7 k || zeroProfileTest lo q (q+1) k ||
    periodTest lo q (q+1) 0 0 k

private def midMixedTest (lo q L P k : ℕ) : Bool :=
  mixedProfileTest lo q L P (k-1) ||
    decide (k ≤ periodSum lo q L 0 0 (L-1) + periodSum lo q P 0 0 (P-1)+1)

private lemma profile_nonneg {X : ℚ} (hx : 0 ≤ X) : 0 ≤ profile X := by
  by_cases hh : X = 0
  · simp [hh,profile_zero]
  have hX : 0 < X := hx.lt_of_ne (Ne.symm hh)
  unfold profile
  refine Finset.sum_nonneg fun h hh => ?_
  have hU := (Nat.le_floor_iff hx).mp (Finset.mem_Icc.mp hh).2
  have hC : (h : ℚ)/X ≤ 1 := (div_le_iff₀ hX).mpr (by simpa using hU)
  exact mul_nonneg (by unfold totientWeight; positivity) (by linarith)

private lemma zeroProfileTest_sound {lo n q w k : ℕ} (hn : lo ≤ n) (hq : 0 < q)
    (hw : 0 < w) (hW : w ≤ 180) (hc : zeroProfileTest lo q w k = true) :
    (k : ℚ)+(finiteErrorSum w : ℚ)/10000 ≤ ((n : ℚ)/(q : ℚ))*profile (w : ℚ) := by
  have h : q*w*(100000*k+10*finiteErrorSum w)+lo*100000*finitePhiSum w ≤
    lo*finiteWeightSum w*w := of_decide_eq_true hc
  have hQ : (0 : ℚ) < q := by exact_mod_cast hq
  have hw' : (0 : ℚ) < w := by exact_mod_cast hw
  have hNat : (q : ℚ)*(w : ℚ)*(100000*(k : ℚ)+10*(finiteErrorSum w : ℚ))+
      (lo : ℚ)*100000*(finitePhiSum w : ℚ) ≤
    (lo : ℚ)*(finiteWeightSum w : ℚ)*(w : ℚ) := by exact_mod_cast h
  have hBudget :
      (k : ℚ)+(finiteErrorSum w : ℚ)/10000 ≤
        ((lo : ℚ)/(q : ℚ))*((finiteWeightSum w : ℚ)/100000-(finitePhiSum w : ℚ)/(w : ℚ)) := by
    apply (mul_le_mul_iff_right₀ (by positivity : (0 : ℚ) < 100000*(q : ℚ)*(w : ℚ))).mp
    calc
      _ = (q : ℚ)*(w : ℚ)*(100000*(k : ℚ)+10*(finiteErrorSum w : ℚ)) := by ring
      _ ≤ (lo : ℚ)*(finiteWeightSum w : ℚ)*(w : ℚ) -
          (lo : ℚ)*100000*(finitePhiSum w : ℚ) := by linarith only [hNat]
      _ = _ := by field_simp
  exact hBudget.trans ((mul_le_mul_of_nonneg_left (profile_int_data_lower hw hW) (by positivity)).trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by exact_mod_cast hn) hQ.le)
      (profile_nonneg (by positivity))))

private lemma mixedProfileTest_sound {lo n q L P k : ℕ} (hn : lo ≤ n) (hq : 0 < q)
    (hL : 0 < L) (hP : 0 < P) (hLH : L ≤ 180) (hPH : P ≤ 180)
    (hc : mixedProfileTest lo q L P k = true) :
    (k : ℚ)+((finiteErrorSum L : ℚ)+(finiteErrorSum P : ℚ))/10000 ≤
      ((n : ℚ)/(q : ℚ))*(profile (L : ℚ)+profile (P : ℚ)) := by
  have h : q*L*P*(100000*k+10*(finiteErrorSum L+finiteErrorSum P)) +
      lo*100000*(finitePhiSum L*P+finitePhiSum P*L) ≤
    lo*(finiteWeightSum L+finiteWeightSum P)*L*P := of_decide_eq_true hc
  have hQ : (0 : ℚ) < q := by exact_mod_cast hq
  have hL' : (0 : ℚ) < L := by exact_mod_cast hL
  have hP' : (0 : ℚ) < P := by exact_mod_cast hP
  let E := (finiteErrorSum L : ℚ)+(finiteErrorSum P : ℚ)
  let W := (finiteWeightSum L : ℚ)+(finiteWeightSum P : ℚ)
  let T := (finitePhiSum L : ℚ)*(P : ℚ)+(finitePhiSum P : ℚ)*(L : ℚ)
  have hNat : (q : ℚ)*(L : ℚ)*(P : ℚ)*(100000*(k : ℚ)+10*E)+
      (lo : ℚ)*100000*T ≤ (lo : ℚ)*W*(L : ℚ)*(P : ℚ) := by dsimp [E,W,T]; exact_mod_cast h
  have hBudget : (k : ℚ)+E/10000 ≤
      ((lo : ℚ)/(q : ℚ))*(W/100000-(finitePhiSum L : ℚ)/(L : ℚ)-
        (finitePhiSum P : ℚ)/(P : ℚ)) := by
    apply (mul_le_mul_iff_right₀
      (by positivity : (0 : ℚ) < 100000*(q : ℚ)*(L : ℚ)*(P : ℚ))).mp
    calc
      _ = (q : ℚ)*(L : ℚ)*(P : ℚ)*(100000*(k : ℚ)+10*E) := by ring
      _ ≤ (lo : ℚ)*W*(L : ℚ)*(P : ℚ)-(lo : ℚ)*100000*T := by linarith only [hNat]
      _ = _ := by
        dsimp [T]
        field_simp
        ring
  have hProfile : W/100000-(finitePhiSum L : ℚ)/(L : ℚ)-(finitePhiSum P : ℚ)/(P : ℚ) ≤
      profile (L : ℚ)+profile (P : ℚ) := by
    dsimp [W]
    linarith [profile_int_data_lower hL hLH,profile_int_data_lower hP hPH]
  exact hBudget.trans ((mul_le_mul_of_nonneg_left hProfile (by positivity)).trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by exact_mod_cast hn) hQ.le)
      (add_nonneg (profile_nonneg (by positivity)) (profile_nonneg (by positivity)))))

private lemma period_fixed_lower {lo n q w : ℕ} (hlo : 0 < lo) (hn : lo ≤ n)
    (hw : 0 < w) (hW : w ≤ 180) {x y z : ℚ} (hQ : z.den = q) (hx : 0 ≤ x) (hy : y ≤ 1)
    {r s ε : ℤ} (hBez : (z.den : ℤ)*r-z.num*s=1) (hε : ε = 1 ∨ ε = -1)
    (hXL : scaledSlope n z x ≤ (if ε = 1 then 0 else -(w : ℚ)))
    (hYR : (if ε = 1 then (w : ℚ) else 0) ≤ scaledSlope n z y) :
    periodSum lo q w 0 0 (w-1) ≤ betweenCount n x y := by
  have h := period_wedge_lower hlo hn hw hQ hx hy hBez hε (X := 0)
    (l := 0) (u := 0) (by simp) (by simp)
    (by simpa only [zero_add] using hXL) (by simp only [zero_add,neg_zero]; exact hYR)
    (fun h hh hE => checked_rows hh (by omega))
  have hE : (0+16*w-1)/16 = w-1 := by omega
  rwa [hE] at h

private lemma midZeroTest_sound {lo n q k : ℕ} (hlo : 0 < lo) (hn : lo ≤ n)
    (hQH : q+1 ≤ 180) {x y z : ℚ} (hQ : z.den = q) (hx : 0 ≤ x) (hy : y ≤ 1)
    {r s : ℤ} (hBez : (z.den : ℤ)*r-z.num*s=1)
    (hXL : scaledSlope n z x ≤ 0) (hYR : ((q+1 : ℕ) : ℚ) ≤ scaledSlope n z y)
    (hc : midZeroTest lo q k = true) :
    k ≤ betweenCount n x y := by
  have hq : 0 < q := hQ ▸ z.pos
  let w := q+1
  have hw : 0 < w := by omega
  have hwQ : (0 : ℚ) < w := by exact_mod_cast hw
  have he := finiteError_wedge_lower (hlo.trans_le hn) hx hy hBez (ε := 1) (Or.inl rfl)
    (X := 0) (Y := (w : ℚ)) le_rfl hwQ
    (by rw [Nat.floor_natCast]; exact hQH)
    (by norm_num; exact hXL) (by norm_num; exact hYR)
  rw [hQ,profile_zero,sub_zero,Nat.floor_natCast] at he
  unfold midZeroTest at hc
  rw [Bool.or_eq_true,Bool.or_eq_true] at hc
  rcases hc with (hc | hc) | hc
  · have hh := scaledProfileTest_sound hn hq (by decide : 0 < 7) hc
    have hG := profile_int_lower (m := w) (by omega)
    have hG' : (2 : ℚ)/7*(q : ℚ) ≤ profile (w : ℚ) := by
      dsimp [w] at hG ⊢
      push_cast at hG ⊢
      linarith
    have hg := mul_le_mul_of_nonneg_left hG' (by positivity : (0 : ℚ) ≤ (n : ℚ)/(q : ℚ))
    have hEq : ((2 : ℚ)/7)*((n : ℚ)/(q : ℚ))*(q : ℚ) = (2 : ℚ)/7*(n : ℚ) := by
      have hqQ : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
      field_simp
    change (k : ℚ)+(finiteErrorSum w : ℚ)/10000 ≤
      ((2 : ℚ)/7)*((n : ℚ)/(q : ℚ))*(q : ℚ) at hh
    rw [hEq] at hh
    have hGQ : (2 : ℚ)/7*(n : ℚ) ≤ ((n : ℚ)/(q : ℚ))*profile (w : ℚ) := by
      rw [← hEq]
      linarith only [hg,show (2 / (7 : ℚ))*((n : ℚ)/(q : ℚ))*(q : ℚ) =
        ((n : ℚ)/(q : ℚ))*((2 : ℚ)/7*(q : ℚ)) by ring]
    exact_mod_cast (show (k : ℚ) ≤ (betweenCount n x y : ℚ) by linarith)
  · have hh := zeroProfileTest_sound hn hq hw hQH hc
    exact_mod_cast (show (k : ℚ) ≤ (betweenCount n x y : ℚ) by linarith)
  · have hh : k ≤ periodSum lo q w 0 0 (w-1) := by
      unfold periodTest at hc
      have ht : (0+16*w-1)/16 = w-1 := by omega
      change decide (k ≤ periodSum lo q w 0 0 ((0+16*w-1)/16)) = true at hc
      exact ht ▸ of_decide_eq_true hc
    exact hh.trans (period_fixed_lower hlo hn hw hQH hQ hx hy hBez (ε := 1) (Or.inl rfl)
      (by norm_num; exact hXL) (by norm_num; exact hYR))

private lemma betweenCount_split_with_middle {n : ℕ} {x z y : ℚ}
    (hz : IsFarey n z) (hx : x < z) (hy : z < y) :
    betweenCount n x z + betweenCount n z y + 1 ≤ betweenCount n x y := by
  let l := betweenFinset n x z
  let r := betweenFinset n z y
  have hd : Disjoint l r := Finset.disjoint_left.mpr (fun w hw₁ hw₂ =>
    (mem_betweenFinset.mp hw₁).2.2.not_ge (mem_betweenFinset.mp hw₂).2.1.le)
  have hh : z ∉ l ∪ r := by simp [l,r,mem_betweenFinset]
  have hsub : insert z (l ∪ r) ⊆ betweenFinset n x y := by
    intro w hw
    rw [Finset.mem_insert,Finset.mem_union] at hw
    rcases hw with rfl | hw | hw
    · exact mem_betweenFinset.mpr ⟨hz,hx,hy⟩
    · obtain ⟨hw,hxw,hwz⟩ := mem_betweenFinset.mp hw
      exact mem_betweenFinset.mpr ⟨hw,hxw,hwz.trans hy⟩
    · obtain ⟨hw,hzw,hwy⟩ := mem_betweenFinset.mp hw
      exact mem_betweenFinset.mpr ⟨hw,hx.trans hzw,hwy⟩
  have h := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hh,Finset.card_union_of_disjoint hd] at h
  exact h

private lemma midMixedTest_sound {lo n q L P k : ℕ} (hlo : 0 < lo) (hn : lo ≤ n)
    (hL : 0 < L) (hP : 0 < P) (hLH : L ≤ 180) (hPH : P ≤ 180)
    {x y z : ℚ} (hf : IsFarey n z) (hQ : z.den = q) (hx : 0 ≤ x) (hy : y ≤ 1)
    {r s : ℤ} (hBez : (z.den : ℤ)*r-z.num*s=1)
    (hXL : scaledSlope n z x ≤ -(L : ℚ)) (hYR : (P : ℚ) ≤ scaledSlope n z y)
    (hc : midMixedTest lo q L P k = true) :
    k ≤ betweenCount n x y := by
  have hN := hlo.trans_le hn
  have hq : 0 < q := hQ ▸ z.pos
  have hLQ : (0 : ℚ) < L := by exact_mod_cast hL
  have hPQ : (0 : ℚ) < P := by exact_mod_cast hP
  have hXZ : x < z := (scaledSlope_strictMono hN z).lt_iff_lt.mp (by rw [scaledSlope_self]; linarith)
  have hZY : z < y := (scaledSlope_strictMono hN z).lt_iff_lt.mp (by rw [scaledSlope_self]; linarith)
  have hSplit := betweenCount_split_with_middle hf hXZ hZY
  unfold midMixedTest at hc
  rw [Bool.or_eq_true] at hc
  rcases hc with hc | hc
  · have hC := mixedProfileTest_sound hn hq hL hP hLH hPH hc
    have hLeft := finiteError_wedge_lower hN hx hf.2.1 hBez (ε := -1) (Or.inr rfl)
      (X := 0) (Y := (L : ℚ)) le_rfl hLQ (by simpa using hLH)
      (by norm_num; exact hXL) (by norm_num [scaledSlope_self])
    have hRight := finiteError_wedge_lower hN hf.1 hy hBez (ε := 1) (Or.inl rfl)
      (X := 0) (Y := (P : ℚ)) le_rfl hPQ (by simpa using hPH)
      (by norm_num [scaledSlope_self]) (by simpa using hYR)
    rw [hQ,profile_zero,sub_zero,Nat.floor_natCast] at hLeft hRight
    have hB : (k-1 : ℕ) ≤ betweenCount n x z+betweenCount n z y := by
      exact_mod_cast (show ((k-1 : ℕ) : ℚ) ≤
        (betweenCount n x z : ℚ)+(betweenCount n z y : ℚ) by
        rw [mul_add] at hC
        linarith)
    omega
  · have h := of_decide_eq_true hc
    have hL := period_fixed_lower hlo hn hL hLH hQ hx hf.2.1 hBez (ε := -1) (Or.inr rfl)
      (by norm_num; exact hXL) (by norm_num [scaledSlope_self])
    have hP := period_fixed_lower hlo hn hP hPH hQ hf.1 hy hBez (ε := 1) (Or.inl rfl)
      (by norm_num [scaledSlope_self]) (by simpa using hYR)
    omega

private def midRightParent (p q : ℕ) : ℕ :=
  ((-p.gcdA q) % (q : ℤ)).toNat

private lemma midRightParent_eq {p q : ℕ} (hg : p.Coprime q) {u v : ℤ}
    (hv : 0 < v) (hvq : v < (q : ℤ)) (hd : (q : ℤ)*u-(p : ℤ)*v=1) :
    (midRightParent p q : ℤ) = v := by
  let A := p.gcdA q
  let B := p.gcdB q
  have h := Nat.gcd_eq_gcd_ab p q
  rw [hg.gcd_eq_one] at h
  change 1 = (p : ℤ)*A+(q : ℤ)*B at h
  have hm : (-A) ≡ v [ZMOD (q : ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨A*(u-B)+B*(v+A),?_⟩
    linear_combination v*h-A*hd
  change (-A) % (q : ℤ) = v % (q : ℤ) at hm
  unfold midRightParent
  rw [hm, Int.emod_eq_of_lt hv.le hvq, Int.toNat_of_nonneg hv.le]

private lemma computed_parent_bounds {R : ℕ} (hR : 0 < R) {x z : ℚ}
    (hz : IsFarey R z) (hP : 0 < z.num) (hQ : z.num < z.den)
    (he : |(z.den : ℚ)*x-z.num| ≤ 1/(R : ℚ))
    (hm : ∀ w : ℚ, IsFarey R w → |(w.den : ℚ)*x-w.num| ≤ 1/(R : ℚ) → z.den ≤ w.den) :
    let p := z.num.toNat
    let q := z.den
    let v := midRightParent p q
    0 < v ∧ v < q ∧
      (0 < (q : ℚ)*x-z.num → (q : ℚ)*x-z.num ≤ ((R : ℚ)-q)/((R : ℚ)*(v : ℚ))) ∧
      (0 < (z.num : ℚ)-(q : ℚ)*x → (z.num : ℚ)-(q : ℚ)*x ≤
        ((R : ℚ)-q)/((R : ℚ)*((q-v : ℕ) : ℚ))) := by
  obtain ⟨u,v,hv,hV,hd,hPos,hNeg⟩ := least_dirichlet_parent_bounds hR hz hP hQ he hm
  let p := z.num.toNat
  let q := z.den
  let V := midRightParent p q
  have hp : (p : ℤ) = z.num := Int.toNat_of_nonneg hP.le
  have hpAbs : p = z.num.natAbs := Int.ofNat.inj (hp.trans (Int.natAbs_of_nonneg hP.le).symm)
  have hC : p.Coprime q := hpAbs.symm ▸ z.reduced
  have hV' : (V : ℤ) = v := midRightParent_eq hC hv hV (by rwa [hp])
  have hVr : (V : ℚ) = (v : ℚ) := by exact_mod_cast hV'
  have hlt : V < q := by exact_mod_cast (show (V : ℤ) < (q : ℤ) by rwa [hV'])
  have hVpos : 0 < V := by exact_mod_cast (show (0 : ℤ) < (V : ℤ) by rwa [hV'])
  refine ⟨hVpos,hlt,?_,?_⟩
  · intro h
    rw [hVr]
    exact (hPos h).le
  · intro h
    rw [Nat.cast_sub hlt.le,hVr]
    exact (hNeg h).le

private def rootGridCap (hi R : ℕ) : ℕ := ceilQuotient (16*hi) R

private def parentGridCap (hi R q v : ℕ) : ℕ :=
  if v = 0 then rootGridCap hi R
  else min (rootGridCap hi R) (ceilQuotient (16*hi*(R-q)) (R*v))

private def posGridCap (hi R p q : ℕ) : ℕ :=
  parentGridCap hi R q (midRightParent p q)

private def negParentDen (p q : ℕ) : ℕ :=
  if q ≤ 1 then 0 else q-midRightParent p q

private def negGridCap (hi R p q : ℕ) : ℕ :=
  parentGridCap hi R q (negParentDen p q)

private lemma ceilQuotient_mul {a b : ℕ} (hb : 0 < b) :
    a ≤ ceilQuotient a b*b := by
  unfold ceilQuotient
  have ht := Nat.div_add_mod (a+b-1) b
  have hd := Nat.mod_lt (a+b-1) hb
  rw [Nat.mul_comm b] at ht
  omega

private lemma ceilQuotient_le {a b k : ℕ} (hb : 0 < b) (ha : a ≤ k*b) :
    ceilQuotient a b ≤ k := by
  unfold ceilQuotient
  apply Nat.lt_succ_iff.mp
  apply (Nat.div_lt_iff_lt_mul hb).mpr
  rw [Nat.succ_mul]
  omega

private lemma grid_ceil_upper {a b : ℕ} (hb : 0 < b) {X : ℚ}
    (h : X ≤ (a : ℚ)/(16*(b : ℚ))) :
    X ≤ (ceilQuotient a b : ℚ)/16 := by
  have hA : (a : ℚ) ≤ (ceilQuotient a b : ℚ)*(b : ℚ) := by exact_mod_cast ceilQuotient_mul hb
  refine h.trans ((div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℚ) < 16)).mpr ?_)
  linarith only [mul_le_mul_of_nonneg_right hA (by norm_num : (0 : ℚ) ≤ 16),
    show (ceilQuotient a b : ℚ)*(16*(b : ℚ)) =
      (ceilQuotient a b : ℚ)*(b : ℚ)*16 by ring]

private lemma get_root_grid {n hi R : ℕ} (hR : 0 < R) (hn : n ≤ hi) {X : ℚ}
    (hX : X ≤ (n : ℚ)/(R : ℚ)) :
    X ≤ (rootGridCap hi R : ℚ)/16 := by
  apply grid_ceil_upper hR
  rw [Nat.cast_mul,Nat.cast_ofNat]
  have hh : (16 : ℚ)*(hi : ℚ)/(16*(R : ℚ)) = (hi : ℚ)/(R : ℚ) := by field_simp
  rw [hh]
  exact hX.trans (div_le_div_of_nonneg_right (by exact_mod_cast hn) (by positivity))

private lemma get_parent_grid {n hi R q v : ℕ} (hR : 0 < R) (hn : n ≤ hi) (hq : q ≤ R)
    {X β : ℚ} (hX : X = (n : ℚ)*β) (hβ : 0 ≤ β)
    (hRaw : X ≤ (rootGridCap hi R : ℚ)/16)
    (hCap : 0 < v → β ≤ ((R : ℚ)-q)/((R : ℚ)*(v : ℚ))) :
    X ≤ (parentGridCap hi R q v : ℚ)/16 := by
  unfold parentGridCap
  by_cases hv : 0 < v
  swap
  · simpa [show v=0 by omega] using hRaw
  rw [if_neg hv.ne',Nat.cast_min]
  have hB : (0 : ℚ) < (R : ℚ)*(v : ℚ) := by positivity
  have hO : (0 : ℚ) ≤ ((R : ℚ)-q)/((R : ℚ)*(v : ℚ)) := hβ.trans (hCap hv)
  have hBound : X ≤ (hi : ℚ)*(((R : ℚ)-q)/((R : ℚ)*(v : ℚ))) := by
    rw [hX]
    exact mul_le_mul (by exact_mod_cast hn) (hCap hv) hβ (by positivity)
  have hc : X ≤ (ceilQuotient (16*hi*(R-q)) (R*v) : ℚ)/16 := by
    apply grid_ceil_upper (Nat.mul_pos hR hv)
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hq,Nat.cast_mul,Nat.cast_ofNat]
    convert hBound using 1
    field_simp
  apply (le_div_iff₀ (by norm_num : (0 : ℚ) < 16)).mpr
  exact le_min ((le_div_iff₀ (by norm_num : (0 : ℚ) < 16)).mp hRaw)
    ((le_div_iff₀ (by norm_num : (0 : ℚ) < 16)).mp hc)

private lemma parent_grid_cap_le {hi R q v : ℕ} (hR : 0 < R) (hH : hi ≤ R^2+2*R) :
    parentGridCap hi R q v ≤ 16*(R+2) := by
  have hr : rootGridCap hi R ≤ 16*(R+2) := by
    apply ceilQuotient_le hR
    nlinarith
  unfold parentGridCap
  split_ifs
  · exact hr
  · exact (min_le_left ..).trans hr

private def midTypeTest (lo hi R k p q : ℕ) : Bool :=
  let d := p+q
  let pos := posGridCap hi R p q
  let neg := negGridCap hi R p q
  let w := d-1
  let v := negParentDen p q
  (if p<q ∧ 16 ≤ pos then midSideTest lo q d pos k else true) &&
  (if 0<p ∧ 16*(w+1) ≤ neg then midSideTest lo q w (neg-16*w) k else true) &&
  (if 0<p ∧ p<q then midZeroTest lo q k else true) &&
  (if 3 ≤ q ∧ 0<p ∧ p<q then
    (List.range (d-1)).all fun j =>
      let L := j+1
      if L*R ≤ hi ∧ L*R*v ≤ (R-q)*hi then midMixedTest lo q L (d-L) k else true
    else true)

private def midBandTest (lo hi R k : ℕ) : Bool :=
  midTypeTest lo hi R k 0 1 && midTypeTest lo hi R k 1 1 &&
    ((List.range R).all fun j =>
      let q := j+1
      (List.range q).all fun p =>
        if 0 < p ∧ p.Coprime q then midTypeTest lo hi R k p q else true)

private lemma midBandTest_type {lo hi R k p q : ℕ} (hQ : 0 < q) (hqR : q ≤ R) (hpq : p ≤ q)
    (he₀ : p=0 → q=1) (he₁ : p=q → q=1) (hcop : p.Coprime q)
    (hc : midBandTest lo hi R k = true) :
    midTypeTest lo hi R k p q = true := by
  unfold midBandTest at hc
  rw [Bool.and_eq_true,Bool.and_eq_true] at hc
  by_cases hp₀ : p = 0
  · obtain rfl := he₀ hp₀
    subst p
    exact hc.1.1
  by_cases hp₁ : p = q
  · obtain rfl := he₁ hp₁
    subst p
    exact hc.1.2
  have h := List.all_eq_true.mp hc.2 (q-1) (List.mem_range.mpr (by omega))
  have hEq : q-1+1 = q := by omega
  rw [hEq] at h
  have h' := List.all_eq_true.mp h p (List.mem_range.mpr (by omega))
  rw [if_pos ⟨by omega,hcop⟩] at h'
  exact h'

set_option maxHeartbeats 2000000 in
private lemma verified_middle_band {lo hi R k n : ℕ} (hlo : 0 < lo) (hR : 2 ≤ R)
    (hRlo : R ≤ lo) (hRH : R ≤ 58) (hTop : hi ≤ R^2+2*R)
    (hnlo : lo ≤ n) (hnhi : n ≤ hi) (hNeed : proposedGap n ≤ k)
    (hCheck : midBandTest lo hi R k = true) {x y : ℚ} (h : BadlyOrdered n x y)
    (hc₁ : 2*x.num-x.den ≠ -1) (hc₂ : 2*x.num-x.den ≠ -2) :
    proposedGap n ≤ betweenCount n x y := by
  have hn : 0 < n := hlo.trans_le hnlo
  have hy' := elementaryEnd_le h
  suffices k ≤ betweenCount n x (elementaryEnd x) from
    hNeed.trans (this.trans (betweenCount_mono_right (n := n) (x := x) hy'))
  obtain ⟨hax,hbx,hy⟩ := bad_left_elem_facts h
  obtain ⟨z,hz,hδ,hmin⟩ := least_dirichlet_farey h.1.1 h.1.2.1 (by omega : 0 < R)
  obtain ⟨r,s,hBez⟩ := bezout_fraction z
  let p := z.num.toNat
  let q := z.den
  let d := p+q
  let A : ℤ := x.num*z.den-(x.den : ℤ)*z.num
  let B : ℤ := A+(d : ℤ)
  let T : ℚ := (n : ℚ)/(x.den : ℚ)
  let T' : ℚ := (n : ℚ)/((x.den : ℚ)-1)
  let U := scaledSlope n z x
  let V := scaledSlope n z (elementaryEnd x)
  let δ := (q : ℚ)*x-z.num
  let β := (z.num : ℚ)-(q : ℚ)*x
  have hP0 : 0 ≤ z.num := Rat.num_nonneg.mpr hz.1
  have hPQ : z.num ≤ z.den := by simpa [Rat.le_iff] using hz.2.1
  have hQ : 0 < q := z.pos
  have hqR : q ≤ R := hz.2.2
  have hpq : p ≤ q := by dsimp [p,q]; omega
  have hdLo : q ≤ d := Nat.le_add_left _ _
  have hdHi : d ≤ 2*R := by dsimp [d]; omega
  have h0 : p = 0 → q = 1 := by
    intro hp
    have he : z.num = 0 := by dsimp [p] at hp; omega
    dsimp [q]
    rw [Rat.zero_of_num_zero he,Rat.den_zero]
  have h1 : p = q → q = 1 := by
    intro he
    have hn : (z.num : ℚ) = (z.den : ℚ) := by
      exact_mod_cast (show z.num=(z.den : ℤ) by dsimp [p,q] at he; omega)
    have hz1 : z = 1 := by
      conv_lhs => rw [← z.num_div_den]
      rw [hn,div_self (by exact_mod_cast z.pos.ne')]
    dsimp [q]
    rw [hz1,Rat.den_one]
  have hpInt : (p : ℤ) = z.num := Int.toNat_of_nonneg hP0
  have hpAbs : p = z.num.natAbs := Int.ofNat.inj (hpInt.trans (Int.natAbs_of_nonneg hP0).symm)
  have hcop : p.Coprime q := hpAbs.symm ▸ z.reduced
  have hType := midBandTest_type hQ hqR hpq h0 h1 hcop hCheck
  unfold midTypeTest at hType
  simp only [Bool.and_eq_true] at hType
  obtain ⟨⟨⟨hTp,hTn⟩,hT0⟩,hTm⟩ := hType
  have hb : (1 : ℚ) < x.den := by exact_mod_cast (show 1 < x.den by omega)
  have hb₀ : (0 : ℚ) < x.den := by linarith
  have hb₁ : (0 : ℚ) < (x.den : ℚ)-1 := by linarith
  have hnQ : (0 : ℚ) < n := by exact_mod_cast hn
  have hbxn : (x.den : ℚ) ≤ n := by exact_mod_cast h.1.2.2
  have hT : 1 ≤ T := (le_div_iff₀ hb₀).mpr (by simpa using hbxn)
  have hT' : 1 ≤ T' := (le_div_iff₀ hb₁).mpr (by linarith)
  have hU : U = T*(A : ℚ) := by
    unfold U scaledSlope T A
    conv_lhs => rw [← x.num_div_den]
    push_cast
    field_simp
  have hV : V = T'*(B : ℚ) := by
    have hnump : (p : ℚ) = (z.num : ℚ) := by
      dsimp [p]
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hP0]
    unfold V scaledSlope elementaryEnd T' B A d
    push_cast
    rw [hnump]
    dsimp [q]
    field_simp [hb₁.ne']
    ring
  have hR' : (0 : ℚ) < R := by exact_mod_cast (by omega : 0 < R)
  have habs : |U| ≤ (n : ℚ)/(R : ℚ) := by
    dsimp [U,scaledSlope]
    rw [abs_mul, abs_of_pos hnQ]
    calc
      _ ≤ (n : ℚ)*(1/(R : ℚ)) := mul_le_mul_of_nonneg_left hδ hnQ.le
      _ = _ := by ring
  have hParents (hp : 0 < p) (hpq : p < q) :=
    computed_parent_bounds (by omega : 0 < R) hz (by dsimp [p] at hp; omega)
      (by dsimp [p,q] at hpq; omega) hδ hmin
  have hUpos : U = (n : ℚ)*δ := rfl
  have hUneg : -U = (n : ℚ)*β := by dsimp [U,scaledSlope,β,q]; ring
  have hRawP : U ≤ (rootGridCap hi R : ℚ)/16 :=
    get_root_grid (by omega) hnhi ((le_abs_self U).trans habs)
  have hRawN : -U ≤ (rootGridCap hi R : ℚ)/16 :=
    get_root_grid (by omega) hnhi ((neg_le_abs U).trans habs)
  have hBar (hp : 0 < p) (hPQ' : p < q) (hβ : 0 < β) :
      0 < negParentDen p q ∧
        β ≤ ((R : ℚ)-q)/((R : ℚ)*(negParentDen p q : ℚ)) := by
    obtain ⟨_,hv,_,hN⟩ := hParents hp hPQ'
    change midRightParent p q < q at hv
    unfold negParentDen
    rw [if_neg (by omega : ¬q ≤ 1)]
    exact ⟨by omega,hN hβ⟩
  have hNC (hp : 0 < p) (hβ : 0 < β) : -U ≤ (negGridCap hi R p q : ℚ)/16 := by
    apply get_parent_grid (by omega : 0 < R) hnhi hqR hUneg hβ.le hRawN
    intro hv
    have hPQ' : p < q := by
      by_contra! he
      have hq1 := h1 (by omega)
      simp [negParentDen,hq1] at hv
    exact (hBar hp hPQ' hβ).2
  by_cases hA0 : A = 0
  · have hXZ : x = z := by
      apply (scaledSlope_strictMono hn z).injective
      change U = _
      rw [hU,hA0,Int.cast_zero,mul_zero,scaledSlope_self]
    have hp : 0 < p := by dsimp [p]; rw [← hXZ]; omega
    have hpq' : p < q := by
      dsimp [p,q]
      rw [← hXZ]
      omega
    have hbig : q+1 ≤ d := by dsimp [d]; omega
    have hBV : d ≤ V := by
      have he : B = (d : ℤ) := by dsimp [B]; omega
      rw [hV,he,Int.cast_natCast]
      exact le_mul_of_one_le_left (by positivity) hT'
    have hL : U ≤ 0 := by rw [hU,hA0]; simp
    rw [if_pos ⟨hp,hpq'⟩] at hT0
    exact midZeroTest_sound hlo hnlo (show q+1 ≤ 180 by omega) rfl h.1.1 hy hBez hL
      ((show ((q+1 : ℕ) : ℚ) ≤ (d : ℚ) by exact_mod_cast hbig).trans hBV) hT0
  by_cases hAP : 0 < A
  · have hA1 : (1 : ℚ) ≤ (A : ℚ) := by exact_mod_cast (show 1 ≤ A by omega)
    have hU1 : 1 ≤ U := by
      rw [hU]
      simpa using mul_le_mul hT hA1 (by norm_num : (0 : ℚ) ≤ 1) (by linarith : 0 ≤ T)
    have hTle : T ≤ T' := (div_le_div_iff₀ hb₀ hb₁).mpr (by nlinarith)
    have hB : (B : ℚ) = (A : ℚ)+(d : ℚ) := by dsimp [B]; push_cast; rfl
    have hVbig : U+(d : ℚ) ≤ V := by
      have ha0 : (0 : ℚ) ≤ A := (by norm_num : (0 : ℚ) ≤ 1).trans hA1
      have hd0 : (0 : ℚ) ≤ d := by positivity
      have hmul := mul_le_mul_of_nonneg_right hTle (add_nonneg ha0 hd0)
      have hmul' := le_mul_of_one_le_left hd0 hT
      rw [hU,hV,hB]
      linarith [mul_add T (A : ℚ) (d : ℚ)]
    have hpq' : p < q := by
      by_contra! hp
      have heq : (z.num : ℚ) = (z.den : ℚ) := by
        exact_mod_cast (show z.num=(z.den : ℤ) by dsimp [p,q] at hp; omega)
      have hmult := mul_le_mul_of_nonneg_left h.1.2.1 (show (0 : ℚ) ≤ z.den by positivity)
      change 1 ≤ scaledSlope n z x at hU1
      unfold scaledSlope at hU1
      rw [heq] at hU1
      have hNeg : (z.den : ℚ)*x-(z.den : ℚ) ≤ 0 := by linarith
      have hMul := mul_nonpos_of_nonneg_of_nonpos hnQ.le hNeg
      linarith
    have hδP : 0 < δ := by
      by_contra! he
      have ht := mul_nonpos_of_nonneg_of_nonpos hnQ.le he
      rw [← hUpos] at ht
      linarith
    let cap := posGridCap hi R p q
    have hUcap : U ≤ (cap : ℚ)/16 := by
      apply get_parent_grid (by omega : 0 < R) hnhi hqR hUpos hδP.le hRawP
      intro hv
      have hp₀ : 0 < p := by
        by_contra! he
        have hq1 := h0 (by omega)
        simp [midRightParent,hq1] at hv
      exact (hParents hp₀ hpq').2.2.1 hδP
    have hCapMin : 16 ≤ cap := by exact_mod_cast (show (16 : ℚ) ≤ cap by linarith)
    have hCapMax : cap ≤ 16*(R+2) := parent_grid_cap_le (by omega) hTop
    rw [if_pos ⟨hpq',hCapMin⟩] at hTp
    exact midSideTest_sound hlo hnlo (show 0 < d by omega) (show (cap+16*d)/16 ≤ 180 by omega)
      rfl h.1.1 hy hBez (ε := 1) (Or.inl rfl) hU1 hUcap
      (by simp [U]) (by norm_num; exact hVbig) hTp
  have hAN : A < 0 := by omega
  have hp1 : 1 ≤ p := by
    by_contra! hh
    have hz0 : z.num = 0 := by dsimp [p] at hh; omega
    have hAP : 0 < A := by
      dsimp [A]
      rw [hz0,mul_zero,sub_zero]
      exact mul_pos hax (by exact_mod_cast hQ)
    omega
  have hAq : (A : ℚ) < 0 := by exact_mod_cast hAN
  have hUN : U < 0 := by rw [hU]; exact mul_neg_of_pos_of_neg (by linarith) hAq
  have hβ : 0 < β := by
    by_contra! he
    have ht := mul_nonpos_of_nonneg_of_nonpos hnQ.le he
    rw [← hUneg] at ht
    linarith
  have hB : (B : ℚ) = (A : ℚ)+(d : ℚ) := by dsimp [B]; push_cast; rfl
  by_cases hBN : B ≤ 0
  · let w := d-1
    have hwq : q ≤ w := by dsimp [w,d]; omega
    have hWd : (w : ℚ) = (d : ℚ)-1 := by exact_mod_cast (show ((w : ℤ)) = (d : ℤ)-1 by
      dsimp [w]; omega)
    have haQ : (A : ℚ) ≤ -(d : ℚ) := by
      have hB' : (B : ℚ) ≤ 0 := by exact_mod_cast hBN
      linarith
    have hAU : U ≤ -(d : ℚ) := by
      rw [hU]
      have hnon := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ T-1) (haQ.trans (neg_nonpos.mpr (by positivity)))
      nlinarith
    have hAV : V-U = T*((d : ℚ) + (B : ℚ)/((x.den : ℚ)-1)) := by
      rw [hU,hV,hB]
      dsimp [T,T']
      field_simp [hb₁.ne',hb₀.ne']
      ring
    have hAL : -(x.den : ℚ) ≤ A := by
      have hR₁ : (1 : ℚ)/(R : ℚ) ≤ 1 := by
        apply (div_le_iff₀ hR').mpr
        have hr' : (2 : ℚ) ≤ R := by exact_mod_cast hR
        linarith
      have hUn : -(n : ℚ) ≤ U := by
        have h₁ : (n : ℚ)/(R : ℚ) ≤ n := by
          calc
            _ = (n : ℚ)*(1/(R : ℚ)) := by ring
            _ ≤ (n : ℚ)*1 := mul_le_mul_of_nonneg_left hR₁ hnQ.le
            _ = _ := by ring
        linarith [neg_le_abs U, habs]
      rw [hU] at hUn
      have hTpos : 0 < T := by linarith
      have hnEq : T * (x.den : ℚ) = n := by dsimp [T]; field_simp
      rw [← hnEq, ← mul_neg] at hUn
      exact le_of_mul_le_mul_left hUn hTpos
    have hBdiv : (-1 : ℚ) < (B : ℚ)/((x.den : ℚ)-1) := by
      apply (lt_div_iff₀ hb₁).mpr
      have hd2 : (2 : ℚ) ≤ d := by exact_mod_cast (show 2 ≤ d by dsimp [d]; omega)
      linarith
    have hWV : U+(w : ℚ) ≤ V := by
      have hk₁ : (w : ℚ) ≤ (d : ℚ)+(B : ℚ)/((x.den : ℚ)-1) := by linarith
      have hk₂ := le_mul_of_one_le_left
        (show (0 : ℚ) ≤ (d : ℚ)+(B : ℚ)/((x.den : ℚ)-1) from (by positivity : (0 : ℚ) ≤ w).trans hk₁)
        hT
      linarith
    let cap := negGridCap hi R p q
    let X := -U-(w : ℚ)
    have hX : 1 ≤ X := by dsimp [X]; linarith
    have hCap := hNC hp1 hβ
    have hMin : 16*(w+1) ≤ cap := by
      have ht : (16 : ℚ)*((w : ℚ)+1) ≤ cap := by dsimp [X] at hX; linarith
      exact_mod_cast ht
    have hCapMax : cap ≤ 16*(R+2) := parent_grid_cap_le (by omega) hTop
    have hU : X ≤ ((cap-16*w : ℕ) : ℚ)/16 := by
      rw [Nat.cast_sub (show 16*w ≤ cap by omega)]
      push_cast
      dsimp [X]
      linarith
    have hH : (cap-16*w+16*w)/16 ≤ 180 := by omega
    rw [if_pos ⟨hp1,hMin⟩] at hTn
    exact midSideTest_sound hlo hnlo (show 0 < w by omega) hH rfl h.1.1 hy hBez
      (ε := -1) (Or.inr rfl) hX hU
      (by norm_num; dsimp [X]; linarith) (by norm_num; dsimp [X]; linarith) hTn
  have hBP : 0 < B := by omega
  let L := (-A).toNat
  let P := B.toNat
  have hL : 0 < L := by dsimp [L]; omega
  have hP : 0 < P := by dsimp [P]; omega
  have hLQ : (L : ℚ) = -(A : ℚ) := by exact_mod_cast (show (L : ℤ) = -A by dsimp [L]; omega)
  have hPQ' : (P : ℚ) = (B : ℚ) := by exact_mod_cast (show (P : ℤ) = B by dsimp [P]; omega)
  have hD : L+P = d := by dsimp [L,P,B]; omega
  have hpq' : p < q := by
    by_contra! he
    have hpEq : p = q := by omega
    have hq1 := h1 hpEq
    have hp' : z.num = 1 := by dsimp [p] at hpEq; omega
    have hq' : z.den = 1 := hq1
    have hA' : A = x.num-(x.den : ℤ) := by dsimp [A]; simp [hp',hq']
    have hd2 : d = 2 := by dsimp [d]; omega
    dsimp [B] at hBP
    omega
  have hq3 : 3 ≤ q := by
    by_contra! hh
    have hq2 : z.den = 2 := by dsimp [q] at *; omega
    have hz1 : z.num = 1 := by dsimp [p,q] at *; omega
    have hd3 : d = 3 := by dsimp [d]; omega
    have hA12 : A = -1 ∨ A = -2 := by dsimp [B] at hBP; omega
    have hh : A = 2*x.num-(x.den : ℤ) := by dsimp [A]; rw [hq2,hz1]; push_cast; ring
    omega
  have hLU : U ≤ -(L : ℚ) := by
    rw [hU,hLQ,neg_neg]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ T-1 by linarith) hAq.le]
  have hVP : (P : ℚ) ≤ V := by
    rw [hV,hPQ']
    exact le_mul_of_one_le_left (by exact_mod_cast hBP.le) hT'
  have hLpossible : L*R ≤ hi := by
    have hh : (L : ℚ) ≤ (hi : ℚ)/(R : ℚ) := by
      have ht := (neg_le_abs U).trans habs
      have hn : (n : ℚ) ≤ hi := by exact_mod_cast hnhi
      exact (show (L : ℚ) ≤ -U by linarith).trans
        (ht.trans (div_le_div_of_nonneg_right hn hR'.le))
    exact_mod_cast (le_div_iff₀ hR').mp hh
  let v := negParentDen p q
  obtain ⟨hv,hApprox⟩ := hBar hp1 hpq' hβ
  have hDen : (0 : ℚ) < (R : ℚ)*(v : ℚ) := by positivity
  have hLpossible' : L*R*v ≤ (R-q)*hi := by
    have hh : (L : ℚ) ≤ (hi : ℚ)*(((R : ℚ)-q)/((R : ℚ)*(v : ℚ))) := by
      have hu : -U ≤ (hi : ℚ)*(((R : ℚ)-q)/((R : ℚ)*(v : ℚ))) := by
        rw [hUneg]
        exact mul_le_mul (by exact_mod_cast hnhi) hApprox hβ.le (by positivity)
      linarith
    rw [← mul_div_assoc] at hh
    have ht := (le_div_iff₀ hDen).mp hh
    have hg : (L : ℚ)*(R : ℚ)*(v : ℚ) ≤ ((R-q : ℕ) : ℚ)*(hi : ℚ) := by
      rw [Nat.cast_sub hqR]
      nlinarith only [ht]
    exact_mod_cast hg
  rw [if_pos ⟨hq3,hp1,hpq'⟩] at hTm
  have ht := List.all_eq_true.mp hTm (L-1) (List.mem_range.mpr (by omega))
  have hLt : L-1+1 = L := by omega
  have hPt : d-L=P := by omega
  rw [hLt] at ht
  change (if L*R ≤ hi ∧ L*R*v ≤ (R-q)*hi then midMixedTest lo q L (d-L) k else true) = true at ht
  have hLR : L*R ≤ hi ∧ L*R*v ≤ (R-q)*hi := ⟨hLpossible,hLpossible'⟩
  rw [if_pos hLR,hPt] at ht
  have hz' : IsFarey n z := ⟨hz.1,hz.2.1,by omega⟩
  exact midMixedTest_sound hlo hnlo hL hP (by omega) (by omega) hz' rfl h.1.1 hy
    hBez hLU hVP ht

private structure MidBand where
  first : ℕ
  last : ℕ
  root : ℕ
  target : ℕ

private def MidBand.check (b : MidBand) : Bool :=
  decide (0 < b.first ∧ 2 ≤ b.root ∧ b.root ≤ b.first ∧ b.root ≤ 58 ∧
    b.last ≤ b.root^2+2*b.root) &&
  (List.range' b.first (b.last+1-b.first)).all (fun n => decide (proposedGap n ≤ b.target)) &&
  midBandTest b.first b.last b.root b.target

private lemma MidBand.sound {b : MidBand} (hc : b.check = true)
    {n : ℕ} (hL : b.first ≤ n) (hH : n ≤ b.last)
    {x y : ℚ} (hb : BadlyOrdered n x y)
    (hc₁ : 2*x.num-x.den ≠ -1) (hc₂ : 2*x.num-x.den ≠ -2) :
    proposedGap n ≤ betweenCount n x y := by
  simp only [MidBand.check,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hb₁,hb₂,hb₃,hb₄,hb₅⟩,hK⟩,hc⟩ := hc
  have ht := of_decide_eq_true (List.all_eq_true.mp hK n
    (List.mem_range'_1.mpr ⟨hL,by omega⟩))
  exact verified_middle_band hb₁ hb₂ hb₃ hb₄ hb₅ hL hH ht hc hb hc₁ hc₂

private def checkMidCover (finish : ℕ) : ℕ → List MidBand → Bool
  | lo, [] => decide (lo = finish)
  | lo, b::bs => decide (lo = b.first ∧ b.first ≤ b.last) && checkMidCover finish (b.last+1) bs

private lemma checkMidCover_sound {finish lo n : ℕ} {bs : List MidBand}
    (hc : checkMidCover finish lo bs = true) (hn : lo ≤ n) (hN : n < finish) :
    ∃ b ∈ bs, b.first ≤ n ∧ n ≤ b.last := by
  induction bs generalizing lo with
  | nil => have he : lo = finish := of_decide_eq_true hc; omega
  | cons b bs ih =>
    simp only [checkMidCover,Bool.and_eq_true,decide_eq_true_eq] at hc
    by_cases hh : n ≤ b.last
    · exact ⟨b,List.mem_cons_self,by omega,hh⟩
    · obtain ⟨c,hm,hL,hH⟩ := ih hc.2 (by omega)
      exact ⟨c,List.mem_cons_of_mem _ hm,hL,hH⟩

private def midRowCheck (lo hi R k j : ℕ) : Bool :=
  let q := j+1
  (List.range q).all fun p =>
    if 0 < p ∧ p.Coprime q then midTypeTest lo hi R k p q else true

private def midRowsCheck (lo hi R k m f : ℕ) : Bool :=
  (List.range' m f).all (midRowCheck lo hi R k)

private lemma midRows_join {lo hi R k m f g : ℕ}
    (hf : midRowsCheck lo hi R k m f = true)
    (hg : midRowsCheck lo hi R k (m+f) g = true) :
    midRowsCheck lo hi R k m (f+g) = true := by
  unfold midRowsCheck at *
  rw [← List.range'_append_1,List.all_append,hf,hg,Bool.and_self]

private lemma midBand_rows {lo hi R k : ℕ} (h₀ : midTypeTest lo hi R k 0 1 = true)
    (h₁ : midTypeTest lo hi R k 1 1 = true) (hAll : midRowsCheck lo hi R k 0 R = true) :
    midBandTest lo hi R k = true := by
  unfold midBandTest midRowsCheck midRowCheck at *
  rw [List.range_eq_range',hAll,h₀,h₁]
  rfl

private def midPackets (lo hi R k : ℕ) : ℕ → ℕ → Prop
  | _, 0 => True
  | m, f+1 => midRowsCheck lo hi R k m 3 = true ∧ midPackets lo hi R k (m+3) f

private lemma midPackets_sound {lo hi R k m f g : ℕ}
    (h : midPackets lo hi R k m f)
    (ht : midRowsCheck lo hi R k (m+3*f) g = true) :
    midRowsCheck lo hi R k m (3*f+g) = true := by
  induction f generalizing m with
  | zero => simpa using ht
  | succ f ih =>
    obtain ⟨hf,hr⟩ := h
    have he : m+3*(f+1) = m+3+3*f := by omega
    rw [he] at ht
    simpa only [show 3*(f+1)+g = 3+(3*f+g) by omega] using midRows_join hf (ih hr ht)

private lemma midBand_packets {lo hi R k : ℕ} (f g : ℕ) (hr : R = 3*f+g)
    (h₀ : midTypeTest lo hi R k 0 1 = true) (h₁ : midTypeTest lo hi R k 1 1 = true)
    (h : midPackets lo hi R k 0 f) (ht : midRowsCheck lo hi R k (3*f) g = true) :
    midBandTest lo hi R k = true := by
  apply midBand_rows h₀ h₁
  have hs := midPackets_sound h (by simpa only [Nat.zero_add] using ht)
  rwa [← hr] at hs

private def middleRanges : List MidBand :=
  [⟨529, 534, 23, 136⟩,
    ⟨535, 540, 23, 138⟩,
    ⟨541, 546, 23, 139⟩,
    ⟨547, 552, 23, 141⟩,
    ⟨553, 558, 23, 142⟩,
    ⟨559, 564, 23, 144⟩,
    ⟨565, 570, 23, 145⟩,
    ⟨571, 575, 23, 147⟩,
    ⟨576, 581, 24, 148⟩,
    ⟨582, 587, 24, 150⟩,
    ⟨588, 593, 24, 151⟩,
    ⟨594, 599, 24, 153⟩,
    ⟨600, 606, 24, 154⟩,
    ⟨607, 613, 24, 156⟩,
    ⟨614, 620, 24, 158⟩,
    ⟨621, 624, 24, 159⟩,
    ⟨625, 631, 25, 161⟩,
    ⟨632, 638, 25, 162⟩,
    ⟨639, 645, 25, 164⟩,
    ⟨646, 652, 25, 166⟩,
    ⟨653, 659, 25, 168⟩,
    ⟨660, 666, 25, 169⟩,
    ⟨667, 673, 25, 171⟩,
    ⟨674, 675, 25, 172⟩,
    ⟨676, 682, 26, 173⟩,
    ⟨683, 689, 26, 175⟩,
    ⟨690, 696, 26, 177⟩,
    ⟨697, 703, 26, 179⟩,
    ⟨704, 711, 26, 181⟩,
    ⟨712, 719, 26, 183⟩,
    ⟨720, 727, 26, 185⟩,
    ⟨728, 728, 26, 183⟩,
    ⟨729, 736, 27, 187⟩,
    ⟨737, 739, 27, 188⟩,
    ⟨740, 769, 27, 195⟩,
    ⟨770, 783, 27, 199⟩,
    ⟨784, 815, 28, 207⟩,
    ⟨816, 840, 28, 213⟩,
    ⟨841, 874, 29, 221⟩,
    ⟨875, 899, 29, 228⟩,
    ⟨900, 936, 30, 237⟩,
    ⟨937, 960, 30, 243⟩,
    ⟨961, 999, 31, 253⟩,
    ⟨1000, 1023, 31, 259⟩,
    ⟨1024, 1064, 32, 269⟩,
    ⟨1065, 1088, 32, 275⟩,
    ⟨1089, 1132, 33, 286⟩,
    ⟨1133, 1155, 33, 292⟩,
    ⟨1156, 1202, 34, 303⟩,
    ⟨1203, 1224, 34, 309⟩,
    ⟨1225, 1274, 35, 321⟩,
    ⟨1275, 1295, 35, 327⟩,
    ⟨1296, 1347, 36, 340⟩,
    ⟨1348, 1368, 36, 345⟩,
    ⟨1369, 1423, 37, 359⟩,
    ⟨1424, 1443, 37, 364⟩,
    ⟨1444, 1501, 38, 378⟩,
    ⟨1502, 1520, 38, 383⟩,
    ⟨1521, 1581, 39, 398⟩,
    ⟨1582, 1599, 39, 403⟩,
    ⟨1600, 1664, 40, 419⟩,
    ⟨1665, 1680, 40, 423⟩,
    ⟨1681, 1748, 41, 440⟩,
    ⟨1749, 1763, 41, 444⟩,
    ⟨1764, 1834, 42, 461⟩,
    ⟨1835, 1848, 42, 465⟩,
    ⟨1849, 1922, 43, 483⟩,
    ⟨1923, 1935, 43, 487⟩,
    ⟨1936, 2013, 44, 506⟩,
    ⟨2014, 2024, 44, 509⟩,
    ⟨2025, 2106, 45, 529⟩,
    ⟨2107, 2115, 45, 532⟩,
    ⟨2116, 2200, 46, 553⟩,
    ⟨2201, 2208, 46, 555⟩,
    ⟨2209, 2297, 47, 577⟩,
    ⟨2298, 2303, 47, 579⟩,
    ⟨2304, 2396, 48, 602⟩,
    ⟨2397, 2400, 48, 603⟩,
    ⟨2401, 2497, 49, 627⟩,
    ⟨2498, 2499, 49, 628⟩,
    ⟨2500, 2600, 50, 653⟩,
    ⟨2601, 2703, 51, 679⟩,
    ⟨2704, 2808, 52, 705⟩,
    ⟨2809, 2915, 53, 732⟩,
    ⟨2916, 3024, 54, 759⟩,
    ⟨3025, 3135, 55, 787⟩,
    ⟨3136, 3248, 56, 815⟩,
    ⟨3249, 3363, 57, 844⟩,
    ⟨3364, 3480, 58, 873⟩]

private lemma middleRanges_cover : checkMidCover 3481 529 middleRanges = true := by
  decide +kernel

set_option maxHeartbeats 12000000000 in
set_option maxRecDepth 32000 in
theorem main_proof : ∀ n : ℕ, 92 ≤ n →
    a n = n / 4 + (if n % 4 = 0 then 1 else if n % 4 = 3 then 4 else 2) := by
  have noncentral_base {n : ℕ} (hlo : 92 ≤ n) (hhi : n ≤ 528)
      {x y : ℚ} (h : BadlyOrdered n x y) (hc₁ : 2*x.num-x.den ≠ -1) (hc₂ : 2*x.num-x.den ≠ -2) :
      proposedGap n ≤ betweenCount n x y := by
    have verified_band_92 {n : ℕ} (hlo : 92 ≤ n) (hhi : n ≤ 99)
        {x y : ℚ} (h : BadlyOrdered n x y) (hc₁ : 2*x.num-x.den ≠ -1) (hc₂ : 2*x.num-x.den ≠ -2) :
        proposedGap n ≤ betweenCount n x y := by
      refine certified_band_chain (lo := 92) (hi := 99) (k := 28) (s := (B 0 1 1 92 1 65 1 64))
        (ch := [(512,(B 12 61 13 66 5 24 19 91)),(512,(B 28 71 15 38 15 37 28 69)),(512,(B 29 49 45 76 38 63 35 58)),(512,(B 56 71 71 90 71 89 4 5)),
          (505,(B 49 50 50 51 77 78 78 79))])
        (by decide) (by decide) (by decide +kernel) ?_ (by decide) (by decide +kernel) hlo hhi h hc₁ hc₂
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel

    have verified_band_100 {n : ℕ} (hlo : 100 ≤ n) (hhi : n ≤ 108)
        {x y : ℚ} (h : BadlyOrdered n x y) (hc₁ : 2*x.num-x.den ≠ -1) (hc₂ : 2*x.num-x.den ≠ -2) :
        proposedGap n ≤ betweenCount n x y := by
      refine certified_band_chain (lo := 100) (hi := 108) (k := 30) (s := (B 0 1 1 100 1 71 1 70))
        (ch := [(512,(B 12 71 11 65 8 45 13 73)),(512,(B 26 77 25 74 9 26 26 75)),(512,(B 37 73 36 71 50 97 33 64)),(512,(B 31 46 60 89 41 60 54 79)),
          (512,(B 37 44 53 63 40 47 63 74)),(438,(B 54 55 55 56 84 85 85 86))])
        (by decide) (by decide) (by decide +kernel) ?_ (by decide) (by decide +kernel) hlo hhi h hc₁ hc₂
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel

    have verified_band_109 {n : ℕ} (hlo : 109 ≤ n) (hhi : n ≤ 117)
        {x y : ℚ} (h : BadlyOrdered n x y) (hc₁ : 2*x.num-x.den ≠ -1) (hc₂ : 2*x.num-x.den ≠ -2) :
        proposedGap n ≤ betweenCount n x y := by
      refine certified_band_chain (lo := 109) (hi := 117) (k := 32) (s := (B 0 1 1 109 1 78 1 77))
        (ch := [(512,(B 6 43 13 93 15 101 11 74)),(512,(B 29 104 12 43 19 66 17 59)),(512,(B 28 67 23 55 26 61 29 68)),(512,(B 29 52 53 95 43 76 30 53)),
          (512,(B 39 56 62 89 43 61 55 78)),(512,(B 61 73 56 67 27 32 92 109)),(512,(B 71 73 36 37 103 105 52 53)),(41,(B 58 59 59 60 90 91 91 92))])
        (by decide) (by decide) (by decide +kernel) ?_ (by decide) (by decide +kernel) hlo hhi h hc₁ hc₂
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel

    have verified_band_118 {n : ℕ} (hlo : 118 ≤ n) (hhi : n ≤ 127)
        {x y : ℚ} (h : BadlyOrdered n x y) (hc₁ : 2*x.num-x.den ≠ -1) (hc₂ : 2*x.num-x.den ≠ -2) :
        proposedGap n ≤ betweenCount n x y := by
      refine certified_band_chain (lo := 118) (hi := 127) (k := 35) (s := (B 0 1 1 118 1 84 1 83))
        (ch := [(512,(B 13 108 10 83 9 70 13 101)),(512,(B 13 54 20 83 26 105 27 109)),(512,(B 35 97 13 36 31 84 24 65)),(512,(B 37 77 25 52 21 43 43 88)),
          (512,(B 59 98 56 93 64 105 25 41)),(512,(B 75 104 44 61 35 48 62 85)),(512,(B 53 63 69 82 96 113 17 20)),(512,(B 74 77 99 103 63 65 95 98)),
          (107,(B 63 64 64 65 98 99 99 100))])
        (by decide) (by decide) (by decide +kernel) ?_ (by decide) (by decide +kernel) hlo hhi h hc₁ hc₂
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel

    have verified_band_128 {n : ℕ} (hlo : 128 ≤ n) (hhi : n ≤ 138)
        {x y : ℚ} (h : BadlyOrdered n x y) (hc₁ : 2*x.num-x.den ≠ -1) (hc₂ : 2*x.num-x.den ≠ -2) :
        proposedGap n ≤ betweenCount n x y := by
      refine certified_band_chain (lo := 128) (hi := 138) (k := 37) (s := (B 0 1 1 128 1 92 1 91))
        (ch := [(512,(B 13 127 4 39 13 119 7 64)),(512,(B 10 49 19 93 15 71 26 123)),(512,(B 26 85 15 49 21 67 37 118)),(512,(B 51 125 20 49 49 118 27 65)),
          (512,(B 49 96 24 47 59 114 44 85)),(512,(B 41 67 71 116 13 21 70 113)),(512,(B 72 101 77 108 31 43 75 104)),(512,(B 84 103 31 38 65 79 79 96)),
          (512,(B 100 109 89 97 86 93 37 40)),(355,(B 69 70 70 71 106 107 107 108))])
        (by decide) (by decide) (by decide +kernel) ?_ (by decide) (by decide +kernel) hlo hhi h hc₁ hc₂
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel

    have verified_band_139 {n : ℕ} (hlo : 139 ≤ n) (hhi : n ≤ 150)
        {x y : ℚ} (h : BadlyOrdered n x y) (hc₁ : 2*x.num-x.den ≠ -1) (hc₂ : 2*x.num-x.den ≠ -2) :
        proposedGap n ≤ betweenCount n x y := by
      refine certified_band_chain (lo := 139) (hi := 150) (k := 40) (s := (B 0 1 1 139 1 100 1 99))
        (ch := [(512,(B 12 139 7 81 7 75 10 107)),(512,(B 5 29 24 139 12 67 19 106)),(512,(B 8 31 31 120 31 117 22 83)),(512,(B 31 90 41 119 33 94 46 131)),
          (512,(B 31 72 59 137 45 103 52 119)),(512,(B 47 91 31 60 34 65 45 86)),(512,(B 47 78 44 73 81 133 67 110)),(512,(B 64 93 53 77 91 131 66 95)),
          (512,(B 89 115 24 31 57 73 82 105)),(512,(B 80 93 117 136 13 15 111 128)),(512,(B 122 129 35 37 20 21 121 127)),(256,(B 75 76 76 77 115 116 116 117))])
        (by decide) (by decide) (by decide +kernel) ?_ (by decide) (by decide +kernel) hlo hhi h hc₁ hc₂
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel

    have verified_band_151 {n : ℕ} (hlo : 151 ≤ n) (hhi : n ≤ 163)
        {x y : ℚ} (h : BadlyOrdered n x y) (hc₁ : 2*x.num-x.den ≠ -1) (hc₂ : 2*x.num-x.den ≠ -2) :
        proposedGap n ≤ betweenCount n x y := by
      refine certified_band_chain (lo := 151) (hi := 163) (k := 44) (s := (B 0 1 1 151 1 108 1 107))
        (ch := [(512,(B 5 68 7 95 7 88 9 113)),(512,(B 13 89 19 130 16 105 9 59)),(512,(B 23 105 16 73 16 71 23 102)),(512,(B 26 89 19 65 37 124 20 67)),
          (512,(B 42 115 19 52 55 148 42 113)),(512,(B 32 73 57 130 4 9 65 146)),(512,(B 65 127 43 84 29 56 72 139)),(512,(B 83 142 38 65 75 127 88 149)),
          (512,(B 71 108 48 73 63 95 65 98)),(512,(B 103 141 19 26 14 19 101 137)),(512,(B 86 107 41 51 98 121 81 100)),(512,(B 64 73 121 138 98 111 83 94)),
          (512,(B 131 138 75 79 107 112 43 45)),(282,(B 81 82 82 83 125 126 126 127))])
        (by decide) (by decide) (by decide +kernel) ?_ (by decide) (by decide +kernel) hlo hhi h hc₁ hc₂
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel

    have verified_band_164 {n : ℕ} (hlo : 164 ≤ n) (hhi : n ≤ 177)
        {x y : ℚ} (h : BadlyOrdered n x y) (hc₁ : 2*x.num-x.den ≠ -1) (hc₂ : 2*x.num-x.den ≠ -2) :
        proposedGap n ≤ betweenCount n x y := by
      refine certified_band_chain (lo := 164) (hi := 177) (k := 47) (s := (B 0 1 1 164 1 118 1 117))
        (ch := [(512,(B 10 161 1 16 3 44 11 161)),(512,(B 15 121 16 129 13 100 16 123)),(512,(B 11 59 25 134 29 151 5 26)),(512,(B 31 125 32 129 27 106 40 157)),
          (512,(B 32 103 23 74 25 79 44 139)),(512,(B 22 59 47 126 25 66 61 161)),(512,(B 27 62 71 163 56 127 71 161)),(512,(B 61 123 62 125 57 113 56 111)),
          (512,(B 47 84 61 109 87 154 13 23)),(512,(B 74 119 51 82 59 94 86 137)),(512,(B 13 19 102 149 89 129 69 100)),(512,(B 91 122 47 63 79 105 76 101)),
          (512,(B 38 47 131 162 127 156 92 113)),(512,(B 74 85 101 116 71 81 135 154)),(512,(B 124 133 69 74 76 81 137 146)),(478,(B 88 89 89 90 135 136 136 137))])
        (by decide) (by decide) (by decide +kernel) ?_ (by decide) (by decide +kernel) hlo hhi h hc₁ hc₂
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel

    have verified_band_178 {n : ℕ} (hlo : 178 ≤ n) (hhi : n ≤ 192)
        {x y : ℚ} (h : BadlyOrdered n x y) (hc₁ : 2*x.num-x.den ≠ -1) (hc₂ : 2*x.num-x.den ≠ -2) :
        proposedGap n ≤ betweenCount n x y := by
      refine certified_band_chain (lo := 178) (hi := 192) (k := 51) (s := (B 0 1 1 178 1 128 1 127))
        (ch := [(512,(B 5 94 9 169 8 137 9 154)),(512,(B 5 47 18 169 17 152 16 143)),(512,(B 25 157 18 113 12 73 25 152)),(512,(B 7 33 31 146 38 175 5 23)),
          (512,(B 43 162 30 113 33 122 23 85)),(512,(B 7 22 50 157 54 167 11 34)),(512,(B 36 97 49 132 29 77 55 146)),(512,(B 53 125 67 158 55 128 52 121)),
          (512,(B 73 153 21 44 55 114 69 143)),(512,(B 87 164 26 49 15 28 82 153)),(512,(B 94 161 87 149 63 107 53 90)),(512,(B 7 11 107 168 111 173 77 120)),
          (512,(B 91 132 111 161 66 95 107 154)),(512,(B 121 163 49 66 68 91 71 95)),(512,(B 35 44 109 137 109 136 105 131)),(512,(B 28 33 129 152 146 171 111 130)),
          (512,(B 119 132 55 61 68 75 107 118)),(512,(B 146 153 167 175 71 74 166 173)),(356,(B 96 97 97 98 147 148 148 149))])
        (by decide) (by decide) (by decide +kernel) ?_ (by decide) (by decide +kernel) hlo hhi h hc₁ hc₂
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel

    have verified_band_193 {n : ℕ} (hlo : 193 ≤ n) (hhi : n ≤ 208)
        {x y : ℚ} (h : BadlyOrdered n x y) (hc₁ : 2*x.num-x.den ≠ -1) (hc₂ : 2*x.num-x.den ≠ -2) :
        proposedGap n ≤ betweenCount n x y := by
      refine certified_band_chain (lo := 193) (hi := 208) (k := 55) (s := (B 0 1 1 193 1 139 1 138))
        (ch := [(512,(B 5 111 6 133 8 161 9 181)),(512,(B 15 167 8 89 7 74 16 169)),(512,(B 23 171 7 52 17 122 23 165)),(512,(B 26 145 33 184 7 38 33 179)),
          (512,(B 24 107 35 156 30 131 41 179)),(512,(B 39 145 46 171 37 135 17 62)),(512,(B 43 137 27 86 51 160 22 69)),(512,(B 47 131 61 170 4 11 67 184)),
          (512,(B 44 109 65 161 29 71 67 164)),(512,(B 13 29 74 165 53 117 82 181)),(512,(B 33 67 67 136 73 147 74 149)),(512,(B 57 106 64 119 89 164 19 35)),
          (512,(B 60 103 67 115 37 63 84 143)),(512,(B 101 161 32 51 55 87 98 155)),(512,(B 115 171 76 113 86 127 107 158)),(512,(B 104 145 137 191 109 151 122 169)),
          (512,(B 16 21 141 185 125 163 102 133)),(512,(B 96 119 71 88 56 69 125 154)),(512,(B 86 101 109 128 119 139 125 146)),(512,(B 147 164 173 193 155 172 73 81)),
          (512,(B 175 186 16 17 35 37 158 167)),(512,(B 131 133 66 67 93 94 187 189)),(69,(B 104 105 105 106 159 160 160 161))])
        (by decide) (by decide) (by decide +kernel) ?_ (by decide) (by decide +kernel) hlo hhi h hc₁ hc₂
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel

    have verified_band_209 {n : ℕ} (hlo : 209 ≤ n) (hhi : n ≤ 225)
        {x y : ℚ} (h : BadlyOrdered n x y) (hc₁ : 2*x.num-x.den ≠ -1) (hc₂ : 2*x.num-x.den ≠ -2) :
        proposedGap n ≤ betweenCount n x y := by
      refine certified_band_chain (lo := 209) (hi := 225) (k := 59) (s := (B 0 1 1 209 1 151 1 150))
        (ch := [(512,(B 8 207 7 181 7 163 4 93)),(512,(B 14 183 15 196 10 123 17 209)),(512,(B 23 200 13 113 19 159 11 92)),(512,(B 17 111 19 124 23 146 26 165)),
          (512,(B 32 167 23 120 39 199 10 51)),(512,(B 37 161 20 87 26 111 41 175)),(512,(B 26 97 37 138 52 191 55 202)),(512,(B 53 173 19 62 60 193 37 119)),
          (512,(B 69 200 59 171 73 209 51 146)),(512,(B 77 201 59 154 43 111 74 191)),(512,(B 67 159 59 140 63 148 43 101)),(512,(B 91 198 74 161 71 153 84 181)),
          (512,(B 78 157 79 159 74 147 73 145)),(512,(B 96 179 59 110 53 98 86 159)),(512,(B 50 87 73 127 106 183 95 164)),(512,(B 122 199 103 168 50 81 121 196)),
          (512,(B 125 192 28 43 78 119 137 209)),(512,(B 111 161 131 190 127 183 93 134)),(512,(B 99 136 91 125 93 127 145 198)),(512,(B 95 124 154 201 47 61 131 170)),
          (512,(B 37 46 144 179 148 183 55 68)),(512,(B 134 159 59 70 133 157 61 72)),(512,(B 170 193 37 42 139 157 85 96)),(512,(B 125 136 91 99 109 118 97 105)),
          (512,(B 45 47 158 165 126 131 101 105)),(469,(B 112 113 113 114 171 172 172 173))])
        (by decide) (by decide) (by decide +kernel) ?_ (by decide) (by decide +kernel) hlo hhi h hc₁ hc₂
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel

    have verified_band_226 {n : ℕ} (hlo : 226 ≤ n) (hhi : n ≤ 244)
        {x y : ℚ} (h : BadlyOrdered n x y) (hc₁ : 2*x.num-x.den ≠ -1) (hc₂ : 2*x.num-x.den ≠ -2) :
        proposedGap n ≤ betweenCount n x y := by
      refine certified_band_chain (lo := 226) (hi := 244) (k := 64) (s := (B 0 1 1 226 1 163 1 162))
        (ch := [(512,(B 6 181 7 211 6 161 5 134)),(512,(B 11 167 6 91 11 157 15 214)),(512,(B 8 81 17 172 7 68 17 165)),(512,(B 22 167 17 129 11 81 25 184)),
          (512,(B 13 79 27 164 25 148 37 219)),(512,(B 31 157 16 81 21 104 41 203)),(512,(B 41 178 44 191 42 179 23 98)),(512,(B 39 148 34 129 19 71 53 198)),
          (512,(B 43 145 35 118 43 143 40 133)),(512,(B 51 155 26 79 74 221 73 218)),(512,(B 25 69 79 218 70 191 81 221)),(512,(B 49 124 66 167 71 178 73 183)),
          (512,(B 83 194 86 201 83 192 16 37)),(512,(B 71 154 77 167 47 101 74 159)),(512,(B 79 160 40 81 87 175 88 177)),(512,(B 97 184 29 55 110 207 93 175)),
          (512,(B 93 166 79 141 57 101 92 163)),(512,(B 121 204 35 59 126 211 43 72)),(512,(B 67 107 129 206 121 192 75 119)),(512,(B 85 129 114 173 59 89 120 181)),
          (512,(B 128 185 137 198 126 181 55 79)),(512,(B 29 40 153 211 148 203 35 48)),(512,(B 119 157 166 219 141 185 125 164)),(512,(B 155 196 121 153 31 39 159 200)),
          (512,(B 145 176 131 159 101 122 178 215)),(512,(B 161 188 167 195 99 115 130 151)),(512,(B 121 136 113 127 143 160 101 113)),(512,(B 202 219 107 116 164 177 101 109)),
          (512,(B 171 179 107 112 189 197 71 74)),(512,(B 79 80 159 161 111 112 223 225)),(76,(B 122 123 123 124 186 187 187 188))])
        (by decide) (by decide) (by decide +kernel) ?_ (by decide) (by decide +kernel) hlo hhi h hc₁ hc₂
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel

    have verified_band_245 {n : ℕ} (hlo : 245 ≤ n) (hhi : n ≤ 264)
        {x y : ℚ} (h : BadlyOrdered n x y) (hc₁ : 2*x.num-x.den ≠ -1) (hc₂ : 2*x.num-x.den ≠ -2) :
        proposedGap n ≤ betweenCount n x y := by
      refine certified_band_chain (lo := 245) (hi := 264) (k := 69) (s := (B 0 1 1 245 1 177 1 176))
        (ch := [(512,(B 5 176 6 211 7 219 4 125)),(512,(B 7 125 13 232 13 218 4 67)),(512,(B 13 155 12 143 19 217 12 137)),(512,(B 17 152 16 143 23 199 20 173)),
          (512,(B 6 43 31 222 27 188 26 181)),(512,(B 26 155 25 149 31 181 37 216)),(512,(B 25 128 42 215 33 166 34 171)),(512,(B 23 103 44 197 32 141 37 163)),
          (512,(B 39 155 38 151 62 243 37 145)),(512,(B 67 240 55 197 69 244 28 99)),(512,(B 31 101 66 215 32 103 55 177)),(512,(B 54 161 53 158 41 121 61 180)),
          (512,(B 78 215 41 113 70 191 81 221)),(512,(B 93 238 34 87 43 109 58 147)),(512,(B 49 117 80 191 30 71 101 239)),(512,(B 67 150 88 197 109 242 50 111)),
          (512,(B 102 215 65 137 87 182 98 205)),(512,(B 80 159 79 157 39 77 116 229)),(512,(B 35 66 96 181 125 234 39 73)),(512,(B 115 206 91 163 59 105 127 226)),
          (512,(B 92 157 109 186 128 217 105 178)),(512,(B 148 241 113 184 76 123 131 212)),(512,(B 95 148 147 229 113 175 144 223)),(512,(B 65 97 128 191 95 141 126 187)),
          (512,(B 97 139 164 235 134 191 87 124)),(512,(B 82 113 127 175 151 207 89 122)),(512,(B 153 203 101 134 128 169 153 202)),(512,(B 68 87 179 229 106 135 117 149)),
          (512,(B 191 236 17 21 135 166 196 241)),(512,(B 139 166 103 123 127 151 90 107)),(512,(B 199 230 122 141 179 206 126 145)),(512,(B 142 159 117 131 113 126 200 223)),
          (512,(B 163 177 198 215 221 239 86 93)),(512,(B 204 215 167 176 181 190 161 169)),(512,(B 167 171 209 214 197 201 148 151)),(311,(B 132 133 133 134 201 202 202 203))])
        (by decide) (by decide) (by decide +kernel) ?_ (by decide) (by decide +kernel) hlo hhi h hc₁ hc₂
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel

    have verified_band_265 {n : ℕ} (hlo : 265 ≤ n) (hhi : n ≤ 286)
        {x y : ℚ} (h : BadlyOrdered n x y) (hc₁ : 2*x.num-x.den ≠ -1) (hc₂ : 2*x.num-x.den ≠ -2) :
        proposedGap n ≤ betweenCount n x y := by
      refine certified_band_chain (lo := 265) (hi := 286) (k := 74) (s := (B 0 1 1 265 1 192 1 191))
        (ch := [(512,(B 2 83 5 207 4 145 5 181)),(512,(B 7 146 6 125 2 39 13 253)),(512,(B 12 167 11 153 16 213 13 173)),(512,(B 15 157 13 136 26 263 9 91)),
          (512,(B 29 243 8 67 20 163 27 220)),(512,(B 31 216 30 209 38 259 27 184)),(512,(B 35 209 34 203 36 211 43 252)),(512,(B 38 199 17 89 41 211 48 247)),
          (512,(B 49 228 23 107 50 229 19 87)),(512,(B 37 155 53 222 23 95 54 223)),(512,(B 47 179 26 99 62 233 33 124)),(512,(B 45 157 43 150 49 169 29 100)),
          (512,(B 76 245 9 29 75 239 59 188)),(512,(B 71 212 70 209 51 151 76 225)),(512,(B 82 229 53 148 30 83 77 213)),(512,(B 55 144 89 233 37 96 69 179)),
          (512,(B 69 170 41 101 70 171 61 149)),(512,(B 52 121 101 235 68 157 81 187)),(512,(B 112 247 39 86 69 151 85 186)),(512,(B 95 199 74 155 113 235 88 183)),
          (512,(B 106 211 105 209 99 196 49 97)),(512,(B 125 238 52 99 120 227 83 157)),(512,(B 95 173 67 122 121 219 142 257)),(512,(B 149 260 98 171 83 144 132 229)),
          (512,(B 108 181 145 243 146 243 143 238)),(512,(B 157 253 18 29 161 258 83 133)),(512,(B 107 166 78 121 116 179 151 233)),(512,(B 103 154 101 151 84 125 125 186)),
          (512,(B 182 263 9 13 151 217 135 194)),(512,(B 53 74 154 215 77 107 172 239)),(512,(B 37 50 168 227 197 265 113 152)),(512,(B 152 199 55 72 89 116 122 159)),
          (512,(B 141 179 167 212 197 249 72 91)),(512,(B 181 223 125 154 119 146 216 265)),(512,(B 127 152 188 225 125 149 99 118)),(512,(B 214 249 159 185 107 124 170 197)),
          (512,(B 189 214 121 137 219 247 133 150)),(512,(B 127 140 215 237 112 123 163 179)),(512,(B 175 188 202 217 128 137 185 198)),(512,(B 190 199 169 177 251 262 137 143)),
          (512,(B 91 93 228 233 107 109 161 164)),(334,(B 143 144 144 145 217 218 218 219))])
        (by decide) (by decide) (by decide +kernel) ?_ (by decide) (by decide +kernel) hlo hhi h hc₁ hc₂
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel

    have verified_band_287 {n : ℕ} (hlo : 287 ≤ n) (hhi : n ≤ 309)
        {x y : ℚ} (h : BadlyOrdered n x y) (hc₁ : 2*x.num-x.den ≠ -1) (hc₂ : 2*x.num-x.den ≠ -2) :
        proposedGap n ≤ betweenCount n x y := by
      refine certified_band_chain (lo := 287) (hi := 309) (k := 80) (s := (B 0 1 1 287 1 208 1 207))
        (ch := [(512,(B 5 243 2 97 5 209 4 167)),(512,(B 11 269 9 220 10 227 3 68)),(512,(B 17 278 3 49 11 171 13 202)),(512,(B 15 184 19 233 21 248 5 59)),
          (512,(B 27 265 16 157 19 181 21 200)),(512,(B 16 131 27 221 29 231 28 223)),(512,(B 35 246 36 253 36 247 7 48)),(512,(B 36 221 29 178 33 199 34 205)),
          (512,(B 35 191 46 251 30 161 41 220)),(512,(B 45 221 56 275 43 208 49 237)),(512,(B 43 192 28 125 52 229 57 251)),(512,(B 32 131 43 176 47 190 71 287)),
          (512,(B 68 257 9 34 71 265 56 209)),(512,(B 49 172 51 179 32 111 79 274)),(512,(B 69 226 40 131 83 269 54 175)),(512,(B 14 43 85 261 47 143 71 216)),
          (512,(B 91 263 9 26 22 63 95 272)),(512,(B 85 232 48 131 17 46 95 257)),(512,(B 29 75 99 256 108 277 85 218)),(512,(B 35 86 116 285 73 178 89 217)),
          (512,(B 91 213 47 110 31 72 121 281)),(512,(B 107 239 30 67 101 224 124 275)),(512,(B 117 250 22 47 90 191 131 278)),(512,(B 104 213 125 256 85 173 57 116)),
          (512,(B 85 167 113 222 21 41 146 285)),(512,(B 118 223 127 240 107 201 74 139)),(512,(B 111 202 61 111 152 275 131 237)),(512,(B 102 179 155 272 145 253 47 82)),
          (512,(B 121 205 85 144 54 91 127 214)),(512,(B 58 95 127 208 143 233 116 189)),(512,(B 176 279 135 214 97 153 123 194)),(512,(B 28 43 183 281 53 81 142 217)),
          (512,(B 178 265 133 198 110 163 137 203)),(512,(B 110 159 119 172 155 223 57 82)),(512,(B 47 66 193 271 88 123 171 239)),(512,(B 178 243 63 86 142 193 181 246)),
          (512,(B 64 85 189 251 183 242 152 201)),(512,(B 133 172 191 247 191 246 66 85)),(512,(B 223 281 50 63 98 123 149 187)),(512,(B 197 242 162 199 143 175 219 268)),
          (512,(B 237 284 116 139 232 277 165 197)),(512,(B 241 282 194 227 151 176 145 169)),(512,(B 239 273 232 265 101 115 166 189)),(512,(B 214 239 137 153 177 197 239 266)),
          (512,(B 239 261 163 178 249 271 34 37)),(512,(B 161 172 205 219 139 148 170 181)),(512,(B 197 206 219 229 166 173 261 272)),(512,(B 125 128 167 171 243 248 146 149)),
          (449,(B 154 155 155 156 234 235 235 236))])
        (by decide) (by decide) (by decide +kernel) ?_ (by decide) (by decide +kernel) hlo hhi h hc₁ hc₂
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel

    have verified_band_310 {n : ℕ} (hlo : 310 ≤ n) (hhi : n ≤ 334)
        {x y : ℚ} (h : BadlyOrdered n x y) (hc₁ : 2*x.num-x.den ≠ -1) (hc₂ : 2*x.num-x.den ≠ -2) :
        proposedGap n ≤ betweenCount n x y := by
      refine certified_band_chain (lo := 310) (hi := 334) (k := 86) (s := (B 0 1 1 310 1 225 1 224))
        (ch := [(512,(B 5 282 3 169 5 242 3 145)),(512,(B 3 85 10 283 11 289 4 105)),(512,(B 1 19 16 303 16 287 15 269)),(512,(B 11 157 15 214 16 219 19 260)),
          (512,(B 17 194 22 251 19 210 20 221)),(512,(B 23 219 25 238 23 213 27 250)),(512,(B 13 106 33 269 22 175 21 167)),(512,(B 37 264 15 107 38 265 37 258)),
          (512,(B 32 203 35 222 35 218 22 137)),(512,(B 31 177 24 137 13 73 44 247)),(512,(B 58 301 37 192 53 271 9 46)),(512,(B 33 157 37 176 13 61 55 258)),
          (512,(B 64 281 41 180 65 282 68 295)),(512,(B 38 155 51 208 63 254 32 129)),(512,(B 67 255 36 137 72 271 55 207)),(512,(B 44 157 81 289 79 279 32 113)),
          (512,(B 92 309 53 178 40 133 77 256)),(512,(B 64 203 35 111 85 267 78 245)),(512,(B 90 271 91 274 42 125 83 247)),(512,(B 41 117 75 214 47 133 88 249)),
          (512,(B 32 87 103 280 109 294 33 89)),(512,(B 42 109 79 205 33 85 106 273)),(512,(B 110 273 27 67 97 239 69 170)),(512,(B 66 157 103 245 69 163 127 300)),
          (512,(B 113 258 53 121 97 220 56 127)),(512,(B 46 101 133 292 11 24 138 301)),(512,(B 61 129 96 203 128 269 69 145)),(512,(B 127 259 51 104 109 221 73 148)),
          (512,(B 31 61 154 303 139 272 23 45)),(512,(B 72 137 113 215 65 123 102 193)),(512,(B 82 151 145 267 83 152 160 293)),(512,(B 139 248 88 157 111 197 71 126)),
          (512,(B 100 173 137 237 61 105 165 284)),(512,(B 184 309 53 89 149 249 76 127)),(512,(B 187 305 84 137 130 211 191 310)),(512,(B 70 111 181 287 102 161 185 292)),
          (512,(B 81 125 197 304 69 106 166 255)),(512,(B 143 215 145 218 204 305 101 151)),(512,(B 97 142 166 243 59 86 212 309)),(512,(B 96 137 185 264 178 253 197 280)),
          (512,(B 209 291 130 181 75 104 194 269)),(512,(B 167 227 103 140 65 88 212 287)),(512,(B 171 227 113 150 152 201 121 160)),(512,(B 121 157 158 205 188 243 147 190)),
          (512,(B 67 85 242 307 125 158 197 249)),(512,(B 112 139 195 242 224 277 93 115)),(512,(B 149 181 163 198 195 236 176 213)),(512,(B 132 157 169 201 232 275 259 307)),
          (512,(B 103 120 200 233 211 245 180 209)),(512,(B 247 282 120 137 239 272 268 305)),(512,(B 243 272 176 197 95 106 216 241)),(512,(B 143 157 235 258 233 255 53 58)),
          (512,(B 207 223 220 237 122 131 217 233)),(512,(B 122 129 279 295 278 293 241 254)),(512,(B 236 245 105 109 143 148 229 237)),(512,(B 203 207 254 259 297 302 119 121)),
          (415,(B 167 168 168 169 253 254 254 255))])
        (by decide) (by decide) (by decide +kernel) ?_ (by decide) (by decide +kernel) hlo hhi h hc₁ hc₂
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel

    have verified_band_335 {n : ℕ} (hlo : 335 ≤ n) (hhi : n ≤ 361)
        {x y : ℚ} (h : BadlyOrdered n x y) (hc₁ : 2*x.num-x.den ≠ -1) (hc₂ : 2*x.num-x.den ≠ -2) :
        proposedGap n ≤ betweenCount n x y := by
      refine certified_band_chain (lo := 335) (hi := 361) (k := 93) (s := (B 0 1 1 335 1 243 1 242))
        (ch := [(512,(B 4 261 5 326 6 335 5 279)),(512,(B 10 333 7 233 7 213 5 152)),(512,(B 11 245 15 334 16 335 15 314)),(512,(B 7 117 17 284 21 335 20 319)),
          (512,(B 19 254 11 147 10 129 19 245)),(512,(B 27 301 7 78 21 227 26 281)),(512,(B 25 239 34 325 19 177 35 326)),(512,(B 25 209 39 326 23 188 29 237)),
          (512,(B 30 223 37 275 45 328 7 51)),(512,(B 42 281 29 194 47 309 7 46)),(512,(B 47 286 12 73 42 251 41 245)),(512,(B 40 223 47 262 41 225 39 214)),
          (512,(B 34 175 41 211 64 325 13 66)),(512,(B 68 325 9 43 46 217 53 250)),(512,(B 37 165 61 272 76 335 27 119)),(512,(B 72 301 61 255 37 153 52 215)),
          (512,(B 61 240 76 299 75 292 28 109)),(512,(B 53 197 60 223 78 287 53 195)),(512,(B 94 331 71 250 76 265 37 129)),(512,(B 90 301 61 204 86 285 51 169)),
          (512,(B 27 86 92 293 101 319 19 60)),(512,(B 73 222 49 149 55 166 111 335)),(512,(B 54 157 97 282 87 251 113 326)),(512,(B 108 301 61 170 111 307 64 177)),
          (512,(B 114 305 77 206 61 162 90 239)),(512,(B 89 229 96 247 92 235 83 212)),(512,(B 109 270 65 161 76 187 63 155)),(512,(B 139 332 121 289 83 197 75 178)),
          (512,(B 111 256 49 113 89 204 113 259)),(512,(B 48 107 131 292 125 277 88 195)),(512,(B 127 274 108 233 117 251 62 133)),(512,(B 100 209 89 186 89 185 140 291)),
          (512,(B 109 221 73 148 117 236 59 119)),(512,(B 121 238 151 297 160 313 137 268)),(512,(B 146 279 101 193 172 327 91 173)),(512,(B 127 236 134 249 152 281 33 61)),
          (512,(B 125 226 151 273 134 241 129 232)),(512,(B 146 257 171 301 117 205 121 212)),(512,(B 137 235 144 247 140 239 99 169)),(512,(B 177 296 119 199 125 208 122 203)),
          (512,(B 179 292 160 261 133 216 125 203)),(512,(B 27 43 184 293 70 111 181 287)),(512,(B 209 325 200 311 184 285 133 206)),(512,(B 123 187 148 225 107 162 179 271)),
          (512,(B 146 217 109 162 102 151 127 188)),(512,(B 152 221 141 205 223 323 29 42)),(512,(B 26 37 227 323 170 241 91 129)),(512,(B 150 209 239 333 219 304 67 93)),
          (512,(B 137 187 211 288 239 325 214 291)),(512,(B 74 99 225 301 223 297 220 293)),(512,(B 167 219 106 139 163 213 238 311)),(512,(B 192 247 199 256 252 323 71 91)),
          (512,(B 229 289 42 53 163 205 229 288)),(512,(B 109 135 239 296 64 79 239 295)),(512,(B 199 242 162 197 250 303 217 263)),(512,(B 139 166 242 289 268 319 247 294)),
          (512,(B 173 203 248 291 218 255 165 193)),(512,(B 111 128 209 241 127 146 234 269)),(512,(B 187 212 202 229 146 165 269 304)),(512,(B 218 243 157 175 251 279 260 289)),
          (512,(B 259 284 114 125 268 293 193 211)),(512,(B 165 178 292 315 304 327 119 128)),(512,(B 308 327 227 241 273 289 256 271)),(512,(B 244 255 111 116 308 321 237 247)),
          (512,(B 275 283 172 177 305 313 267 274)),(512,(B 218 221 291 295 272 275 91 92)),(299,(B 180 181 181 182 273 274 274 275))])
        (by decide) (by decide) (by decide +kernel) ?_ (by decide) (by decide +kernel) hlo hhi h hc₁ hc₂
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel

    have verified_band_362 {n : ℕ} (hlo : 362 ≤ n) (hhi : n ≤ 390)
        {x y : ℚ} (h : BadlyOrdered n x y) (hc₁ : 2*x.num-x.den ≠ -1) (hc₂ : 2*x.num-x.den ≠ -2) :
        proposedGap n ≤ betweenCount n x y := by
      refine certified_band_chain (lo := 362) (hi := 390) (k := 100) (s := (B 0 1 1 362 1 263 1 262))
        (ch := [(512,(B 4 303 3 227 2 129 5 322)),(512,(B 6 233 5 194 5 177 8 283)),(512,(B 13 337 12 311 5 122 13 317)),(512,(B 15 292 13 253 12 223 19 353)),
          (512,(B 5 78 22 343 21 316 22 331)),(512,(B 27 352 1 13 17 214 12 151)),(512,(B 32 357 13 145 33 358 13 141)),(512,(B 33 322 37 361 19 181 21 200)),
          (512,(B 34 295 37 321 29 246 27 229)),(512,(B 31 242 36 281 29 222 26 199)),(512,(B 49 348 10 71 32 223 31 216)),(512,(B 41 267 43 280 37 237 42 269)),
          (512,(B 55 331 56 337 35 207 58 343)),(512,(B 45 251 26 145 65 358 2 11)),(512,(B 34 177 39 203 29 149 51 262)),(512,(B 33 161 74 361 67 323 39 188)),
          (512,(B 76 349 49 225 61 277 37 168)),(512,(B 53 230 56 243 65 279 24 103)),(512,(B 73 300 64 263 73 297 44 179)),(512,(B 52 203 83 324 15 58 82 317)),
          (512,(B 71 264 39 145 98 361 79 291)),(512,(B 31 110 73 259 85 299 29 102)),(512,(B 104 353 33 112 93 313 52 175)),(512,(B 59 192 63 205 22 71 97 313)),
          (512,(B 65 203 57 178 101 313 91 282)),(512,(B 106 319 107 322 49 146 97 289)),(512,(B 102 295 37 107 101 290 31 89)),(512,(B 71 198 123 343 126 349 13 36)),
          (512,(B 13 35 133 358 83 222 126 337)),(512,(B 131 341 68 177 99 256 70 181)),(512,(B 79 199 106 267 107 268 109 273)),(512,(B 141 344 116 283 127 308 40 97)),
          (512,(B 41 97 134 317 125 294 54 127)),(512,(B 145 333 27 62 113 258 53 121)),(512,(B 147 328 160 357 119 264 87 193)),(512,(B 136 295 71 154 89 192 159 343)),
          (512,(B 136 287 127 268 131 275 121 254)),(512,(B 164 337 73 150 112 229 157 321)),(512,(B 161 323 162 325 102 203 101 201)),(512,(B 165 322 103 201 69 134 155 301)),
          (512,(B 73 139 125 238 105 199 124 235)),(512,(B 78 145 163 303 147 272 167 309)),(512,(B 141 256 103 187 135 244 109 197)),(512,(B 102 181 133 236 193 341 30 53)),
          (512,(B 151 262 117 203 169 292 180 311)),(512,(B 76 129 185 314 184 311 71 120)),(512,(B 59 98 174 289 81 134 188 311)),(512,(B 75 122 158 257 50 81 221 358)),
          (512,(B 91 145 150 239 155 246 201 319)),(512,(B 187 292 57 89 209 325 200 311)),(512,(B 211 323 130 199 219 334 40 61)),(512,(B 193 290 195 293 107 160 212 317)),
          (512,(B 241 355 74 109 139 204 216 317)),(512,(B 157 227 240 347 202 291 143 206)),(512,(B 112 159 255 362 41 58 234 331)),(512,(B 246 343 175 244 172 239 95 132)),
          (512,(B 192 263 119 163 241 329 63 86)),(512,(B 263 354 237 319 120 161 161 216)),(512,(B 99 131 263 348 254 335 69 91)),(512,(B 239 311 83 108 101 131 266 345)),
          (512,(B 268 343 243 311 279 356 29 37)),(512,(B 212 267 239 301 184 231 231 290)),(512,(B 117 145 280 347 225 278 242 299)),(512,(B 241 294 191 233 37 45 273 332)),
          (512,(B 283 340 144 173 248 297 81 97)),(512,(B 235 278 82 97 301 355 262 309)),(512,(B 115 134 224 261 278 323 173 201)),(512,(B 209 240 236 271 269 308 69 79)),
          (512,(B 281 318 319 361 288 325 109 123)),(512,(B 277 309 303 338 89 99 276 307)),(512,(B 241 265 231 254 269 295 238 261)),(512,(B 71 77 296 321 184 199 319 345)),
          (512,(B 273 292 115 123 284 303 299 319)),(512,(B 181 191 163 172 229 241 210 221)),(512,(B 341 355 268 279 339 352 313 325)),(512,(B 255 262 328 337 201 206 161 165)),
          (512,(B 139 141 348 353 339 343 85 86)),(385,(B 195 196 196 197 295 296 296 297))])
        (by decide) (by decide) (by decide +kernel) ?_ (by decide) (by decide +kernel) hlo hhi h hc₁ hc₂
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel

    have verified_band_391 {n : ℕ} (hlo : 391 ≤ n) (hhi : n ≤ 422)
        {x y : ℚ} (h : BadlyOrdered n x y) (hc₁ : 2*x.num-x.den ≠ -1) (hc₂ : 2*x.num-x.den ≠ -2) :
        proposedGap n ≤ betweenCount n x y := by
      refine certified_band_chain (lo := 391) (hi := 422) (k := 108) (s := (B 0 1 1 391 1 284 1 283))
        (ch := [(512,(B 4 355 3 266 4 295 3 221)),(512,(B 3 136 7 317 8 329 9 370)),(512,(B 9 272 5 151 3 85 13 368)),(512,(B 17 386 10 227 5 108 17 367)),
          (512,(B 9 164 14 255 15 262 13 227)),(512,(B 17 258 23 349 26 381 23 337)),(512,(B 29 378 30 391 21 265 13 164)),(512,(B 18 205 31 353 31 344 21 233)),
          (512,(B 8 81 33 334 9 89 35 346)),(512,(B 28 255 19 173 12 107 35 312)),(512,(B 25 207 43 356 47 382 8 65)),(512,(B 49 372 22 167 37 276 24 179)),
          (512,(B 48 337 49 344 48 331 19 131)),(512,(B 47 306 49 319 22 141 49 314)),(512,(B 53 322 40 243 52 311 51 305)),(512,(B 49 279 62 353 50 281 21 118)),
          (512,(B 53 284 67 359 41 217 65 344)),(512,(B 47 238 63 319 72 361 73 366)),(512,(B 39 187 73 350 35 166 66 313)),(512,(B 79 360 9 41 49 221 51 230)),
          (512,(B 50 217 53 230 71 305 44 189)),(512,(B 78 323 71 294 88 361 49 201)),(512,(B 25 99 74 293 93 365 53 208)),(512,(B 93 353 44 167 97 365 59 222)),
          (512,(B 45 164 104 379 101 365 44 159)),(512,(B 77 270 79 277 21 73 103 358)),(512,(B 8 27 115 388 63 211 106 355)),(512,(B 47 153 98 319 113 365 100 323)),
          (512,(B 113 355 106 333 92 287 67 209)),(512,(B 103 313 26 79 56 169 113 341)),(512,(B 115 338 82 241 62 181 99 289)),(512,(B 59 168 131 373 111 314 35 99)),
          (512,(B 130 359 109 301 82 225 121 332)),(512,(B 122 327 25 67 89 237 86 229)),(512,(B 53 138 111 289 131 339 114 295)),(512,(B 32 81 145 367 149 375 60 151)),
          (512,(B 121 298 67 165 127 311 78 191)),(512,(B 83 199 161 386 13 31 164 391)),(512,(B 92 215 95 222 34 79 167 388)),(512,(B 151 344 169 385 109 247 94 213)),
          (512,(B 175 389 9 20 109 241 128 283)),(512,(B 165 358 112 243 170 367 63 136)),(512,(B 42 89 143 303 175 369 129 272)),(512,(B 127 263 113 234 180 371 131 270)),
          (512,(B 39 79 157 318 184 371 123 248)),(512,(B 151 299 50 99 176 347 35 69)),(512,(B 179 347 65 126 100 193 157 303)),(512,(B 167 317 108 205 100 189 109 206)),
          (512,(B 121 225 185 344 175 324 74 137)),(512,(B 152 277 197 359 178 323 151 274)),(512,(B 164 293 89 159 145 258 77 137)),(512,(B 101 177 206 361 51 89 200 349)),
          (512,(B 146 251 89 153 212 363 139 238)),(512,(B 163 275 147 248 166 279 119 200)),(512,(B 230 381 131 217 163 269 183 302)),(512,(B 59 96 185 301 124 201 153 248)),
          (512,(B 229 366 112 179 238 379 211 336)),(512,(B 170 267 163 256 223 349 200 313)),(512,(B 79 122 226 349 154 237 167 257)),(512,(B 241 366 27 41 224 339 187 283)),
          (512,(B 152 227 227 339 260 387 43 64)),(512,(B 115 169 164 241 155 227 183 268)),(512,(B 65 94 269 389 179 258 213 307)),(512,(B 144 205 229 326 253 359 74 105)),
          (512,(B 107 150 219 307 209 292 277 387)),(512,(B 247 341 113 156 194 267 101 139)),(512,(B 261 355 286 389 104 141 253 343)),(512,(B 247 331 50 67 122 163 247 330)),
          (512,(B 287 379 78 103 218 287 297 391)),(512,(B 295 384 179 233 178 231 131 170)),(512,(B 233 299 173 222 161 206 229 293)),(512,(B 290 367 113 143 191 241 149 188)),
          (512,(B 254 317 125 156 229 285 274 341)),(512,(B 121 149 255 314 294 361 79 97)),(512,(B 200 243 307 373 293 355 52 63)),(512,(B 161 193 317 380 225 269 179 214)),
          (512,(B 169 200 229 271 111 131 272 321)),(512,(B 315 368 107 125 297 346 97 113)),(512,(B 163 188 313 361 133 153 286 329)),(512,(B 187 213 223 254 147 167 272 309)),
          (512,(B 345 388 337 379 254 285 295 331)),(512,(B 323 359 332 369 323 358 120 133)),(512,(B 92 101 317 348 200 219 179 196)),(512,(B 224 243 283 307 134 145 329 356)),
          (512,(B 236 253 361 387 173 185 274 293)),(512,(B 319 338 84 89 281 297 123 130)),(512,(B 211 221 190 199 89 93 334 349)),(512,(B 169 175 310 321 333 344 212 219)),
          (512,(B 376 385 209 214 93 95 326 333)),(512,(B 311 315 78 79 383 387 96 97)),(392,(B 211 212 212 213 319 320 320 321))])
        (by decide) (by decide) (by decide +kernel) ?_ (by decide) (by decide +kernel) hlo hhi h hc₁ hc₂
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel

    have verified_band_423 {n : ℕ} (hlo : 423 ≤ n) (hhi : n ≤ 456)
        {x y : ℚ} (h : BadlyOrdered n x y) (hc₁ : 2*x.num-x.den ≠ -1) (hc₂ : 2*x.num-x.den ≠ -2) :
        proposedGap n ≤ betweenCount n x y := by
      refine certified_band_chain (lo := 423) (hi := 456) (k := 117) (s := (B 0 1 1 423 1 307 1 306))
        (ch := [(512,(B 1 103 4 411 1 84 5 419)),(512,(B 4 211 7 369 7 332 5 237)),(512,(B 8 283 11 389 11 361 5 164)),(512,(B 12 319 7 186 8 201 9 226)),
          (512,(B 17 362 7 149 8 163 19 387)),(512,(B 4 71 23 408 10 171 21 359)),(512,(B 14 213 19 289 11 162 18 265)),(512,(B 19 253 16 213 17 220 16 207)),
          (512,(B 32 379 19 225 11 127 35 404)),(512,(B 23 245 20 213 29 302 17 177)),(512,(B 35 339 19 184 33 313 31 294)),(512,(B 33 293 41 364 45 392 38 331)),
          (512,(B 51 418 46 377 50 403 17 137)),(512,(B 44 335 31 236 41 307 39 292)),(512,(B 48 341 29 206 58 405 57 398)),(512,(B 47 313 44 293 37 243 30 197)),
          (512,(B 67 420 41 257 43 266 27 167)),(512,(B 25 148 62 367 71 415 58 339)),(512,(B 41 230 64 359 57 316 46 255)),(512,(B 58 309 55 293 26 137 67 353)),
          (512,(B 66 335 53 269 41 206 83 417)),(512,(B 45 218 77 373 34 163 63 302)),(512,(B 41 190 71 329 90 413 17 78)),(512,(B 59 262 84 373 73 321 68 299)),
          (512,(B 61 260 42 179 67 283 76 321)),(512,(B 51 209 92 377 79 321 95 386)),(512,(B 37 146 92 363 23 90 103 403)),(512,(B 67 255 103 392 40 151 111 419)),
          (512,(B 114 419 77 283 113 412 48 175)),(512,(B 105 373 67 238 97 342 78 275)),(512,(B 121 416 16 55 63 215 80 273)),(512,(B 85 283 82 273 75 248 62 205)),
          (512,(B 48 155 131 423 82 263 111 356)),(512,(B 52 163 119 373 44 137 97 302)),(512,(B 111 338 89 271 77 233 116 351)),(512,(B 124 367 99 293 137 403 17 50)),
          (512,(B 25 72 133 383 131 375 80 229)),(512,(B 143 401 97 272 80 223 127 354)),(512,(B 71 194 127 347 113 307 60 163)),(512,(B 107 285 104 277 134 355 57 151)),
          (512,(B 132 343 127 330 118 305 65 168)),(512,(B 67 170 121 307 149 376 128 323)),(512,(B 136 337 113 280 157 387 114 281)),(512,(B 64 155 147 356 127 306 149 359)),
          (512,(B 106 251 87 206 73 172 132 311)),(512,(B 60 139 139 322 154 355 59 136)),(512,(B 157 356 86 195 187 422 113 255)),(512,(B 109 242 159 353 167 369 105 232)),
          (512,(B 143 311 103 224 79 171 152 329)),(512,(B 99 211 160 341 74 157 181 384)),(512,(B 145 303 67 140 199 414 112 233)),(512,(B 121 248 101 207 197 402 74 151)),
          (512,(B 86 173 173 348 184 369 185 371)),(512,(B 112 221 149 294 199 391 142 279)),(512,(B 16 31 207 401 156 301 85 164)),(512,(B 134 255 103 196 105 199 124 235)),
          (512,(B 23 43 222 415 225 419 29 54)),(512,(B 123 226 166 305 153 280 100 183)),(512,(B 129 233 227 410 164 295 159 286)),(512,(B 192 341 125 222 204 361 217 384)),
          (512,(B 233 407 154 269 235 409 104 181)),(512,(B 185 318 217 373 153 262 226 387)),(512,(B 107 181 201 340 213 359 89 150)),(512,(B 167 278 164 273 223 370 44 73)),
          (512,(B 86 141 233 382 243 397 172 281)),(512,(B 179 289 262 423 133 214 156 251)),(512,(B 188 299 83 132 94 149 241 382)),(512,(B 231 362 164 257 194 303 89 139)),
          (512,(B 259 400 169 261 254 391 89 137)),(512,(B 245 373 67 102 143 217 172 261)),(512,(B 239 359 241 362 117 175 232 347)),(512,(B 25 37 273 404 223 329 162 239)),
          (512,(B 87 127 211 308 123 179 257 374)),(512,(B 259 373 284 409 163 234 225 323)),(512,(B 202 287 183 260 269 381 257 364)),(512,(B 271 380 92 129 93 130 274 383)),
          (512,(B 211 292 99 137 208 287 287 396)),(512,(B 243 332 71 97 196 267 127 173)),(512,(B 255 344 149 201 197 265 310 417)),(512,(B 208 277 205 273 259 344 64 85)),
          (512,(B 263 346 244 321 125 164 234 307)),(512,(B 207 269 197 256 125 162 223 289)),(512,(B 229 294 303 389 107 137 239 306)),(512,(B 242 307 175 222 313 396 132 167)),
          (512,(B 264 331 331 415 295 369 299 374)),(512,(B 297 368 251 311 335 414 229 283)),(512,(B 169 207 298 365 167 204 325 397)),(512,(B 109 132 346 419 255 308 332 401)),
          (512,(B 223 267 147 176 175 209 314 375)),(512,(B 163 193 288 341 337 398 221 261)),(512,(B 339 397 76 89 107 125 327 382)),(512,(B 341 395 120 139 341 394 148 171)),
          (512,(B 329 377 48 55 314 359 321 367)),(512,(B 172 195 359 407 313 354 84 95)),(512,(B 271 304 115 129 361 404 42 47)),(512,(B 109 121 318 353 93 103 307 340)),
          (512,(B 294 323 365 401 281 308 229 251)),(512,(B 286 311 389 423 106 115 377 409)),(512,(B 327 352 157 169 365 392 338 363)),(512,(B 137 146 335 357 379 403 79 84)),
          (512,(B 399 421 127 134 303 319 322 339)),(512,(B 379 396 223 233 47 49 400 417)),(512,(B 173 179 375 388 154 159 339 350)),(512,(B 121 124 323 331 355 363 222 227)),
          (512,(B 199 202 332 337 387 392 155 157)),(512,(B 172 173 345 347 250 251 251 252)),(95,(B 228 229 229 230 345 346 346 347))])
        (by decide) (by decide) (by decide +kernel) ?_ (by decide) (by decide +kernel) hlo hhi h hc₁ hc₂
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel

    have verified_band_457 {n : ℕ} (hlo : 457 ≤ n) (hhi : n ≤ 493)
        {x y : ℚ} (h : BadlyOrdered n x y) (hc₁ : 2*x.num-x.den ≠ -1) (hc₂ : 2*x.num-x.den ≠ -2) :
        proposedGap n ≤ betweenCount n x y := by
      refine certified_band_chain (lo := 457) (hi := 493) (k := 126) (s := (B 0 1 1 457 1 332 1 331))
        (ch := [(512,(B 1 120 3 359 4 389 1 97)),(512,(B 7 431 2 123 8 441 1 55)),(512,(B 11 453 6 247 11 420 6 229)),(512,(B 11 342 12 373 4 117 13 380)),
          (512,(B 17 422 11 273 3 71 17 402)),(512,(B 17 352 10 207 15 298 22 437)),(512,(B 25 444 4 71 13 223 20 343)),(512,(B 15 233 17 264 27 407 14 211)),
          (512,(B 16 221 21 290 29 390 9 121)),(512,(B 30 373 7 87 22 267 37 449)),(512,(B 37 418 27 305 18 199 37 409)),(512,(B 25 259 39 404 13 132 33 335)),
          (512,(B 39 373 16 153 44 413 13 122)),(512,(B 42 373 25 222 11 96 51 445)),(512,(B 55 456 31 257 51 416 32 261)),(512,(B 48 373 13 101 23 176 43 329)),
          (512,(B 51 373 16 117 19 137 62 447)),(512,(B 54 373 43 297 43 293 59 402)),(512,(B 68 445 57 373 50 323 37 239)),(512,(B 55 342 23 143 69 424 7 43)),
          (512,(B 51 302 38 225 34 199 61 357)),(512,(B 66 373 43 243 39 218 56 313)),(512,(B 27 146 59 319 77 412 20 107)),(512,(B 71 368 82 425 77 395 54 277)),
          (512,(B 37 184 73 363 67 330 40 197)),(512,(B 60 287 83 397 65 308 42 199)),(512,(B 33 152 71 327 94 429 55 251)),(512,(B 84 373 25 111 72 317 77 339)),
          (512,(B 59 253 66 283 87 370 91 387)),(512,(B 103 427 55 228 98 403 107 440)),(512,(B 70 281 71 285 91 362 45 179)),(512,(B 96 373 61 237 83 320 76 293)),
          (512,(B 99 373 43 162 73 273 96 359)),(512,(B 99 362 32 117 111 403 46 167)),(512,(B 38 135 105 373 125 441 36 127)),(512,(B 108 373 97 335 65 223 72 247)),
          (512,(B 97 326 61 205 121 404 62 207)),(512,(B 114 373 103 337 115 374 119 387)),(512,(B 143 456 53 169 71 225 77 244)),(512,(B 101 314 147 457 78 241 145 448)),
          (512,(B 148 449 89 270 125 377 63 190)),(512,(B 126 373 151 447 123 362 35 103)),(512,(B 129 373 46 133 153 440 8 23)),(512,(B 132 373 109 308 137 385 79 222)),
          (512,(B 38 105 135 373 103 283 99 272)),(512,(B 64 173 165 446 106 285 167 449)),(512,(B 110 291 141 373 106 279 125 329)),(512,(B 149 386 127 329 116 299 71 183)),
          (512,(B 106 269 93 236 139 351 179 452)),(512,(B 150 373 37 92 99 245 158 391)),(512,(B 73 178 162 395 143 347 68 165)),(512,(B 189 452 23 55 192 457 121 288)),
          (512,(B 127 298 153 359 122 285 125 292)),(512,(B 175 403 142 327 106 243 171 392)),(512,(B 134 303 157 355 159 358 163 367)),(512,(B 145 322 68 151 90 199 199 440)),
          (512,(B 204 445 193 421 209 454 180 391)),(512,(B 187 401 97 208 170 363 207 442)),(512,(B 139 293 102 215 101 212 192 403)),(512,(B 151 313 206 427 109 225 187 386)),
          (512,(B 77 157 180 367 161 327 129 262)),(512,(B 137 275 138 277 196 391 195 389)),(512,(B 38 75 227 448 147 289 88 173)),(512,(B 193 375 228 443 202 391 233 451)),
          (512,(B 196 375 219 419 85 162 223 425)),(512,(B 164 309 233 439 57 107 236 443)),(512,(B 125 232 243 451 73 135 199 368)),(512,(B 216 395 35 64 208 379 163 297)),
          (512,(B 81 146 248 447 240 431 191 343)),(512,(B 179 318 85 151 135 239 209 370)),(512,(B 133 233 137 240 216 377 161 281)),(512,(B 260 449 249 430 262 451 61 105)),
          (512,(B 226 385 199 339 235 399 139 236)),(512,(B 191 321 263 442 157 263 197 330)),(512,(B 272 451 155 257 239 395 167 276)),(512,(B 272 445 261 427 187 305 271 442)),
          (512,(B 187 302 174 281 100 161 241 388)),(512,(B 143 228 249 397 246 391 151 240)),(512,(B 195 307 148 233 209 328 137 215)),(512,(B 110 171 211 328 231 358 211 327)),
          (512,(B 127 195 226 347 211 323 130 199)),(512,(B 209 317 269 408 244 369 285 431)),(512,(B 215 322 213 319 160 239 239 357)),(512,(B 256 379 179 265 21 31 292 431)),
          (512,(B 257 376 311 455 85 124 279 407)),(512,(B 316 457 65 94 224 323 267 385)),(512,(B 142 203 291 416 181 258 315 449)),(512,(B 196 277 317 448 193 272 215 303)),
          (512,(B 224 313 297 415 216 301 277 386)),(512,(B 309 427 55 76 201 277 283 390)),(512,(B 30 41 311 425 135 184 259 353)),(512,(B 307 415 253 342 247 333 135 182)),
          (512,(B 83 111 335 448 305 407 308 411)),(512,(B 257 340 96 127 169 223 241 318)),(512,(B 55 72 343 449 350 457 193 252)),(512,(B 44 57 325 421 332 429 89 115)),
          (512,(B 280 359 319 409 104 133 269 344)),(512,(B 145 184 264 335 222 281 143 181)),(512,(B 203 255 285 358 245 307 328 411)),(512,(B 271 337 193 240 79 98 341 423)),
          (512,(B 307 378 160 197 311 382 92 113)),(512,(B 333 406 73 89 245 298 282 343)),(512,(B 352 425 217 262 313 377 269 324)),(512,(B 281 336 327 391 311 371 254 303)),
          (512,(B 385 456 141 167 292 345 281 332)),(512,(B 329 386 127 149 346 405 217 254)),(512,(B 265 308 302 351 307 356 94 109)),(512,(B 33 38 383 441 356 409 309 355)),
          (512,(B 220 251 291 332 253 288 347 395)),(512,(B 222 251 245 277 164 185 289 326)),(512,(B 407 456 108 121 407 455 212 237)),(512,(B 145 161 281 312 315 349 139 154)),
          (512,(B 159 175 328 361 112 123 387 425)),(512,(B 419 457 408 445 192 209 305 332)),(512,(B 381 412 295 319 177 191 392 423)),(512,(B 97 104 402 431 229 245 272 291)),
          (512,(B 397 422 270 287 247 262 280 297)),(512,(B 241 254 204 215 367 386 425 447)),(512,(B 355 371 111 116 256 267 419 437)),(512,(B 302 313 357 370 146 151 409 423)),
          (512,(B 323 332 359 369 349 358 194 199)),(512,(B 257 262 360 367 172 175 287 292)),(512,(B 441 446 353 357 215 217 323 326)),(485,(B 246 247 247 248 372 373 373 374))])
        (by decide) (by decide) (by decide +kernel) ?_ (by decide) (by decide +kernel) hlo hhi h hc₁ hc₂
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel

    have verified_band_494 {n : ℕ} (hlo : 494 ≤ n) (hhi : n ≤ 528)
        {x y : ℚ} (h : BadlyOrdered n x y) (hc₁ : 2*x.num-x.den ≠ -1) (hc₂ : 2*x.num-x.den ≠ -2) :
        proposedGap n ≤ betweenCount n x y := by
      refine certified_band_chain (lo := 494) (hi := 528) (k := 135) (s := (B 0 1 1 494 1 360 1 359))
        (ch := [(512,(B 1 140 3 419 1 112 4 447)),(512,(B 3 214 4 285 5 318 7 445)),(512,(B 9 434 5 241 4 177 9 398)),(512,(B 4 145 13 471 12 409 13 443)),
          (512,(B 12 347 11 318 13 358 15 413)),(512,(B 5 121 16 387 11 255 17 394)),(512,(B 15 311 11 228 21 419 20 399)),(512,(B 27 490 7 127 16 281 25 439)),
          (512,(B 8 129 25 403 3 47 29 454)),(512,(B 19 276 21 305 20 283 27 382)),(512,(B 5 66 36 475 9 116 35 451)),(512,(B 21 254 32 387 6 71 41 485)),
          (512,(B 35 391 41 458 18 197 35 383)),(512,(B 27 280 46 477 39 397 28 285)),(512,(B 22 213 47 455 31 295 33 314)),(512,(B 38 345 51 463 55 491 41 366)),
          (512,(B 24 205 37 316 22 185 49 412)),(512,(B 15 121 61 492 56 445 37 294)),(512,(B 39 298 64 489 54 407 41 309)),(512,(B 27 196 58 421 49 351 43 308)),
          (512,(B 57 394 34 235 52 355 23 157)),(512,(B 72 475 67 442 44 287 67 437)),(512,(B 67 423 16 101 54 337 79 493)),(512,(B 39 236 59 357 50 299 49 293)),
          (512,(B 73 424 26 151 67 385 63 362)),(512,(B 53 296 65 363 17 94 87 481)),(512,(B 82 441 45 242 83 442 40 213)),(512,(B 70 363 27 140 51 262 73 375)),
          (512,(B 79 396 80 401 76 377 25 124)),(512,(B 81 392 56 271 64 307 59 283)),(512,(B 19 89 98 459 104 483 59 274)),(512,(B 80 363 67 304 107 482 109 491)),
          (512,(B 107 471 112 493 41 179 93 406)),(512,(B 81 346 70 299 88 373 109 462)),(512,(B 67 278 114 473 93 383 110 453)),(512,(B 115 464 29 117 103 413 104 417)),
          (512,(B 93 365 53 208 29 113 106 413)),(512,(B 129 493 28 107 83 315 122 463)),(512,(B 76 283 123 458 63 233 116 429)),(512,(B 119 432 73 265 61 220 94 339)),
          (512,(B 131 464 24 85 77 271 129 454)),(512,(B 59 204 94 325 133 457 39 134)),(512,(B 53 179 114 385 115 386 101 339)),(512,(B 133 439 143 472 57 187 139 456)),
          (512,(B 119 384 97 313 24 77 149 478)),(512,(B 51 161 134 423 151 474 36 113)),(512,(B 145 448 67 207 55 169 124 381)),(512,(B 115 348 77 233 92 277 93 280)),
          (512,(B 136 403 163 483 153 451 19 56)),(512,(B 167 485 73 212 170 491 161 465)),(512,(B 131 373 72 205 131 371 125 354)),(512,(B 82 229 135 377 113 314 122 339)),
          (512,(B 73 200 169 463 179 488 84 229)),(512,(B 103 277 177 476 139 372 105 281)),(512,(B 114 301 139 367 137 360 94 247)),(512,(B 145 376 86 223 74 191 179 462)),
          (512,(B 188 479 115 293 97 246 125 317)),(512,(B 109 273 111 278 187 466 124 309)),(512,(B 180 443 167 411 91 223 111 272)),(512,(B 88 213 157 380 61 147 205 494)),
          (512,(B 197 469 176 419 170 403 197 467)),(512,(B 73 171 184 431 181 422 178 415)),(512,(B 154 355 213 491 115 264 159 365)),(512,(B 193 438 26 59 177 400 127 287)),
          (512,(B 111 248 158 353 111 247 151 336)),(512,(B 194 427 199 438 193 423 120 263)),(512,(B 149 323 155 336 151 326 107 231)),(512,(B 140 299 199 425 149 317 102 217)),
          (512,(B 191 402 86 181 31 65 207 434)),(512,(B 174 361 67 139 194 401 209 432)),(512,(B 153 313 175 358 79 161 211 430)),(512,(B 172 347 115 232 96 193 193 388)),
          (512,(B 173 344 86 171 219 434 164 325)),(512,(B 186 365 239 469 179 350 246 481)),(512,(B 204 395 251 486 241 465 85 164)),(512,(B 56 107 235 449 240 457 73 139)),
          (512,(B 149 281 184 347 83 156 224 421)),(512,(B 123 229 217 404 256 475 83 154)),(512,(B 241 443 173 318 244 447 119 218)),(512,(B 249 452 92 167 173 313 152 275)),
          (512,(B 111 199 193 346 230 411 61 109)),(512,(B 227 402 275 487 277 489 98 173)),(512,(B 243 425 239 418 125 218 207 361)),(512,(B 284 491 59 102 253 436 206 355)),
          (512,(B 223 381 247 422 219 373 283 482)),(512,(B 273 461 167 282 218 367 139 234)),(512,(B 239 399 121 202 125 208 247 411)),(512,(B 163 269 183 302 203 334 234 385)),
          (512,(B 220 359 239 390 126 205 193 314)),(512,(B 295 476 251 405 156 251 179 288)),(512,(B 193 308 240 383 137 218 296 471)),(512,(B 261 412 121 191 54 85 277 436)),
          (512,(B 130 203 187 292 70 109 289 450)),(512,(B 178 275 167 258 209 322 246 379)),(512,(B 87 133 244 373 143 218 225 343)),(512,(B 39 59 314 475 230 347 173 261)),
          (512,(B 308 461 153 229 282 421 211 315)),(512,(B 303 449 110 163 113 167 316 467)),(512,(B 227 333 242 355 311 455 54 79)),(512,(B 157 228 272 395 165 239 194 281)),
          (512,(B 153 220 322 463 205 294 334 479)),(512,(B 328 467 59 84 219 311 269 382)),(512,(B 161 227 222 313 219 308 251 353)),(512,(B 275 384 164 229 28 39 331 461)),
          (512,(B 154 213 355 491 295 407 108 149)),(512,(B 227 311 327 448 311 425 281 384)),(512,(B 333 452 347 471 308 417 65 88)),(512,(B 235 316 206 277 331 444 290 389)),
          (512,(B 247 329 244 325 231 307 307 408)),(512,(B 331 437 178 235 347 457 306 403)),(512,(B 373 488 253 331 367 479 213 278)),(512,(B 209 271 327 424 344 445 109 141)),
          (512,(B 228 293 221 284 163 209 365 468)),(512,(B 376 479 303 386 155 197 358 455)),(512,(B 175 221 331 418 377 475 327 412)),(512,(B 242 303 365 457 233 291 229 286)),
          (512,(B 257 319 228 283 239 296 369 457)),(512,(B 386 475 373 459 193 237 329 404)),(512,(B 363 443 59 72 147 179 317 386)),(512,(B 157 190 295 357 395 477 53 64)),
          (512,(B 354 425 359 431 410 491 81 97)),(512,(B 352 419 331 394 378 449 197 234)),(512,(B 238 281 393 464 376 443 275 324)),(512,(B 403 472 257 301 397 464 160 187)),
          (512,(B 173 201 414 481 389 451 320 371)),(512,(B 308 355 367 423 233 268 253 291)),(512,(B 188 215 383 438 333 380 248 283)),(512,(B 431 489 379 430 431 488 121 137)),
          (512,(B 310 349 159 179 397 446 316 355)),(512,(B 316 353 205 229 357 398 209 233)),(512,(B 175 194 304 337 442 489 395 437)),(512,(B 339 373 349 384 347 381 296 325)),
          (512,(B 424 463 87 95 245 267 323 352)),(512,(B 179 194 370 401 453 490 49 53)),(512,(B 317 341 251 270 163 175 394 423)),(512,(B 221 236 280 299 76 81 441 470)),
          (512,(B 283 300 333 353 293 310 362 383)),(512,(B 191 201 363 382 397 417 139 146)),(512,(B 67 70 447 467 257 268 444 463)),(512,(B 107 111 455 472 310 321 451 467)),
          (512,(B 267 275 434 447 178 183 463 476)),(512,(B 481 492 175 179 335 342 383 391)),(512,(B 255 259 319 324 433 439 361 366)),(512,(B 229 231 344 347 433 436 289 291)),
          (396,(B 264 265 265 266 399 400 400 401))])
        (by decide) (by decide) (by decide +kernel) ?_ (by decide) (by decide +kernel) hlo hhi h hc₁ hc₂
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel

    by_cases h0 : n ≤ 99
    · exact verified_band_92 (by omega) h0 h hc₁ hc₂
    by_cases h1 : n ≤ 108
    · exact verified_band_100 (by omega) h1 h hc₁ hc₂
    by_cases h2 : n ≤ 117
    · exact verified_band_109 (by omega) h2 h hc₁ hc₂
    by_cases h3 : n ≤ 127
    · exact verified_band_118 (by omega) h3 h hc₁ hc₂
    by_cases h4 : n ≤ 138
    · exact verified_band_128 (by omega) h4 h hc₁ hc₂
    by_cases h5 : n ≤ 150
    · exact verified_band_139 (by omega) h5 h hc₁ hc₂
    by_cases h6 : n ≤ 163
    · exact verified_band_151 (by omega) h6 h hc₁ hc₂
    by_cases h7 : n ≤ 177
    · exact verified_band_164 (by omega) h7 h hc₁ hc₂
    by_cases h8 : n ≤ 192
    · exact verified_band_178 (by omega) h8 h hc₁ hc₂
    by_cases h9 : n ≤ 208
    · exact verified_band_193 (by omega) h9 h hc₁ hc₂
    by_cases h10 : n ≤ 225
    · exact verified_band_209 (by omega) h10 h hc₁ hc₂
    by_cases h11 : n ≤ 244
    · exact verified_band_226 (by omega) h11 h hc₁ hc₂
    by_cases h12 : n ≤ 264
    · exact verified_band_245 (by omega) h12 h hc₁ hc₂
    by_cases h13 : n ≤ 286
    · exact verified_band_265 (by omega) h13 h hc₁ hc₂
    by_cases h14 : n ≤ 309
    · exact verified_band_287 (by omega) h14 h hc₁ hc₂
    by_cases h15 : n ≤ 334
    · exact verified_band_310 (by omega) h15 h hc₁ hc₂
    by_cases h16 : n ≤ 361
    · exact verified_band_335 (by omega) h16 h hc₁ hc₂
    by_cases h17 : n ≤ 390
    · exact verified_band_362 (by omega) h17 h hc₁ hc₂
    by_cases h18 : n ≤ 422
    · exact verified_band_391 (by omega) h18 h hc₁ hc₂
    by_cases h19 : n ≤ 456
    · exact verified_band_423 (by omega) h19 h hc₁ hc₂
    by_cases h20 : n ≤ 493
    · exact verified_band_457 (by omega) h20 h hc₁ hc₂
    exact verified_band_494 (by omega) hhi h hc₁ hc₂

  have exact_base {n : ℕ} (hl : 92 ≤ n) (hh : n ≤ 528) : a n = proposedGap n := by
    apply a_eq_of_minimum _ (exact_upper_bound (by omega))
    intro x y h
    by_cases hc : 2*x.num-x.den = -1 ∨ 2*x.num-x.den = -2
    · exact central_lower_bound (by omega) h hc
    · exact noncentral_base hl hh h (fun he => hc (Or.inl he)) (fun he => hc (Or.inr he))

  have middleRanges_checked : middleRanges.all MidBand.check = true := by
    have h_529 : MidBand.check ⟨529,534,23,136⟩ = true := by
      unfold MidBand.check
      rw [Bool.and_eq_true,Bool.and_eq_true]
      refine ⟨⟨by decide,by decide +kernel⟩,?_⟩
      refine midBand_packets 7 2 rfl
        (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel
    have h_535 : MidBand.check ⟨535,540,23,138⟩ = true := by
      unfold MidBand.check
      rw [Bool.and_eq_true,Bool.and_eq_true]
      refine ⟨⟨by decide,by decide +kernel⟩,?_⟩
      refine midBand_packets 7 2 rfl
        (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel
    have h_541 : MidBand.check ⟨541,546,23,139⟩ = true := by
      unfold MidBand.check
      rw [Bool.and_eq_true,Bool.and_eq_true]
      refine ⟨⟨by decide,by decide +kernel⟩,?_⟩
      refine midBand_packets 7 2 rfl
        (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel
    have h_547 : MidBand.check ⟨547,552,23,141⟩ = true := by
      unfold MidBand.check
      rw [Bool.and_eq_true,Bool.and_eq_true]
      refine ⟨⟨by decide,by decide +kernel⟩,?_⟩
      refine midBand_packets 7 2 rfl
        (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel
    have h_553 : MidBand.check ⟨553,558,23,142⟩ = true := by
      unfold MidBand.check
      rw [Bool.and_eq_true,Bool.and_eq_true]
      refine ⟨⟨by decide,by decide +kernel⟩,?_⟩
      refine midBand_packets 7 2 rfl
        (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel
    have h_559 : MidBand.check ⟨559,564,23,144⟩ = true := by
      unfold MidBand.check
      rw [Bool.and_eq_true,Bool.and_eq_true]
      refine ⟨⟨by decide,by decide +kernel⟩,?_⟩
      refine midBand_packets 7 2 rfl
        (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel
    have h_565 : MidBand.check ⟨565,570,23,145⟩ = true := by
      unfold MidBand.check
      rw [Bool.and_eq_true,Bool.and_eq_true]
      refine ⟨⟨by decide,by decide +kernel⟩,?_⟩
      refine midBand_packets 7 2 rfl
        (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel
    have h_571 : MidBand.check ⟨571,575,23,147⟩ = true := by
      unfold MidBand.check
      rw [Bool.and_eq_true,Bool.and_eq_true]
      refine ⟨⟨by decide,by decide +kernel⟩,?_⟩
      refine midBand_packets 7 2 rfl
        (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel
    have h_576 : MidBand.check ⟨576,581,24,148⟩ = true := by
      unfold MidBand.check
      rw [Bool.and_eq_true,Bool.and_eq_true]
      refine ⟨⟨by decide,by decide +kernel⟩,?_⟩
      refine midBand_packets 8 0 rfl
        (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel
    have h_582 : MidBand.check ⟨582,587,24,150⟩ = true := by
      unfold MidBand.check
      rw [Bool.and_eq_true,Bool.and_eq_true]
      refine ⟨⟨by decide,by decide +kernel⟩,?_⟩
      refine midBand_packets 8 0 rfl
        (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel
    have h_588 : MidBand.check ⟨588,593,24,151⟩ = true := by
      unfold MidBand.check
      rw [Bool.and_eq_true,Bool.and_eq_true]
      refine ⟨⟨by decide,by decide +kernel⟩,?_⟩
      refine midBand_packets 8 0 rfl
        (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel
    have h_594 : MidBand.check ⟨594,599,24,153⟩ = true := by
      unfold MidBand.check
      rw [Bool.and_eq_true,Bool.and_eq_true]
      refine ⟨⟨by decide,by decide +kernel⟩,?_⟩
      refine midBand_packets 8 0 rfl
        (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel
    have h_600 : MidBand.check ⟨600,606,24,154⟩ = true := by
      unfold MidBand.check
      rw [Bool.and_eq_true,Bool.and_eq_true]
      refine ⟨⟨by decide,by decide +kernel⟩,?_⟩
      refine midBand_packets 8 0 rfl
        (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel
    have h_607 : MidBand.check ⟨607,613,24,156⟩ = true := by
      unfold MidBand.check
      rw [Bool.and_eq_true,Bool.and_eq_true]
      refine ⟨⟨by decide,by decide +kernel⟩,?_⟩
      refine midBand_packets 8 0 rfl
        (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel
    have h_614 : MidBand.check ⟨614,620,24,158⟩ = true := by
      unfold MidBand.check
      rw [Bool.and_eq_true,Bool.and_eq_true]
      refine ⟨⟨by decide,by decide +kernel⟩,?_⟩
      refine midBand_packets 8 0 rfl
        (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel
    have h_621 : MidBand.check ⟨621,624,24,159⟩ = true := by
      unfold MidBand.check
      rw [Bool.and_eq_true,Bool.and_eq_true]
      refine ⟨⟨by decide,by decide +kernel⟩,?_⟩
      refine midBand_packets 8 0 rfl
        (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel
    have h_625 : MidBand.check ⟨625,631,25,161⟩ = true := by
      unfold MidBand.check
      rw [Bool.and_eq_true,Bool.and_eq_true]
      refine ⟨⟨by decide,by decide +kernel⟩,?_⟩
      refine midBand_packets 8 1 rfl
        (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel
    have h_632 : MidBand.check ⟨632,638,25,162⟩ = true := by
      unfold MidBand.check
      rw [Bool.and_eq_true,Bool.and_eq_true]
      refine ⟨⟨by decide,by decide +kernel⟩,?_⟩
      refine midBand_packets 8 1 rfl
        (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel
    have h_639 : MidBand.check ⟨639,645,25,164⟩ = true := by
      unfold MidBand.check
      rw [Bool.and_eq_true,Bool.and_eq_true]
      refine ⟨⟨by decide,by decide +kernel⟩,?_⟩
      refine midBand_packets 8 1 rfl
        (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel
    have h_646 : MidBand.check ⟨646,652,25,166⟩ = true := by
      unfold MidBand.check
      rw [Bool.and_eq_true,Bool.and_eq_true]
      refine ⟨⟨by decide,by decide +kernel⟩,?_⟩
      refine midBand_packets 8 1 rfl
        (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel
    have h_653 : MidBand.check ⟨653,659,25,168⟩ = true := by
      unfold MidBand.check
      rw [Bool.and_eq_true,Bool.and_eq_true]
      refine ⟨⟨by decide,by decide +kernel⟩,?_⟩
      refine midBand_packets 8 1 rfl
        (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel
    have h_660 : MidBand.check ⟨660,666,25,169⟩ = true := by
      unfold MidBand.check
      rw [Bool.and_eq_true,Bool.and_eq_true]
      refine ⟨⟨by decide,by decide +kernel⟩,?_⟩
      refine midBand_packets 8 1 rfl
        (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel
    have h_667 : MidBand.check ⟨667,673,25,171⟩ = true := by
      unfold MidBand.check
      rw [Bool.and_eq_true,Bool.and_eq_true]
      refine ⟨⟨by decide,by decide +kernel⟩,?_⟩
      refine midBand_packets 8 1 rfl
        (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel
    have h_674 : MidBand.check ⟨674,675,25,172⟩ = true := by
      unfold MidBand.check
      rw [Bool.and_eq_true,Bool.and_eq_true]
      refine ⟨⟨by decide,by decide +kernel⟩,?_⟩
      refine midBand_packets 8 1 rfl
        (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel
    have h_676 : MidBand.check ⟨676,682,26,173⟩ = true := by
      unfold MidBand.check
      rw [Bool.and_eq_true,Bool.and_eq_true]
      refine ⟨⟨by decide,by decide +kernel⟩,?_⟩
      refine midBand_packets 8 2 rfl
        (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel
    have h_683 : MidBand.check ⟨683,689,26,175⟩ = true := by
      unfold MidBand.check
      rw [Bool.and_eq_true,Bool.and_eq_true]
      refine ⟨⟨by decide,by decide +kernel⟩,?_⟩
      refine midBand_packets 8 2 rfl
        (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel
    have h_690 : MidBand.check ⟨690,696,26,177⟩ = true := by
      unfold MidBand.check
      rw [Bool.and_eq_true,Bool.and_eq_true]
      refine ⟨⟨by decide,by decide +kernel⟩,?_⟩
      refine midBand_packets 8 2 rfl
        (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel
    have h_697 : MidBand.check ⟨697,703,26,179⟩ = true := by
      unfold MidBand.check
      rw [Bool.and_eq_true,Bool.and_eq_true]
      refine ⟨⟨by decide,by decide +kernel⟩,?_⟩
      refine midBand_packets 8 2 rfl
        (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel
    have h_704 : MidBand.check ⟨704,711,26,181⟩ = true := by
      unfold MidBand.check
      rw [Bool.and_eq_true,Bool.and_eq_true]
      refine ⟨⟨by decide,by decide +kernel⟩,?_⟩
      refine midBand_packets 8 2 rfl
        (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel
    have h_712 : MidBand.check ⟨712,719,26,183⟩ = true := by
      unfold MidBand.check
      rw [Bool.and_eq_true,Bool.and_eq_true]
      refine ⟨⟨by decide,by decide +kernel⟩,?_⟩
      refine midBand_packets 8 2 rfl
        (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel
    have h_720 : MidBand.check ⟨720,727,26,185⟩ = true := by
      unfold MidBand.check
      rw [Bool.and_eq_true,Bool.and_eq_true]
      refine ⟨⟨by decide,by decide +kernel⟩,?_⟩
      refine midBand_packets 8 2 rfl
        (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel
    have h_728 : MidBand.check ⟨728,728,26,183⟩ = true := by
      unfold MidBand.check
      rw [Bool.and_eq_true,Bool.and_eq_true]
      refine ⟨⟨by decide,by decide +kernel⟩,?_⟩
      refine midBand_packets 8 2 rfl
        (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel
    have h_729 : MidBand.check ⟨729,736,27,187⟩ = true := by
      unfold MidBand.check
      rw [Bool.and_eq_true,Bool.and_eq_true]
      refine ⟨⟨by decide,by decide +kernel⟩,?_⟩
      refine midBand_packets 9 0 rfl
        (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel
    have h_737 : MidBand.check ⟨737,739,27,188⟩ = true := by
      unfold MidBand.check
      rw [Bool.and_eq_true,Bool.and_eq_true]
      refine ⟨⟨by decide,by decide +kernel⟩,?_⟩
      refine midBand_packets 9 0 rfl
        (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel
    have h_740 : MidBand.check ⟨740,769,27,195⟩ = true := by
      unfold MidBand.check
      rw [Bool.and_eq_true,Bool.and_eq_true]
      refine ⟨⟨by decide,by decide +kernel⟩,?_⟩
      refine midBand_packets 9 0 rfl
        (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel
    have h_770 : MidBand.check ⟨770,783,27,199⟩ = true := by
      unfold MidBand.check
      rw [Bool.and_eq_true,Bool.and_eq_true]
      refine ⟨⟨by decide,by decide +kernel⟩,?_⟩
      refine midBand_packets 9 0 rfl
        (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel
    have h_784 : MidBand.check ⟨784,815,28,207⟩ = true := by
      unfold MidBand.check
      rw [Bool.and_eq_true,Bool.and_eq_true]
      refine ⟨⟨by decide,by decide +kernel⟩,?_⟩
      refine midBand_packets 9 1 rfl
        (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel
    have h_816 : MidBand.check ⟨816,840,28,213⟩ = true := by
      unfold MidBand.check
      rw [Bool.and_eq_true,Bool.and_eq_true]
      refine ⟨⟨by decide,by decide +kernel⟩,?_⟩
      refine midBand_packets 9 1 rfl
        (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel
    have h_841 : MidBand.check ⟨841,874,29,221⟩ = true := by
      unfold MidBand.check
      rw [Bool.and_eq_true,Bool.and_eq_true]
      refine ⟨⟨by decide,by decide +kernel⟩,?_⟩
      refine midBand_packets 9 2 rfl
        (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel
    have h_875 : MidBand.check ⟨875,899,29,228⟩ = true := by
      unfold MidBand.check
      rw [Bool.and_eq_true,Bool.and_eq_true]
      refine ⟨⟨by decide,by decide +kernel⟩,?_⟩
      refine midBand_packets 9 2 rfl
        (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel
    have h_900 : MidBand.check ⟨900,936,30,237⟩ = true := by
      unfold MidBand.check
      rw [Bool.and_eq_true,Bool.and_eq_true]
      refine ⟨⟨by decide,by decide +kernel⟩,?_⟩
      refine midBand_packets 10 0 rfl
        (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel
    have h_937 : MidBand.check ⟨937,960,30,243⟩ = true := by
      unfold MidBand.check
      rw [Bool.and_eq_true,Bool.and_eq_true]
      refine ⟨⟨by decide,by decide +kernel⟩,?_⟩
      refine midBand_packets 10 0 rfl
        (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel
    have h_961 : MidBand.check ⟨961,999,31,253⟩ = true := by
      unfold MidBand.check
      rw [Bool.and_eq_true,Bool.and_eq_true]
      refine ⟨⟨by decide,by decide +kernel⟩,?_⟩
      refine midBand_packets 10 1 rfl
        (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel
    have h_1000 : MidBand.check ⟨1000,1023,31,259⟩ = true := by
      unfold MidBand.check
      rw [Bool.and_eq_true,Bool.and_eq_true]
      refine ⟨⟨by decide,by decide +kernel⟩,?_⟩
      refine midBand_packets 10 1 rfl
        (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel
    have h_1024 : MidBand.check ⟨1024,1064,32,269⟩ = true := by
      unfold MidBand.check
      rw [Bool.and_eq_true,Bool.and_eq_true]
      refine ⟨⟨by decide,by decide +kernel⟩,?_⟩
      refine midBand_packets 10 2 rfl
        (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel
    have h_1065 : MidBand.check ⟨1065,1088,32,275⟩ = true := by
      unfold MidBand.check
      rw [Bool.and_eq_true,Bool.and_eq_true]
      refine ⟨⟨by decide,by decide +kernel⟩,?_⟩
      refine midBand_packets 10 2 rfl
        (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel
    have h_1089 : MidBand.check ⟨1089,1132,33,286⟩ = true := by
      unfold MidBand.check
      rw [Bool.and_eq_true,Bool.and_eq_true]
      refine ⟨⟨by decide,by decide +kernel⟩,?_⟩
      refine midBand_packets 11 0 rfl
        (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel
    have h_1133 : MidBand.check ⟨1133,1155,33,292⟩ = true := by
      unfold MidBand.check
      rw [Bool.and_eq_true,Bool.and_eq_true]
      refine ⟨⟨by decide,by decide +kernel⟩,?_⟩
      refine midBand_packets 11 0 rfl
        (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel
    have h_1156 : MidBand.check ⟨1156,1202,34,303⟩ = true := by
      unfold MidBand.check
      rw [Bool.and_eq_true,Bool.and_eq_true]
      refine ⟨⟨by decide,by decide +kernel⟩,?_⟩
      refine midBand_packets 11 1 rfl
        (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel
    have h_1203 : MidBand.check ⟨1203,1224,34,309⟩ = true := by
      unfold MidBand.check
      rw [Bool.and_eq_true,Bool.and_eq_true]
      refine ⟨⟨by decide,by decide +kernel⟩,?_⟩
      refine midBand_packets 11 1 rfl
        (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel
    have h_1225 : MidBand.check ⟨1225,1274,35,321⟩ = true := by
      unfold MidBand.check
      rw [Bool.and_eq_true,Bool.and_eq_true]
      refine ⟨⟨by decide,by decide +kernel⟩,?_⟩
      refine midBand_packets 11 2 rfl
        (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel
    have h_1275 : MidBand.check ⟨1275,1295,35,327⟩ = true := by
      unfold MidBand.check
      rw [Bool.and_eq_true,Bool.and_eq_true]
      refine ⟨⟨by decide,by decide +kernel⟩,?_⟩
      refine midBand_packets 11 2 rfl
        (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel
    have h_1296 : MidBand.check ⟨1296,1347,36,340⟩ = true := by
      unfold MidBand.check
      rw [Bool.and_eq_true,Bool.and_eq_true]
      refine ⟨⟨by decide,by decide +kernel⟩,?_⟩
      refine midBand_packets 12 0 rfl
        (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel
    have h_1348 : MidBand.check ⟨1348,1368,36,345⟩ = true := by
      unfold MidBand.check
      rw [Bool.and_eq_true,Bool.and_eq_true]
      refine ⟨⟨by decide,by decide +kernel⟩,?_⟩
      refine midBand_packets 12 0 rfl
        (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel
    have h_1369 : MidBand.check ⟨1369,1423,37,359⟩ = true := by
      unfold MidBand.check
      rw [Bool.and_eq_true,Bool.and_eq_true]
      refine ⟨⟨by decide,by decide +kernel⟩,?_⟩
      refine midBand_packets 12 1 rfl
        (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel
    have h_1424 : MidBand.check ⟨1424,1443,37,364⟩ = true := by
      unfold MidBand.check
      rw [Bool.and_eq_true,Bool.and_eq_true]
      refine ⟨⟨by decide,by decide +kernel⟩,?_⟩
      refine midBand_packets 12 1 rfl
        (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel
    have h_1444 : MidBand.check ⟨1444,1501,38,378⟩ = true := by
      unfold MidBand.check
      rw [Bool.and_eq_true,Bool.and_eq_true]
      refine ⟨⟨by decide,by decide +kernel⟩,?_⟩
      refine midBand_packets 12 2 rfl
        (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel
    have h_1502 : MidBand.check ⟨1502,1520,38,383⟩ = true := by
      unfold MidBand.check
      rw [Bool.and_eq_true,Bool.and_eq_true]
      refine ⟨⟨by decide,by decide +kernel⟩,?_⟩
      refine midBand_packets 12 2 rfl
        (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel
    have h_1521 : MidBand.check ⟨1521,1581,39,398⟩ = true := by
      unfold MidBand.check
      rw [Bool.and_eq_true,Bool.and_eq_true]
      refine ⟨⟨by decide,by decide +kernel⟩,?_⟩
      refine midBand_packets 13 0 rfl
        (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel
    have h_1582 : MidBand.check ⟨1582,1599,39,403⟩ = true := by
      unfold MidBand.check
      rw [Bool.and_eq_true,Bool.and_eq_true]
      refine ⟨⟨by decide,by decide +kernel⟩,?_⟩
      refine midBand_packets 13 0 rfl
        (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel
    have h_1600 : MidBand.check ⟨1600,1664,40,419⟩ = true := by
      unfold MidBand.check
      rw [Bool.and_eq_true,Bool.and_eq_true]
      refine ⟨⟨by decide,by decide +kernel⟩,?_⟩
      refine midBand_packets 13 1 rfl
        (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel
    have h_1665 : MidBand.check ⟨1665,1680,40,423⟩ = true := by
      unfold MidBand.check
      rw [Bool.and_eq_true,Bool.and_eq_true]
      refine ⟨⟨by decide,by decide +kernel⟩,?_⟩
      refine midBand_packets 13 1 rfl
        (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel
    have h_1681 : MidBand.check ⟨1681,1748,41,440⟩ = true := by
      unfold MidBand.check
      rw [Bool.and_eq_true,Bool.and_eq_true]
      refine ⟨⟨by decide,by decide +kernel⟩,?_⟩
      refine midBand_packets 13 2 rfl
        (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel
    have h_1749 : MidBand.check ⟨1749,1763,41,444⟩ = true := by
      unfold MidBand.check
      rw [Bool.and_eq_true,Bool.and_eq_true]
      refine ⟨⟨by decide,by decide +kernel⟩,?_⟩
      refine midBand_packets 13 2 rfl
        (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel
    have h_1764 : MidBand.check ⟨1764,1834,42,461⟩ = true := by
      unfold MidBand.check
      rw [Bool.and_eq_true,Bool.and_eq_true]
      refine ⟨⟨by decide,by decide +kernel⟩,?_⟩
      refine midBand_packets 14 0 rfl
        (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel
    have h_1835 : MidBand.check ⟨1835,1848,42,465⟩ = true := by
      unfold MidBand.check
      rw [Bool.and_eq_true,Bool.and_eq_true]
      refine ⟨⟨by decide,by decide +kernel⟩,?_⟩
      refine midBand_packets 14 0 rfl
        (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel
    have h_1849 : MidBand.check ⟨1849,1922,43,483⟩ = true := by
      unfold MidBand.check
      rw [Bool.and_eq_true,Bool.and_eq_true]
      refine ⟨⟨by decide,by decide +kernel⟩,?_⟩
      refine midBand_packets 14 1 rfl
        (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel
    have h_1923 : MidBand.check ⟨1923,1935,43,487⟩ = true := by
      unfold MidBand.check
      rw [Bool.and_eq_true,Bool.and_eq_true]
      refine ⟨⟨by decide,by decide +kernel⟩,?_⟩
      refine midBand_packets 14 1 rfl
        (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel
    have h_1936 : MidBand.check ⟨1936,2013,44,506⟩ = true := by
      unfold MidBand.check
      rw [Bool.and_eq_true,Bool.and_eq_true]
      refine ⟨⟨by decide,by decide +kernel⟩,?_⟩
      refine midBand_packets 14 2 rfl
        (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel
    have h_2014 : MidBand.check ⟨2014,2024,44,509⟩ = true := by
      unfold MidBand.check
      rw [Bool.and_eq_true,Bool.and_eq_true]
      refine ⟨⟨by decide,by decide +kernel⟩,?_⟩
      refine midBand_packets 14 2 rfl
        (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel
    have h_2025 : MidBand.check ⟨2025,2106,45,529⟩ = true := by
      unfold MidBand.check
      rw [Bool.and_eq_true,Bool.and_eq_true]
      refine ⟨⟨by decide,by decide +kernel⟩,?_⟩
      refine midBand_packets 15 0 rfl
        (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel
    have h_2107 : MidBand.check ⟨2107,2115,45,532⟩ = true := by
      unfold MidBand.check
      rw [Bool.and_eq_true,Bool.and_eq_true]
      refine ⟨⟨by decide,by decide +kernel⟩,?_⟩
      refine midBand_packets 15 0 rfl
        (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel
    have h_2116 : MidBand.check ⟨2116,2200,46,553⟩ = true := by
      unfold MidBand.check
      rw [Bool.and_eq_true,Bool.and_eq_true]
      refine ⟨⟨by decide,by decide +kernel⟩,?_⟩
      refine midBand_packets 15 1 rfl
        (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel
    have h_2201 : MidBand.check ⟨2201,2208,46,555⟩ = true := by
      unfold MidBand.check
      rw [Bool.and_eq_true,Bool.and_eq_true]
      refine ⟨⟨by decide,by decide +kernel⟩,?_⟩
      refine midBand_packets 15 1 rfl
        (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel
    have h_2209 : MidBand.check ⟨2209,2297,47,577⟩ = true := by
      unfold MidBand.check
      rw [Bool.and_eq_true,Bool.and_eq_true]
      refine ⟨⟨by decide,by decide +kernel⟩,?_⟩
      refine midBand_packets 15 2 rfl
        (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel
    have h_2298 : MidBand.check ⟨2298,2303,47,579⟩ = true := by
      unfold MidBand.check
      rw [Bool.and_eq_true,Bool.and_eq_true]
      refine ⟨⟨by decide,by decide +kernel⟩,?_⟩
      refine midBand_packets 15 2 rfl
        (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel
    have h_2304 : MidBand.check ⟨2304,2396,48,602⟩ = true := by
      unfold MidBand.check
      rw [Bool.and_eq_true,Bool.and_eq_true]
      refine ⟨⟨by decide,by decide +kernel⟩,?_⟩
      refine midBand_packets 16 0 rfl
        (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel
    have h_2397 : MidBand.check ⟨2397,2400,48,603⟩ = true := by
      unfold MidBand.check
      rw [Bool.and_eq_true,Bool.and_eq_true]
      refine ⟨⟨by decide,by decide +kernel⟩,?_⟩
      refine midBand_packets 16 0 rfl
        (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel
    have h_2401 : MidBand.check ⟨2401,2497,49,627⟩ = true := by
      unfold MidBand.check
      rw [Bool.and_eq_true,Bool.and_eq_true]
      refine ⟨⟨by decide,by decide +kernel⟩,?_⟩
      refine midBand_packets 16 1 rfl
        (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel
    have h_2498 : MidBand.check ⟨2498,2499,49,628⟩ = true := by
      unfold MidBand.check
      rw [Bool.and_eq_true,Bool.and_eq_true]
      refine ⟨⟨by decide,by decide +kernel⟩,?_⟩
      refine midBand_packets 16 1 rfl
        (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel
    have h_2500 : MidBand.check ⟨2500,2600,50,653⟩ = true := by
      unfold MidBand.check
      rw [Bool.and_eq_true,Bool.and_eq_true]
      refine ⟨⟨by decide,by decide +kernel⟩,?_⟩
      refine midBand_packets 16 2 rfl
        (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel
    have h_2601 : MidBand.check ⟨2601,2703,51,679⟩ = true := by
      unfold MidBand.check
      rw [Bool.and_eq_true,Bool.and_eq_true]
      refine ⟨⟨by decide,by decide +kernel⟩,?_⟩
      refine midBand_packets 17 0 rfl
        (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel
    have h_2704 : MidBand.check ⟨2704,2808,52,705⟩ = true := by
      unfold MidBand.check
      rw [Bool.and_eq_true,Bool.and_eq_true]
      refine ⟨⟨by decide,by decide +kernel⟩,?_⟩
      refine midBand_packets 17 1 rfl
        (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel
    have h_2809 : MidBand.check ⟨2809,2915,53,732⟩ = true := by
      unfold MidBand.check
      rw [Bool.and_eq_true,Bool.and_eq_true]
      refine ⟨⟨by decide,by decide +kernel⟩,?_⟩
      refine midBand_packets 17 2 rfl
        (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel
    have h_2916 : MidBand.check ⟨2916,3024,54,759⟩ = true := by
      unfold MidBand.check
      rw [Bool.and_eq_true,Bool.and_eq_true]
      refine ⟨⟨by decide,by decide +kernel⟩,?_⟩
      refine midBand_packets 18 0 rfl
        (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel
    have h_3025 : MidBand.check ⟨3025,3135,55,787⟩ = true := by
      unfold MidBand.check
      rw [Bool.and_eq_true,Bool.and_eq_true]
      refine ⟨⟨by decide,by decide +kernel⟩,?_⟩
      refine midBand_packets 18 1 rfl
        (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel
    have h_3136 : MidBand.check ⟨3136,3248,56,815⟩ = true := by
      unfold MidBand.check
      rw [Bool.and_eq_true,Bool.and_eq_true]
      refine ⟨⟨by decide,by decide +kernel⟩,?_⟩
      refine midBand_packets 18 2 rfl
        (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel
    have h_3249 : MidBand.check ⟨3249,3363,57,844⟩ = true := by
      unfold MidBand.check
      rw [Bool.and_eq_true,Bool.and_eq_true]
      refine ⟨⟨by decide,by decide +kernel⟩,?_⟩
      refine midBand_packets 19 0 rfl
        (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel
    have h_3364 : MidBand.check ⟨3364,3480,58,873⟩ = true := by
      unfold MidBand.check
      rw [Bool.and_eq_true,Bool.and_eq_true]
      refine ⟨⟨by decide,by decide +kernel⟩,?_⟩
      refine midBand_packets 19 1 rfl
        (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
      repeat
        first
        | exact True.intro
        | refine And.intro ?_ ?_
          · decide +kernel
    simp only [middleRanges,List.all_cons,List.all_nil,h_529, h_535, h_541, h_547, h_553, h_559, h_565, h_571, h_576, h_582, h_588, h_594, h_600, h_607, h_614, h_621, h_625, h_632, h_639, h_646, h_653, h_660, h_667, h_674, h_676, h_683, h_690, h_697, h_704, h_712, h_720, h_728, h_729, h_737, h_740, h_770, h_784, h_816, h_841, h_875, h_900, h_937, h_961, h_1000, h_1024, h_1065, h_1089, h_1133, h_1156, h_1203, h_1225, h_1275, h_1296, h_1348, h_1369, h_1424, h_1444, h_1502, h_1521, h_1582, h_1600, h_1665, h_1681, h_1749, h_1764, h_1835, h_1849, h_1923, h_1936, h_2014, h_2025, h_2107, h_2116, h_2201, h_2209, h_2298, h_2304, h_2397, h_2401, h_2498, h_2500, h_2601, h_2704, h_2809, h_2916, h_3025, h_3136, h_3249, h_3364,Bool.and_self]

  have noncentral_middle {n : ℕ} (hL : 529 ≤ n) (hH : n ≤ 3480)
      {x y : ℚ} (h : BadlyOrdered n x y)
      (hc₁ : 2*x.num-x.den ≠ -1) (hc₂ : 2*x.num-x.den ≠ -2) :
      proposedGap n ≤ betweenCount n x y := by
    obtain ⟨b,hb,hl,hh⟩ := checkMidCover_sound middleRanges_cover hL (by omega)
    exact MidBand.sound (List.all_eq_true.mp middleRanges_checked b hb) hl hh h hc₁ hc₂

  have exact_middle {n : ℕ} (hL : 529 ≤ n) (hH : n ≤ 3480) : a n = proposedGap n := by
    apply a_eq_of_minimum _ (exact_upper_bound (by omega))
    intro x y h
    by_cases hc : 2*x.num-x.den = -1 ∨ 2*x.num-x.den = -2
    · exact central_lower_bound (by omega) h hc
    · exact noncentral_middle hL hH h (fun he => hc (Or.inl he)) (fun he => hc (Or.inr he))

  intro n hn
  change a n = proposedGap n
  by_cases hBase : n ≤ 528
  · exact exact_base hn hBase
  by_cases hMid : n ≤ 3480
  · exact exact_middle (by omega) hMid
  · exact exact_from_3481 (by omega)

end OMA.S_oeis_a386893

theorem OMA.solution : type_of% @OMA.S_oeis_a386893.main := OMA.S_oeis_a386893.main_proof
