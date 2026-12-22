import FormalConjectures.GreensOpenProblems.«40»
import Mathlib

/-! The all-dimensions problem reduced to a codimension gain at dyadic
Hamming-ball volume crossings. Credit: @bigdegenenergy. -/

namespace OMA.R_Green40_green_40_variants_all_n_R2

open Green40 Filter Topology
open scoped ENNReal Pointwise BigOperators

/-- The elementary fixed-radius bound, in a form retaining the dimensions that
witness it. The threshold here is `2^(j+1)`, so `j` is one less than the
threshold exponent. -/
def H1 : Prop :=
  ∀ (r : ℕ), 1 ≤ r → ∀ t : ℝ≥0∞, t < 2 → ∀ N : ℕ,
    ∀ᶠ j : ℕ in atTop, ∃ n : ℕ, N ≤ n ∧
      Nat.card (hammingBall n r) < 2 ^ (j + 1) ∧
      2 ^ (j + 1) ≤ Nat.card (hammingBall (n + 1) r) ∧
      t * (2 : ℝ≥0∞) ^ j ≤ (Nat.card (hammingBall n r) : ℝ≥0∞) ∧
      ∀ V : Submodule (ZMod 2) (Fin n → ZMod 2), IsCoveringSubspace n r V →
        Module.finrank (ZMod 2) ((Fin n → ZMod 2) ⧸ V) ≤ j

/-- Open step: improve the elementary codimension bound by any fixed number
of bits, for sufficiently large radii and then sufficiently large thresholds. -/
def H2 : Prop :=
  ∀ M : ℕ, ∀ᶠ r : ℕ in atTop, ∀ᶠ j : ℕ in atTop, ∀ n : ℕ,
    Nat.card (hammingBall n r) < 2 ^ (j + 1) →
    2 ^ (j + 1) ≤ Nat.card (hammingBall (n + 1) r) →
    ∀ V : Submodule (ZMod 2) (Fin n → ZMod 2), IsCoveringSubspace n r V →
      Module.finrank (ZMod 2) ((Fin n → ZMod 2) ⧸ V) + M ≤ j

lemma quotient_card {n : ℕ} (V : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    Nat.card ((Fin n → ZMod 2) ⧸ V) =
      2 ^ Module.finrank (ZMod 2) ((Fin n → ZMod 2) ⧸ V) := by
  classical
  let := Fintype.ofFinite ((Fin n → ZMod 2) ⧸ V)
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]

private lemma covering_card {n r : ℕ} {V : Submodule (ZMod 2) (Fin n → ZMod 2)}
    (hV : IsCoveringSubspace n r V) :
    Nat.card ((Fin n → ZMod 2) ⧸ V) ≤ Nat.card (hammingBall n r) := by
  classical
  apply Nat.card_le_card_of_surjective (fun b : hammingBall n r => V.mkQ b.1)
  intro y
  obtain ⟨x, rfl⟩ := V.mkQ_surjective y
  have hx : x ∈ (V : Set (Fin n → ZMod 2)) + hammingBall n r := hV ▸ Set.mem_univ x
  obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_add.mp hx
  refine ⟨⟨b, hb⟩, ?_⟩
  simp [show a ∈ V from ha]

private lemma density_eq {n r : ℕ} (V : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    (Nat.card V : ℝ≥0∞) * (Nat.card (hammingBall n r) : ℝ≥0∞) / 2 ^ n =
      (Nat.card (hammingBall n r) : ℝ≥0∞) /
        2 ^ Module.finrank (ZMod 2) ((Fin n → ZMod 2) ⧸ V) := by
  have h := V.card_eq_card_quotient_mul_card
  rw [quotient_card] at h
  have hc : Nat.card (Fin n → ZMod 2) = 2 ^ n := by simp [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card]
  rw [hc] at h
  have he : (2 : ℝ≥0∞) ^ n = (Nat.card V : ℝ≥0∞) *
      2 ^ Module.finrank (ZMod 2) ((Fin n → ZMod 2) ⧸ V) := by exact_mod_cast h
  rw [he, ENNReal.mul_div_mul_left]
  · exact Nat.cast_ne_zero.mpr (Nat.card_pos.ne')
  · simp

private lemma amplified_bound (h : H1) (r M : ℕ) (hr : 1 ≤ r)
    (hcodim : ∀ᶠ j : ℕ in atTop, ∀ n : ℕ,
      Nat.card (hammingBall n r) < 2 ^ (j + 1) →
      2 ^ (j + 1) ≤ Nat.card (hammingBall (n + 1) r) →
      ∀ V : Submodule (ZMod 2) (Fin n → ZMod 2), IsCoveringSubspace n r V →
        Module.finrank (ZMod 2) ((Fin n → ZMod 2) ⧸ V) + M ≤ j) :
    (2 : ℝ≥0∞) * 2 ^ M ≤ f_all r := by
  apply ENNReal.mul_le_of_forall_lt
  intro t ht u hu
  apply le_limsup_of_frequently_le'
  apply frequently_atTop.mpr
  intro N
  obtain ⟨j, hJ, n, hn, hlo, hhi, hb, _⟩ := (hcodim.and (h r hr t ht N)).exists
  refine ⟨n, hn, le_iInf₂ fun V hV => ?_⟩
  rw [density_eq]
  refine (ENNReal.le_div_iff_mul_le (Or.inl (by simp)) (Or.inl (by simp))).2 ?_
  calc
    t * u * 2 ^ Module.finrank (ZMod 2) ((Fin n → ZMod 2) ⧸ V) ≤
        t * (2 ^ Module.finrank (ZMod 2) ((Fin n → ZMod 2) ⧸ V) * 2 ^ M) := by
          rw [mul_comm (2 ^ Module.finrank (ZMod 2) ((Fin n → ZMod 2) ⧸ V)) _, ← mul_assoc]
          gcongr
    _ ≤ t * 2 ^ j := by
      rw [← pow_add]
      have hdim := hJ n hlo hhi V hV
      gcongr <;> norm_num
    _ ≤ _ := hb

private lemma ball_volume (n r : ℕ) :
    Nat.card (hammingBall n r) = ∑ k ∈ Finset.range (r + 1), n.choose k := by
  have hbin : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
  classical
  let supp (x : Fin n → ZMod 2) := Finset.univ.filter fun i => x i ≠ 0
  let indicator (s : Finset (Fin n)) (i : Fin n) : ZMod 2 := if i ∈ s then 1 else 0
  have hsi (s : Finset (Fin n)) : supp (indicator s) = s := by
    ext i
    by_cases hi : i ∈ s <;> simp [supp, indicator, hi]
  have his (x : Fin n → ZMod 2) : indicator (supp x) = x := by
    funext i
    by_cases h : x i = 0
    · simp [indicator, supp, h]
    · simp [indicator, supp, h, hbin _ h]
  let S := {s : Finset (Fin n) // s.card ≤ r}
  let e : hammingBall n r ≃ S :=
    { toFun := fun x => ⟨supp x.1, x.2⟩
      invFun := fun s => ⟨indicator s.1, by
        change (supp (indicator s.1)).card ≤ r
        simpa only [hsi] using s.2⟩
      left_inv := fun x => Subtype.ext (his x.1)
      right_inv := fun s => Subtype.ext (hsi s.1) }
  let weight (s : S) : Fin (r + 1) := ⟨s.1.card, Nat.lt_succ_of_le s.2⟩
  let e' (k : Fin (r + 1)) : {s : S // weight s = k} ≃
      (Finset.univ : Finset (Fin n)).powersetCard (k : ℕ) :=
    { toFun := fun s => ⟨s.1.1, Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, congrArg Fin.val s.2⟩⟩
      invFun := fun s => ⟨⟨s.1, (Finset.mem_powersetCard.mp s.2).2.le.trans
        (Nat.le_of_lt_succ k.2)⟩, Fin.ext (Finset.mem_powersetCard.mp s.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let E := e.trans ((Equiv.sigmaFiberEquiv weight).symm.trans (Equiv.sigmaCongrRight e'))
  rw [Nat.card_congr E, Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp [Finset.card_powersetCard, Fin.sum_univ_eq_sum_range]

private lemma ball_mono (r : ℕ) : Monotone (fun n => Nat.card (hammingBall n r)) := by
  intro m n hmn
  simp only [ball_volume]
  exact Finset.sum_le_sum fun k _ => Nat.choose_le_choose k hmn

/-- A crossing dimension is the largest dimension below the volume threshold. -/
theorem crossing_isGreatest {r n j : ℕ}
    (hlo : Nat.card (hammingBall n r) < 2 ^ (j + 1))
    (hhi : 2 ^ (j + 1) ≤ Nat.card (hammingBall (n + 1) r)) :
    IsGreatest {m : ℕ | Nat.card (hammingBall m r) < 2 ^ (j + 1)} n := by
  refine ⟨hlo, ?_⟩
  intro m hm
  by_contra! hnm
  exact (not_lt_of_ge (hhi.trans (ball_mono r (Nat.succ_le_of_lt hnm)))) hm

private lemma ball_ge_dim (n r : ℕ) (hr : 1 ≤ r) : n ≤ Nat.card (hammingBall n r) := by
  rw [ball_volume]
  calc
    n = n.choose 1 := (Nat.choose_one_right n).symm
    _ ≤ _ := Finset.single_le_sum (f := fun k => n.choose k) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by omega))

-- Count the same subsets with a distinguished missing coordinate.
private lemma ball_growth (n r : ℕ) :
    (n + 1 - r) * Nat.card (hammingBall (n + 1) r) ≤
      (n + 1) * Nat.card (hammingBall n r) := by
  simp only [ball_volume, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  have hkr : k ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  calc
    (n + 1 - r) * (n + 1).choose k ≤ (n + 1 - k) * (n + 1).choose k := by
      exact Nat.mul_le_mul_right _ (Nat.sub_le_sub_left hkr _)
    _ = (n + 1) * n.choose k := by
      simpa only [mul_comm] using (Nat.choose_mul_succ_eq n k).symm

/-- The fixed-radius estimate and its threshold witnesses require no open input. -/
theorem fixed_radius_crossings : H1 := by
  intro r hr t ht N
  classical
  have htfin : t ≠ ⊤ := ne_top_of_lt ht
  have htR : t.toReal < 2 := by
    have h := (ENNReal.toReal_lt_toReal htfin (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).2 ht
    simpa using h
  have hd : 0 < 2 - t.toReal := sub_pos.mpr htR
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * (r : ℝ) / (2 - t.toReal))
  let L := max N (max r K)
  refine eventually_atTop.mpr ⟨Nat.card (hammingBall L r), fun j hj => ?_⟩
  have hsmall : Nat.card (hammingBall L r) < 2 ^ (j + 1) :=
    hj.trans_lt ((Nat.lt_succ_self j).trans (j + 1).lt_two_pow_self)
  have hex : ∃ m : ℕ, 2 ^ (j + 1) ≤ Nat.card (hammingBall m r) :=
    ⟨2 ^ (j + 1), ball_ge_dim _ r hr⟩
  have hm := Nat.find_spec hex
  have hLm : L < Nat.find hex := by
    by_contra! h
    exact hsmall.not_ge (hm.trans (ball_mono r h))
  obtain ⟨n, hn⟩ : ∃ n, Nat.find hex = n + 1 := ⟨Nat.find hex - 1, by omega⟩
  have hLn : L ≤ n := by omega
  have hlo : Nat.card (hammingBall n r) < 2 ^ (j + 1) := by
    exact not_le.mp (Nat.find_min hex (by omega : n < Nat.find hex))
  have hhi : 2 ^ (j + 1) ≤ Nat.card (hammingBall (n + 1) r) := hn ▸ hm
  have hrn : r ≤ n := (le_max_left r K).trans ((le_max_right N _).trans hLn)
  have hKn : K ≤ n := (le_max_right r K).trans ((le_max_right N _).trans hLn)
  refine ⟨n, (le_max_left N _).trans hLn, hlo, hhi, ?_, ?_⟩
  · have hA : 2 * (r : ℝ) < K * (2 - t.toReal) := (div_lt_iff₀ hd).mp hK
    have hB : (K : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hKn.trans (Nat.le_succ n)
    have hfac : t.toReal * ((n : ℝ) + 1) ≤ ((n : ℝ) + 1 - r) * 2 := by
      have hAB := hA.le.trans (mul_le_mul_of_nonneg_right hB hd.le)
      nlinarith only [hAB]
    have hhiR : (2 : ℝ) ^ j * 2 ≤ (Nat.card (hammingBall (n + 1) r) : ℝ) := by
      rw [← pow_succ]
      exact_mod_cast hhi
    have hg : ((n : ℝ) + 1 - r) * (Nat.card (hammingBall (n + 1) r) : ℝ) ≤
        ((n : ℝ) + 1) * (Nat.card (hammingBall n r) : ℝ) := by
      have hg' : (((n + 1 - r) * Nat.card (hammingBall (n + 1) r) : ℕ) : ℝ) ≤
          (((n + 1) * Nat.card (hammingBall n r) : ℕ) : ℝ) := by
        exact_mod_cast ball_growth n r
      simpa only [Nat.cast_mul, Nat.cast_sub (hrn.trans (Nat.le_succ n)), Nat.cast_succ,
        Nat.cast_add, Nat.cast_one] using hg'
    have hnonneg : 0 ≤ (n : ℝ) + 1 - r := by
      have h' : (r : ℝ) ≤ n := by exact_mod_cast hrn
      linarith
    have hmul : (t.toReal * (2 : ℝ) ^ j) * ((n : ℝ) + 1) ≤
        (Nat.card (hammingBall n r) : ℝ) * ((n : ℝ) + 1) := calc
      _ = (t.toReal * ((n : ℝ) + 1)) * 2 ^ j := by ring
      _ ≤ (((n : ℝ) + 1 - r) * 2) * 2 ^ j := mul_le_mul_of_nonneg_right hfac (by positivity)
      _ = ((n : ℝ) + 1 - r) * ((2 : ℝ) ^ j * 2) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hhiR hnonneg).trans (by simpa only [mul_comm] using hg)
    have hreal := (mul_le_mul_iff_left₀ (by positivity : 0 < (n : ℝ) + 1)).mp hmul
    apply (ENNReal.toReal_le_toReal (ENNReal.mul_ne_top htfin (by simp)) (by simp)).mp
    simpa [ENNReal.toReal_mul, ENNReal.toReal_pow] using hreal
  · intro V hV
    have hc := (covering_card hV).trans_lt hlo
    rw [quotient_card] at hc
    have hdim := (pow_lt_pow_iff_right₀ (by decide : (1 : ℕ) < 2)).mp hc
    omega

/-- The density consequence of the elementary threshold argument. -/
theorem fixed_radius_density (r : ℕ) (hr : 1 ≤ r) : (2 : ℝ≥0∞) ≤ f_all r := by
  apply le_of_forall_lt
  intro t ht
  obtain ⟨s, hts, hs⟩ := exists_between ht
  refine hts.trans_le (le_limsup_of_frequently_le' (frequently_atTop.mpr fun N => ?_))
  obtain ⟨j, n, hn, _, _, hb, hcov⟩ := (fixed_radius_crossings r hr s hs N).exists
  refine ⟨n, hn, le_iInf₂ fun V hV => ?_⟩
  rw [density_eq]
  apply (ENNReal.le_div_iff_mul_le (Or.inl (by simp)) (Or.inl (by simp))).2
  have hdim := hcov V hV
  calc
    s * 2 ^ Module.finrank (ZMod 2) ((Fin n → ZMod 2) ⧸ V) ≤ s * 2 ^ j := by
      gcongr
      norm_num
    _ ≤ _ := hb

theorem main : H1 → H2 → type_of% @Green40.green_40.variants.all_n := by
  intro h1 h2
  apply ENNReal.tendsto_nhds_top
  intro m
  filter_upwards [h2 m, eventually_ge_atTop (1 : ℕ)] with r hr hrpos
  have hm : (m : ℝ≥0∞) < 2 ^ m := by exact_mod_cast m.lt_two_pow_self
  have hmul : (2 : ℝ≥0∞) ^ m ≤ 2 * 2 ^ m := calc
    _ = 1 * (2 : ℝ≥0∞) ^ m := by rw [one_mul]
    _ ≤ _ := by gcongr <;> norm_num
  exact (hm.trans_le hmul).trans_le (amplified_bound h1 r m hrpos hr)

end OMA.R_Green40_green_40_variants_all_n_R2
