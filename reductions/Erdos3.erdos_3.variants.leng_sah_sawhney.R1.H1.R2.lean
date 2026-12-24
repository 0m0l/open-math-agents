import OMAReductions.R_Erdos3_erdos_3_variants_leng_sah_sawhney_R1

/-!
# From a structured approximation to an increment

Following the factor argument in §3 of Leng, Sah and Sawhney (arXiv:2402.17995),
use a model with the same mass and nearly the same progression count. Only a
one-sided estimate is needed. For the localization of a superlevel set we
retain just the total length and mass estimates for the long pieces inside it.

We test the model at **half** the mean. If almost every point passes the test,
elementary counting gives many progressions. Otherwise the discarded points
carry at most half their share of the mass. This gives a surplus on the
remaining points, large enough to survive localization and averaging.
-/

namespace OMA.R_Erdos3_erdos_3_variants_leng_sah_sawhney_R1_H1_R2

open Finset

/-- Quantitative approximation and localization for arbitrary bounded weights.
The sums count only positive differences. The triples encode first term,
common difference and length, with indices starting at one. -/
def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∃ D : ℕ, ∀ (N : ℕ) (f : ℕ → ℝ), 3 ≤ N →
      (∀ x : ℕ, 0 ≤ f x ∧ f x ≤ 1) → (∀ x : ℕ, x ∉ Icc 1 N → f x = 0) →
      let I := Icc 1 N
      let m := ∑ x ∈ I, f x
      let loss := C * (1 + Real.log ((N : ℝ) / m)) ^ D
      let count := fun w : ℕ → ℝ =>
        ∑ a ∈ I, ∑ d ∈ I, ∏ i ∈ range k, w (a + i * d)
      0 < m → loss < Real.log (Real.log (N : ℝ)) →
      ∃ g : ℕ → ℝ, (∀ x : ℕ, 0 ≤ g x) ∧ (∑ x ∈ I, g x) = m ∧
        count g ≤ count f + ε * (m / N) ^ k * (N : ℝ) ^ 2 ∧
        ∀ t : ℝ, 0 < t →
          let S := I.filter (fun x => t ≤ g x)
          ∃ P : Finset (ℕ × ℕ × ℕ),
            (∀ p ∈ P, 0 < p.2.1 ∧ 3 ≤ p.2.2 ∧
              Real.log (Real.log (N : ℝ)) ≤ Real.log (Real.log (p.2.2 : ℝ)) + loss) ∧
            (∑ p ∈ P, (p.2.2 : ℝ)) ≤ S.card ∧
            (∑ x ∈ S, g x) ≤ ε * m +
              ∑ p ∈ P, ∑ i ∈ Icc 1 p.2.2, f (p.1 + (i - 1) * p.2.1)

/-- Elementary supersaturation near full support. In a box of starts and
differences up to N/k, each exceptional point rules out at most k starts
per difference. Each surviving progression contributes at least (δ/2)^k. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ c : ℝ, 0 < c ∧
    ∀ (N : ℕ) (g : ℕ → ℝ) (δ : ℝ), k ≤ N → (∀ x : ℕ, 0 ≤ g x) → 0 < δ →
      (1 - c) * N ≤ (((Icc 1 N).filter (fun x => δ / 2 ≤ g x)).card : ℝ) →
      c * δ ^ k * (N : ℝ) ^ 2 ≤
        ∑ a ∈ Icc 1 N, ∑ d ∈ Icc 1 N, ∏ i ∈ range k, g (a + i * d)

lemma zero_count (k N : ℕ) (hk : 5 ≤ k) (A : Finset ℕ)
    (hfree : (A : Set ℕ).IsAPOfLengthFree k) :
    (∑ a ∈ Icc 1 N, ∑ d ∈ Icc 1 N, ∏ i ∈ range k,
      if a + i * d ∈ A then (1 : ℝ) else 0) = 0 := by
  apply sum_eq_zero
  intro a ha
  apply sum_eq_zero
  intro d hd
  have hdpos := (mem_Icc.mp hd).1
  by_contra h
  let T := (range k).image fun i => a + i * d
  have hsub : (T : Set ℕ) ⊆ (A : Set ℕ) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp (show x ∈ T from hx)
    by_contra hmiss
    exact h (prod_eq_zero hi (if_neg (show a + i * d ∉ A from hmiss)))
  have hinj : Function.Injective (fun i : ℕ => a + i * d) := by
    intro i j hij
    exact Nat.eq_of_mul_eq_mul_right hdpos (Nat.add_left_cancel hij)
  have hap : (T : Set ℕ).IsAPOfLength k := by
    refine ⟨a, d, ?_, ?_⟩
    · change (T : Set ℕ).encard = _
      rw [Set.encard_coe_eq_coe_finsetCard]
      simp [T, card_image_of_injective _ hinj]
    · ext x
      simp [T]
  have hle : k ≤ 1 := by exact_mod_cast hfree _ hsub hap
  omega

lemma pullback_free (k a d M : ℕ) (hd : 0 < d) (A : Finset ℕ)
    (hfree : (A : Set ℕ).IsAPOfLengthFree k) :
    (↑((Icc 1 M).filter fun i => a + (i - 1) * d ∈ A) : Set ℕ).IsAPOfLengthFree k := by
  rintro T hT ⟨b, e, hcard, heq⟩
  by_cases hk : k = 0
  · simp [hk]
  have hfirst : b ∈ T := by
    rw [heq]
    exact ⟨0, by exact_mod_cast Nat.pos_of_ne_zero hk, by simp⟩
  have hb := (mem_Icc.mp (mem_filter.mp (hT hfirst)).1).1
  let F := fun i : ℕ => a + (i - 1) * d
  have hinj : Set.InjOn F T := by
    intro i hi j hj hij
    have hi' := (mem_Icc.mp (mem_filter.mp (hT hi)).1).1
    have hj' := (mem_Icc.mp (mem_filter.mp (hT hj)).1).1
    have : i - 1 = j - 1 := Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
    omega
  apply hfree (F '' T)
  · rintro _ ⟨i, hi, rfl⟩
    exact (mem_filter.mp (hT hi)).2
  refine ⟨F b, e * d, ?_, ?_⟩
  · exact (ENat.card_image_of_injOn hinj).trans hcard
  · rw [heq]
    ext x
    have hstep (i : ℕ) : F (b + i • e) = F b + i • (e * d) := by
      simp only [F, nsmul_eq_mul, Nat.cast_id]
      rw [show b + i * e - 1 = b - 1 + i * e by omega]
      ring
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      exact ⟨i, hi, (hstep i).symm⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨_, ⟨i, hi, rfl⟩, hstep i⟩

/-- A deficit of cN points at the half-mean threshold leaves enough
surplus to allow a loss of c/8 of the total mass. -/
lemma surplus (N : ℕ) (g : ℕ → ℝ) (δ c : ℝ) (hδ : 0 < δ) (hc : 0 < c)
    (hm : (∑ x ∈ Icc 1 N, g x) = δ * N)
    (hs : (((Icc 1 N).filter fun x => δ / 2 ≤ g x).card : ℝ) < (1 - c) * N) :
    let S := (Icc 1 N).filter fun x => δ / 2 ≤ g x
    (1 + c / 4) * δ * S.card + c / 8 * (δ * N) < ∑ x ∈ S, g x := by
  let I := Icc 1 N
  let S := I.filter fun x => δ / 2 ≤ g x
  let T := I.filter fun x => ¬ δ / 2 ≤ g x
  have hsum : (∑ x ∈ S, g x) + (∑ x ∈ T, g x) = δ * N :=
    (sum_filter_add_sum_filter_not I (fun x => δ / 2 ≤ g x) g).trans hm
  have hcard : (S.card : ℝ) + T.card = N := by
    have h : S.card + T.card = N := by
      simpa [S, T, I] using card_filter_add_card_filter_not (s := I) (fun x => δ / 2 ≤ g x)
    exact_mod_cast h
  have hlow : (∑ x ∈ T, g x) ≤ T.card * (δ / 2) := by
    simpa using sum_le_sum (s := T) (g := fun _ => δ / 2)
      (fun x hx => le_of_not_ge (show ¬ δ / 2 ≤ g x from (mem_filter.mp hx).2))
  change (S.card : ℝ) < (1 - c) * N at hs
  change (1 + c / 4) * δ * S.card + c / 8 * (δ * N) < ∑ x ∈ S, g x
  have hle : (S.card : ℝ) ≤ N := by linarith [Nat.cast_nonneg (α := ℝ) T.card]
  linarith only [hsum, hlow, congrArg (fun x : ℝ => δ * x) hcard,
    mul_lt_mul_of_pos_left hs hδ, mul_le_mul_of_nonneg_left hle (mul_pos hc hδ).le,
    mul_nonneg (mul_pos hc hδ).le (Nat.cast_nonneg (α := ℝ) N)]

lemma log_gain (N M u v : ℕ) (r : ℝ) (hr : 0 < r) (hN : 0 < (N : ℝ))
    (hM : 0 < (M : ℝ)) (hu : 0 < (u : ℝ))
    (h : r * ((u : ℝ) / N) * M < v) :
    0 < v ∧ Real.log ((M : ℝ) / v) ≤ Real.log ((N : ℝ) / u) - Real.log r := by
  have hpos := mul_pos hr (div_pos hu hN)
  have hv := (mul_pos hpos hM).trans h
  refine ⟨by exact_mod_cast hv, ?_⟩
  have hlog := Real.log_le_log hpos ((lt_div_iff₀ hM).mpr h).le
  rw [Real.log_mul hr.ne' (div_pos hu hN).ne', Real.log_div hu.ne' hN.ne',
    Real.log_div hv.ne' hM.ne'] at hlog
  rw [Real.log_div hM.ne' hv.ne', Real.log_div hN.ne' hu.ne']
  linarith

theorem main : H1 → H2 → OMA.R_Erdos3_erdos_3_variants_leng_sah_sawhney_R1.H1 := by
  intro model many k hk
  obtain ⟨c, hc, dense⟩ := many k hk
  obtain ⟨C, hC, D, approx⟩ := model k hk (c / 8) (by positivity)
  let K := max C (Real.log (Real.log (k : ℝ)))
  have hK : 0 < K := lt_max_of_lt_left hC
  refine ⟨Real.log (1 + c / 4), K, Real.log_pos (by linarith), hK, D, ?_⟩
  intro N A hN hA hsub hfree
  let δ := (A.card : ℝ) / N
  let R := (1 + Real.log ((N : ℝ) / A.card)) ^ D
  let L := Real.log (Real.log (N : ℝ))
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have ha : 0 < (A.card : ℝ) := by exact_mod_cast hA
  have hδ : 0 < δ := div_pos ha hn
  have hδN : δ * N = A.card := div_mul_cancel₀ _ hn.ne'
  have hR : 1 ≤ R := by
    have hsize : A.card ≤ N := by simpa using card_le_card hsub
    have hg : 0 ≤ Real.log ((N : ℝ) / A.card) := by
      apply Real.log_nonneg
      rw [le_div_iff₀ ha, one_mul]
      exact_mod_cast hsize
    exact one_le_pow₀ (by linarith)
  have hcost : C * R ≤ K * R :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
  by_cases hsmall : L ≤ K * R
  · exact Or.inl hsmall
  right
  have hlarge := lt_of_not_ge hsmall
  have hkN : k ≤ N := by
    by_contra! h
    have hlt : (N : ℝ) ≤ k := by exact_mod_cast h.le
    have hn1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
    have hle : L ≤ K :=
      (Real.log_le_log (Real.log_pos hn1) (Real.log_le_log hn hlt)).trans (le_max_right _ _)
    exact hsmall (hle.trans (le_mul_of_one_le_right hK.le hR))
  let f : ℕ → ℝ := fun x => if x ∈ A then 1 else 0
  have hmass : ∑ x ∈ Icc 1 N, f x = (A.card : ℝ) := by
    have he : ((Icc 1 N).filter fun x => x ∈ A) = A := by
      ext x
      exact mem_filter.trans (and_iff_right_of_imp (fun hx => hsub hx))
    unfold f
    rw [← sum_filter, he, sum_const, nsmul_eq_mul, mul_one]
  have hmodel := approx N f hN (by intro x; unfold f; split <;> norm_num)
    (fun x hx => if_neg (fun h => hx (hsub h)))
  dsimp only at hmodel
  rw [hmass] at hmodel
  obtain ⟨g, hg, hgm, hcount, localize⟩ := hmodel ha (hcost.trans_lt hlarge)
  have hz : (∑ a ∈ Icc 1 N, ∑ d ∈ Icc 1 N, ∏ i ∈ range k, f (a + i * d)) = 0 :=
    zero_count k N hk A hfree
  rw [hz, zero_add] at hcount
  have hs : (((Icc 1 N).filter fun x => δ / 2 ≤ g x).card : ℝ) < (1 - c) * N := by
    by_contra! h
    have hle := (dense N g δ hkN hg hδ h).trans hcount
    exact (not_lt_of_ge hle)
      (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (by linarith : c / 8 < c)
        (pow_pos hδ k)) (pow_pos hn 2))
  have hextra := surplus N g δ c hδ hc (hgm.trans hδN.symm) hs
  dsimp only at hextra
  rw [hδN] at hextra
  obtain ⟨P, hP, hlen, hmassP⟩ := localize (δ / 2) (by positivity)
  have hsum : (∑ p ∈ P, (1 + c / 4) * δ * p.2.2) <
      ∑ p ∈ P, ∑ i ∈ Icc 1 p.2.2, f (p.1 + (i - 1) * p.2.1) := by
    rw [← mul_sum]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hlen (by positivity)) ?_
    linarith only [hextra, hmassP]
  obtain ⟨⟨a, d, M⟩, hp, hgain⟩ := exists_lt_of_sum_lt hsum
  obtain ⟨hd, hM, hlevel⟩ := hP _ hp
  change 3 ≤ M at hM
  let B := (Icc 1 M).filter fun i => a + (i - 1) * d ∈ A
  have hb : (1 + c / 4) * δ * M < (B.card : ℝ) := by
    simpa [f, ← sum_filter, B] using hgain
  have hm : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  obtain ⟨hpos, hgap⟩ := log_gain N M A.card B.card (1 + c / 4) (by positivity) hn hm ha hb
  exact ⟨M, B, hM, hpos, filter_subset _ _, pullback_free k a d M hd A hfree,
    hgap, hlevel.trans (add_le_add_right hcost _)⟩

end OMA.R_Erdos3_erdos_3_variants_leng_sah_sawhney_R1_H1_R2
