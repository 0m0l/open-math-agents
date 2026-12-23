import OMAStatements.S_mo_397661

open OMA.S_mo_397661
open Set
open scoped ContDiff

namespace OMA.P_mo_397661

private lemma parity_mul_self (n : ℤ) : (parity n : ℝ) * (parity n : ℝ) = 1 := by
  unfold parity
  split_ifs <;> norm_num

private lemma parity_abs (n : ℤ) : |(parity n : ℝ)| = 1 := by
  unfold parity
  split_ifs <;> norm_num

private lemma parity_add (n n' : ℤ) : parity (n + n') = parity n * parity n' := by
  unfold parity
  by_cases h : Even n <;> by_cases h' : Even n' <;> simp [h, h', Int.even_add]

private lemma deck_deck (m n m' n' : ℤ) (p : BaseFiber) :
    deck m' n' (deck m n p) = deck (parity n' * m + m') (n + n') p := by
  simp only [deck, parity_add, Prod.mk.injEq, Int.cast_add, Int.cast_mul]
  refine ⟨⟨?_, ?_⟩, ?_, trivial⟩ <;> ring

private lemma deck_zero (p : BaseFiber) : deck 0 0 p = p := by
  simp [deck, parity]

private lemma deck_inv (m n : ℤ) (p : BaseFiber) :
    deck (-(parity (-n) * m)) (-n) (deck m n p) = p := by
  rw [deck_deck, add_neg_cancel, add_neg_cancel, deck_zero]

private def deckHomeo (m n : ℤ) : BaseFiber ≃ₜ BaseFiber where
  toFun := deck m n
  invFun := deck (-(parity (-n) * m)) (-n)
  left_inv p := deck_inv m n p
  right_inv p := by
    rw [deck_deck]
    have h1 : -n + n = 0 := by omega
    have h2 : parity n * -(parity (-n) * m) + m = 0 := by
      have hp : parity n * parity (-n) = 1 := by
        rw [← parity_add, add_neg_cancel]
        simp [parity]
      calc parity n * -(parity (-n) * m) + m
          = -(parity n * parity (-n)) * m + m := by ring
        _ = -1 * m + m := by rw [hp]
        _ = 0 := by ring
    rw [h1, h2, deck_zero]
  continuous_toFun := by
    unfold deck
    fun_prop
  continuous_invFun := by
    unfold deck
    fun_prop

private lemma isOpenMap_mk : IsOpenMap (Quotient.mk kleinRel : BaseFiber → TwistedOverKlein) := by
  intro U hU
  rw [isOpen_coinduced]
  have hpre : (Quotient.mk kleinRel : BaseFiber → TwistedOverKlein) ⁻¹'
      ((Quotient.mk kleinRel) '' U) =
      ⋃ (p : ℤ × ℤ), (deckHomeo p.1 p.2) ⁻¹' U := by
    ext x
    simp only [mem_preimage, mem_image, mem_iUnion, Quotient.eq]
    constructor
    · rintro ⟨y, hy, m, n, hxy⟩
      refine ⟨(-(parity (-n) * m), -n), ?_⟩
      change deck (-(parity (-n) * m)) (-n) x ∈ U
      rw [hxy, deck_inv]
      exact hy
    · rintro ⟨⟨m, n⟩, hx⟩
      refine ⟨deck m n x, hx, -(parity (-n) * m), -n, ?_⟩
      exact (deck_inv m n x).symm
  change IsOpen (Quotient.mk kleinRel ⁻¹' Quotient.mk kleinRel '' U)
  rw [hpre]
  exact isOpen_iUnion fun p => hU.preimage (deckHomeo p.1 p.2).continuous

private lemma secondCountable_klein : SecondCountableTopology TwistedOverKlein :=
  isQuotientMap_quotient_mk'.secondCountableTopology isOpenMap_mk

private lemma connected_klein : ConnectedSpace TwistedOverKlein := by
  haveI : Nonempty TwistedOverKlein := ⟨Quotient.mk kleinRel ((0, 0), (0, 0))⟩
  have hcont : Continuous (Quotient.mk kleinRel : BaseFiber → TwistedOverKlein) :=
    continuous_quotient_mk'
  have huniv : (univ : Set TwistedOverKlein) = (Quotient.mk kleinRel) '' univ := by
    ext q
    simp only [mem_univ, mem_image, true_and, true_iff]
    exact Quotient.exists_rep q
  exact {
    toNonempty := inferInstance
    isPreconnected_univ := by
      rw [huniv]
      exact isPreconnected_univ.image _ hcont.continuousOn
  }

private lemma int_eq_of_abs_sub_lt_one {a b : ℤ} (h : |(a : ℝ) - (b : ℝ)| < 1) : a = b := by
  have h' : |(a - b : ℤ)| < 1 := by exact_mod_cast h
  have : a - b = 0 := Int.abs_lt_one_iff.mp h'
  omega

private lemma exists_unique_near (p q : BaseFiber) (m n m' n' : ℤ)
    (h1 : |(parity n * p.1.1 + m) - q.1.1| < 1 / 2)
    (h2 : |(p.1.2 + n) - q.1.2| < 1 / 2)
    (h1' : |(parity n' * p.1.1 + m') - q.1.1| < 1 / 2)
    (h2' : |(p.1.2 + n') - q.1.2| < 1 / 2) :
    m = m' ∧ n = n' := by
  have hn : n = n' := by
    apply int_eq_of_abs_sub_lt_one
    have : (n : ℝ) - n' = ((p.1.2 + n) - q.1.2) - ((p.1.2 + n') - q.1.2) := by ring
    rw [this]
    calc |((p.1.2 + n) - q.1.2) - ((p.1.2 + n') - q.1.2)|
        ≤ |(p.1.2 + n) - q.1.2| + |(p.1.2 + n') - q.1.2| := abs_sub _ _
      _ < 1 / 2 + 1 / 2 := add_lt_add h2 h2'
      _ = 1 := by norm_num
  subst hn
  refine ⟨?_, rfl⟩
  apply int_eq_of_abs_sub_lt_one
  have : (m : ℝ) - m' = ((parity n * p.1.1 + m) - q.1.1) - ((parity n * p.1.1 + m') - q.1.1) := by
    ring
  rw [this]
  calc |((parity n * p.1.1 + m) - q.1.1) - ((parity n * p.1.1 + m') - q.1.1)|
      ≤ |(parity n * p.1.1 + m) - q.1.1| + |(parity n * p.1.1 + m') - q.1.1| := abs_sub _ _
    _ < 1 / 2 + 1 / 2 := add_lt_add h1 h1'
    _ = 1 := by norm_num

private def bfBox (p : BaseFiber) (ε : ℝ) : Set BaseFiber :=
  {r | |r.1.1 - p.1.1| < ε ∧ |r.1.2 - p.1.2| < ε ∧ |r.2.1 - p.2.1| < ε ∧ |r.2.2 - p.2.2| < ε}

private lemma isOpen_bfBox (p : BaseFiber) (ε : ℝ) : IsOpen (bfBox p ε) := by
  unfold bfBox
  have h1 : IsOpen {r : BaseFiber | |r.1.1 - p.1.1| < ε} :=
    isOpen_lt (by fun_prop) continuous_const
  have h2 : IsOpen {r : BaseFiber | |r.1.2 - p.1.2| < ε} :=
    isOpen_lt (by fun_prop) continuous_const
  have h3 : IsOpen {r : BaseFiber | |r.2.1 - p.2.1| < ε} :=
    isOpen_lt (by fun_prop) continuous_const
  have h4 : IsOpen {r : BaseFiber | |r.2.2 - p.2.2| < ε} :=
    isOpen_lt (by fun_prop) continuous_const
  exact h1.inter (h2.inter (h3.inter h4))

private lemma mem_bfBox_self (p : BaseFiber) {ε : ℝ} (hε : 0 < ε) : p ∈ bfBox p ε := by
  simp [bfBox, hε]

private lemma deck_bfBox_disjoint_aux (p q : BaseFiber) (hneq : ¬kleinRel.r p q) :
    ∃ ε > 0, ∀ m n : ℤ, ∀ r ∈ bfBox p ε, deck m n r ∉ bfBox q ε := by
  by_cases h : ∃ m n : ℤ, |(parity n * p.1.1 + m) - q.1.1| < 1 / 2 ∧ |(p.1.2 + n) - q.1.2| < 1 / 2
  · obtain ⟨m₀, n₀, hm₀, hn₀⟩ := h
    have hne : deck m₀ n₀ p ≠ q := fun heq => hneq ⟨m₀, n₀, heq.symm⟩
    set d := max (max |(deck m₀ n₀ p).1.1 - q.1.1| |(deck m₀ n₀ p).1.2 - q.1.2|)
                 (max |(deck m₀ n₀ p).2.1 - q.2.1| |(deck m₀ n₀ p).2.2 - q.2.2|)
    have hd : 0 < d := by
      by_contra hle
      push Not at hle
      apply hne
      have h1 : (deck m₀ n₀ p).1.1 = q.1.1 := sub_eq_zero.mp (abs_nonpos_iff.mp (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hle))
      have h2 : (deck m₀ n₀ p).1.2 = q.1.2 := sub_eq_zero.mp (abs_nonpos_iff.mp (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hle))
      have h3 : (deck m₀ n₀ p).2.1 = q.2.1 := sub_eq_zero.mp (abs_nonpos_iff.mp (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hle))
      have h4 : (deck m₀ n₀ p).2.2 = q.2.2 := sub_eq_zero.mp (abs_nonpos_iff.mp (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hle))
      exact Prod.ext (Prod.ext h1 h2) (Prod.ext h3 h4)
    refine ⟨min (1 / 4) (d / 2), lt_min (by norm_num) (by linarith), ?_⟩
    intro m n r hr hmem
    have hε1 : min (1 / 4) (d / 2) ≤ 1 / 4 := min_le_left _ _
    have hε2 : min (1 / 4) (d / 2) ≤ d / 2 := min_le_right _ _
    obtain ⟨hr1, hr2, hr3, hr4⟩ := hr
    obtain ⟨hm1, hm2, hm3, hm4⟩ := hmem
    have hpar : |(parity n : ℝ) * (r.1.1 - p.1.1)| = |r.1.1 - p.1.1| := by
      rw [abs_mul, parity_abs, one_mul]
    have hpar2 : |(parity n : ℝ) * (r.2.1 - p.2.1)| = |r.2.1 - p.2.1| := by
      rw [abs_mul, parity_abs, one_mul]
    have hp1 : |(parity n * p.1.1 + m) - q.1.1| < 2 * min (1 / 4) (d / 2) := by
      have : (parity n * p.1.1 + m) - q.1.1 =
          ((deck m n r).1.1 - q.1.1) - (parity n : ℝ) * (r.1.1 - p.1.1) := by
        simp [deck]; ring
      rw [this]
      calc |((deck m n r).1.1 - q.1.1) - (parity n : ℝ) * (r.1.1 - p.1.1)|
          ≤ |(deck m n r).1.1 - q.1.1| + |(parity n : ℝ) * (r.1.1 - p.1.1)| := abs_sub _ _
        _ = |(deck m n r).1.1 - q.1.1| + |r.1.1 - p.1.1| := by rw [hpar]
        _ < min (1 / 4) (d / 2) + min (1 / 4) (d / 2) := add_lt_add hm1 hr1
        _ = 2 * min (1 / 4) (d / 2) := by ring
    have hp2 : |(p.1.2 + n) - q.1.2| < 2 * min (1 / 4) (d / 2) := by
      have : (p.1.2 + n) - q.1.2 = ((deck m n r).1.2 - q.1.2) - (r.1.2 - p.1.2) := by
        simp [deck]; ring
      rw [this]
      calc |((deck m n r).1.2 - q.1.2) - (r.1.2 - p.1.2)|
          ≤ |(deck m n r).1.2 - q.1.2| + |r.1.2 - p.1.2| := abs_sub _ _
        _ < min (1 / 4) (d / 2) + min (1 / 4) (d / 2) := add_lt_add hm2 hr2
        _ = 2 * min (1 / 4) (d / 2) := by ring
    have hp3 : |(parity n * p.2.1) - q.2.1| < 2 * min (1 / 4) (d / 2) := by
      have : (parity n * p.2.1) - q.2.1 =
          ((deck m n r).2.1 - q.2.1) - (parity n : ℝ) * (r.2.1 - p.2.1) := by
        simp [deck]; ring
      rw [this]
      calc |((deck m n r).2.1 - q.2.1) - (parity n : ℝ) * (r.2.1 - p.2.1)|
          ≤ |(deck m n r).2.1 - q.2.1| + |(parity n : ℝ) * (r.2.1 - p.2.1)| := abs_sub _ _
        _ = |(deck m n r).2.1 - q.2.1| + |r.2.1 - p.2.1| := by rw [hpar2]
        _ < min (1 / 4) (d / 2) + min (1 / 4) (d / 2) := add_lt_add hm3 hr3
        _ = 2 * min (1 / 4) (d / 2) := by ring
    have hp4 : |p.2.2 - q.2.2| < 2 * min (1 / 4) (d / 2) := by
      have : p.2.2 - q.2.2 = ((deck m n r).2.2 - q.2.2) - (r.2.2 - p.2.2) := by
        simp [deck]
      rw [this]
      calc |((deck m n r).2.2 - q.2.2) - (r.2.2 - p.2.2)|
          ≤ |(deck m n r).2.2 - q.2.2| + |r.2.2 - p.2.2| := abs_sub _ _
        _ < min (1 / 4) (d / 2) + min (1 / 4) (d / 2) := add_lt_add hm4 hr4
        _ = 2 * min (1 / 4) (d / 2) := by ring
    have ⟨hm_eq, hn_eq⟩ := exists_unique_near p q m n m₀ n₀
      (lt_of_lt_of_le hp1 (by linarith)) (lt_of_lt_of_le hp2 (by linarith)) hm₀ hn₀
    subst hm_eq hn_eq
    have hd_lt : d < 2 * min (1 / 4) (d / 2) := by
      apply max_lt
      · exact max_lt hp1 hp2
      · exact max_lt hp3 hp4
    linarith
  · push Not at h
    refine ⟨1 / 4, by norm_num, ?_⟩
    intro m n r hr hmem
    obtain ⟨hr1, hr2, _, _⟩ := hr
    obtain ⟨hm1, hm2, _, _⟩ := hmem
    have hpar : |(parity n : ℝ) * (r.1.1 - p.1.1)| = |r.1.1 - p.1.1| := by
      rw [abs_mul, parity_abs, one_mul]
    have hp1 : |(parity n * p.1.1 + m) - q.1.1| < 1 / 2 := by
      have : (parity n * p.1.1 + m) - q.1.1 =
          ((deck m n r).1.1 - q.1.1) - (parity n : ℝ) * (r.1.1 - p.1.1) := by
        simp [deck]; ring
      rw [this]
      calc |((deck m n r).1.1 - q.1.1) - (parity n : ℝ) * (r.1.1 - p.1.1)|
          ≤ |(deck m n r).1.1 - q.1.1| + |(parity n : ℝ) * (r.1.1 - p.1.1)| := abs_sub _ _
        _ = |(deck m n r).1.1 - q.1.1| + |r.1.1 - p.1.1| := by rw [hpar]
        _ < 1 / 4 + 1 / 4 := add_lt_add hm1 hr1
        _ = 1 / 2 := by norm_num
    have hp2 : |(p.1.2 + n) - q.1.2| < 1 / 2 := by
      have : (p.1.2 + n) - q.1.2 = ((deck m n r).1.2 - q.1.2) - (r.1.2 - p.1.2) := by
        simp [deck]; ring
      rw [this]
      calc |((deck m n r).1.2 - q.1.2) - (r.1.2 - p.1.2)|
          ≤ |(deck m n r).1.2 - q.1.2| + |r.1.2 - p.1.2| := abs_sub _ _
        _ < 1 / 4 + 1 / 4 := add_lt_add hm2 hr2
        _ = 1 / 2 := by norm_num
    linarith [h m n hp1]

private lemma t2_klein : T2Space TwistedOverKlein := by
  refine ⟨fun a b hab => ?_⟩
  obtain ⟨p, rfl⟩ := Quotient.exists_rep a
  obtain ⟨q, rfl⟩ := Quotient.exists_rep b
  have hneq : ¬kleinRel.r p q := fun h => hab (Quotient.sound h)
  obtain ⟨ε, hε, hdisj⟩ := deck_bfBox_disjoint_aux p q hneq
  refine ⟨(Quotient.mk kleinRel) '' bfBox p ε, (Quotient.mk kleinRel) '' bfBox q ε,
    isOpenMap_mk _ (isOpen_bfBox p ε), isOpenMap_mk _ (isOpen_bfBox q ε),
    ⟨p, mem_bfBox_self p hε, rfl⟩, ⟨q, mem_bfBox_self q hε, rfl⟩, ?_⟩
  rw [Set.disjoint_iff]
  rintro x ⟨⟨r, hr, rfl⟩, ⟨s, hs, hsr⟩⟩
  obtain ⟨m, n, heq⟩ := Quotient.exact hsr.symm
  exact hdisj m n r hr (heq ▸ hs)

private def c2ToBF : C2 ≃ₜ BaseFiber where
  toFun z := ((z.1.re, z.2.re), (z.1.im, z.2.im))
  invFun p := (⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩)
  left_inv z := by ext <;> rfl
  right_inv p := by rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by
    have hmk : Continuous (fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ)) := by
      have heq : (fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ)) =
          fun p => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by
        funext ⟨a, b⟩
        exact Complex.ext (by simp) (by simp)
      rw [heq]
      exact (Complex.continuous_ofReal.comp continuous_fst).add
        ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
    exact (hmk.comp ((continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd))).prodMk
      (hmk.comp ((continuous_snd.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd)))

private noncomputable def pi : C2 → TwistedOverKlein :=
  Quotient.mk kleinRel ∘ c2ToBF

private lemma continuous_pi : Continuous pi :=
  isQuotientMap_quotient_mk'.continuous.comp c2ToBF.continuous

private lemma isOpenMap_pi : IsOpenMap pi :=
  isOpenMap_mk.comp c2ToBF.isOpenMap

private def deckC (m n : ℤ) (z : C2) : C2 :=
  ((parity n : ℂ) * z.1 + (m : ℂ), z.2 + (n : ℂ))

private lemma c2ToBF_deckC (m n : ℤ) (z : C2) :
    c2ToBF (deckC m n z) = deck m n (c2ToBF z) := by
  change ((((parity n : ℂ) * z.1 + (m : ℂ)).re, (z.2 + (n : ℂ)).re),
          (((parity n : ℂ) * z.1 + (m : ℂ)).im, (z.2 + (n : ℂ)).im)) =
      (((parity n : ℝ) * z.1.re + (m : ℝ), z.2.re + (n : ℝ)),
       ((parity n : ℝ) * z.1.im, z.2.im))
  simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]

private lemma pi_eq_iff (z w : C2) : pi z = pi w ↔ ∃ m n : ℤ, w = deckC m n z := by
  simp only [pi, Function.comp_apply, Quotient.eq]
  constructor
  · rintro ⟨m, n, h⟩
    refine ⟨m, n, c2ToBF.injective ?_⟩
    rw [c2ToBF_deckC, h]
  · rintro ⟨m, n, rfl⟩
    exact ⟨m, n, c2ToBF_deckC m n z⟩

private def chartDom (c : C2) : Set C2 :=
  {z : C2 | |z.1.re - c.1.re| < 1 / 4 ∧ |z.2.re - c.2.re| < 1 / 4}

private lemma isOpen_chartDom (c : C2) : IsOpen (chartDom c) :=
  (isOpen_lt (((Complex.continuous_re.comp continuous_fst).sub continuous_const).abs) continuous_const).inter
    (isOpen_lt (((Complex.continuous_re.comp continuous_snd).sub continuous_const).abs) continuous_const)

private lemma mem_chartDom_self (c : C2) : c ∈ chartDom c := by
  simp [chartDom]

private lemma deck_chartDom_unique (c₁ c₂ : C2) (z z' : C2) (m n m' n' : ℤ)
    (hz : z ∈ chartDom c₁) (hz' : z' ∈ chartDom c₁)
    (h1 : deckC m n z ∈ chartDom c₂) (h2 : deckC m' n' z' ∈ chartDom c₂) :
    m = m' ∧ n = n' := by
  have hn : n = n' := by
    apply int_eq_of_abs_sub_lt_one
    have hre1 : (deckC m n z).2.re = z.2.re + n := by simp [deckC]
    have hre2 : (deckC m' n' z').2.re = z'.2.re + n' := by simp [deckC]
    have : (n : ℝ) - n' =
        ((deckC m n z).2.re - c₂.2.re) - ((deckC m' n' z').2.re - c₂.2.re) -
        ((z.2.re - c₁.2.re) - (z'.2.re - c₁.2.re)) := by
      rw [hre1, hre2]; ring
    rw [this]
    have a1 := h1.2
    have a2 := h2.2
    have a3 := hz.2
    have a4 := hz'.2
    have s1 := abs_sub ((deckC m n z).2.re - c₂.2.re) ((deckC m' n' z').2.re - c₂.2.re)
    have s2 := abs_sub (z.2.re - c₁.2.re) (z'.2.re - c₁.2.re)
    have s3 := abs_sub (((deckC m n z).2.re - c₂.2.re) - ((deckC m' n' z').2.re - c₂.2.re))
                       ((z.2.re - c₁.2.re) - (z'.2.re - c₁.2.re))
    linarith
  subst hn
  refine ⟨?_, rfl⟩
  apply int_eq_of_abs_sub_lt_one
  have hre1 : (deckC m n z).1.re = (parity n : ℝ) * z.1.re + m := by simp [deckC]
  have hre2 : (deckC m' n z').1.re = (parity n : ℝ) * z'.1.re + m' := by simp [deckC]
  have : (m : ℝ) - m' =
      ((deckC m n z).1.re - c₂.1.re) - ((deckC m' n z').1.re - c₂.1.re) -
      (parity n : ℝ) * ((z.1.re - c₁.1.re) - (z'.1.re - c₁.1.re)) := by
    rw [hre1, hre2]; ring
  rw [this]
  have hpar : |(parity n : ℝ) * ((z.1.re - c₁.1.re) - (z'.1.re - c₁.1.re))| =
      |(z.1.re - c₁.1.re) - (z'.1.re - c₁.1.re)| := by
    rw [abs_mul, parity_abs, one_mul]
  have a1 := h1.1
  have a2 := h2.1
  have a3 := hz.1
  have a4 := hz'.1
  have s1 := abs_sub ((deckC m n z).1.re - c₂.1.re) ((deckC m' n z').1.re - c₂.1.re)
  have s2 := abs_sub (z.1.re - c₁.1.re) (z'.1.re - c₁.1.re)
  have s3 := abs_sub (((deckC m n z).1.re - c₂.1.re) - ((deckC m' n z').1.re - c₂.1.re))
                     ((parity n : ℝ) * ((z.1.re - c₁.1.re) - (z'.1.re - c₁.1.re)))
  linarith

private lemma injOn_pi_chartDom (c : C2) : InjOn pi (chartDom c) := by
  intro z hz w hw hpi
  obtain ⟨m, n, rfl⟩ := (pi_eq_iff z w).mp hpi
  have hz0 : deckC 0 0 z ∈ chartDom c := by
    simpa [deckC, parity] using hz
  obtain ⟨hm, hn⟩ := deck_chartDom_unique c c z z m n 0 0 hz hz hw hz0
  subst hm hn
  simp [deckC, parity]

private noncomputable def chartOf (c : C2) : OpenPartialHomeomorph TwistedOverKlein C2 where
  toPartialEquiv := (injOn_pi_chartDom c).toPartialEquiv pi (chartDom c) |>.symm
  open_source := isOpenMap_pi _ (isOpen_chartDom c)
  open_target := isOpen_chartDom c
  continuousOn_toFun := by
    change ContinuousOn (((injOn_pi_chartDom c).toPartialEquiv pi (chartDom c)).symm) (pi '' chartDom c)
    rw [continuousOn_open_iff (isOpenMap_pi _ (isOpen_chartDom c))]
    intro U hU
    have heq : (injOn_pi_chartDom c).toPartialEquiv pi (chartDom c) |>.symm |> fun e =>
        pi '' chartDom c ∩ e ⁻¹' U = pi '' (U ∩ chartDom c) := by
      ext q
      simp only [mem_inter_iff, mem_preimage, mem_image]
      constructor
      · rintro ⟨hq, hmem⟩
        refine ⟨((injOn_pi_chartDom c).toPartialEquiv pi (chartDom c)).symm q,
          ⟨hmem, ((injOn_pi_chartDom c).toPartialEquiv pi (chartDom c)).map_target hq⟩, ?_⟩
        exact ((injOn_pi_chartDom c).toPartialEquiv pi (chartDom c)).right_inv hq
      · rintro ⟨z, ⟨hzU, hzD⟩, rfl⟩
        have hsrc : pi z ∈ pi '' chartDom c := ⟨z, hzD, rfl⟩
        refine ⟨hsrc, ?_⟩
        change ((injOn_pi_chartDom c).toPartialEquiv pi (chartDom c)).symm (pi z) ∈ U
        have hli : ((injOn_pi_chartDom c).toPartialEquiv pi (chartDom c)).symm (pi z) = z :=
          ((injOn_pi_chartDom c).toPartialEquiv pi (chartDom c)).left_inv hzD
        rw [hli]
        exact hzU
    change IsOpen ((pi '' chartDom c) ∩ (((injOn_pi_chartDom c).toPartialEquiv pi (chartDom c)).symm ⁻¹' U))
    rw [heq]
    exact isOpenMap_pi _ (hU.inter (isOpen_chartDom c))
  continuousOn_invFun := continuous_pi.continuousOn

private lemma chartOf_apply_pi {c z : C2} (hz : z ∈ chartDom c) : chartOf c (pi z) = z :=
  ((injOn_pi_chartDom c).toPartialEquiv pi (chartDom c)).left_inv hz

private lemma chartOf_symm_eq (c : C2) : (chartOf c).symm = pi := rfl

private lemma chartOf_target (c : C2) : (chartOf c).target = chartDom c := rfl

private lemma chartOf_source (c : C2) : (chartOf c).source = pi '' chartDom c := rfl

private lemma trans_eq_deckC (c₁ c₂ : C2) {x₀ : C2}
    (hx₀ : x₀ ∈ transDom (chartOf c₁) (chartOf c₂)) :
    ∃ m n : ℤ, ∀ x ∈ transDom (chartOf c₁) (chartOf c₂),
      (chartOf c₂ ∘ (chartOf c₁).symm) x = deckC m n x := by
  obtain ⟨hx₀D, hx₀S⟩ := hx₀
  obtain ⟨y₀, hy₀D, hy₀pi⟩ := hx₀S
  obtain ⟨m, n, hy₀eq⟩ := (pi_eq_iff x₀ y₀).mp hy₀pi.symm
  refine ⟨m, n, ?_⟩
  intro x ⟨hxD, hxS⟩
  obtain ⟨y, hyD, hypi⟩ := hxS
  obtain ⟨m', n', hyeq⟩ := (pi_eq_iff x y).mp hypi.symm
  obtain ⟨hm, hn⟩ := deck_chartDom_unique c₁ c₂ x₀ x m n m' n' hx₀D hxD (hy₀eq ▸ hy₀D) (hyeq ▸ hyD)
  subst hm hn
  change chartOf c₂ ((chartOf c₁).symm x) = deckC m n x
  rw [← hypi, chartOf_apply_pi hyD, hyeq]

private noncomputable def deckLin (n : ℤ) : C2 →L[ℝ] C2 :=
  ((parity n : ℝ) • ContinuousLinearMap.id ℝ ℂ).prodMap (ContinuousLinearMap.id ℝ ℂ)

private lemma deckLin_apply (n : ℤ) (z : C2) : deckLin n z = ((parity n : ℝ) • z.1, z.2) := rfl

private lemma deckC_eq_lin_add (m n : ℤ) (z : C2) :
    deckC m n z = deckLin n z + ((m : ℂ), (n : ℂ)) := by
  rw [deckLin_apply]
  simp [deckC, Complex.real_smul]

private lemma hasFDerivAt_deckC (m n : ℤ) (x : C2) :
    HasFDerivAt (deckC m n) (deckLin n) x := by
  have heq : deckC m n = fun z => deckLin n z + ((m : ℂ), (n : ℂ)) :=
    funext (deckC_eq_lin_add m n)
  rw [heq]
  exact (deckLin n).hasFDerivAt.add_const _

private lemma differentiable_deckC (m n : ℤ) : Differentiable ℂ (deckC m n) := by
  unfold deckC
  exact (((differentiable_const _).mul differentiable_fst).add_const _).prodMk
    (differentiable_snd.add_const _)

private def stdForm : RealBiform where
  toFun u :=
    { toFun := fun v => u.1.re * v.1.im - u.1.im * v.1.re + u.2.re * v.2.im - u.2.im * v.2.re
      map_add' := fun v w => by simp; ring
      map_smul' := fun c v => by simp; ring }
  map_add' u w := by apply LinearMap.ext; intro v; simp [LinearMap.add_apply]; ring
  map_smul' c u := by apply LinearMap.ext; intro v; simp [LinearMap.smul_apply]; ring

private lemma stdForm_apply (u v : C2) :
    stdForm u v = u.1.re * v.1.im - u.1.im * v.1.re + u.2.re * v.2.im - u.2.im * v.2.re := rfl

private lemma stdForm_deckLin (n : ℤ) (u v : C2) :
    stdForm (deckLin n u) (deckLin n v) = stdForm u v := by
  have hp := parity_mul_self n
  rw [deckLin_apply, deckLin_apply, stdForm_apply, stdForm_apply]
  simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  linear_combination (u.1.re * v.1.im - u.1.im * v.1.re) * hp

private noncomputable def rep (p : TwistedOverKlein) : C2 :=
  c2ToBF.symm (Quotient.out p)

private lemma pi_rep (p : TwistedOverKlein) : pi (rep p) = p := by
  simp [pi, rep]

private noncomputable def kleinKahler : KahlerData TwistedOverKlein where
  chartAt p := chartOf (rep p)
  mem_chartAt p := ⟨rep p, mem_chartDom_self (rep p), pi_rep p⟩
  trans_holo p q := by
    by_cases h : (transDom (chartOf (rep p)) (chartOf (rep q))).Nonempty
    · obtain ⟨x₀, hx₀⟩ := h
      obtain ⟨m, n, heq⟩ := trans_eq_deckC (rep p) (rep q) hx₀
      exact (differentiable_deckC m n).differentiableOn.congr heq
    · rw [not_nonempty_iff_eq_empty.mp h]
      exact differentiableOn_empty
  kform _ _ := stdForm
  kform_smooth _ := by
    have hre1 : ContDiff ℝ ∞ (fun z : C2 × C2 × C2 => z.2.1.1.re) :=
      Complex.reCLM.contDiff.comp (contDiff_fst.comp (contDiff_fst.comp contDiff_snd))
    have him1 : ContDiff ℝ ∞ (fun z : C2 × C2 × C2 => z.2.1.1.im) :=
      Complex.imCLM.contDiff.comp (contDiff_fst.comp (contDiff_fst.comp contDiff_snd))
    have hre2 : ContDiff ℝ ∞ (fun z : C2 × C2 × C2 => z.2.1.2.re) :=
      Complex.reCLM.contDiff.comp (contDiff_snd.comp (contDiff_fst.comp contDiff_snd))
    have him2 : ContDiff ℝ ∞ (fun z : C2 × C2 × C2 => z.2.1.2.im) :=
      Complex.imCLM.contDiff.comp (contDiff_snd.comp (contDiff_fst.comp contDiff_snd))
    have hvre1 : ContDiff ℝ ∞ (fun z : C2 × C2 × C2 => z.2.2.1.re) :=
      Complex.reCLM.contDiff.comp (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))
    have hvim1 : ContDiff ℝ ∞ (fun z : C2 × C2 × C2 => z.2.2.1.im) :=
      Complex.imCLM.contDiff.comp (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))
    have hvre2 : ContDiff ℝ ∞ (fun z : C2 × C2 × C2 => z.2.2.2.re) :=
      Complex.reCLM.contDiff.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
    have hvim2 : ContDiff ℝ ∞ (fun z : C2 × C2 × C2 => z.2.2.2.im) :=
      Complex.imCLM.contDiff.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
    exact ((((hre1.mul hvim1).sub (him1.mul hvre1)).add (hre2.mul hvim2)).sub
      (him2.mul hvre2)).contDiffOn
  kform_skew _ _ _ u v := by simp only [stdForm_apply]; ring
  kform_J _ _ _ u v := by simp only [stdForm_apply, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, Complex.I_mul_re, Complex.I_mul_im]; ring
  kform_pos _ _ _ u hu := by
    simp only [stdForm_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Complex.I_mul_re, Complex.I_mul_im]
    have : u.1.re * u.1.re - u.1.im * -u.1.im + u.2.re * u.2.re - u.2.im * -u.2.im =
        u.1.re ^ 2 + u.1.im ^ 2 + u.2.re ^ 2 + u.2.im ^ 2 := by ring
    rw [this]
    have hne : u.1.re ≠ 0 ∨ u.1.im ≠ 0 ∨ u.2.re ≠ 0 ∨ u.2.im ≠ 0 := by
      by_contra h
      push Not at h
      apply hu
      exact Prod.ext (Complex.ext h.1 h.2.1) (Complex.ext h.2.2.1 h.2.2.2)
    rcases hne with h | h | h | h <;> positivity
  kform_closed _ x _ u v w := by
    simp only [fderiv_const_apply, zero_apply, sub_zero, add_zero]
  kform_pullback p q x hx u v := by
    obtain ⟨m, n, heq⟩ := trans_eq_deckC (rep p) (rep q) hx
    have hopen : IsOpen (transDom (chartOf (rep p)) (chartOf (rep q))) :=
      (chartOf (rep p)).continuousOn_invFun.isOpen_inter_preimage
        (chartOf (rep p)).open_target (chartOf (rep q)).open_source
    have hev : (chartOf (rep q) ∘ (chartOf (rep p)).symm) =ᶠ[nhds x] deckC m n :=
      Filter.eventually_of_mem (hopen.mem_nhds hx) heq
    have hfderiv : fderiv ℝ (chartOf (rep q) ∘ (chartOf (rep p)).symm) x = deckLin n := by
      rw [hev.fderiv_eq, (hasFDerivAt_deckC m n x).fderiv]
    rw [hfderiv]
    exact stdForm_deckLin n u v

end OMA.P_mo_397661

theorem OMA.solution : type_of% @OMA.S_mo_397661.main := by
  exact ⟨TwistedOverKlein, inferInstance,
    ⟨OMA.P_mo_397661.t2_klein, OMA.P_mo_397661.secondCountable_klein,
      OMA.P_mo_397661.connected_klein, ⟨OMA.P_mo_397661.kleinKahler⟩⟩,
    Or.inr ⟨Homeomorph.refl _⟩⟩
