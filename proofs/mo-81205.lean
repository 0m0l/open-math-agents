import OMAStatements.S_mo_81205

namespace Mo81205Proof

open OMA.S_mo_81205 Polynomial


section ComplexSubfield

lemma imaginaryUnit_sq (H : Type*) [Field H] :
    (imaginaryUnit H : AlgebraicClosure H) ^ 2 = -1 :=
  Classical.choose_spec
    (IsAlgClosed.exists_pow_nat_eq (-1 : AlgebraicClosure H) (Nat.zero_lt_succ 1))

lemma imaginaryUnit_mul_self (H : Type*) [Field H] :
    (imaginaryUnit H : AlgebraicClosure H) * imaginaryUnit H = -1 := by
  simpa [sq] using imaginaryUnit_sq H

lemma sum_sq_ne_zero {H : Type*} [Field H] [LinearOrder H] [IsStrictOrderedRing H]
    {a b : H} (h : a ≠ 0 ∨ b ≠ 0) : a ^ 2 + b ^ 2 ≠ 0 := by
  have ha : 0 ≤ a ^ 2 := sq_nonneg a
  have hb : 0 ≤ b ^ 2 := sq_nonneg b
  rcases h with ha0 | hb0
  · exact ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha0) hb)
  · exact ne_of_gt (add_pos_of_nonneg_of_pos ha (sq_pos_of_ne_zero hb0))

lemma pair_eq_iff {H : Type*} [Field H] [LinearOrder H] [IsStrictOrderedRing H]
    {a₁ b₁ a₂ b₂ : H} :
    algebraMap H (AlgebraicClosure H) a₁ +
        algebraMap H (AlgebraicClosure H) b₁ * imaginaryUnit H =
      algebraMap H (AlgebraicClosure H) a₂ +
        algebraMap H (AlgebraicClosure H) b₂ * imaginaryUnit H ↔ a₁ = a₂ ∧ b₁ = b₂ := by
  constructor
  · intro h
    by_cases hb : b₁ = b₂
    · subst hb
      have ha : algebraMap H (AlgebraicClosure H) a₁ = algebraMap H (AlgebraicClosure H) a₂ :=
        add_right_cancel h
      exact ⟨(algebraMap H (AlgebraicClosure H)).injective ha, rfl⟩
    · exfalso
      have h1 : algebraMap H (AlgebraicClosure H) (a₁ - a₂) =
          algebraMap H (AlgebraicClosure H) (b₂ - b₁) * imaginaryUnit H := by
        rw [map_sub, map_sub]
        linear_combination h
      have h2 : algebraMap H (AlgebraicClosure H) ((a₁ - a₂) ^ 2) =
          algebraMap H (AlgebraicClosure H) (-((b₂ - b₁) ^ 2)) := by
        rw [map_pow, map_neg, map_pow, h1, mul_pow, imaginaryUnit_sq]
        ring
      have h3 : (a₁ - a₂) ^ 2 = -((b₂ - b₁) ^ 2) :=
        (algebraMap H (AlgebraicClosure H)).injective h2
      have hpos : 0 < (b₂ - b₁) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hb))
      linarith [sq_nonneg (a₁ - a₂)]
  · rintro ⟨rfl, rfl⟩; rfl

def complexSubfield (H : Type*) [Field H] [LinearOrder H] [IsStrictOrderedRing H] :
    Subfield (AlgebraicClosure H) where
  carrier := {w | ∃ a b : H, w = algebraMap H (AlgebraicClosure H) a +
    algebraMap H (AlgebraicClosure H) b * imaginaryUnit H}
  zero_mem' := ⟨0, 0, by simp⟩
  one_mem' := ⟨1, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
    refine ⟨a₁ + a₂, b₁ + b₂, ?_⟩
    simp only [map_add]; ring
  neg_mem' := by
    rintro _ ⟨a, b, rfl⟩
    refine ⟨-a, -b, ?_⟩
    simp only [map_neg]; ring
  mul_mem' := by
    rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
    refine ⟨a₁ * a₂ - b₁ * b₂, a₁ * b₂ + b₁ * a₂, ?_⟩
    have hi : imaginaryUnit H * imaginaryUnit H = -1 := imaginaryUnit_mul_self H
    simp only [map_sub, map_add, map_mul]
    linear_combination (algebraMap H (AlgebraicClosure H) b₁ *
      algebraMap H (AlgebraicClosure H) b₂) * hi
  inv_mem' := by
    rintro w ⟨a, b, rfl⟩
    by_cases h : a = 0 ∧ b = 0
    · rcases h with ⟨rfl, rfl⟩
      exact ⟨0, 0, by simp⟩
    · have hne : a ≠ 0 ∨ b ≠ 0 := by tauto
      have hd : a ^ 2 + b ^ 2 ≠ 0 := sum_sq_ne_zero hne
      refine ⟨a / (a ^ 2 + b ^ 2), -b / (a ^ 2 + b ^ 2), ?_⟩
      have hi : imaginaryUnit H ^ 2 = -1 := imaginaryUnit_sq H
      set dK := algebraMap H (AlgebraicClosure H) (a ^ 2 + b ^ 2)
      have hdd : dK ≠ 0 := (map_ne_zero (algebraMap H (AlgebraicClosure H))).mpr hd
      have hmul : (algebraMap H (AlgebraicClosure H) a +
            algebraMap H (AlgebraicClosure H) b * imaginaryUnit H) *
          (algebraMap H (AlgebraicClosure H) (a / (a ^ 2 + b ^ 2)) +
            algebraMap H (AlgebraicClosure H) (-b / (a ^ 2 + b ^ 2)) * imaginaryUnit H) = 1 := by
        rw [map_div₀, map_div₀, map_neg]
        have hd_eq : dK = algebraMap H (AlgebraicClosure H) a ^ 2 +
            algebraMap H (AlgebraicClosure H) b ^ 2 := by
          simp [dK]
        have h1 : (algebraMap H (AlgebraicClosure H) a +
              algebraMap H (AlgebraicClosure H) b * imaginaryUnit H) *
            (algebraMap H (AlgebraicClosure H) a +
              -(algebraMap H (AlgebraicClosure H) b) * imaginaryUnit H) = dK := by
          rw [hd_eq]
          linear_combination -(algebraMap H (AlgebraicClosure H) b ^ 2) * hi
        calc (algebraMap H (AlgebraicClosure H) a +
                algebraMap H (AlgebraicClosure H) b * imaginaryUnit H) *
              (algebraMap H (AlgebraicClosure H) a / dK +
                -(algebraMap H (AlgebraicClosure H) b) / dK * imaginaryUnit H)
            = ((algebraMap H (AlgebraicClosure H) a +
                algebraMap H (AlgebraicClosure H) b * imaginaryUnit H) *
              (algebraMap H (AlgebraicClosure H) a +
                -(algebraMap H (AlgebraicClosure H) b) * imaginaryUnit H)) / dK := by ring
          _ = dK / dK := by rw [h1]
          _ = 1 := div_self hdd
      exact (eq_inv_of_mul_eq_one_right hmul).symm

lemma mem_complexSubfield_of_algebraMap {H : Type*} [Field H] [LinearOrder H]
    [IsStrictOrderedRing H] (a : H) :
    algebraMap H (AlgebraicClosure H) a ∈ complexSubfield H :=
  ⟨a, 0, by simp⟩

lemma e_mono {H : Type*} [Field H] [LinearOrder H] [IsStrictOrderedRing H]
    (e : ℝ →+*o H) : Monotone e :=
  OrderHomClass.monotone e

lemma e_strictMono {H : Type*} [Field H] [LinearOrder H] [IsStrictOrderedRing H]
    (e : ℝ →+*o H) : StrictMono e :=
  (e_mono e).strictMono_of_injective (RingHom.injective e.toRingHom)

lemma e_le_iff {H : Type*} [Field H] [LinearOrder H] [IsStrictOrderedRing H]
    (e : ℝ →+*o H) {x y : ℝ} : e x ≤ e y ↔ x ≤ y :=
  (e_strictMono e).le_iff_le

lemma e_pos {H : Type*} [Field H] [LinearOrder H] [IsStrictOrderedRing H]
    (e : ℝ →+*o H) {x : ℝ} (hx : 0 < x) : 0 < e x := by
  simpa using e_strictMono e hx

lemma abs_e {H : Type*} [Field H] [LinearOrder H] [IsStrictOrderedRing H]
    (e : ℝ →+*o H) (x : ℝ) : |e x| = e |x| := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (by simpa using e_mono e h)]
  · rw [abs_of_nonpos h, abs_of_nonpos (by simpa using e_mono e h), map_neg]

noncomputable def stReal {H : Type*} [Field H] [LinearOrder H] [IsStrictOrderedRing H]
    (e : ℝ →+*o H) (a : H) : ℝ :=
  sSup {r : ℝ | e r ≤ a}

lemma stReal_spec {H : Type*} [Field H] [LinearOrder H] [IsStrictOrderedRing H]
    (e : ℝ →+*o H) {a : H} {M : ℝ} (hM : |a| ≤ e M) :
    ∀ ε : ℝ, 0 < ε → |a - e (stReal e a)| < e ε := by
  have hne : {r : ℝ | e r ≤ a}.Nonempty := by
    refine ⟨-M, ?_⟩
    change e (-M) ≤ a
    rw [map_neg]
    exact neg_le_of_abs_le hM
  have hbdd : BddAbove {r : ℝ | e r ≤ a} := by
    refine ⟨M, fun r hr => ?_⟩
    have : e r ≤ e M := hr.trans (le_of_abs_le hM)
    exact (e_le_iff e).mp this
  intro ε hε
  rw [abs_lt]
  constructor
  · have hlt : stReal e a - ε < stReal e a := by linarith
    obtain ⟨r, hr_mem, hr_gt⟩ := exists_lt_of_lt_csSup hne hlt
    have h1 : e (stReal e a - ε) < e r := e_strictMono e hr_gt
    rw [map_sub] at h1
    linarith [show e r ≤ a from hr_mem]
  · have hnot : stReal e a + ε ∉ {r : ℝ | e r ≤ a} := by
      intro hmem
      have hle : stReal e a + ε ≤ stReal e a := le_csSup hbdd hmem
      linarith
    have hlt : a < e (stReal e a + ε) := lt_of_not_ge hnot
    rw [map_add] at hlt
    linarith

lemma stReal_unique {H : Type*} [Field H] [LinearOrder H] [IsStrictOrderedRing H]
    (e : ℝ →+*o H) {a : H} {r₁ r₂ : ℝ}
    (h1 : ∀ ε : ℝ, 0 < ε → |a - e r₁| < e ε)
    (h2 : ∀ ε : ℝ, 0 < ε → |a - e r₂| < e ε) : r₁ = r₂ := by
  by_contra hne
  have hpos : 0 < |r₁ - r₂| / 2 := by
    have : 0 < |r₁ - r₂| := abs_pos.mpr (sub_ne_zero.mpr hne)
    linarith
  have k1 := h1 _ hpos
  have k2 := h2 _ hpos
  have htri : |e r₁ - e r₂| < e (|r₁ - r₂| / 2) + e (|r₁ - r₂| / 2) := by
    have : e r₁ - e r₂ = (a - e r₂) - (a - e r₁) := by ring
    rw [this]
    calc |(a - e r₂) - (a - e r₁)| ≤ |a - e r₂| + |a - e r₁| := abs_sub _ _
      _ < e (|r₁ - r₂| / 2) + e (|r₁ - r₂| / 2) := add_lt_add k2 k1
  have hsum : e (|r₁ - r₂| / 2) + e (|r₁ - r₂| / 2) = e |r₁ - r₂| := by
    rw [← map_add]; congr 1; ring
  rw [hsum, ← map_sub, abs_e] at htri
  exact lt_irrefl _ htri

lemma stReal_eq_of_spec {H : Type*} [Field H] [LinearOrder H] [IsStrictOrderedRing H]
    (e : ℝ →+*o H) {a : H} {M : ℝ} (hM : |a| ≤ e M) {r : ℝ}
    (hr : ∀ ε : ℝ, 0 < ε → |a - e r| < e ε) : stReal e a = r :=
  stReal_unique e (stReal_spec e hM) hr

end ComplexSubfield

section RealClosedClosure

variable {H : Type*} [Field H] [LinearOrder H] [IsStrictOrderedRing H] [IsRealClosed H]


lemma exists_sq_eq_in_complexSubfield {w : (AlgebraicClosure H)} (hw : w ∈ complexSubfield H) :
    ∃ z ∈ complexSubfield H, z ^ 2 = w := by
  rcases hw with ⟨a, b, rfl⟩
  have hsum : 0 ≤ a ^ 2 + b ^ 2 := add_nonneg (sq_nonneg a) (sq_nonneg b)
  obtain ⟨r0, hr0⟩ := IsRealClosed.exists_eq_pow_of_nonneg hsum (n := 2) (by norm_num)
  set r := |r0|
  have hr_nonneg : 0 ≤ r := abs_nonneg r0
  have hr_sq : r ^ 2 = a ^ 2 + b ^ 2 := by
    simp only [r, sq_abs, ← hr0]
  have ha_le_r : |a| ≤ r := by
    have h1 : |a| ^ 2 ≤ r ^ 2 := by
      rw [sq_abs, hr_sq]
      linarith [sq_nonneg b]
    nlinarith [abs_nonneg a]
  have h1 : 0 ≤ (r + a) / 2 := by
    have := neg_abs_le a
    linarith
  have h2 : 0 ≤ (r - a) / 2 := by
    have := le_abs_self a
    linarith
  obtain ⟨u0, hu0⟩ := IsRealClosed.exists_eq_pow_of_nonneg h1 (n := 2) (by norm_num)
  obtain ⟨v0, hv0⟩ := IsRealClosed.exists_eq_pow_of_nonneg h2 (n := 2) (by norm_num)
  set u := |u0|
  set v := |v0|
  have hu_sq : u ^ 2 = (r + a) / 2 := by simp [u, sq_abs, ← hu0]
  have hv_sq : v ^ 2 = (r - a) / 2 := by simp [v, sq_abs, ← hv0]
  have huv_sq : (2 * u * v) ^ 2 = b ^ 2 := by
    have : (2 * u * v) ^ 2 = 4 * u ^ 2 * v ^ 2 := by ring
    rw [this, hu_sq, hv_sq]
    nlinarith [hr_sq]
  have h2uv_nonneg : 0 ≤ 2 * u * v := by positivity
  have h2uv : 2 * u * v = |b| := by
    have h3 : (2 * u * v) ^ 2 = |b| ^ 2 := by rw [huv_sq, sq_abs]
    nlinarith [abs_nonneg b]
  set v' := if 0 ≤ b then v else -v
  have hv'_sq : v' ^ 2 = v ^ 2 := by
    dsimp only [v']
    split_ifs <;> simp
  have h2uv' : 2 * u * v' = b := by
    dsimp only [v']
    split_ifs with hb
    · rw [h2uv, abs_of_nonneg hb]
    · have hb' : b < 0 := lt_of_not_ge hb
      linarith [abs_of_neg hb']
  refine ⟨algebraMap H (AlgebraicClosure H) u + algebraMap H (AlgebraicClosure H) v' * (imaginaryUnit H), ⟨u, v', rfl⟩, ?_⟩
  have hi : ((imaginaryUnit H) : (AlgebraicClosure H)) ^ 2 = -1 := imaginaryUnit_sq H
  have hre : u ^ 2 - v' ^ 2 = a := by linarith [hu_sq, hv_sq, hv'_sq]
  have him : 2 * u * v' = b := h2uv'
  calc (algebraMap H (AlgebraicClosure H) u + algebraMap H (AlgebraicClosure H) v' * (imaginaryUnit H)) ^ 2
      = algebraMap H (AlgebraicClosure H) (u ^ 2 - v' ^ 2) + algebraMap H (AlgebraicClosure H) (2 * u * v') * (imaginaryUnit H) := by
        simp only [map_sub, map_pow, map_mul, map_ofNat]
        linear_combination (algebraMap H (AlgebraicClosure H) v' ^ 2) * hi
    _ = algebraMap H (AlgebraicClosure H) a + algebraMap H (AlgebraicClosure H) b * (imaginaryUnit H) := by rw [hre, him]

lemma mem_complexSubfield_of_quadratic {p q α : (AlgebraicClosure H)}
    (hp : p ∈ complexSubfield H) (hq : q ∈ complexSubfield H)
    (hα : α ^ 2 + p * α + q = 0) : α ∈ complexSubfield H := by
  have hdisc : (p / 2) ^ 2 - q ∈ complexSubfield H :=
    sub_mem (pow_mem (div_mem hp (ofNat_mem (complexSubfield H) 2)) 2) hq
  obtain ⟨δ, hδ, hδsq⟩ := exists_sq_eq_in_complexSubfield hdisc
  have hfac : (α + p / 2 - δ) * (α + p / 2 + δ) = 0 := by
    linear_combination hα - hδsq
  rcases mul_eq_zero.mp hfac with h1 | h2
  · have : α = δ - p / 2 := by linear_combination h1
    rw [this]; exact sub_mem hδ (div_mem hp (ofNat_mem (complexSubfield H) 2))
  · have : α = -δ - p / 2 := by linear_combination h2
    rw [this]; exact sub_mem (neg_mem hδ) (div_mem hp (ofNat_mem (complexSubfield H) 2))

lemma nat_choose_two_not_dvd {k d : ℕ} (h1 : 2 ^ (k + 1) ∣ d) (h2 : ¬ 2 ^ (k + 2) ∣ d) :
    ¬ 2 ^ (k + 1) ∣ d.choose 2 := by
  rcases h1 with ⟨m, rfl⟩
  have hm_odd : Odd m := by
    rcases Nat.even_or_odd m with ⟨r, rfl⟩ | hodd
    · exfalso; apply h2
      refine ⟨r, ?_⟩
      ring
    · exact hodd
  have hchoose : (2 ^ (k + 1) * m).choose 2 = 2 ^ k * (m * (2 ^ (k + 1) * m - 1)) := by
    rw [Nat.choose_two_right]
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    rw [hpow]
    have : 2 * 2 ^ k * m * (2 * 2 ^ k * m - 1) = 2 * (2 ^ k * (m * (2 * 2 ^ k * m - 1))) := by ring
    rw [this, Nat.mul_div_right _ (by norm_num)]
  rw [hchoose]
  intro hdvd
  have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := by ring
  rw [hpow] at hdvd
  have h2dvd : 2 ∣ m * (2 ^ (k + 1) * m - 1) :=
    (mul_dvd_mul_iff_left (by positivity : 2 ^ k ≠ 0)).mp hdvd
  have hodd2 : Odd (2 ^ (k + 1) * m - 1) := by
    have hm_pos : 0 < m := by rcases hm_odd with ⟨r, rfl⟩; omega
    have heven : Even (2 ^ (k + 1) * m) := by
      refine ⟨2 ^ k * m, ?_⟩; ring
    rcases heven with ⟨t, ht⟩
    have htpos : 1 ≤ t := by
      have : 0 < 2 ^ (k + 1) * m := by positivity
      omega
    refine ⟨t - 1, ?_⟩; omega
  have hprod_odd : Odd (m * (2 ^ (k + 1) * m - 1)) := hm_odd.mul hodd2
  exact Nat.not_even_iff_odd.mpr hprod_odd (even_iff_two_dvd.mpr h2dvd)

lemma exists_root_in_complexSubfield :
    ∀ k : ℕ, ∀ f : H[X], f.Monic → f.natDegree ≠ 0 → ¬ 2 ^ (k + 1) ∣ f.natDegree →
      ∃ α ∈ complexSubfield H, aeval α f = 0 := by
  intro k
  induction k with
  | zero =>
    intro f _ _ hnd
    have hodd : Odd f.natDegree := Nat.odd_iff.mpr (by
      have : ¬ 2 ∣ f.natDegree := by simpa using hnd
      omega)
    obtain ⟨r, hr⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree hodd
    refine ⟨algebraMap H (AlgebraicClosure H) r, mem_complexSubfield_of_algebraMap r, ?_⟩
    simp [Polynomial.aeval_algebraMap_apply, hr.eq_zero]
  | succ k ih =>
    intro f hf hdeg hnd
    by_cases hprev : ¬ 2 ^ (k + 1) ∣ f.natDegree
    · exact ih f hf hdeg hprev
    push Not at hprev
    set d := f.natDegree
    have hfm : (f.map (algebraMap H (AlgebraicClosure H))).Monic := hf.map _
    have hsplits : (f.map (algebraMap H (AlgebraicClosure H))).Splits := IsAlgClosed.splits _
    have hcard : (f.map (algebraMap H (AlgebraicClosure H))).roots.card = d := by
      rw [hsplits.natDegree_eq_card_roots.symm, hf.natDegree_map]
    let rootsList := (f.map (algebraMap H (AlgebraicClosure H))).roots.toList
    have hlen : rootsList.length = d := by
      rw [Multiset.length_toList, hcard]
    let α : Fin d → (AlgebraicClosure H) := fun j => rootsList.get (j.cast hlen.symm)
    have hroots_eq : (f.map (algebraMap H (AlgebraicClosure H))).roots = (Finset.univ : Finset (Fin d)).val.map α := by
      have h1 : (f.map (algebraMap H (AlgebraicClosure H))).roots = (rootsList : Multiset (AlgebraicClosure H)) :=
        (Multiset.coe_toList _).symm
      rw [h1]
      have h2 : List.ofFn α = rootsList := by
        apply List.ext_getElem
        · simp [hlen]
        · intro n hn1 hn2
          simp [α]
      have h3 : (Finset.univ : Finset (Fin d)).val.map α = (List.ofFn α : Multiset (AlgebraicClosure H)) := by
        have huniv : (Finset.univ : Finset (Fin d)).val = (List.finRange d : Multiset (Fin d)) := rfl
        rw [huniv, Multiset.map_coe, List.ofFn_eq_map]
      rw [h3, h2]
    have hf_prod : f.map (algebraMap H (AlgebraicClosure H)) = ∏ j : Fin d, (X - C (α j)) := by
      have hp := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hfm
        (by rw [hcard, hf.natDegree_map])
      rw [← hp, hroots_eq, Multiset.map_map]
      rfl
    have hesymm_mem : ∀ r : ℕ, MvPolynomial.aeval α (MvPolynomial.esymm (Fin d) H r) ∈
        (algebraMap H (AlgebraicClosure H)).range := by
      intro r
      rw [MvPolynomial.aeval_esymm_eq_multiset_esymm, ← hroots_eq]
      by_cases hr : r ≤ d
      · have hcoeff := (f.map (algebraMap H (AlgebraicClosure H))).coeff_eq_esymm_roots_of_splits hsplits
          (k := d - r) (by rw [hf.natDegree_map]; omega)
        rw [hf.natDegree_map, Polynomial.coeff_map, hfm.leadingCoeff, one_mul,
          Nat.sub_sub_self hr] at hcoeff
        refine ⟨(-1) ^ r * f.coeff (d - r), ?_⟩
        rw [map_mul, map_pow, map_neg, map_one, hcoeff]
        have : (-1 : (AlgebraicClosure H)) ^ r * ((-1 : (AlgebraicClosure H)) ^ r * Multiset.esymm (f.map (algebraMap H (AlgebraicClosure H))).roots r) =
            Multiset.esymm (f.map (algebraMap H (AlgebraicClosure H))).roots r := by
          rw [← mul_assoc, ← mul_pow]; simp
        exact this
      · refine ⟨0, ?_⟩
        rw [map_zero, Multiset.esymm]
        symm
        apply Multiset.sum_eq_zero
        intro x hx
        rw [Multiset.mem_map] at hx
        rcases hx with ⟨t, ht, _⟩
        rw [Multiset.mem_powersetCard] at ht
        have := Multiset.card_le_card ht.1
        omega
    let pairs := Finset.powersetCard 2 (Finset.univ : Finset (Fin d))
    have hstep : ∀ c : H, ∃ s ∈ pairs,
        (∑ j ∈ s, α j) + algebraMap H (AlgebraicClosure H) c * (∏ j ∈ s, α j) ∈ complexSubfield H := by
      intro c
      let Pc : (MvPolynomial (Fin d) H)[X] :=
        ∏ s ∈ pairs, (Polynomial.X - Polynomial.C
          ((∑ j ∈ s, MvPolynomial.X j) + MvPolynomial.C c * (∏ j ∈ s, MvPolynomial.X j)))
      have hPc_monic : Pc.Monic :=
        Polynomial.monic_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)
      have hPc_deg : Pc.natDegree = d.choose 2 := by
        rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)]
        have h1 : ∀ s ∈ pairs, (Polynomial.X - Polynomial.C
            ((∑ j ∈ s, MvPolynomial.X j) + MvPolynomial.C c * (∏ j ∈ s, MvPolynomial.X j))).natDegree = 1 :=
          fun _ _ => Polynomial.natDegree_X_sub_C _
        rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
        simp [pairs, Finset.card_powersetCard]
      have hPc_symm : ∀ m : ℕ, (Pc.coeff m).IsSymmetric := by
        intro m σ
        have hmap : Pc.map (MvPolynomial.rename σ).toRingHom = Pc := by
          simp only [Pc, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X,
            Polynomial.map_C]
          refine Finset.prod_bij (fun s _ => s.map σ.toEmbedding) ?_ ?_ ?_ ?_
          · intro s hs
            rw [Finset.mem_powersetCard] at hs ⊢
            exact ⟨Finset.subset_univ _, by rw [Finset.card_map, hs.2]⟩
          · intro s₁ _ s₂ _ h
            ext x
            have := Finset.ext_iff.mp h (σ x)
            simpa using this
          · intro s hs
            refine ⟨s.map σ.symm.toEmbedding, ?_, ?_⟩
            · rw [Finset.mem_powersetCard] at hs ⊢
              exact ⟨Finset.subset_univ _, by rw [Finset.card_map, hs.2]⟩
            · ext x; simp
          · intro s _
            congr 2
            simp only [map_add, map_mul, map_sum, map_prod, AlgHom.toRingHom_eq_coe,
              RingHom.coe_coe, MvPolynomial.rename_X, MvPolynomial.rename_C,
              Finset.sum_map, Finset.prod_map]
            rfl
        have := congr_arg (fun p => p.coeff m) hmap
        simpa [Polynomial.coeff_map] using this
      have hcoeff_mem : ∀ m : ℕ, MvPolynomial.aeval α (Pc.coeff m) ∈ (algebraMap H (AlgebraicClosure H)).range := by
        intro m
        obtain ⟨q, hq⟩ := MvPolynomial.esymmAlgHom_surjective (σ := Fin d) (R := H) (n := d)
          (by simp) ⟨Pc.coeff m, hPc_symm m⟩
        have hq' : Pc.coeff m = MvPolynomial.aeval (fun i : Fin d =>
            MvPolynomial.esymm (Fin d) H (i.1 + 1)) q := by
          have := congr_arg Subtype.val hq
          simpa [MvPolynomial.esymmAlgHom_apply] using this.symm
        rw [hq']
        clear hq hq'
        induction q using MvPolynomial.induction_on with
        | C a =>
          rw [MvPolynomial.aeval_C, AlgHom.commutes]
          exact ⟨a, rfl⟩
        | add p₁ p₂ ih₁ ih₂ =>
          simp only [map_add]
          exact add_mem ih₁ ih₂
        | mul_X p j ihp =>
          simp only [map_mul, MvPolynomial.aeval_X]
          exact mul_mem ihp (hesymm_mem (j.1 + 1))
      choose coeffH hcoeffH using hcoeff_mem
      let gc : H[X] := ∑ m ∈ Finset.range (Pc.natDegree + 1),
        Polynomial.C (coeffH m) * Polynomial.X ^ m
      have hgc_map : gc.map (algebraMap H (AlgebraicClosure H)) = Pc.map (MvPolynomial.aeval α).toRingHom := by
        ext m
        simp only [gc, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
          Polynomial.map_pow, Polynomial.map_X, Polynomial.finsetSum_coeff,
          Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
          Polynomial.coeff_map]
        rw [Finset.sum_ite_eq (Finset.range (Pc.natDegree + 1)) m]
        split_ifs with hm
        · exact hcoeffH m
        · rw [Finset.mem_range] at hm
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
      have hgc_monic : gc.Monic := by
        rw [Polynomial.Monic]
        apply (algebraMap H (AlgebraicClosure H)).injective
        rw [map_one, ← Polynomial.leadingCoeff_map_of_injective (algebraMap H (AlgebraicClosure H)).injective,
          hgc_map]
        exact (hPc_monic.map _).leadingCoeff
      have hgc_deg : gc.natDegree = d.choose 2 := by
        rw [← Polynomial.natDegree_map_eq_of_injective (algebraMap H (AlgebraicClosure H)).injective,
          hgc_map, hPc_monic.natDegree_map, hPc_deg]
      have hdeg_pos : d.choose 2 ≠ 0 := by
        have hd2 : 2 ≤ d := by
          have h2 : 2 ≤ 2 ^ (k + 1) := by
            calc 2 = 2 ^ 1 := by ring
              _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
          rcases hprev with ⟨m, hm⟩
          have : 0 < m := by
            by_contra hm0; simp at hm0; rw [hm0, mul_zero] at hm; exact hdeg hm
          nlinarith
        exact ne_of_gt (Nat.choose_pos hd2)
      obtain ⟨β, hβS, hβroot⟩ := ih gc hgc_monic (by rw [hgc_deg]; exact hdeg_pos)
        (by rw [hgc_deg]; exact nat_choose_two_not_dvd hprev hnd)
      have hβroot' : Polynomial.eval β (Pc.map (MvPolynomial.aeval α).toRingHom) = 0 := by
        rw [← hgc_map, Polynomial.eval_map, ← Polynomial.aeval_def]
        exact hβroot
      simp only [Pc, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
        Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        Finset.prod_eq_zero_iff] at hβroot'
      obtain ⟨s, hs, hsub⟩ := hβroot'
      have heq : β = (∑ j ∈ s, α j) + algebraMap H (AlgebraicClosure H) c * (∏ j ∈ s, α j) := by
        have := sub_eq_zero.mp hsub
        simpa [RingHom.coe_coe, map_add, map_mul, map_sum, map_prod] using this
      exact ⟨s, hs, heq ▸ hβS⟩
    choose fpair hfpair_mem hfpair_val using hstep
    let g : H → pairs := fun c => ⟨fpair c, hfpair_mem c⟩
    obtain ⟨c₁, c₂, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite g
    have hs_eq : fpair c₁ = fpair c₂ := congr_arg Subtype.val heq
    set s := fpair c₁
    have hs_mem : s ∈ pairs := hfpair_mem c₁
    have h1 : (∑ j ∈ s, α j) + algebraMap H (AlgebraicClosure H) c₁ * (∏ j ∈ s, α j) ∈ complexSubfield H :=
      hfpair_val c₁
    have h2 : (∑ j ∈ s, α j) + algebraMap H (AlgebraicClosure H) c₂ * (∏ j ∈ s, α j) ∈ complexSubfield H :=
      hs_eq ▸ hfpair_val c₂
    have hdiff : algebraMap H (AlgebraicClosure H) (c₁ - c₂) * (∏ j ∈ s, α j) ∈ complexSubfield H := by
      have : algebraMap H (AlgebraicClosure H) (c₁ - c₂) * (∏ j ∈ s, α j) =
          ((∑ j ∈ s, α j) + algebraMap H (AlgebraicClosure H) c₁ * (∏ j ∈ s, α j)) -
          ((∑ j ∈ s, α j) + algebraMap H (AlgebraicClosure H) c₂ * (∏ j ∈ s, α j)) := by
        rw [map_sub]; ring
      rw [this]
      exact sub_mem h1 h2
    have hprod_mem : ∏ j ∈ s, α j ∈ complexSubfield H := by
      have hne' : algebraMap H (AlgebraicClosure H) (c₁ - c₂) ≠ 0 :=
        (map_ne_zero (algebraMap H (AlgebraicClosure H))).mpr (sub_ne_zero.mpr hne)
      have : ∏ j ∈ s, α j = (algebraMap H (AlgebraicClosure H) (c₁ - c₂))⁻¹ *
          (algebraMap H (AlgebraicClosure H) (c₁ - c₂) * ∏ j ∈ s, α j) := by
        rw [inv_mul_cancel_left₀ hne']
      rw [this]
      exact mul_mem (inv_mem (mem_complexSubfield_of_algebraMap _)) hdiff
    have hsum_mem : ∑ j ∈ s, α j ∈ complexSubfield H := by
      have : ∑ j ∈ s, α j = ((∑ j ∈ s, α j) + algebraMap H (AlgebraicClosure H) c₁ * ∏ j ∈ s, α j) -
          algebraMap H (AlgebraicClosure H) c₁ * ∏ j ∈ s, α j := by ring
      rw [this]
      exact sub_mem h1 (mul_mem (mem_complexSubfield_of_algebraMap _) hprod_mem)
    rw [Finset.mem_powersetCard] at hs_mem
    obtain ⟨j₁, j₂, hjne, hs2⟩ := Finset.card_eq_two.mp hs_mem.2
    rw [hs2, Finset.sum_pair hjne] at hsum_mem
    rw [hs2, Finset.prod_pair hjne] at hprod_mem
    have hα₁_mem : α j₁ ∈ complexSubfield H := by
      apply mem_complexSubfield_of_quadratic (p := -(α j₁ + α j₂)) (q := α j₁ * α j₂)
        (neg_mem hsum_mem) hprod_mem
      ring
    refine ⟨α j₁, hα₁_mem, ?_⟩
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hf_prod, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j₁) (by simp)

lemma eq_add_mul_imaginaryUnit (w : (AlgebraicClosure H)) :
    ∃ a b : H, w = algebraMap H (AlgebraicClosure H) a + algebraMap H (AlgebraicClosure H) b * (imaginaryUnit H) := by
  have hint : IsIntegral H w := (Algebra.IsAlgebraic.isAlgebraic w).isIntegral
  set f := minpoly H w
  have hf_monic : f.Monic := minpoly.monic hint
  have hf_irred : Irreducible f := minpoly.irreducible hint
  have hf_deg : f.natDegree ≠ 0 := ne_of_gt (minpoly.natDegree_pos hint)
  have hnd : ¬ 2 ^ (f.natDegree + 1) ∣ f.natDegree := by
    intro hdvd
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hf_deg) hdvd
    have hlt : f.natDegree < 2 ^ (f.natDegree + 1) :=
      lt_trans (Nat.lt_two_pow_self) (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _))
    omega
  obtain ⟨β, ⟨a, b, rfl⟩, hβ⟩ := exists_root_in_complexSubfield f.natDegree f hf_monic hf_deg hnd
  let q : H[X] := (X - C a) ^ 2 + C (b ^ 2)
  have hq_map : q.map (algebraMap H (AlgebraicClosure H)) =
      (X - C (algebraMap H (AlgebraicClosure H) a + algebraMap H (AlgebraicClosure H) b * (imaginaryUnit H))) *
      (X - C (algebraMap H (AlgebraicClosure H) a - algebraMap H (AlgebraicClosure H) b * (imaginaryUnit H))) := by
    have hi : ((imaginaryUnit H) : (AlgebraicClosure H)) ^ 2 = -1 := imaginaryUnit_sq H
    simp only [q, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C, map_add, map_sub, map_pow]
    have hC : C (algebraMap H (AlgebraicClosure H) b * (imaginaryUnit H)) ^ 2 = - C (algebraMap H (AlgebraicClosure H) b) ^ 2 := by
      rw [← map_pow, mul_pow, hi, mul_neg_one, map_neg, map_pow]
    linear_combination hC
  have hq_root : aeval (algebraMap H (AlgebraicClosure H) a + algebraMap H (AlgebraicClosure H) b * (imaginaryUnit H)) q = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hq_map]
    simp
  have hfq : f ∣ q := by
    have hmin_eq : minpoly H (algebraMap H (AlgebraicClosure H) a + algebraMap H (AlgebraicClosure H) b * (imaginaryUnit H)) = f :=
      (minpoly.eq_of_irreducible_of_monic hf_irred hβ hf_monic).symm
    rw [← hmin_eq]
    exact minpoly.dvd H _ hq_root
  have hw_q : aeval w q = 0 := by
    rcases hfq with ⟨r, hr⟩
    rw [hr, map_mul, minpoly.aeval, zero_mul]
  rw [Polynomial.aeval_def, ← Polynomial.eval_map, hq_map] at hw_q
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    mul_eq_zero, sub_eq_zero] at hw_q
  rcases hw_q with rfl | rfl
  · exact ⟨a, b, rfl⟩
  · exact ⟨a, -b, by simp only [map_neg]; ring⟩


noncomputable def reK (w : (AlgebraicClosure H)) : H :=
  (eq_add_mul_imaginaryUnit w).choose

noncomputable def imK (w : (AlgebraicClosure H)) : H :=
  (eq_add_mul_imaginaryUnit w).choose_spec.choose

lemma eq_reK_add_imK (w : (AlgebraicClosure H)) :
    w = algebraMap H (AlgebraicClosure H) (reK w) + algebraMap H (AlgebraicClosure H) (imK w) * (imaginaryUnit H) :=
  (eq_add_mul_imaginaryUnit w).choose_spec.choose_spec

lemma reK_imK_eq {w : (AlgebraicClosure H)} {a b : H}
    (h : w = algebraMap H (AlgebraicClosure H) a + algebraMap H (AlgebraicClosure H) b * (imaginaryUnit H)) :
    reK w = a ∧ imK w = b :=
  pair_eq_iff.mp ((eq_reK_add_imK w).symm.trans h)

lemma reK_zero : reK (0 : (AlgebraicClosure H)) = 0 := (reK_imK_eq (a := 0) (b := 0) (by simp)).1
lemma imK_zero : imK (0 : (AlgebraicClosure H)) = 0 := (reK_imK_eq (a := 0) (b := 0) (by simp)).2
lemma reK_one : reK (1 : (AlgebraicClosure H)) = 1 := (reK_imK_eq (a := 1) (b := 0) (by simp)).1
lemma imK_one : imK (1 : (AlgebraicClosure H)) = 0 := (reK_imK_eq (a := 1) (b := 0) (by simp)).2

lemma reK_add (w₁ w₂ : (AlgebraicClosure H)) : reK (w₁ + w₂) = reK w₁ + reK w₂ := by
  refine (reK_imK_eq (a := reK w₁ + reK w₂) (b := imK w₁ + imK w₂) ?_).1
  conv_lhs => rw [eq_reK_add_imK w₁, eq_reK_add_imK w₂]
  simp only [map_add]; ring

lemma imK_add (w₁ w₂ : (AlgebraicClosure H)) : imK (w₁ + w₂) = imK w₁ + imK w₂ := by
  refine (reK_imK_eq (a := reK w₁ + reK w₂) (b := imK w₁ + imK w₂) ?_).2
  conv_lhs => rw [eq_reK_add_imK w₁, eq_reK_add_imK w₂]
  simp only [map_add]; ring

lemma reK_neg (w : (AlgebraicClosure H)) : reK (-w) = -reK w := by
  refine (reK_imK_eq (a := -reK w) (b := -imK w) ?_).1
  conv_lhs => rw [eq_reK_add_imK w]
  simp only [map_neg]; ring

lemma imK_neg (w : (AlgebraicClosure H)) : imK (-w) = -imK w := by
  refine (reK_imK_eq (a := -reK w) (b := -imK w) ?_).2
  conv_lhs => rw [eq_reK_add_imK w]
  simp only [map_neg]; ring

lemma reK_mul (w₁ w₂ : (AlgebraicClosure H)) : reK (w₁ * w₂) = reK w₁ * reK w₂ - imK w₁ * imK w₂ := by
  refine (reK_imK_eq (a := reK w₁ * reK w₂ - imK w₁ * imK w₂)
    (b := reK w₁ * imK w₂ + imK w₁ * reK w₂) ?_).1
  conv_lhs => rw [eq_reK_add_imK w₁, eq_reK_add_imK w₂]
  have hi : ((imaginaryUnit H) : (AlgebraicClosure H)) * (imaginaryUnit H) = -1 := imaginaryUnit_mul_self H
  simp only [map_sub, map_add, map_mul]
  linear_combination (algebraMap H (AlgebraicClosure H) (imK w₁) * algebraMap H (AlgebraicClosure H) (imK w₂)) * hi

lemma imK_mul (w₁ w₂ : (AlgebraicClosure H)) : imK (w₁ * w₂) = reK w₁ * imK w₂ + imK w₁ * reK w₂ := by
  refine (reK_imK_eq (a := reK w₁ * reK w₂ - imK w₁ * imK w₂)
    (b := reK w₁ * imK w₂ + imK w₁ * reK w₂) ?_).2
  conv_lhs => rw [eq_reK_add_imK w₁, eq_reK_add_imK w₂]
  have hi : ((imaginaryUnit H) : (AlgebraicClosure H)) * (imaginaryUnit H) = -1 := imaginaryUnit_mul_self H
  simp only [map_sub, map_add, map_mul]
  linear_combination (algebraMap H (AlgebraicClosure H) (imK w₁) * algebraMap H (AlgebraicClosure H) (imK w₂)) * hi

lemma inv_eq_reK_imK (w : (AlgebraicClosure H)) :
    w⁻¹ = algebraMap H (AlgebraicClosure H) (reK w / (reK w ^ 2 + imK w ^ 2)) +
      algebraMap H (AlgebraicClosure H) (-imK w / (reK w ^ 2 + imK w ^ 2)) * (imaginaryUnit H) := by
  by_cases hw : w = 0
  · subst hw; simp [reK_zero, imK_zero]
  · set a := reK w
    set b := imK w
    have hw_eq : w = algebraMap H (AlgebraicClosure H) a + algebraMap H (AlgebraicClosure H) b * (imaginaryUnit H) := eq_reK_add_imK w
    have hne : a ≠ 0 ∨ b ≠ 0 := by
      by_contra h
      push Not at h
      apply hw
      rw [hw_eq, h.1, h.2]; simp
    have hd : a ^ 2 + b ^ 2 ≠ 0 := sum_sq_ne_zero hne
    have hmul : w * (algebraMap H (AlgebraicClosure H) (a / (a ^ 2 + b ^ 2)) +
        algebraMap H (AlgebraicClosure H) (-b / (a ^ 2 + b ^ 2)) * (imaginaryUnit H)) = 1 := by
      rw [hw_eq]
      have hi : ((imaginaryUnit H) : (AlgebraicClosure H)) ^ 2 = -1 := imaginaryUnit_sq H
      set dK := algebraMap H (AlgebraicClosure H) (a ^ 2 + b ^ 2)
      have hdd : dK ≠ 0 := (map_ne_zero (algebraMap H (AlgebraicClosure H))).mpr hd
      rw [map_div₀, map_div₀, map_neg]
      have h1 : (algebraMap H (AlgebraicClosure H) a + algebraMap H (AlgebraicClosure H) b * (imaginaryUnit H)) *
          (algebraMap H (AlgebraicClosure H) a + -(algebraMap H (AlgebraicClosure H) b) * (imaginaryUnit H)) = dK := by
        simp only [dK, map_add, map_pow]
        linear_combination -(algebraMap H (AlgebraicClosure H) b ^ 2) * hi
      calc (algebraMap H (AlgebraicClosure H) a + algebraMap H (AlgebraicClosure H) b * (imaginaryUnit H)) *
            (algebraMap H (AlgebraicClosure H) a / dK + -(algebraMap H (AlgebraicClosure H) b) / dK * (imaginaryUnit H))
          = ((algebraMap H (AlgebraicClosure H) a + algebraMap H (AlgebraicClosure H) b * (imaginaryUnit H)) *
            (algebraMap H (AlgebraicClosure H) a + -(algebraMap H (AlgebraicClosure H) b) * (imaginaryUnit H))) / dK := by ring
        _ = dK / dK := by rw [h1]
        _ = 1 := div_self hdd
    exact (eq_inv_of_mul_eq_one_right hmul).symm

lemma reK_inv (w : (AlgebraicClosure H)) : reK w⁻¹ = reK w / (reK w ^ 2 + imK w ^ 2) :=
  (reK_imK_eq (inv_eq_reK_imK w)).1

lemma imK_inv (w : (AlgebraicClosure H)) : imK w⁻¹ = -imK w / (reK w ^ 2 + imK w ^ 2) :=
  (reK_imK_eq (inv_eq_reK_imK w)).2

noncomputable def finiteVal (e : ℝ →+*o H) : ValuationSubring (AlgebraicClosure H) where
  carrier := {w : (AlgebraicClosure H) | ∃ M : ℝ, |reK w| ≤ e M ∧ |imK w| ≤ e M}
  zero_mem' := ⟨0, by simp [reK_zero, imK_zero]⟩
  one_mem' := ⟨1, by simp [reK_one, imK_one]⟩
  add_mem' := by
    rintro w₁ w₂ ⟨M₁, ha₁, hb₁⟩ ⟨M₂, ha₂, hb₂⟩
    refine ⟨M₁ + M₂, ?_, ?_⟩
    · rw [reK_add, map_add]
      exact (abs_add_le _ _).trans (add_le_add ha₁ ha₂)
    · rw [imK_add, map_add]
      exact (abs_add_le _ _).trans (add_le_add hb₁ hb₂)
  neg_mem' := by
    rintro w ⟨M, ha, hb⟩
    exact ⟨M, by rwa [reK_neg, abs_neg], by rwa [imK_neg, abs_neg]⟩
  mul_mem' := by
    rintro w₁ w₂ ⟨M₁, ha₁, hb₁⟩ ⟨M₂, ha₂, hb₂⟩
    have hM₁ : 0 ≤ e M₁ := (abs_nonneg _).trans ha₁
    refine ⟨2 * (M₁ * M₂), ?_, ?_⟩
    · rw [reK_mul]
      have h1 : |reK w₁ * reK w₂ - imK w₁ * imK w₂| ≤
          |reK w₁| * |reK w₂| + |imK w₁| * |imK w₂| := by
        simpa [abs_mul] using abs_sub (reK w₁ * reK w₂) (imK w₁ * imK w₂)
      have h2 : |reK w₁| * |reK w₂| ≤ e M₁ * e M₂ :=
        mul_le_mul ha₁ ha₂ (abs_nonneg _) hM₁
      have h3 : |imK w₁| * |imK w₂| ≤ e M₁ * e M₂ :=
        mul_le_mul hb₁ hb₂ (abs_nonneg _) hM₁
      calc |reK w₁ * reK w₂ - imK w₁ * imK w₂|
          ≤ e M₁ * e M₂ + e M₁ * e M₂ := h1.trans (add_le_add h2 h3)
        _ = e (2 * (M₁ * M₂)) := by simp only [map_mul, map_ofNat]; ring
    · rw [imK_mul]
      have h1 : |reK w₁ * imK w₂ + imK w₁ * reK w₂| ≤
          |reK w₁| * |imK w₂| + |imK w₁| * |reK w₂| := by
        simpa [abs_mul] using abs_add_le (reK w₁ * imK w₂) (imK w₁ * reK w₂)
      have h2 : |reK w₁| * |imK w₂| ≤ e M₁ * e M₂ :=
        mul_le_mul ha₁ hb₂ (abs_nonneg _) hM₁
      have h3 : |imK w₁| * |reK w₂| ≤ e M₁ * e M₂ :=
        mul_le_mul hb₁ ha₂ (abs_nonneg _) hM₁
      calc |reK w₁ * imK w₂ + imK w₁ * reK w₂|
          ≤ e M₁ * e M₂ + e M₁ * e M₂ := h1.trans (add_le_add h2 h3)
        _ = e (2 * (M₁ * M₂)) := by simp only [map_mul, map_ofNat]; ring
  mem_or_inv_mem' := by
    intro w
    by_cases h : ∃ M : ℝ, |reK w| ≤ e M ∧ |imK w| ≤ e M
    · exact Or.inl h
    · right
      push Not at h
      have h1 : e 1 < |reK w| ∨ e 1 < |imK w| := by
        by_contra hle
        push Not at hle
        exact not_lt_of_ge hle.2 (h 1 hle.1)
      have hd_gt : 1 < reK w ^ 2 + imK w ^ 2 := by
        rcases h1 with ha | hb
        · rw [map_one] at ha
          have : 1 < |reK w| ^ 2 := by nlinarith [abs_nonneg (reK w)]
          rw [sq_abs] at this
          linarith [sq_nonneg (imK w)]
        · rw [map_one] at hb
          have : 1 < |imK w| ^ 2 := by nlinarith [abs_nonneg (imK w)]
          rw [sq_abs] at this
          linarith [sq_nonneg (reK w)]
      have hd_pos : 0 < reK w ^ 2 + imK w ^ 2 := by linarith
      refine ⟨1, ?_, ?_⟩
      · rw [reK_inv, abs_div, abs_of_pos hd_pos, map_one, div_le_one hd_pos]
        have hsq : |reK w| ^ 2 ≤ reK w ^ 2 + imK w ^ 2 := by
          rw [sq_abs]; linarith [sq_nonneg (imK w)]
        nlinarith [abs_nonneg (reK w)]
      · rw [imK_inv, abs_div, abs_neg, abs_of_pos hd_pos, map_one, div_le_one hd_pos]
        have hsq : |imK w| ^ 2 ≤ reK w ^ 2 + imK w ^ 2 := by
          rw [sq_abs]; linarith [sq_nonneg (reK w)]
        nlinarith [abs_nonneg (imK w)]

noncomputable def stHom (e : ℝ →+*o H) : finiteVal e →+* ℂ where
  toFun w := ⟨stReal e (reK w.1), stReal e (imK w.1)⟩
  map_one' := by
    apply Complex.ext
    · simp only [OneMemClass.coe_one, reK_one, Complex.one_re]
      exact stReal_eq_of_spec e (M := 1) (by simp) fun ε hε => by
        rw [map_one, sub_self, abs_zero]; exact e_pos e hε
    · simp only [OneMemClass.coe_one, imK_one, Complex.one_im]
      exact stReal_eq_of_spec e (M := 0) (by simp) fun ε hε => by
        rw [map_zero, sub_self, abs_zero]; exact e_pos e hε
  map_zero' := by
    apply Complex.ext
    · simp only [ZeroMemClass.coe_zero, reK_zero, Complex.zero_re]
      exact stReal_eq_of_spec e (M := 0) (by simp) fun ε hε => by
        rw [map_zero, sub_self, abs_zero]; exact e_pos e hε
    · simp only [ZeroMemClass.coe_zero, imK_zero, Complex.zero_im]
      exact stReal_eq_of_spec e (M := 0) (by simp) fun ε hε => by
        rw [map_zero, sub_self, abs_zero]; exact e_pos e hε
  map_add' := by
    intro w₁ w₂
    rcases w₁.2 with ⟨M₁, ha₁, hb₁⟩
    rcases w₂.2 with ⟨M₂, ha₂, hb₂⟩
    have hadd_coe : ((w₁ + w₂ : finiteVal e) : (AlgebraicClosure H)) = (w₁ : (AlgebraicClosure H)) + (w₂ : (AlgebraicClosure H)) := rfl
    apply Complex.ext
    · simp only [hadd_coe, reK_add, Complex.add_re]
      apply stReal_eq_of_spec e (M := M₁ + M₂)
        (by rw [map_add]; exact (abs_add_le _ _).trans (add_le_add ha₁ ha₂))
      intro ε hε
      have h1 := stReal_spec e ha₁ (ε / 2) (by linarith)
      have h2 := stReal_spec e ha₂ (ε / 2) (by linarith)
      rw [map_add]
      have : reK w₁.1 + reK w₂.1 - (e (stReal e (reK w₁.1)) + e (stReal e (reK w₂.1))) =
          (reK w₁.1 - e (stReal e (reK w₁.1))) + (reK w₂.1 - e (stReal e (reK w₂.1))) := by ring
      rw [this]
      calc |(reK w₁.1 - e (stReal e (reK w₁.1))) + (reK w₂.1 - e (stReal e (reK w₂.1)))|
          ≤ |reK w₁.1 - e (stReal e (reK w₁.1))| + |reK w₂.1 - e (stReal e (reK w₂.1))| :=
            abs_add_le _ _
        _ < e (ε / 2) + e (ε / 2) := add_lt_add h1 h2
        _ = e ε := by rw [← map_add]; congr 1; ring
    · simp only [hadd_coe, imK_add, Complex.add_im]
      apply stReal_eq_of_spec e (M := M₁ + M₂)
        (by rw [map_add]; exact (abs_add_le _ _).trans (add_le_add hb₁ hb₂))
      intro ε hε
      have h1 := stReal_spec e hb₁ (ε / 2) (by linarith)
      have h2 := stReal_spec e hb₂ (ε / 2) (by linarith)
      rw [map_add]
      have : imK w₁.1 + imK w₂.1 - (e (stReal e (imK w₁.1)) + e (stReal e (imK w₂.1))) =
          (imK w₁.1 - e (stReal e (imK w₁.1))) + (imK w₂.1 - e (stReal e (imK w₂.1))) := by ring
      rw [this]
      calc |(imK w₁.1 - e (stReal e (imK w₁.1))) + (imK w₂.1 - e (stReal e (imK w₂.1)))|
          ≤ |imK w₁.1 - e (stReal e (imK w₁.1))| + |imK w₂.1 - e (stReal e (imK w₂.1))| :=
            abs_add_le _ _
        _ < e (ε / 2) + e (ε / 2) := add_lt_add h1 h2
        _ = e ε := by rw [← map_add]; congr 1; ring
  map_mul' := by
    intro w₁ w₂
    rcases w₁.2 with ⟨M₁, ha₁, hb₁⟩
    rcases w₂.2 with ⟨M₂, ha₂, hb₂⟩
    have hmul_coe : ((w₁ * w₂ : finiteVal e) : (AlgebraicClosure H)) = (w₁ : (AlgebraicClosure H)) * (w₂ : (AlgebraicClosure H)) := rfl
    have hmul_aux : ∀ {x y : H} {Mx My : ℝ}, |x| ≤ e Mx → |y| ≤ e My →
        ∀ ε : ℝ, 0 < ε → |x * y - e (stReal e x * stReal e y)| < e ε := by
      intro x y Mx My hx hy ε hε
      set rx := stReal e x
      set ry := stReal e y
      set B : ℝ := max (|rx| + 1) (max My 1)
      have hB_pos : 0 < B := lt_of_lt_of_le (by norm_num) (le_max_of_le_right (le_max_right _ _))
      have hrx_le : |rx| < B := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      have hMy_le : My ≤ B := le_max_of_le_right (le_max_left _ _)
      have hyB : |y| ≤ e B := hy.trans (e_mono e hMy_le)
      have hδ_pos : 0 < ε / (2 * B) := div_pos hε (by linarith)
      have hdx := stReal_spec e hx (ε / (2 * B)) hδ_pos
      have hdy := stReal_spec e hy (ε / (2 * B)) hδ_pos
      have hsplit : x * y - e (rx * ry) = (x - e rx) * y + e rx * (y - e ry) := by
        rw [map_mul]; ring
      rw [hsplit]
      have ht1 : |(x - e rx) * y| < e (ε / 2) := by
        rw [abs_mul]
        have heB_pos : 0 < e B := e_pos e hB_pos
        calc |x - e rx| * |y| ≤ |x - e rx| * e B :=
              mul_le_mul_of_nonneg_left hyB (abs_nonneg _)
          _ < e (ε / (2 * B)) * e B := mul_lt_mul_of_pos_right hdx heB_pos
          _ = e (ε / 2) := by rw [← map_mul]; congr 1; field_simp [ne_of_gt hB_pos]
      have ht2 : |e rx * (y - e ry)| < e (ε / 2) := by
        rw [abs_mul]
        have herx_le : |e rx| ≤ e B := by
          rw [abs_e]
          exact e_mono e (le_of_lt hrx_le)
        have heB_pos : 0 < e B := e_pos e hB_pos
        calc |e rx| * |y - e ry| ≤ e B * |y - e ry| :=
              mul_le_mul_of_nonneg_right herx_le (abs_nonneg _)
          _ < e B * e (ε / (2 * B)) := mul_lt_mul_of_pos_left hdy heB_pos
          _ = e (ε / 2) := by rw [← map_mul]; congr 1; field_simp [ne_of_gt hB_pos]
      calc |(x - e rx) * y + e rx * (y - e ry)|
          ≤ |(x - e rx) * y| + |e rx * (y - e ry)| := abs_add_le _ _
        _ < e (ε / 2) + e (ε / 2) := add_lt_add ht1 ht2
        _ = e ε := by rw [← map_add]; congr 1; ring
    have hM₁ : 0 ≤ e M₁ := (abs_nonneg _).trans ha₁
    apply Complex.ext
    · simp only [hmul_coe, reK_mul, Complex.mul_re]
      apply stReal_eq_of_spec e (M := 2 * (M₁ * M₂))
      · have h1 : |reK w₁.1 * reK w₂.1 - imK w₁.1 * imK w₂.1| ≤
            |reK w₁.1| * |reK w₂.1| + |imK w₁.1| * |imK w₂.1| := by
          simpa [abs_mul] using abs_sub (reK w₁.1 * reK w₂.1) (imK w₁.1 * imK w₂.1)
        calc |reK w₁.1 * reK w₂.1 - imK w₁.1 * imK w₂.1|
            ≤ e M₁ * e M₂ + e M₁ * e M₂ :=
              h1.trans (add_le_add (mul_le_mul ha₁ ha₂ (abs_nonneg _) hM₁)
                (mul_le_mul hb₁ hb₂ (abs_nonneg _) hM₁))
          _ = e (2 * (M₁ * M₂)) := by simp only [map_mul, map_ofNat]; ring
      · intro ε hε
        have h1 := hmul_aux ha₁ ha₂ (ε / 2) (by linarith)
        have h2 := hmul_aux hb₁ hb₂ (ε / 2) (by linarith)
        rw [map_sub]
        have : reK w₁.1 * reK w₂.1 - imK w₁.1 * imK w₂.1 -
            (e (stReal e (reK w₁.1) * stReal e (reK w₂.1)) -
              e (stReal e (imK w₁.1) * stReal e (imK w₂.1))) =
            (reK w₁.1 * reK w₂.1 - e (stReal e (reK w₁.1) * stReal e (reK w₂.1))) -
            (imK w₁.1 * imK w₂.1 - e (stReal e (imK w₁.1) * stReal e (imK w₂.1))) := by ring
        rw [this]
        calc _ ≤ |reK w₁.1 * reK w₂.1 - e (stReal e (reK w₁.1) * stReal e (reK w₂.1))| +
                 |imK w₁.1 * imK w₂.1 - e (stReal e (imK w₁.1) * stReal e (imK w₂.1))| :=
               abs_sub _ _
          _ < e (ε / 2) + e (ε / 2) := add_lt_add h1 h2
          _ = e ε := by rw [← map_add]; congr 1; ring
    · simp only [hmul_coe, imK_mul, Complex.mul_im]
      apply stReal_eq_of_spec e (M := 2 * (M₁ * M₂))
      · have h1 : |reK w₁.1 * imK w₂.1 + imK w₁.1 * reK w₂.1| ≤
            |reK w₁.1| * |imK w₂.1| + |imK w₁.1| * |reK w₂.1| := by
          simpa [abs_mul] using abs_add_le (reK w₁.1 * imK w₂.1) (imK w₁.1 * reK w₂.1)
        calc |reK w₁.1 * imK w₂.1 + imK w₁.1 * reK w₂.1|
            ≤ e M₁ * e M₂ + e M₁ * e M₂ :=
              h1.trans (add_le_add (mul_le_mul ha₁ hb₂ (abs_nonneg _) hM₁)
                (mul_le_mul hb₁ ha₂ (abs_nonneg _) hM₁))
          _ = e (2 * (M₁ * M₂)) := by simp only [map_mul, map_ofNat]; ring
      · intro ε hε
        have h1 := hmul_aux ha₁ hb₂ (ε / 2) (by linarith)
        have h2 := hmul_aux hb₁ ha₂ (ε / 2) (by linarith)
        rw [map_add]
        have : reK w₁.1 * imK w₂.1 + imK w₁.1 * reK w₂.1 -
            (e (stReal e (reK w₁.1) * stReal e (imK w₂.1)) +
              e (stReal e (imK w₁.1) * stReal e (reK w₂.1))) =
            (reK w₁.1 * imK w₂.1 - e (stReal e (reK w₁.1) * stReal e (imK w₂.1))) +
            (imK w₁.1 * reK w₂.1 - e (stReal e (imK w₁.1) * stReal e (reK w₂.1))) := by ring
        rw [this]
        calc _ ≤ |reK w₁.1 * imK w₂.1 - e (stReal e (reK w₁.1) * stReal e (imK w₂.1))| +
                 |imK w₁.1 * reK w₂.1 - e (stReal e (imK w₁.1) * stReal e (reK w₂.1))| :=
               abs_add_le _ _
          _ < e (ε / 2) + e (ε / 2) := add_lt_add h1 h2
          _ = e ε := by rw [← map_add]; congr 1; ring

noncomputable def embedC (e : ℝ →+*o H) : ℂ →+* finiteVal e where
  toFun z := ⟨algebraMap H (AlgebraicClosure H) (e z.re) + algebraMap H (AlgebraicClosure H) (e z.im) * (imaginaryUnit H), by
    refine ⟨max |z.re| |z.im|, ?_, ?_⟩
    · rw [(reK_imK_eq (a := e z.re) (b := e z.im) rfl).1, abs_e]
      exact e_mono e (le_max_left _ _)
    · rw [(reK_imK_eq (a := e z.re) (b := e z.im) rfl).2, abs_e]
      exact e_mono e (le_max_right _ _)⟩
  map_one' := by ext; simp
  map_zero' := by ext; simp
  map_add' z₁ z₂ := by
    apply Subtype.ext
    change algebraMap H (AlgebraicClosure H) (e (z₁ + z₂).re) + algebraMap H (AlgebraicClosure H) (e (z₁ + z₂).im) * (imaginaryUnit H) =
      (algebraMap H (AlgebraicClosure H) (e z₁.re) + algebraMap H (AlgebraicClosure H) (e z₁.im) * (imaginaryUnit H)) +
      (algebraMap H (AlgebraicClosure H) (e z₂.re) + algebraMap H (AlgebraicClosure H) (e z₂.im) * (imaginaryUnit H))
    simp only [Complex.add_re, Complex.add_im, map_add]
    ring
  map_mul' z₁ z₂ := by
    apply Subtype.ext
    change algebraMap H (AlgebraicClosure H) (e (z₁ * z₂).re) + algebraMap H (AlgebraicClosure H) (e (z₁ * z₂).im) * (imaginaryUnit H) =
      (algebraMap H (AlgebraicClosure H) (e z₁.re) + algebraMap H (AlgebraicClosure H) (e z₁.im) * (imaginaryUnit H)) *
      (algebraMap H (AlgebraicClosure H) (e z₂.re) + algebraMap H (AlgebraicClosure H) (e z₂.im) * (imaginaryUnit H))
    have hi : ((imaginaryUnit H) : (AlgebraicClosure H)) * (imaginaryUnit H) = -1 := imaginaryUnit_mul_self H
    simp only [Complex.mul_re, Complex.mul_im, map_sub, map_add, map_mul]
    linear_combination -(algebraMap H (AlgebraicClosure H) (e z₁.im) * algebraMap H (AlgebraicClosure H) (e z₂.im)) * hi

lemma stHom_embedC (e : ℝ →+*o H) (z : ℂ) : stHom e (embedC e z) = z := by
  apply Complex.ext
  · change stReal e (reK (algebraMap H (AlgebraicClosure H) (e z.re) + algebraMap H (AlgebraicClosure H) (e z.im) * (imaginaryUnit H))) = z.re
    rw [(reK_imK_eq (a := e z.re) (b := e z.im) rfl).1]
    exact stReal_eq_of_spec e (M := |z.re|) (le_of_eq (abs_e e z.re)) fun ε hε => by
      rw [sub_self, abs_zero]; exact e_pos e hε
  · change stReal e (imK (algebraMap H (AlgebraicClosure H) (e z.re) + algebraMap H (AlgebraicClosure H) (e z.im) * (imaginaryUnit H))) = z.im
    rw [(reK_imK_eq (a := e z.re) (b := e z.im) rfl).2]
    exact stReal_eq_of_spec e (M := |z.im|) (le_of_eq (abs_e e z.im)) fun ε hε => by
      rw [sub_self, abs_zero]; exact e_pos e hε

lemma stHom_surjective (e : ℝ →+*o H) : Function.Surjective (stHom e) :=
  fun z => ⟨embedC e z, stHom_embedC e z⟩

lemma ker_stHom_eq_maximalIdeal (e : ℝ →+*o H) :
    RingHom.ker (stHom e) = IsLocalRing.maximalIdeal (finiteVal e) :=
  IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective (stHom e) (stHom_surjective e))

lemma infinitesimallyClose_iff (e : ℝ →+*o H) (z : ℂ) (w : (AlgebraicClosure H)) :
    InfinitesimallyClose e z w ↔ ∃ h : w ∈ finiteVal e, stHom e ⟨w, h⟩ = z := by
  constructor
  · rintro ⟨a, b, rfl, hclose⟩
    have hre := (reK_imK_eq (a := a) (b := b) rfl).1
    have him := (reK_imK_eq (a := a) (b := b) rfl).2
    have h1 := hclose 1 (by norm_num)
    have hmem : algebraMap H (AlgebraicClosure H) a + algebraMap H (AlgebraicClosure H) b * (imaginaryUnit H) ∈ finiteVal e := by
      refine ⟨max (|z.re| + 1) (|z.im| + 1), ?_, ?_⟩
      · rw [hre]
        have ha : |a| ≤ |e z.re| + e 1 := by
          have := abs_sub_abs_le_abs_sub a (e z.re)
          linarith [h1.1]
        rw [abs_e, ← map_add] at ha
        exact ha.trans (e_mono e (le_max_left _ _))
      · rw [him]
        have hb : |b| ≤ |e z.im| + e 1 := by
          have := abs_sub_abs_le_abs_sub b (e z.im)
          linarith [h1.2]
        rw [abs_e, ← map_add] at hb
        exact hb.trans (e_mono e (le_max_right _ _))
    refine ⟨hmem, ?_⟩
    rcases hmem with ⟨M, hMa, hMb⟩
    apply Complex.ext
    · exact stReal_eq_of_spec e hMa (fun ε hε => by rw [hre]; exact (hclose ε hε).1)
    · exact stReal_eq_of_spec e hMb (fun ε hε => by rw [him]; exact (hclose ε hε).2)
  · rintro ⟨hmem, hst⟩
    refine ⟨reK w, imK w, eq_reK_add_imK w, ?_⟩
    rcases hmem with ⟨M, hMa, hMb⟩
    have hre_st : stReal e (reK w) = z.re := congr_arg Complex.re hst
    have him_st : stReal e (imK w) = z.im := congr_arg Complex.im hst
    intro ε hε
    exact ⟨hre_st ▸ stReal_spec e hMa ε hε, him_st ▸ stReal_spec e hMb ε hε⟩

end RealClosedClosure


section HomogeneousAndNoether

def IsHomogeneousIdeal {σ R : Type*} [CommRing R] (I : Ideal (MvPolynomial σ R)) : Prop :=
  ∀ f ∈ I, ∀ d : ℕ, MvPolynomial.homogeneousComponent d f ∈ I

lemma homogeneousComponent_map {σ R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (d : ℕ) (f : MvPolynomial σ R) :
    MvPolynomial.homogeneousComponent d (MvPolynomial.map φ f) =
      MvPolynomial.map φ (MvPolynomial.homogeneousComponent d f) := by
  ext m
  rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_map,
    MvPolynomial.coeff_map, MvPolynomial.coeff_homogeneousComponent]
  split_ifs <;> simp

lemma isHomogeneousIdeal_comap {σ R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {I : Ideal (MvPolynomial σ S)} (hI : IsHomogeneousIdeal I) :
    IsHomogeneousIdeal (I.comap (MvPolynomial.map φ)) := by
  intro f hf d
  change MvPolynomial.map φ (MvPolynomial.homogeneousComponent d f) ∈ I
  rw [← homogeneousComponent_map]
  exact hI _ hf d

lemma isHomogeneousIdeal_map_of_surjective {σ R S : Type*} [CommRing R] [CommRing S]
    {φ : R →+* S} (hφ : Function.Surjective φ)
    {I : Ideal (MvPolynomial σ R)} (hI : IsHomogeneousIdeal I) :
    IsHomogeneousIdeal (I.map (MvPolynomial.map φ)) := by
  have hsurj : Function.Surjective (MvPolynomial.map (σ := σ) φ) :=
    MvPolynomial.map_surjective φ hφ
  intro g hg d
  rw [Ideal.mem_map_iff_of_surjective _ hsurj] at hg ⊢
  rcases hg with ⟨f, hf, rfl⟩
  exact ⟨MvPolynomial.homogeneousComponent d f, hI f hf d, (homogeneousComponent_map φ d f).symm⟩

lemma homogeneousComponent_mul_sum {σ R : Type*} [CommRing R]
    (f g : MvPolynomial σ R) (d N : ℕ) (hfN : f.totalDegree ≤ N) (hgN : g.totalDegree ≤ N) :
    MvPolynomial.homogeneousComponent d (f * g) =
      ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
        if i + j = d then
          MvPolynomial.homogeneousComponent i f * MvPolynomial.homogeneousComponent j g
        else 0 := by
  have hf_sum : f = ∑ i ∈ Finset.range (N + 1), MvPolynomial.homogeneousComponent i f := by
    conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent f]
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro i _ hi
    rw [Finset.mem_range] at hi
    exact MvPolynomial.homogeneousComponent_eq_zero i f (by omega)
  have hg_sum : g = ∑ j ∈ Finset.range (N + 1), MvPolynomial.homogeneousComponent j g := by
    conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent g]
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro j _ hj
    rw [Finset.mem_range] at hj
    exact MvPolynomial.homogeneousComponent_eq_zero j g (by omega)
  conv_lhs => rw [hf_sum, hg_sum, Finset.sum_mul]
  simp only [Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hhom : (MvPolynomial.homogeneousComponent i f * MvPolynomial.homogeneousComponent j g).IsHomogeneous (i + j) :=
    (MvPolynomial.homogeneousComponent_isHomogeneous i f).mul
      (MvPolynomial.homogeneousComponent_isHomogeneous j g)
  split_ifs with hij
  · subst hij
    exact MvPolynomial.homogeneousComponent_eq_self hhom
  · rw [MvPolynomial.homogeneousComponent_of_mem hhom, if_neg (Ne.symm hij)]

lemma isHomogeneousIdeal_of_mem_minimalPrimes {σ R : Type*} [CommRing R]
    {I P : Ideal (MvPolynomial σ R)} (hI : IsHomogeneousIdeal I) (hP : P ∈ I.minimalPrimes) :
    IsHomogeneousIdeal P := by
  have hP_prime : P.IsPrime := hP.1.1
  have hIP : I ≤ P := hP.1.2
  let Pstar : Ideal (MvPolynomial σ R) :=
    { carrier := {f | ∀ d, MvPolynomial.homogeneousComponent d f ∈ P}
      zero_mem' := fun d => by simp
      add_mem' := fun hf hg d => by rw [map_add]; exact P.add_mem (hf d) (hg d)
      smul_mem' := fun c f hf d => by
        change MvPolynomial.homogeneousComponent d (c * f) ∈ P
        set N := max c.totalDegree f.totalDegree
        rw [homogeneousComponent_mul_sum c f d N (le_max_left _ _) (le_max_right _ _)]
        refine P.sum_mem fun i _ => P.sum_mem fun j _ => ?_
        split_ifs
        · exact P.mul_mem_left _ (hf j)
        · exact P.zero_mem }
  have hPstar_prime : Pstar.IsPrime := by
    refine ⟨?_, ?_⟩
    · intro htop
      have h1 : (1 : MvPolynomial σ R) ∈ Pstar := htop ▸ Submodule.mem_top
      have h10 := h1 0
      rw [show (1 : MvPolynomial σ R) = MvPolynomial.C 1 from rfl,
        MvPolynomial.homogeneousComponent_eq_self (MvPolynomial.isHomogeneous_C σ (1 : R))] at h10
      exact hP_prime.ne_top (Ideal.eq_top_of_isUnit_mem P h10 isUnit_one)
    · intro f g hfg
      by_contra hnot
      push Not at hnot
      rcases hnot with ⟨hf, hg⟩
      have hf' : ∃ d, MvPolynomial.homogeneousComponent d f ∉ P := by
        by_contra hall; push Not at hall; exact hf hall
      have hg' : ∃ d, MvPolynomial.homogeneousComponent d g ∉ P := by
        by_contra hall; push Not at hall; exact hg hall
      classical
      let d₁ := Nat.find hf'
      let d₂ := Nat.find hg'
      have hd₁ : MvPolynomial.homogeneousComponent d₁ f ∉ P := Nat.find_spec hf'
      have hd₂ : MvPolynomial.homogeneousComponent d₂ g ∉ P := Nat.find_spec hg'
      have hd₁_lt : ∀ i < d₁, MvPolynomial.homogeneousComponent i f ∈ P := fun i hi =>
        by_contra fun h => Nat.find_min hf' hi h
      have hd₂_lt : ∀ j < d₂, MvPolynomial.homogeneousComponent j g ∈ P := fun j hj =>
        by_contra fun h => Nat.find_min hg' hj h
      set N := max f.totalDegree (max g.totalDegree (d₁ + d₂))
      have hsum_mem : MvPolynomial.homogeneousComponent (d₁ + d₂) (f * g) ∈ P := hfg (d₁ + d₂)
      rw [homogeneousComponent_mul_sum f g (d₁ + d₂) N (le_max_left _ _)
        ((le_max_left _ _).trans (le_max_right _ _))] at hsum_mem
      have hd₁_mem : d₁ ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
      have hd₂_mem : d₂ ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
      have hrest : ∀ i ∈ Finset.range (N + 1), ∀ j ∈ Finset.range (N + 1),
          (i ≠ d₁ ∨ j ≠ d₂) →
          (if i + j = d₁ + d₂ then
            MvPolynomial.homogeneousComponent i f * MvPolynomial.homogeneousComponent j g
          else 0) ∈ P := by
        intro i _ j _ hne
        split_ifs with hij
        · by_cases hi : i < d₁
          · exact P.mul_mem_right _ (hd₁_lt i hi)
          · have hj : j < d₂ := by omega
            exact P.mul_mem_left _ (hd₂_lt j hj)
        · exact P.zero_mem
      have hprod_mem : MvPolynomial.homogeneousComponent d₁ f *
          MvPolynomial.homogeneousComponent d₂ g ∈ P := by
        have hsplit1 : (∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
            if i + j = d₁ + d₂ then
              MvPolynomial.homogeneousComponent i f * MvPolynomial.homogeneousComponent j g
            else 0) -
            MvPolynomial.homogeneousComponent d₁ f * MvPolynomial.homogeneousComponent d₂ g ∈ P := by
          rw [← Finset.add_sum_erase _ _ hd₁_mem]
          rw [← Finset.add_sum_erase _ _ hd₂_mem]
          simp only [if_true]
          have hsub : (MvPolynomial.homogeneousComponent d₁ f * MvPolynomial.homogeneousComponent d₂ g +
              ∑ j ∈ (Finset.range (N + 1)).erase d₂, (if d₁ + j = d₁ + d₂ then
                MvPolynomial.homogeneousComponent d₁ f * MvPolynomial.homogeneousComponent j g else 0) +
              ∑ i ∈ (Finset.range (N + 1)).erase d₁, ∑ j ∈ Finset.range (N + 1), (if i + j = d₁ + d₂ then
                MvPolynomial.homogeneousComponent i f * MvPolynomial.homogeneousComponent j g else 0)) -
              MvPolynomial.homogeneousComponent d₁ f * MvPolynomial.homogeneousComponent d₂ g =
              (∑ j ∈ (Finset.range (N + 1)).erase d₂, (if d₁ + j = d₁ + d₂ then
                MvPolynomial.homogeneousComponent d₁ f * MvPolynomial.homogeneousComponent j g else 0)) +
              (∑ i ∈ (Finset.range (N + 1)).erase d₁, ∑ j ∈ Finset.range (N + 1), (if i + j = d₁ + d₂ then
                MvPolynomial.homogeneousComponent i f * MvPolynomial.homogeneousComponent j g else 0)) := by
            ring
          rw [hsub]
          refine P.add_mem ?_ ?_
          · refine P.sum_mem fun j hj => hrest d₁ hd₁_mem j (Finset.mem_of_mem_erase hj)
              (Or.inr (Finset.ne_of_mem_erase hj))
          · refine P.sum_mem fun i hi => P.sum_mem fun j hj =>
              hrest i (Finset.mem_of_mem_erase hi) j hj (Or.inl (Finset.ne_of_mem_erase hi))
        have heq : MvPolynomial.homogeneousComponent d₁ f * MvPolynomial.homogeneousComponent d₂ g =
            (∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
              if i + j = d₁ + d₂ then
                MvPolynomial.homogeneousComponent i f * MvPolynomial.homogeneousComponent j g
              else 0) -
            ((∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
              if i + j = d₁ + d₂ then
                MvPolynomial.homogeneousComponent i f * MvPolynomial.homogeneousComponent j g
              else 0) -
              MvPolynomial.homogeneousComponent d₁ f * MvPolynomial.homogeneousComponent d₂ g) := by
          ring
        rw [heq]
        exact P.sub_mem hsum_mem hsplit1
      exact (hP_prime.mem_or_mem hprod_mem).elim hd₁ hd₂
  have hIPstar : I ≤ Pstar := fun f hf d => hIP (hI f hf d)
  have hPstarP : Pstar ≤ P := fun f hf => by
    rw [← MvPolynomial.sum_homogeneousComponent f]
    exact P.sum_mem fun d _ => hf d
  have hP_le : P ≤ Pstar := hP.2 ⟨hPstar_prime, hIPstar⟩ hPstarP
  exact fun f hf d => hP_le hf d

lemma exists_eval_ne_zero_of_ne_zero :
    ∀ {m : ℕ} {F : MvPolynomial (Fin m) ℂ}, F ≠ 0 → ∃ a : Fin m → ℂ, MvPolynomial.eval a F ≠ 0 := by
  intro m
  induction m with
  | zero =>
    intro F hF
    refine ⟨Fin.elim0, ?_⟩
    intro hev
    apply hF
    ext s
    have hs : s = 0 := by ext i; exact Fin.elim0 i
    subst hs
    have : MvPolynomial.eval Fin.elim0 F = MvPolynomial.coeff 0 F := by
      rw [MvPolynomial.eval_eq']
      rw [Finset.sum_eq_single 0]
      · simp
      · intro b _ hb; exact absurd (by ext i; exact Fin.elim0 i) hb
      · intro h0
        simp [MvPolynomial.notMem_support_iff.mp h0]
    rw [← this, hev, MvPolynomial.coeff_zero]
  | succ m ih =>
    intro F hF
    let P : (MvPolynomial (Fin m) ℂ)[X] := MvPolynomial.finSuccEquiv ℂ m F
    have hP_ne : P ≠ 0 := by
      intro h0
      exact hF ((MvPolynomial.finSuccEquiv ℂ m).injective (by simp [P, h0]))
    obtain ⟨k, hk⟩ : ∃ k, P.coeff k ≠ 0 := by
      by_contra h
      push Not at h
      exact hP_ne (Polynomial.ext fun k => by simp [h k])
    obtain ⟨b, hb⟩ := ih hk
    let q : ℂ[X] := P.map (MvPolynomial.eval b)
    have hq_ne : q ≠ 0 := by
      intro h0
      have := congr_arg (fun p => p.coeff k) h0
      simp [q, Polynomial.coeff_map, hb] at this
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset q.roots.toFinset
    have hqt : Polynomial.eval t q ≠ 0 := by
      intro hev
      apply ht
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hq_ne]
      exact hev
    refine ⟨Fin.cons t b, ?_⟩
    have heval : MvPolynomial.eval (Fin.cons t b) F = Polynomial.eval t q :=
      MvPolynomial.eval_eq_eval_mv_eval' b t F
    rw [heval]
    exact hqt

lemma homogeneous_eval_smul {σ F : Type*} [Fintype σ] [CommRing F] {p : MvPolynomial σ F} {d : ℕ}
    (hp : p.IsHomogeneous d) (c : F) (a : σ → F) :
    MvPolynomial.eval (c • a) p = c ^ d * MvPolynomial.eval a p := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hdeg : s.sum (fun _ k => k) = d := by
    simpa [Finsupp.weight_apply] using hp (MvPolynomial.mem_support_iff.mp hs)
  have hdeg_univ : ∑ i : σ, s i = d := by
    rwa [← Finsupp.sum_fintype s (fun _ k => k) (fun _ => rfl)]
  have hprod : (∏ i : σ, (c • a) i ^ s i) = c ^ d * ∏ i : σ, a i ^ s i := by
    calc ∏ i : σ, (c • a) i ^ s i
        = ∏ i : σ, (c ^ s i * a i ^ s i) :=
          Finset.prod_congr rfl fun i _ => mul_pow c (a i) (s i)
      _ = (∏ i : σ, c ^ s i) * ∏ i : σ, a i ^ s i := Finset.prod_mul_distrib
      _ = c ^ d * ∏ i : σ, a i ^ s i := by rw [Finset.prod_pow_eq_pow_sum, hdeg_univ]
  rw [hprod]; ring

lemma isHomogeneous_aeval_linear {σ τ R : Type*} [CommRing R]
    {L : τ → MvPolynomial σ R} (hL : ∀ j, (L j).IsHomogeneous 1)
    {F : MvPolynomial τ R} {d : ℕ} (hF : F.IsHomogeneous d) :
    (MvPolynomial.aeval L F).IsHomogeneous d := by
  rw [F.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun s hs => ?_
  have hdeg : s.sum (fun _ k => k) = d := by
    simpa [Finsupp.weight_apply] using hF (MvPolynomial.mem_support_iff.mp hs)
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul]
  have hprod : (MvPolynomial.aeval L (s.prod fun i k => (MvPolynomial.X i : MvPolynomial τ R) ^ k)).IsHomogeneous d := by
    rw [Finsupp.prod, map_prod]
    have h1 := MvPolynomial.IsHomogeneous.prod s.support (fun i => (L i) ^ s i) (fun i => s i)
      (fun i _ => by simpa [mul_one] using (hL i).pow (s i))
    have h2 : ∑ i ∈ s.support, s i = d := hdeg
    have h3 : (∏ i ∈ s.support, (MvPolynomial.aeval L) ((MvPolynomial.X i : MvPolynomial τ R) ^ s i)) =
        ∏ i ∈ s.support, L i ^ s i :=
      Finset.prod_congr rfl fun i _ => by rw [map_pow, MvPolynomial.aeval_X]
    rw [h3, ← h2]
    exact h1
  rw [MvPolynomial.smul_eq_C_mul]
  simpa [zero_add] using (MvPolynomial.isHomogeneous_C σ (MvPolynomial.coeff s F)).mul hprod

lemma aeval_homogeneousComponent_linear {σ τ R : Type*} [CommRing R]
    {L : τ → MvPolynomial σ R} (hL : ∀ j, (L j).IsHomogeneous 1)
    (F : MvPolynomial τ R) (d : ℕ) :
    MvPolynomial.homogeneousComponent d (MvPolynomial.aeval L F) =
      MvPolynomial.aeval L (MvPolynomial.homogeneousComponent d F) := by
  conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent F, map_sum, map_sum]
  by_cases hd : d ≤ F.totalDegree
  · rw [Finset.sum_eq_single d]
    · exact MvPolynomial.homogeneousComponent_eq_self
        (isHomogeneous_aeval_linear hL (MvPolynomial.homogeneousComponent_isHomogeneous d F))
    · intro k _ hkd
      rw [MvPolynomial.homogeneousComponent_of_mem
        (isHomogeneous_aeval_linear hL (MvPolynomial.homogeneousComponent_isHomogeneous k F)),
        if_neg (Ne.symm hkd)]
    · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
  · rw [MvPolynomial.homogeneousComponent_eq_zero d F (by omega), map_zero]
    apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.mem_range] at hk
    rw [MvPolynomial.homogeneousComponent_of_mem
      (isHomogeneous_aeval_linear hL (MvPolynomial.homogeneousComponent_isHomogeneous k F)),
      if_neg (by omega)]

lemma coeff_mul_of_coeff_eq_zero_gt {R : Type*} [CommSemiring R]
    {p q : R[X]} {d₁ d₂ : ℕ}
    (hp : ∀ r > d₁, p.coeff r = 0) (hq : ∀ r > d₂, q.coeff r = 0) :
    (∀ r > d₁ + d₂, (p * q).coeff r = 0) ∧
      (p * q).coeff (d₁ + d₂) = p.coeff d₁ * q.coeff d₂ := by
  constructor
  · intro r hr
    rw [Polynomial.coeff_mul]
    apply Finset.sum_eq_zero
    rintro ⟨a, b⟩ hab
    have hab' : a + b = r := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    by_cases ha : d₁ < a
    · rw [hp a ha, zero_mul]
    · rw [hq b (by omega), mul_zero]
  · rw [Polynomial.coeff_mul]
    rw [Finset.sum_eq_single (d₁, d₂)]
    · rintro ⟨a, b⟩ hab hne
      have hab' : a + b = d₁ + d₂ := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
      by_cases ha : d₁ < a
      · rw [hp a ha, zero_mul]
      · have hb : d₂ < b := by
          have : a ≠ d₁ := by
            intro heq; apply hne; ext
            · exact heq
            · omega
          omega
        rw [hq b hb, mul_zero]
    · intro hmem
      have hmem' : (d₁, d₂) ∈ Finset.HasAntidiagonal.antidiagonal (d₁ + d₂) :=
        Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
      exact absurd hmem' hmem

lemma coeff_linear_pow {R : Type*} [CommRing R] (u w : R) (k : ℕ) :
    (∀ r > k, ((Polynomial.C u + Polynomial.C w * Polynomial.X) ^ k).coeff r = 0) ∧
      ((Polynomial.C u + Polynomial.C w * Polynomial.X) ^ k).coeff k = w ^ k := by
  induction k with
  | zero =>
    refine ⟨fun r hr => ?_, by simp⟩
    simp [Polynomial.coeff_one, Nat.ne_of_gt hr]
  | succ k ih =>
    have h1 : (∀ r > 1, (Polynomial.C u + Polynomial.C w * Polynomial.X).coeff r = 0) ∧
        (Polynomial.C u + Polynomial.C w * Polynomial.X).coeff 1 = w := by
      refine ⟨fun r hr => ?_, ?_⟩
      · rw [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul, Polynomial.coeff_X]
        have hr0 : r ≠ 0 := by omega
        have hr1 : 1 ≠ r := by omega
        simp [hr0, hr1]
      · simp
    rw [pow_succ]
    have hmul := coeff_mul_of_coeff_eq_zero_gt ih.1 h1.1
    exact ⟨hmul.1, by rw [hmul.2, ih.2, h1.2, pow_succ]⟩

lemma coeff_prod_linear_pow {ι R : Type*} [CommRing R] (s : Finset ι) (u w : ι → R) (e : ι → ℕ) :
    (∀ r > ∑ i ∈ s, e i,
      (∏ i ∈ s, (Polynomial.C (u i) + Polynomial.C (w i) * Polynomial.X) ^ e i).coeff r = 0) ∧
    (∏ i ∈ s, (Polynomial.C (u i) + Polynomial.C (w i) * Polynomial.X) ^ e i).coeff (∑ i ∈ s, e i) =
      ∏ i ∈ s, (w i) ^ e i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun r hr => ?_, by simp⟩
    simp only [Finset.sum_empty] at hr
    simp [Polynomial.coeff_one, Nat.ne_of_gt hr]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.prod_insert ha]
    have h1 := coeff_linear_pow (u a) (w a) (e a)
    have hmul := coeff_mul_of_coeff_eq_zero_gt h1.1 ih.1
    exact ⟨hmul.1, by rw [hmul.2, h1.2, ih.2]⟩

lemma isIntegral_of_subalgebra_le_integralClosure {R B : Type*} [CommRing R] [CommRing B]
    [Algebra R B] (T S' : Subalgebra R B) (hST : ∀ s : S', IsIntegral T (s : B))
    {x : B} (hx : IsIntegral S' x) : IsIntegral T x := by
  let ιS : S' →+* integralClosure T B :=
    { toFun := fun s => ⟨s.1, hST s⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hmem : IsIntegral (integralClosure T B) x := by
    rcases hx with ⟨p, hpm, hpr⟩
    exact ⟨p.map ιS, hpm.map ιS, by rw [Polynomial.eval₂_map]; exact hpr⟩
  exact isIntegral_trans (R := T) (A := integralClosure T B) (B := B) x hmem

lemma graded_noether_normalization_aux {n : ℕ} (J : Ideal (MvPolynomial (Fin (n + 1)) ℂ))
    (hJ_hom : IsHomogeneousIdeal J) (hJ_ne : J ≠ ⊤) :
    ∀ (m : ℕ) (y : Fin m → MvPolynomial (Fin (n + 1)) ℂ),
      (∀ i, (y i).IsHomogeneous 1) →
      ∃ (k : ℕ) (L : Fin k → MvPolynomial (Fin (n + 1)) ℂ),
        (∀ j, (L j).IsHomogeneous 1) ∧
        Function.Injective ((Ideal.Quotient.mk J).comp (MvPolynomial.aeval (R := ℂ) L).toRingHom) ∧
        ∀ i : Fin m, IsIntegral (Algebra.adjoin ℂ (Set.range (Ideal.Quotient.mk J ∘ L)))
          (Ideal.Quotient.mk J (y i)) := by
  intro m
  induction m with
  | zero =>
    intro y _
    refine ⟨0, Fin.elim0, fun j => Fin.elim0 j, ?_, fun i => Fin.elim0 i⟩
    rw [injective_iff_map_eq_zero]
    intro F hF
    have hF_eq : F = MvPolynomial.C (MvPolynomial.coeff 0 F) := by
      ext s
      have hs : s = 0 := by ext i; exact Fin.elim0 i
      subst hs
      simp
    rw [hF_eq] at hF ⊢
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C,
      Ideal.Quotient.eq_zero_iff_mem] at hF
    have hc0 : MvPolynomial.coeff 0 F = 0 := by
      by_contra hc
      have hu : IsUnit (MvPolynomial.C (MvPolynomial.coeff 0 F) : MvPolynomial (Fin (n + 1)) ℂ) :=
        (Ne.isUnit hc).map MvPolynomial.C
      exact hJ_ne (Ideal.eq_top_of_isUnit_mem J hF hu)
    rw [hc0, map_zero]
  | succ m ih =>
    intro y hy
    by_cases hinj : Function.Injective ((Ideal.Quotient.mk J).comp (MvPolynomial.aeval (R := ℂ) y).toRingHom)
    · refine ⟨m + 1, y, hy, hinj, fun i => ?_⟩
      let T := Algebra.adjoin ℂ (Set.range (Ideal.Quotient.mk J ∘ y))
      have hmem : Ideal.Quotient.mk J (y i) ∈ T :=
        Algebra.subset_adjoin ⟨i, rfl⟩
      exact isIntegral_algebraMap (x := (⟨Ideal.Quotient.mk J (y i), hmem⟩ : T))
    · rw [injective_iff_map_eq_zero] at hinj
      push Not at hinj
      obtain ⟨F, hF_zero, hF_ne⟩ := hinj
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Ideal.Quotient.eq_zero_iff_mem] at hF_zero
      have hD_ex : ∃ D : ℕ, MvPolynomial.homogeneousComponent D F ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hF_ne
        rw [← MvPolynomial.sum_homogeneousComponent F]
        exact Finset.sum_eq_zero fun d _ => hall d
      obtain ⟨D, hFD_ne⟩ := hD_ex
      set FD := MvPolynomial.homogeneousComponent D F
      have hFD_hom : FD.IsHomogeneous D := MvPolynomial.homogeneousComponent_isHomogeneous D F
      have hFD_J : MvPolynomial.aeval y FD ∈ J := by
        rw [← aeval_homogeneousComponent_linear hy F D]
        exact hJ_hom _ hF_zero D
      have hD_pos : 0 < D := by
        by_contra hD0
        have hD0' : D = 0 := by omega
        subst hD0'
        have hFD_C : FD = MvPolynomial.C (MvPolynomial.coeff 0 F) :=
          MvPolynomial.homogeneousComponent_zero F
        rw [hFD_C] at hFD_J hFD_ne
        have hc_ne : MvPolynomial.coeff 0 F ≠ 0 := by
          intro hc; apply hFD_ne; rw [hc, map_zero]
        have hu : IsUnit (MvPolynomial.aeval y (MvPolynomial.C (MvPolynomial.coeff 0 F))) := by
          rw [MvPolynomial.aeval_C]
          exact (Ne.isUnit hc_ne).map (algebraMap ℂ _)
        exact hJ_ne (Ideal.eq_top_of_isUnit_mem J hFD_J hu)
      obtain ⟨a, ha⟩ := exists_eval_ne_zero_of_ne_zero hFD_ne
      have ha_ne0 : ∃ i₀ : Fin (m + 1), a i₀ ≠ 0 := by
        by_contra h0
        push Not at h0
        have ha0 : a = 0 := funext h0
        rw [ha0] at ha
        have hzero : MvPolynomial.eval (0 : Fin (m + 1) → ℂ) FD = 0 := by
          have := homogeneous_eval_smul hFD_hom (0 : ℂ) (0 : Fin (m + 1) → ℂ)
          simpa [zero_pow (Nat.ne_of_gt hD_pos)] using this
        exact ha hzero
      obtain ⟨i₀, hi₀⟩ := ha_ne0
      let b : Fin (m + 1) → ℂ := (a i₀)⁻¹ • a
      have hbi₀ : b i₀ = 1 := by simp [b, inv_mul_cancel₀ hi₀]
      have hFb_ne : MvPolynomial.eval b FD ≠ 0 := by
        rw [homogeneous_eval_smul hFD_hom]
        exact mul_ne_zero (pow_ne_zero D (inv_ne_zero hi₀)) ha
      let z : Fin (m + 1) → MvPolynomial (Fin (n + 1)) ℂ :=
        fun i => y i - MvPolynomial.C (b i) * y i₀
      have hz_hom : ∀ i, (z i).IsHomogeneous 1 := fun i => by
        have h1 : (MvPolynomial.C (b i) * y i₀).IsHomogeneous 1 := by
          simpa [zero_add] using (MvPolynomial.isHomogeneous_C _ (b i)).mul (hy i₀)
        exact (hy i).sub h1
      let y' : Fin m → MvPolynomial (Fin (n + 1)) ℂ := fun j => z (i₀.succAbove j)
      have hy'_hom : ∀ j, (y' j).IsHomogeneous 1 := fun j => hz_hom (i₀.succAbove j)
      obtain ⟨k, L, hL_hom, hL_inj, hL_int⟩ := ih y' hy'_hom
      refine ⟨k, L, hL_hom, hL_inj, ?_⟩
      let B := MvPolynomial (Fin (n + 1)) ℂ ⧸ J
      let T : Subalgebra ℂ B := Algebra.adjoin ℂ (Set.range (Ideal.Quotient.mk J ∘ L))
      let S' : Subalgebra ℂ B := Algebra.adjoin ℂ (Set.range (Ideal.Quotient.mk J ∘ y'))
      have hz_mem_S' : ∀ i, Ideal.Quotient.mk J (z i) ∈ S' := by
        intro i
        by_cases hi : i = i₀
        · rw [hi]
          have hz0 : z i₀ = 0 := by simp [z, hbi₀]
          rw [hz0, map_zero]
          exact S'.zero_mem
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
          exact Algebra.subset_adjoin ⟨j, rfl⟩
      have hyi₀_int_S' : IsIntegral S' (Ideal.Quotient.mk J (y i₀)) := by
        let v : Fin (m + 1) → S'[X] := fun i =>
          Polynomial.C ⟨Ideal.Quotient.mk J (z i), hz_mem_S' i⟩ +
            Polynomial.C (algebraMap ℂ S' (b i)) * Polynomial.X
        let P : S'[X] := MvPolynomial.aeval v FD
        let c0 : ℂ := MvPolynomial.eval b FD
        let P' : S'[X] := Polynomial.C (algebraMap ℂ S' c0⁻¹) * P
        have hP_coeff : (∀ r > D, P.coeff r = 0) ∧ P.coeff D = algebraMap ℂ S' c0 := by
          have hP_sum : P = ∑ s ∈ FD.support,
              Polynomial.C (algebraMap ℂ S' (MvPolynomial.coeff s FD)) *
                ∏ i ∈ s.support, (Polynomial.C ⟨Ideal.Quotient.mk J (z i), hz_mem_S' i⟩ +
                  Polynomial.C (algebraMap ℂ S' (b i)) * Polynomial.X) ^ s i := by
            dsimp only [P]
            conv_lhs => rw [FD.as_sum, map_sum]
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, Finsupp.prod, map_prod]
            congr 1
            exact Finset.prod_congr rfl fun i _ => by rw [map_pow, MvPolynomial.aeval_X]
          rw [hP_sum]
          constructor
          · intro r hr
            rw [Polynomial.finsetSum_coeff]
            apply Finset.sum_eq_zero
            intro s hs
            have hdeg : ∑ i ∈ s.support, s i = D := by
              simpa [Finsupp.weight_apply, Finsupp.sum] using hFD_hom (MvPolynomial.mem_support_iff.mp hs)
            rw [Polynomial.coeff_C_mul]
            have h0 := (coeff_prod_linear_pow s.support
              (fun i => (⟨Ideal.Quotient.mk J (z i), hz_mem_S' i⟩ : S'))
              (fun i => algebraMap ℂ S' (b i)) s).1 r (by omega)
            rw [h0, mul_zero]
          · rw [Polynomial.finsetSum_coeff]
            have hc0_eq : algebraMap ℂ S' c0 =
                ∑ s ∈ FD.support, algebraMap ℂ S' (MvPolynomial.coeff s FD) *
                  ∏ i ∈ s.support, (algebraMap ℂ S' (b i)) ^ s i := by
              dsimp only [c0]
              rw [MvPolynomial.eval_eq', map_sum]
              refine Finset.sum_congr rfl fun s _ => ?_
              rw [map_mul, map_prod]
              congr 1
              rw [← Finset.prod_subset (Finset.subset_univ s.support)]
              · exact Finset.prod_congr rfl fun i _ => map_pow _ _ _
              · intro i _ hi
                rw [Finsupp.notMem_support_iff.mp hi, pow_zero, map_one]
            rw [hc0_eq]
            refine Finset.sum_congr rfl fun s hs => ?_
            have hdeg : ∑ i ∈ s.support, s i = D := by
              simpa [Finsupp.weight_apply, Finsupp.sum] using hFD_hom (MvPolynomial.mem_support_iff.mp hs)
            rw [Polynomial.coeff_C_mul, ← hdeg]
            congr 1
            exact (coeff_prod_linear_pow s.support
              (fun i => (⟨Ideal.Quotient.mk J (z i), hz_mem_S' i⟩ : S'))
              (fun i => algebraMap ℂ S' (b i)) s).2
        have hP'_monic : P'.Monic := by
          haveI : Nontrivial B := Ideal.Quotient.nontrivial_iff.mpr hJ_ne
          have h10 : (1 : S') ≠ 0 := fun h => one_ne_zero (congr_arg Subtype.val h)
          have hP'_gt : ∀ r > D, P'.coeff r = 0 := fun r hr => by
            simp [P', Polynomial.coeff_C_mul, hP_coeff.1 r hr]
          have hP'_D : P'.coeff D = 1 := by
            simp only [P', Polynomial.coeff_C_mul, hP_coeff.2, ← map_mul]
            rw [show c0⁻¹ * c0 = 1 from inv_mul_cancel₀ hFb_ne, map_one]
          have hdeg : P'.natDegree = D := by
            apply le_antisymm
            · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hP'_gt
            · exact Polynomial.le_natDegree_of_ne_zero (by rw [hP'_D]; exact h10)
          rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hP'_D]
        have hP'_root : Polynomial.aeval (Ideal.Quotient.mk J (y i₀)) P' = 0 := by
          have hP_root : Polynomial.aeval (Ideal.Quotient.mk J (y i₀)) P = 0 := by
            let φ : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] B :=
              ((Polynomial.aeval (Ideal.Quotient.mk J (y i₀))).restrictScalars ℂ).comp
                (MvPolynomial.aeval v)
            change φ FD = 0
            have hφ_eq : φ = (Ideal.Quotient.mkₐ ℂ J).comp (MvPolynomial.aeval y) := by
              apply MvPolynomial.algHom_ext
              intro i
              simp only [φ, AlgHom.comp_apply, AlgHom.coe_restrictScalars', MvPolynomial.aeval_X,
                v, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
                Ideal.Quotient.mkₐ_eq_mk]
              change Ideal.Quotient.mk J (z i) +
                (algebraMap ℂ B (b i)) * Ideal.Quotient.mk J (y i₀) = Ideal.Quotient.mk J (y i)
              have : algebraMap ℂ B (b i) = Ideal.Quotient.mk J (MvPolynomial.C (b i)) := rfl
              rw [this, ← map_mul, ← map_add]
              congr 1
              simp [z]
            rw [hφ_eq]
            simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
            exact Ideal.Quotient.eq_zero_iff_mem.mpr hFD_J
          simp [P', hP_root]
        exact ⟨P', hP'_monic, hP'_root⟩
      have hS'_int_T : ∀ s : S', IsIntegral T (s : B) := by
        intro ⟨s, hs⟩
        have hle : S' ≤ (integralClosure T B).restrictScalars ℂ := by
          refine Algebra.adjoin_le ?_
          rintro _ ⟨j, rfl⟩
          exact hL_int j
        exact hle hs
      have hyi₀_int_T : IsIntegral T (Ideal.Quotient.mk J (y i₀)) :=
        isIntegral_of_subalgebra_le_integralClosure T S' hS'_int_T hyi₀_int_S'
      intro i
      have hy_eq : Ideal.Quotient.mk J (y i) = Ideal.Quotient.mk J (z i) +
          (algebraMap T B (algebraMap ℂ T (b i))) * Ideal.Quotient.mk J (y i₀) := by
        have h1 : (algebraMap T B (algebraMap ℂ T (b i))) * Ideal.Quotient.mk J (y i₀) =
            Ideal.Quotient.mk J (MvPolynomial.C (b i) * y i₀) := by
          change Ideal.Quotient.mk J (MvPolynomial.C (b i)) * Ideal.Quotient.mk J (y i₀) =
            Ideal.Quotient.mk J (MvPolynomial.C (b i) * y i₀)
          rw [map_mul]
        rw [h1, ← map_add]
        congr 1
        simp [z]
      change IsIntegral T (Ideal.Quotient.mk J (y i))
      rw [hy_eq]
      exact (hS'_int_T ⟨Ideal.Quotient.mk J (z i), hz_mem_S' i⟩).add
        (isIntegral_algebraMap.mul hyi₀_int_T)

lemma exists_degree_surj_of_integral {n k : ℕ}
    (J : Ideal (MvPolynomial (Fin (n + 1)) ℂ))
    (hJ_hom : IsHomogeneousIdeal J) (hJ_ne : J ≠ ⊤)
    (L : Fin k → MvPolynomial (Fin (n + 1)) ℂ) (hL_hom : ∀ j, (L j).IsHomogeneous 1)
    (hint : ∀ i : Fin (n + 1),
      IsIntegral (Algebra.adjoin ℂ (Set.range (Ideal.Quotient.mk J ∘ L)))
        (Ideal.Quotient.mk J (MvPolynomial.X i))) :
    ∃ N : ℕ, 0 < N ∧
      ∀ f : MvPolynomial (Fin (n + 1)) ℂ, f.IsHomogeneous N →
        ∃ (h : MvPolynomial (Fin (n + 1)) ℂ) (q : Fin k → MvPolynomial (Fin (n + 1)) ℂ),
          h ∈ J ∧ (∀ j, (q j).IsHomogeneous (N - 1)) ∧ f = h + ∑ j, L j * q j := by
  let B := MvPolynomial (Fin (n + 1)) ℂ ⧸ J
  let T : Subalgebra ℂ B := Algebra.adjoin ℂ (Set.range (Ideal.Quotient.mk J ∘ L))
  have hT_range : ∀ t : T, ∃ Q : MvPolynomial (Fin k) ℂ,
      (t : B) = Ideal.Quotient.mk J (MvPolynomial.aeval L Q) := by
    intro ⟨t, ht⟩
    have hle : T ≤ ((Ideal.Quotient.mkₐ ℂ J).comp (MvPolynomial.aeval L)).range := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨j, rfl⟩
      exact ⟨MvPolynomial.X j, by simp⟩
    obtain ⟨Q, hQ⟩ := hle ht
    exact ⟨Q, hQ.symm⟩
  have haeval_decomp : ∀ (s : ℕ), 0 < s → ∀ Q : MvPolynomial (Fin k) ℂ, Q.IsHomogeneous s →
      ∃ q : Fin k → MvPolynomial (Fin (n + 1)) ℂ,
        (∀ j, (q j).IsHomogeneous (s - 1)) ∧ MvPolynomial.aeval L Q = ∑ j, L j * q j := by
    intro s hs Q hQ
    have hmon : ∀ m : Fin k →₀ ℕ, m.sum (fun _ e => e) = s →
        ∀ c : ℂ, ∃ q : Fin k → MvPolynomial (Fin (n + 1)) ℂ,
          (∀ j, (q j).IsHomogeneous (s - 1)) ∧
          MvPolynomial.aeval L (MvPolynomial.monomial m c) = ∑ j, L j * q j := by
      intro m hm c
      have hm_ne : m ≠ 0 := by
        intro h0; subst h0; simp at hm; omega
      obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin k, 0 < m j₀ := by
        by_contra h
        push Not at h
        apply hm_ne
        ext j; exact Nat.eq_zero_of_le_zero (h j)
      let m' : Fin k →₀ ℕ := m - Finsupp.single j₀ 1
      have hm_eq : m = Finsupp.single j₀ 1 + m' := by
        ext j
        by_cases hj : j = j₀
        · subst hj; simp only [m', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
        · simp [m', hj]
      have hm'_deg : m'.sum (fun _ e => e) = s - 1 := by
        have hadd : (Finsupp.single j₀ 1 + m').sum (fun _ e => e) =
            (Finsupp.single j₀ 1).sum (fun _ e => e) + m'.sum (fun _ e => e) :=
          Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
        rw [← hm_eq, hm, Finsupp.sum_single_index rfl] at hadd
        omega
      let q : Fin k → MvPolynomial (Fin (n + 1)) ℂ := fun j =>
        if j = j₀ then MvPolynomial.aeval L (MvPolynomial.monomial m' c) else 0
      refine ⟨q, fun j => ?_, ?_⟩
      · dsimp only [q]
        split_ifs
        · exact isHomogeneous_aeval_linear hL_hom
            (MvPolynomial.isHomogeneous_monomial c hm'_deg)
        · exact MvPolynomial.isHomogeneous_zero _ _ _
      · rw [Finset.sum_eq_single j₀]
        · simp only [q, if_true]
          have hsplit : MvPolynomial.monomial m c =
              MvPolynomial.X j₀ * MvPolynomial.monomial m' c := by
            rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, ← hm_eq]
          rw [hsplit, map_mul, MvPolynomial.aeval_X]
        · intro j _ hne; simp [q, hne]
        · intro h; exact absurd (Finset.mem_univ j₀) h
    classical
    have hsum_rec : ∀ (S : Finset (Fin k →₀ ℕ)),
        (∀ m ∈ S, m.sum (fun _ e => e) = s) →
        ∃ q : Fin k → MvPolynomial (Fin (n + 1)) ℂ,
          (∀ j, (q j).IsHomogeneous (s - 1)) ∧
          ∑ m ∈ S, MvPolynomial.aeval L (MvPolynomial.monomial m (MvPolynomial.coeff m Q)) =
            ∑ j, L j * q j := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro _
        exact ⟨0, fun _ => MvPolynomial.isHomogeneous_zero _ _ _, by simp⟩
      | insert a S ha ihS =>
        intro hS
        obtain ⟨q₁, hq₁_hom, hq₁_eq⟩ := hmon a (hS a (Finset.mem_insert_self a S))
          (MvPolynomial.coeff a Q)
        obtain ⟨q₂, hq₂_hom, hq₂_eq⟩ := ihS (fun m hm => hS m (Finset.mem_insert_of_mem hm))
        refine ⟨q₁ + q₂, fun j => (hq₁_hom j).add (hq₂_hom j), ?_⟩
        rw [Finset.sum_insert ha, hq₁_eq, hq₂_eq, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by simp [mul_add]
    obtain ⟨q, hq_hom, hq_eq⟩ := hsum_rec Q.support (fun m hm => by
      simpa [Finsupp.weight_apply] using hQ (MvPolynomial.mem_support_iff.mp hm))
    exact ⟨q, hq_hom, by rw [Q.as_sum, map_sum, hq_eq]⟩
  have hpow : ∀ i : Fin (n + 1), ∃ (d : ℕ), 0 < d ∧
      ∃ (h : MvPolynomial (Fin (n + 1)) ℂ) (q : Fin k → MvPolynomial (Fin (n + 1)) ℂ),
        h ∈ J ∧ (∀ j, (q j).IsHomogeneous (d - 1)) ∧
        (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) ℂ) ^ d = h + ∑ j, L j * q j := by
    intro i
    obtain ⟨p, hpm, hpr⟩ := hint i
    set d := p.natDegree
    have hd_pos : 0 < d := by
      by_contra hd0
      have hd0' : d = 0 := by omega
      have hp1 : p = 1 := Polynomial.eq_one_of_monic_natDegree_zero hpm hd0'
      rw [hp1, Polynomial.eval₂_one] at hpr
      have h1J : (1 : MvPolynomial (Fin (n + 1)) ℂ) ∈ J := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_one]; exact hpr
      exact hJ_ne (Ideal.eq_top_of_isUnit_mem J h1J isUnit_one)
    choose Q hQ using fun r : Fin d => hT_range (p.coeff r.1)
    have hrel_J : (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) ℂ) ^ d +
        ∑ r : Fin d, MvPolynomial.aeval L (Q r) * (MvPolynomial.X i) ^ r.1 ∈ J := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_add, map_pow, map_sum]
      have hp_eq : p = Polynomial.X ^ d + ∑ r ∈ Finset.range d, Polynomial.C (p.coeff r) * Polynomial.X ^ r := by
        conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
        rw [Finset.sum_range_succ, hpm.coeff_natDegree, map_one, one_mul]
        abel
      have hpr' := hpr
      rw [hp_eq, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum] at hpr'
      rw [← hpr']
      congr 1
      rw [Finset.sum_fin_eq_sum_range]
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [Finset.mem_range] at hr
      simp only [hr, dite_true, map_mul, map_pow, Polynomial.eval₂_mul, Polynomial.eval₂_C,
        Polynomial.eval₂_X_pow]
      rw [← hQ ⟨r, hr⟩]
      rfl
    have hrel_hom := hJ_hom _ hrel_J d
    rw [map_add, MvPolynomial.homogeneousComponent_eq_self
      (by simpa [mul_one] using (MvPolynomial.isHomogeneous_X ℂ i).pow d), map_sum] at hrel_hom
    have hterm : ∀ r : Fin d, ∃ q : Fin k → MvPolynomial (Fin (n + 1)) ℂ,
        (∀ j, (q j).IsHomogeneous (d - 1)) ∧
        MvPolynomial.homogeneousComponent d (MvPolynomial.aeval L (Q r) * MvPolynomial.X i ^ r.1) =
          ∑ j, L j * q j := by
      intro r
      have hcomp : MvPolynomial.homogeneousComponent d (MvPolynomial.aeval L (Q r) * MvPolynomial.X i ^ r.1) =
          MvPolynomial.aeval L (MvPolynomial.homogeneousComponent (d - r.1) (Q r)) * MvPolynomial.X i ^ r.1 := by
        rw [← aeval_homogeneousComponent_linear hL_hom]
        set g := MvPolynomial.aeval L (Q r)
        conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent g, Finset.sum_mul, map_sum]
        by_cases hle : d - r.1 ≤ g.totalDegree
        · rw [Finset.sum_eq_single (d - r.1)]
          · have hhom : (MvPolynomial.homogeneousComponent (d - r.1) g * MvPolynomial.X i ^ r.1).IsHomogeneous d := by
              have h1 := (MvPolynomial.homogeneousComponent_isHomogeneous (d - r.1) g).mul
                (by simpa [mul_one] using (MvPolynomial.isHomogeneous_X ℂ i).pow r.1)
              have hsub : d - r.1 + r.1 = d := Nat.sub_add_cancel (le_of_lt r.2)
              rwa [hsub] at h1
            exact MvPolynomial.homogeneousComponent_eq_self hhom
          · intro s _ hne
            have hhom := (MvPolynomial.homogeneousComponent_isHomogeneous s g).mul
              (by simpa [mul_one] using (MvPolynomial.isHomogeneous_X ℂ i).pow r.1)
            have hne' : d ≠ s + r.1 := by have := r.2; omega
            rw [MvPolynomial.homogeneousComponent_of_mem hhom, if_neg hne']
          · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
        · rw [MvPolynomial.homogeneousComponent_eq_zero (d - r.1) g (by omega), zero_mul]
          apply Finset.sum_eq_zero
          intro s hs
          rw [Finset.mem_range] at hs
          have hhom := (MvPolynomial.homogeneousComponent_isHomogeneous s g).mul
            (by simpa [mul_one] using (MvPolynomial.isHomogeneous_X ℂ i).pow r.1)
          have hne' : d ≠ s + r.1 := by have := r.2; omega
          rw [MvPolynomial.homogeneousComponent_of_mem hhom, if_neg hne']
      rw [hcomp]
      obtain ⟨q, hq_hom, hq_eq⟩ := haeval_decomp (d - r.1) (by omega)
        (MvPolynomial.homogeneousComponent (d - r.1) (Q r))
        (MvPolynomial.homogeneousComponent_isHomogeneous _ _)
      refine ⟨fun j => q j * MvPolynomial.X i ^ r.1, fun j => ?_, ?_⟩
      · have h1 := (hq_hom j).mul (by simpa [mul_one] using (MvPolynomial.isHomogeneous_X ℂ i).pow r.1)
        have hsub : d - r.1 - 1 + r.1 = d - 1 := by omega
        rwa [hsub] at h1
      · rw [hq_eq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
    choose qr hqr_hom hqr_eq using hterm
    refine ⟨d, hd_pos, MvPolynomial.X i ^ d + ∑ r : Fin d,
      MvPolynomial.homogeneousComponent d (MvPolynomial.aeval L (Q r) * MvPolynomial.X i ^ r.1),
      fun j => -(∑ r : Fin d, qr r j), hrel_hom, fun j => ?_, ?_⟩
    · exact (MvPolynomial.IsHomogeneous.sum _ _ _ fun r _ => hqr_hom r j).neg
    · have hsum_eq : ∑ j, L j * -(∑ r : Fin d, qr r j) =
          -(∑ r : Fin d, ∑ j, L j * qr r j) := by
        simp only [mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
        rw [Finset.sum_comm]
      rw [hsum_eq]
      simp_rw [← hqr_eq]
      ring
  choose di hdi_pos hi qi hhi_J hqi_hom hxi_eq using hpow
  let N := ∑ i : Fin (n + 1), di i
  have hN_pos : 0 < N := by
    calc 0 < di 0 := hdi_pos 0
      _ ≤ ∑ i : Fin (n + 1), di i := Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ 0)
  refine ⟨N, hN_pos, ?_⟩
  have hmonN : ∀ m : Fin (n + 1) →₀ ℕ, m.sum (fun _ e => e) = N → ∀ c : ℂ,
      ∃ (h : MvPolynomial (Fin (n + 1)) ℂ) (q : Fin k → MvPolynomial (Fin (n + 1)) ℂ),
        h ∈ J ∧ (∀ j, (q j).IsHomogeneous (N - 1)) ∧
        MvPolynomial.monomial m c = h + ∑ j, L j * q j := by
    intro m hm c
    have hex : ∃ i : Fin (n + 1), di i ≤ m i := by
      by_contra hall
      push Not at hall
      have hlt : ∑ i : Fin (n + 1), m i < ∑ i : Fin (n + 1), di i :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => hall i
      have hm_eq : m.sum (fun _ e => e) = ∑ i : Fin (n + 1), m i :=
        Finsupp.sum_fintype _ _ (fun _ => rfl)
      omega
    obtain ⟨i₀, hi₀⟩ := hex
    let m' : Fin (n + 1) →₀ ℕ := m - Finsupp.single i₀ (di i₀)
    have hm_eq : m = Finsupp.single i₀ (di i₀) + m' := by
      ext i
      by_cases h : i = i₀
      · subst h; simp only [m', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
      · simp [m', h]
    have hm'_deg : m'.sum (fun _ e => e) = N - di i₀ := by
      have hadd : (Finsupp.single i₀ (di i₀) + m').sum (fun _ e => e) =
          (Finsupp.single i₀ (di i₀)).sum (fun _ e => e) + m'.sum (fun _ e => e) :=
        Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
      rw [← hm_eq, hm, Finsupp.sum_single_index rfl] at hadd
      omega
    have hsplit : MvPolynomial.monomial m c =
        (MvPolynomial.X i₀ : MvPolynomial (Fin (n + 1)) ℂ) ^ di i₀ *
          MvPolynomial.monomial m' c := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, one_mul, ← hm_eq]
    rw [hsplit, hxi_eq i₀, add_mul, Finset.sum_mul]
    refine ⟨hi i₀ * MvPolynomial.monomial m' c,
      fun j => qi i₀ j * MvPolynomial.monomial m' c,
      J.mul_mem_right _ (hhi_J i₀), fun j => ?_, ?_⟩
    · have h1 := (hqi_hom i₀ j).mul (MvPolynomial.isHomogeneous_monomial c hm'_deg)
      have hle : di i₀ ≤ N :=
        Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ i₀)
      have hsub : di i₀ - 1 + (N - di i₀) = N - 1 := by
        have := hdi_pos i₀; omega
      rwa [hsub] at h1
    · congr 1
      refine Finset.sum_congr rfl fun j _ => by ring
  intro f hf
  classical
  have hsum_rec : ∀ (S : Finset (Fin (n + 1) →₀ ℕ)),
      (∀ m ∈ S, m.sum (fun _ e => e) = N) →
      ∃ (h : MvPolynomial (Fin (n + 1)) ℂ) (q : Fin k → MvPolynomial (Fin (n + 1)) ℂ),
        h ∈ J ∧ (∀ j, (q j).IsHomogeneous (N - 1)) ∧
        ∑ m ∈ S, MvPolynomial.monomial m (MvPolynomial.coeff m f) = h + ∑ j, L j * q j := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨0, 0, J.zero_mem, fun _ => MvPolynomial.isHomogeneous_zero _ _ _, by simp⟩
    | insert a S ha ihS =>
      intro hS
      obtain ⟨h₁, q₁, hh₁, hq₁, heq₁⟩ := hmonN a (hS a (Finset.mem_insert_self a S))
        (MvPolynomial.coeff a f)
      obtain ⟨h₂, q₂, hh₂, hq₂, heq₂⟩ := ihS (fun m hm => hS m (Finset.mem_insert_of_mem hm))
      refine ⟨h₁ + h₂, q₁ + q₂, J.add_mem hh₁ hh₂, fun j => (hq₁ j).add (hq₂ j), ?_⟩
      rw [Finset.sum_insert ha, heq₁, heq₂]
      have : ∑ j, L j * (q₁ + q₂) j = (∑ j, L j * q₁ j) + ∑ j, L j * q₂ j := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by simp [mul_add]
      rw [this]; ring
  obtain ⟨h, q, hh, hq, heq⟩ := hsum_rec f.support (fun m hm => by
    simpa [Finsupp.weight_apply] using hf (MvPolynomial.mem_support_iff.mp hm))
  exact ⟨h, q, hh, hq, by rw [f.as_sum, heq]⟩

end HomogeneousAndNoether


section ValuationAndNakayama

lemma isIntegrallyClosed_mvPolynomial_fin (R : Type*) [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] : ∀ k : ℕ, IsIntegrallyClosed (MvPolynomial (Fin k) R) := by
  intro k
  induction k with
  | zero =>
    exact IsIntegrallyClosed.of_equiv (MvPolynomial.isEmptyRingEquiv R (Fin 0)).symm
  | succ k ih =>
    haveI : IsIntegrallyClosed (MvPolynomial (Fin k) R) := ih
    exact IsIntegrallyClosed.of_equiv (MvPolynomial.finSuccEquiv R k).symm.toRingEquiv

lemma valuationSubring_exists_gcd {F : Type*} [Field F] (O : ValuationSubring F)
    (s : Finset O) (hs : s.Nonempty) :
    ∃ a ∈ s, ∀ b ∈ s, ∃ c : O, b = a * c := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert x s hx ih =>
    by_cases hse : s.Nonempty
    · obtain ⟨a, ha, hadvd⟩ := ih hse
      by_cases hx0 : x = 0
      · refine ⟨a, Finset.mem_insert_of_mem ha, fun b hb => ?_⟩
        rcases Finset.mem_insert.mp hb with rfl | hbs
        · exact ⟨0, by simp [hx0]⟩
        · exact hadvd b hbs
      · by_cases ha0 : a = 0
        · refine ⟨x, Finset.mem_insert_self x s, fun b hb => ?_⟩
          rcases Finset.mem_insert.mp hb with rfl | hbs
          · exact ⟨1, by simp⟩
          · obtain ⟨c, hc⟩ := hadvd b hbs
            rw [ha0, zero_mul] at hc
            exact ⟨0, by simp [hc]⟩
        · have hxK : (x : F) ≠ 0 := by intro h; exact hx0 (Subtype.ext h)
          have haK : (a : F) ≠ 0 := by intro h; exact ha0 (Subtype.ext h)
          rcases O.mem_or_inv_mem ((a : F) / (x : F)) with h1 | h2
          · refine ⟨x, Finset.mem_insert_self x s, fun b hb => ?_⟩
            rcases Finset.mem_insert.mp hb with hbx | hbs
            · subst hbx; exact ⟨1, by simp⟩
            · obtain ⟨c, hc⟩ := hadvd b hbs
              refine ⟨⟨(a : F) / (x : F), h1⟩ * c, ?_⟩
              apply Subtype.ext
              rw [hc]
              change (a : F) * (c : F) = (x : F) * (((a : F) / (x : F)) * (c : F))
              field_simp [hxK]
          · have h2' : (x : F) / (a : F) ∈ O := by simpa [inv_div] using h2
            refine ⟨a, Finset.mem_insert_of_mem ha, fun b hb => ?_⟩
            rcases Finset.mem_insert.mp hb with hbx | hbs
            · rw [hbx]
              refine ⟨⟨(x : F) / (a : F), h2'⟩, ?_⟩
              apply Subtype.ext
              change (x : F) = (a : F) * ((x : F) / (a : F))
              field_simp [haK]
            · exact hadvd b hbs
    · rw [Finset.not_nonempty_iff_eq_empty] at hse
      subst hse
      exact ⟨x, Finset.mem_singleton_self x, fun b hb => by
        rw [Finset.mem_singleton.mp hb]; exact ⟨1, by simp⟩⟩

lemma finsupp_exists_split_degree {n : ℕ} (m : Fin (n + 1) →₀ ℕ) {N : ℕ}
    (hN : N ≤ m.sum (fun _ e => e)) :
    ∃ m₁ m₂ : Fin (n + 1) →₀ ℕ, m = m₁ + m₂ ∧ m₁.sum (fun _ e => e) = N := by
  induction N generalizing m with
  | zero =>
    exact ⟨0, m, by simp, by simp⟩
  | succ N ih =>
    have hm_ne : m ≠ 0 := by
      intro h0; subst h0; simp at hN
    obtain ⟨i, hi⟩ : ∃ i, 0 < m i := by
      by_contra h; push Not at h; apply hm_ne; ext j; exact Nat.eq_zero_of_le_zero (h j)
    let m' := m - Finsupp.single i 1
    have hm_eq : m = Finsupp.single i 1 + m' := by
      ext j
      by_cases hj : j = i
      · subst hj; simp only [m', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
      · simp [m', hj]
    have hm'_deg : m'.sum (fun _ e => e) + 1 = m.sum (fun _ e => e) := by
      have hadd := Finsupp.sum_add_index' (f := Finsupp.single i 1) (g := m')
        (h := fun (_ : Fin (n + 1)) (e : ℕ) => e) (fun _ => rfl) (fun _ _ _ => rfl)
      rw [← hm_eq, Finsupp.sum_single_index rfl] at hadd
      omega
    obtain ⟨m₁, m₂, heq, hdeg⟩ := ih m' (by omega)
    refine ⟨Finsupp.single i 1 + m₁, m₂, by rw [hm_eq, heq, add_assoc], ?_⟩
    have hadd := Finsupp.sum_add_index' (f := Finsupp.single i 1) (g := m₁)
      (h := fun (_ : Fin (n + 1)) (e : ℕ) => e) (fun _ => rfl) (fun _ _ _ => rfl)
    rw [hadd, Finsupp.sum_single_index rfl, hdeg]; omega

lemma finite_monomials_of_degree_le (n N : ℕ) :
    Set.Finite {m : Fin (n + 1) →₀ ℕ | m.sum (fun _ e => e) ≤ N} := by
  have hsub : {m : Fin (n + 1) →₀ ℕ | m.sum (fun _ e => e) ≤ N} ⊆
      (Finsupp.equivFunOnFinite.symm) ''
        {f : Fin (n + 1) → ℕ | ∀ i, f i ≤ N} := by
    intro m hm
    change m.sum (fun _ e => e) ≤ N at hm
    refine ⟨m, fun i => ?_, Finsupp.equivFunOnFinite.symm_apply_apply m⟩
    have h1 : m i ≤ ∑ j : Fin (n + 1), m j :=
      Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    have h2 : m.sum (fun _ e => e) = ∑ j : Fin (n + 1), m j :=
      Finsupp.sum_fintype _ _ (fun _ => rfl)
    omega
  refine Set.Finite.subset (Set.Finite.image _ ?_) hsub
  have hpi : {f : Fin (n + 1) → ℕ | ∀ i, f i ≤ N} =
      Set.pi Set.univ (fun (_ : Fin (n + 1)) => Set.Iic N) := by
    ext f
    exact ⟨fun hf i _ => hf i, fun hf i => hf i (Set.mem_univ i)⟩
  rw [hpi]
  exact Set.Finite.pi fun _ => Set.finite_Iic N

end ValuationAndNakayama


section MainProof

variable {H : Type*} [Field H] [LinearOrder H] [IsStrictOrderedRing H] [IsRealClosed H]


def algebraOfRingHom {R S : Type*} [CommSemiring R] [Semiring S]
    (f : R →+* S) (hcomm : ∀ r s, f r * s = s * f r) : Algebra R S where
  algebraMap := f
  smul r s := f r * s
  commutes' := hcomm
  smul_def' _ _ := rfl

def projectiveVanishingIdeal {n : ℕ} (V : Set (ProjectiveSpace (AlgebraicClosure H) n)) :
    Ideal (MvPolynomial (Fin (n + 1)) (AlgebraicClosure H)) where
  carrier := {f | ∀ (w : Fin (n + 1) → (AlgebraicClosure H)) (hw : w ≠ 0),
    Projectivization.mk (AlgebraicClosure H) w hw ∈ V → MvPolynomial.eval w f = 0}
  zero_mem' := fun _ _ _ => by simp
  add_mem' := fun hf hg w hw hV => by simp [hf w hw hV, hg w hw hV]
  smul_mem' := fun c f hf w hw hV => by simp [hf w hw hV]

lemma projectiveVanishingIdeal_isHomogeneous {n : ℕ} (V : Set (ProjectiveSpace (AlgebraicClosure H) n)) :
    IsHomogeneousIdeal (projectiveVanishingIdeal V) := by
  intro f hf d w hw hV
  let q : (AlgebraicClosure H)[X] := ∑ k ∈ Finset.range (f.totalDegree + 1),
    Polynomial.C (MvPolynomial.eval w (MvPolynomial.homogeneousComponent k f)) * Polynomial.X ^ k
  have hq_zero : ∀ t : (AlgebraicClosure H), t ≠ 0 → Polynomial.eval t q = 0 := by
    intro t ht
    have htw : t • w ≠ 0 := smul_ne_zero ht hw
    have hmk : Projectivization.mk (AlgebraicClosure H) (t • w) htw = Projectivization.mk (AlgebraicClosure H) w hw := by
      rw [Projectivization.mk_eq_mk_iff]
      exact ⟨Units.mk0 t ht, rfl⟩
    have hfev := hf (t • w) htw (hmk ▸ hV)
    rw [← MvPolynomial.sum_homogeneousComponent f, map_sum] at hfev
    simp only [q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    rw [← hfev]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [homogeneous_eval_smul (MvPolynomial.homogeneousComponent_isHomogeneous k f) t w, mul_comm]
  have hq_eq0 : q = 0 := by
    classical
    by_contra hq_ne
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset (insert (0 : (AlgebraicClosure H)) q.roots.toFinset)
    have ht0 : t ≠ 0 := fun h => ht (Finset.mem_insert.mpr (Or.inl h))
    have hroot : t ∈ q.roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hq_ne]
      exact hq_zero t ht0
    exact ht (Finset.mem_insert.mpr (Or.inr hroot))
  by_cases hd : d ≤ f.totalDegree
  · have := congr_arg (fun p => p.coeff d) hq_eq0
    simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero, Polynomial.coeff_zero] at this
    rw [Finset.sum_ite_eq (Finset.range (f.totalDegree + 1)) d] at this
    simpa [Finset.mem_range, Nat.lt_succ_of_le hd] using this
  · rw [MvPolynomial.homogeneousComponent_eq_zero d f (by omega), map_zero]

lemma projectiveVanishingIdeal_isRadical {n : ℕ} (V : Set (ProjectiveSpace (AlgebraicClosure H) n)) :
    (projectiveVanishingIdeal V).IsRadical := by
  intro f ⟨k, hfk⟩ w hw hV
  have := hfk w hw hV
  rw [map_pow] at this
  exact eq_zero_of_pow_eq_zero this

lemma eval_rep_eq_zero_iff {F : Type*} [Field F] {n : ℕ}
    {f : MvPolynomial (Fin (n + 1)) F} {d : ℕ} (hf : f.IsHomogeneous d)
    {w : Fin (n + 1) → F} (hw : w ≠ 0) :
    MvPolynomial.eval (Projectivization.mk F w hw).rep f = 0 ↔ MvPolynomial.eval w f = 0 := by
  have hmk : Projectivization.mk F (Projectivization.mk F w hw).rep
      (Projectivization.rep_nonzero _) = Projectivization.mk F w hw :=
    Projectivization.mk_rep _
  rw [Projectivization.mk_eq_mk_iff] at hmk
  rcases hmk with ⟨u, hu⟩
  rw [← hu, Units.smul_def, homogeneous_eval_smul hf (u : F) w]
  exact ⟨fun h => (mul_eq_zero.mp h).resolve_left (pow_ne_zero d u.ne_zero),
    fun h => by rw [h, mul_zero]⟩

lemma exists_mem_of_integral_over_valuationSubring
    {F : Type*} [Field F] [IsAlgClosed F] (O : ValuationSubring F)
    {D : Type*} [CommRing D] [IsDomain D] (fO : O →+* D) (hfO : Function.Injective fO)
    {x : D} (hx : ∃ p : O[X], p.Monic ∧ Polynomial.eval₂ fO x p = 0) :
    ∃ r : O, x = fO r := by
  obtain ⟨p, hpm, hpr⟩ := hx
  let E := FractionRing D
  let gOE : O →+* E := (algebraMap D E).comp fO
  have hgOE_inj : Function.Injective gOE := (IsFractionRing.injective D E).comp hfO
  let jFE : F →+* E := IsLocalization.lift (M := nonZeroDivisors O) (g := gOE) (fun ⟨r, hr⟩ => by
    rw [isUnit_iff_ne_zero]
    intro h0
    exact nonZeroDivisors.ne_zero hr (hgOE_inj (by rw [h0, map_zero])))
  have hjFE_comp : jFE.comp O.subtype = gOE := by
    ext r; exact IsLocalization.lift_eq _ r
  let pF : F[X] := p.map O.subtype
  have hpF_monic : pF.Monic := hpm.map O.subtype
  have hpF_splits : pF.Splits := IsAlgClosed.splits pF
  have hpF_prod : pF = (pF.roots.map fun a => Polynomial.X - Polynomial.C a).prod :=
    (Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hpF_monic
      hpF_splits.natDegree_eq_card_roots.symm).symm
  have hev0 : Polynomial.eval₂ jFE (algebraMap D E x) pF = 0 := by
    dsimp only [pF]
    rw [Polynomial.eval₂_map, hjFE_comp]
    have h0 := congr_arg (algebraMap D E) hpr
    rw [map_zero, Polynomial.hom_eval₂] at h0
    exact h0
  rw [hpF_prod, Polynomial.eval₂_multiset_prod, Multiset.map_map] at hev0
  rw [Multiset.prod_eq_zero_iff, Multiset.mem_map] at hev0
  rcases hev0 with ⟨w, hw_root, hw_ev⟩
  have hw_eq : algebraMap D E x = jFE w := by
    simp only [Function.comp_apply, Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C,
      sub_eq_zero] at hw_ev
    exact hw_ev
  have hw_int : IsIntegral O w := by
    refine ⟨p, hpm, ?_⟩
    have hroot : Polynomial.eval w pF = 0 := (Polynomial.mem_roots hpF_monic.ne_zero).mp hw_root
    rwa [Polynomial.eval_map] at hroot
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := O) hw_int
  refine ⟨r, ?_⟩
  apply IsFractionRing.injective D E
  rw [hw_eq, ← hr]
  exact IsLocalization.lift_eq _ r

lemma eval_eq_zero_of_mem_prime_lift
    {F : Type*} [Field F] {n : ℕ} (O : ValuationSubring F)
    (P : Ideal (MvPolynomial (Fin (n + 1)) F))
    {D : Type*} [CommRing D]
    (fO : O →+* D) (hfO : Function.Injective fO)
    (π : MvPolynomial (Fin (n + 1)) O →+* D)
    (hπ_ker : ∀ g, MvPolynomial.map O.subtype g ∈ P → π g = 0)
    (hπ_C : ∀ r : O, π (MvPolynomial.C r) = fO r)
    (wO : Fin (n + 1) → O)
    (hπ_X : ∀ i : Fin (n + 1), π (MvPolynomial.X i) = fO (wO i))
    {g : MvPolynomial (Fin (n + 1)) F} (hgP : g ∈ P) :
    MvPolynomial.eval (fun i => (wO i : F)) g = 0 := by
  classical
  have hex_denom : ∃ d : O, d ≠ 0 ∧ ∀ s ∈ g.support, (d : F) * MvPolynomial.coeff s g ∈ O := by
    have hrec : ∀ (S : Finset (Fin (n + 1) →₀ ℕ)),
        ∃ d : O, d ≠ 0 ∧ ∀ s ∈ S, (d : F) * MvPolynomial.coeff s g ∈ O := by
      intro S
      induction S using Finset.induction_on with
      | empty => exact ⟨1, one_ne_zero, fun _ h => absurd h (Finset.notMem_empty _)⟩
      | insert a S ha ihS =>
        obtain ⟨d₁, hd₁0, hd₁⟩ := ihS
        by_cases hmem : MvPolynomial.coeff a g ∈ O
        · refine ⟨d₁, hd₁0, fun s hs => ?_⟩
          rcases Finset.mem_insert.mp hs with hsa | hS
          · rw [hsa]; exact mul_mem d₁.2 hmem
          · exact hd₁ s hS
        · have hinv : (MvPolynomial.coeff a g)⁻¹ ∈ O :=
            (O.mem_or_inv_mem _).resolve_left hmem
          have hc_ne : MvPolynomial.coeff a g ≠ 0 := fun h0 => hmem (h0 ▸ O.zero_mem)
          let d₂ : O := ⟨(MvPolynomial.coeff a g)⁻¹, hinv⟩
          have hd₂0 : d₂ ≠ 0 := fun h0 => inv_ne_zero hc_ne (congr_arg Subtype.val h0)
          refine ⟨d₁ * d₂, mul_ne_zero hd₁0 hd₂0, fun s hs => ?_⟩
          rcases Finset.mem_insert.mp hs with hsa | hS
          · rw [hsa]
            change (d₁ : F) * (MvPolynomial.coeff a g)⁻¹ * MvPolynomial.coeff a g ∈ O
            rw [mul_assoc, inv_mul_cancel₀ hc_ne, mul_one]
            exact d₁.2
          · change (d₁ : F) * (d₂ : F) * MvPolynomial.coeff s g ∈ O
            rw [show (d₁ : F) * (d₂ : F) * MvPolynomial.coeff s g =
              (d₂ : F) * ((d₁ : F) * MvPolynomial.coeff s g) by ring]
            exact mul_mem d₂.2 (hd₁ s hS)
    exact hrec g.support
  obtain ⟨d, hd0, hd_mem⟩ := hex_denom
  let gO : MvPolynomial (Fin (n + 1)) O :=
    ∑ s ∈ g.support, MvPolynomial.monomial s
      (if hs : s ∈ g.support then ⟨(d : F) * MvPolynomial.coeff s g, hd_mem s hs⟩ else 0)
  have hgO_map : MvPolynomial.map O.subtype gO = MvPolynomial.C (d : F) * g := by
    ext s
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul]
    simp only [gO, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq' g.support s]
    split_ifs with hs
    · rfl
    · rw [map_zero, MvPolynomial.notMem_support_iff.mp hs, mul_zero]
  have hgO_eval : MvPolynomial.eval wO gO = 0 := by
    apply hfO
    rw [map_zero]
    have hev_eq : ∀ q : MvPolynomial (Fin (n + 1)) O,
        fO (MvPolynomial.eval wO q) = π q := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C r => rw [MvPolynomial.eval_C, hπ_C r]
      | add p₁ p₂ ih₁ ih₂ => rw [map_add, map_add, map_add, ih₁, ih₂]
      | mul_X p i ihp => rw [map_mul, map_mul, map_mul, ihp, MvPolynomial.eval_X, hπ_X i]
    rw [hev_eq gO]
    exact hπ_ker gO (hgO_map.symm ▸ P.mul_mem_left _ hgP)
  have hdF : (d : F) ≠ 0 := fun h0 => hd0 (Subtype.ext h0)
  have hev_map : ∀ q : MvPolynomial (Fin (n + 1)) O,
      O.subtype (MvPolynomial.eval wO q) =
        MvPolynomial.eval (fun i => (wO i : F)) (MvPolynomial.map O.subtype q) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C r => simp
    | add p₁ p₂ ih₁ ih₂ => rw [map_add, map_add, map_add, map_add, ih₁, ih₂]
    | mul_X p i ihp =>
      rw [map_mul, map_mul, map_mul, map_mul, ihp, MvPolynomial.eval_X,
        MvPolynomial.map_X, MvPolynomial.eval_X]
      rfl
  have h0 : O.subtype (MvPolynomial.eval wO gO) = 0 := by rw [hgO_eval, map_zero]
  rw [hev_map gO, hgO_map, map_mul, MvPolynomial.eval_C] at h0
  exact (mul_eq_zero.mp h0).resolve_left hdF

lemma exists_shadow_lift_of_prime (e : ℝ →+*o H) {n : ℕ}
    (z : Fin (n + 1) → ℂ) (hz : z ≠ 0)
    (P : Ideal (MvPolynomial (Fin (n + 1)) (AlgebraicClosure H))) (hP_prime : P.IsPrime)
    (hP_hom : IsHomogeneousIdeal P)
    (hPO_le_ker : P.comap (MvPolynomial.map (finiteVal e).subtype) ≤
      RingHom.ker ((MvPolynomial.eval z).comp (MvPolynomial.map (stHom e)))) :
    ∃ (w : Fin (n + 1) → (AlgebraicClosure H)) (_ : w ≠ 0),
      (∀ g ∈ P, MvPolynomial.eval w g = 0) ∧
      ∀ i, InfinitesimallyClose e (z i) (w i) := by
  classical
  let O := finiteVal e
  let Φz : MvPolynomial (Fin (n + 1)) O →+* ℂ :=
    (MvPolynomial.eval z).comp (MvPolynomial.map (stHom e))
  let PO : Ideal (MvPolynomial (Fin (n + 1)) O) := P.comap (MvPolynomial.map O.subtype)
  have hPO_prime : PO.IsPrime := Ideal.IsPrime.comap (MvPolynomial.map O.subtype)
  have hPO_hom : IsHomogeneousIdeal PO := isHomogeneousIdeal_comap O.subtype hP_hom
  let JP : Ideal (MvPolynomial (Fin (n + 1)) ℂ) := PO.map (MvPolynomial.map (stHom e))
  have hJP_hom : IsHomogeneousIdeal JP :=
    isHomogeneousIdeal_map_of_surjective (stHom_surjective e) hPO_hom
  have hJP_ne_top : JP ≠ ⊤ := by
    intro htop
    have h1 : (1 : MvPolynomial (Fin (n + 1)) ℂ) ∈ JP := htop ▸ Submodule.mem_top
    have hsurj : Function.Surjective (MvPolynomial.map (σ := Fin (n + 1)) (stHom e)) :=
      MvPolynomial.map_surjective _ (stHom_surjective e)
    rw [Ideal.mem_map_iff_of_surjective _ hsurj] at h1
    rcases h1 with ⟨g, hgPO, hgst⟩
    have h0 : Φz g = 0 := hPO_le_ker hgPO
    change MvPolynomial.eval z (MvPolynomial.map (stHom e) g) = 0 at h0
    rw [hgst, map_one] at h0
    exact one_ne_zero h0
  obtain ⟨k, L, hL_hom, hL_inj, hL_int⟩ :=
    graded_noether_normalization_aux JP hJP_hom hJP_ne_top (n + 1) MvPolynomial.X
      (fun i => MvPolynomial.isHomogeneous_X ℂ i)
  obtain ⟨N, hN_pos, hN_surj⟩ := exists_degree_surj_of_integral JP hJP_hom hJP_ne_top L hL_hom hL_int
  let Ltilde : Fin k → MvPolynomial (Fin (n + 1)) O :=
    fun j => MvPolynomial.map (embedC e) (L j)
  have hLtilde_hom : ∀ j, (Ltilde j).IsHomogeneous 1 := fun j =>
    (hL_hom j).map (embedC e)
  have hLtilde_st : ∀ j, MvPolynomial.map (stHom e) (Ltilde j) = L j := fun j => by
    rw [MvPolynomial.map_map]
    have hcomp : (stHom e).comp (embedC e) = RingHom.id ℂ := by
      ext c; exact stHom_embedC e c
    rw [hcomp, MvPolynomial.map_id]
  let R := MvPolynomial (Fin k) O
  let A := MvPolynomial (Fin (n + 1)) O ⧸ PO
  let ι : R →+* A := (Ideal.Quotient.mk PO).comp (MvPolynomial.aeval Ltilde).toRingHom
  letI : Algebra R A := algebraOfRingHom ι (fun r a => mul_comm (ι r) a)
  letI : Module R A := Algebra.toModule
  have hι_inj : Function.Injective ι := by
    rw [injective_iff_map_eq_zero]
    intro F hF
    by_contra hF_ne
    have hsupp_ne : F.support.Nonempty := MvPolynomial.support_nonempty.mpr hF_ne
    let coeffs : Finset O := F.support.image (fun m => MvPolynomial.coeff m F)
    have hcoeffs_ne : coeffs.Nonempty := hsupp_ne.image _
    obtain ⟨a, ha_mem, hadvd⟩ := valuationSubring_exists_gcd O coeffs hcoeffs_ne
    rw [Finset.mem_image] at ha_mem
    rcases ha_mem with ⟨m₀, hm₀_supp, hm₀_eq⟩
    have ha_ne0 : a ≠ 0 := by
      rw [← hm₀_eq]; exact MvPolynomial.mem_support_iff.mp hm₀_supp
    have hdiv : ∀ m : Fin k →₀ ℕ, ∃ c : O, MvPolynomial.coeff m F = a * c := by
      intro m
      by_cases hm : m ∈ F.support
      · exact hadvd _ (Finset.mem_image_of_mem _ hm)
      · exact ⟨0, by rw [mul_zero, MvPolynomial.notMem_support_iff.mp hm]⟩
    choose coeffF' hcoeffF' using hdiv
    let F' : R := ∑ m ∈ F.support, MvPolynomial.monomial m (coeffF' m)
    have hF_eq : F = MvPolynomial.C a * F' := by
      apply MvPolynomial.ext
      intro m
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
      simp only [MvPolynomial.coeff_monomial]
      rw [Finset.sum_ite_eq' F.support m]
      split_ifs with hm
      · exact hcoeffF' m
      · rw [mul_zero, MvPolynomial.notMem_support_iff.mp hm]
    have hF'_m0 : MvPolynomial.coeff m₀ F' = 1 := by
      have h1 : a * MvPolynomial.coeff m₀ F' = a * 1 := by
        rw [mul_one, ← MvPolynomial.coeff_C_mul, ← hF_eq, hm₀_eq]
      exact mul_left_cancel₀ ha_ne0 h1
    have hF'_PO : MvPolynomial.aeval Ltilde F' ∈ PO := by
      have hF_PO : MvPolynomial.aeval Ltilde F ∈ PO :=
        Ideal.Quotient.eq_zero_iff_mem.mp hF
      rw [hF_eq, map_mul, MvPolynomial.aeval_C] at hF_PO
      change MvPolynomial.map O.subtype (MvPolynomial.C a * MvPolynomial.aeval Ltilde F') ∈ P at hF_PO
      rw [map_mul, MvPolynomial.map_C] at hF_PO
      have hCa_not : MvPolynomial.C (a : (AlgebraicClosure H)) ∉ P := by
        intro hmem
        have haK : (a : (AlgebraicClosure H)) ≠ 0 := fun h0 => ha_ne0 (Subtype.ext h0)
        exact hP_prime.ne_top (Ideal.eq_top_of_isUnit_mem P hmem ((Ne.isUnit haK).map MvPolynomial.C))
      exact (hP_prime.mem_or_mem hF_PO).resolve_left hCa_not
    have hF'_JP : MvPolynomial.aeval L (MvPolynomial.map (stHom e) F') ∈ JP := by
      have hmap_eq : ∀ G : R, MvPolynomial.map (stHom e) (MvPolynomial.aeval Ltilde G) =
          MvPolynomial.aeval L (MvPolynomial.map (stHom e) G) := by
        intro G
        induction G using MvPolynomial.induction_on with
        | C r => simp
        | add p₁ p₂ ih₁ ih₂ => rw [map_add, map_add, map_add, map_add, ih₁, ih₂]
        | mul_X p j ihp =>
          rw [map_mul, map_mul, map_mul, map_mul, ihp, MvPolynomial.aeval_X,
            MvPolynomial.map_X, MvPolynomial.aeval_X, hLtilde_st j]
      rw [← hmap_eq F']
      exact Ideal.mem_map_of_mem _ hF'_PO
    have hstF'_0 : MvPolynomial.map (stHom e) F' = 0 := by
      apply hL_inj
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_zero,
        Ideal.Quotient.eq_zero_iff_mem]
      exact hF'_JP
    have h10 := congr_arg (MvPolynomial.coeff m₀) hstF'_0
    rw [MvPolynomial.coeff_map, hF'_m0, map_one, MvPolynomial.coeff_zero] at h10
    exact one_ne_zero h10
  have _ : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective R A).mpr hι_inj
  let mkO : MvPolynomial (Fin (n + 1)) O →ₗ[O] A :=
    (Ideal.Quotient.mkₐ O PO).toLinearMap
  let MN : Submodule O A := (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) O N).map mkO
  let SN : Submodule O A :=
    ⨆ j : Fin k, ((MvPolynomial.homogeneousSubmodule (Fin (n + 1)) O (N - 1)).map
      (LinearMap.mulLeft O (Ltilde j))).map mkO
  have hMN_fg : MN.FG := by
    have hfin : Set.Finite {m : Fin (n + 1) →₀ ℕ | m.sum (fun _ e => e) = N} :=
      (finite_monomials_of_degree_le n N).subset fun m hm => le_of_eq hm
    refine ⟨hfin.toFinset.image fun m => mkO (MvPolynomial.monomial m 1), ?_⟩
    apply le_antisymm
    · rw [Submodule.span_le]
      intro x hx
      rw [Finset.mem_coe, Finset.mem_image] at hx
      rcases hx with ⟨m, hm, rfl⟩
      rw [Set.Finite.mem_toFinset] at hm
      exact ⟨MvPolynomial.monomial m 1, MvPolynomial.isHomogeneous_monomial 1 hm, rfl⟩
    · rintro _ ⟨g, hg, rfl⟩
      rw [g.as_sum, map_sum]
      refine Submodule.sum_mem _ fun m hm => ?_
      have hdeg : m.sum (fun _ e => e) = N := by
        simpa [Finsupp.weight_apply] using hg (MvPolynomial.mem_support_iff.mp hm)
      rw [show MvPolynomial.monomial m (MvPolynomial.coeff m g) =
          MvPolynomial.coeff m g • MvPolynomial.monomial m 1 by simp [MvPolynomial.smul_monomial],
        map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span
        (Finset.mem_image_of_mem _ (hfin.mem_toFinset.mpr hdeg)))
  have hMN_le_nak : MN ≤ SN ⊔ (IsLocalRing.maximalIdeal O) • MN := by
    rintro _ ⟨g, hg, rfl⟩
    have hg_st : (MvPolynomial.map (stHom e) g).IsHomogeneous N := hg.map (stHom e)
    obtain ⟨hJP, q, hhJP, hq_hom, hgst_eq⟩ := hN_surj (MvPolynomial.map (stHom e) g) hg_st
    have hsurj : Function.Surjective (MvPolynomial.map (σ := Fin (n + 1)) (stHom e)) :=
      MvPolynomial.map_surjective _ (stHom_surjective e)
    rw [Ideal.mem_map_iff_of_surjective _ hsurj] at hhJP
    rcases hhJP with ⟨hO_raw, hhO_raw, hhO_st⟩
    let hO : MvPolynomial (Fin (n + 1)) O := MvPolynomial.homogeneousComponent N hO_raw
    have hhO_PO : hO ∈ PO := hPO_hom hO_raw hhO_raw N
    have hhO_hom : hO.IsHomogeneous N := MvPolynomial.homogeneousComponent_isHomogeneous N hO_raw
    have hhO_st' : MvPolynomial.map (stHom e) hO = MvPolynomial.homogeneousComponent N hJP := by
      rw [← homogeneousComponent_map, hhO_st]
    have hJP_hom : hJP.IsHomogeneous N := by
      have hsum_hom : (∑ j, L j * q j).IsHomogeneous N := by
        refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => ?_
        have h1 := (hL_hom j).mul (hq_hom j)
        have hN1 : 1 + (N - 1) = N := by omega
        rwa [hN1] at h1
      have : hJP = MvPolynomial.map (stHom e) g - ∑ j, L j * q j := by
        linear_combination -hgst_eq
      rw [this]
      exact hg_st.sub hsum_hom
    rw [MvPolynomial.homogeneousComponent_eq_self hJP_hom] at hhO_st'
    let qO : Fin k → MvPolynomial (Fin (n + 1)) O := fun j => MvPolynomial.map (embedC e) (q j)
    have hqO_hom : ∀ j, (qO j).IsHomogeneous (N - 1) := fun j => (hq_hom j).map (embedC e)
    have hqO_st : ∀ j, MvPolynomial.map (stHom e) (qO j) = q j := fun j => by
      rw [MvPolynomial.map_map]
      have hcomp : (stHom e).comp (embedC e) = RingHom.id ℂ := by
        ext c; exact stHom_embedC e c
      rw [hcomp, MvPolynomial.map_id]
    let diff : MvPolynomial (Fin (n + 1)) O := g - hO - ∑ j, Ltilde j * qO j
    have hdiff_hom : diff.IsHomogeneous N := by
      refine (hg.sub hhO_hom).sub (MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => ?_)
      have h1 := (hLtilde_hom j).mul (hqO_hom j)
      have hN1 : 1 + (N - 1) = N := by omega
      rwa [hN1] at h1
    have hdiff_st : MvPolynomial.map (stHom e) diff = 0 := by
      simp only [diff, map_sub, map_sum, map_mul, hhO_st', hLtilde_st, hqO_st, hgst_eq]
      ring
    have hdiff_mem : mkO diff ∈ (IsLocalRing.maximalIdeal O) • MN := by
      rw [diff.as_sum, map_sum]
      refine Submodule.sum_mem _ fun m hm => ?_
      have hc_ker : MvPolynomial.coeff m diff ∈ IsLocalRing.maximalIdeal O := by
        rw [← ker_stHom_eq_maximalIdeal e, RingHom.mem_ker]
        have := congr_arg (MvPolynomial.coeff m) hdiff_st
        simpa [MvPolynomial.coeff_map] using this
      have hdeg : m.sum (fun _ e => e) = N := by
        simpa [Finsupp.weight_apply] using hdiff_hom (MvPolynomial.mem_support_iff.mp hm)
      rw [show MvPolynomial.monomial m (MvPolynomial.coeff m diff) =
          MvPolynomial.coeff m diff • MvPolynomial.monomial m 1 by simp [MvPolynomial.smul_monomial],
        map_smul]
      exact Submodule.smul_mem_smul hc_ker
        ⟨MvPolynomial.monomial m 1, MvPolynomial.isHomogeneous_monomial 1 hdeg, rfl⟩
    have hSN_mem : mkO (∑ j, Ltilde j * qO j) ∈ SN := by
      rw [map_sum]
      refine Submodule.sum_mem _ fun j _ => ?_
      refine Submodule.mem_iSup_of_mem j ?_
      exact ⟨Ltilde j * qO j, ⟨qO j, hqO_hom j, rfl⟩, rfl⟩
    have hmk_eq : mkO g = mkO (∑ j, Ltilde j * qO j) + mkO diff := by
      have : g - (∑ j, Ltilde j * qO j + diff) = hO := by simp [diff]
      have h0 : mkO (g - (∑ j, Ltilde j * qO j + diff)) = 0 := by
        rw [this]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hhO_PO
      rw [map_sub, map_add, sub_eq_zero] at h0
      exact h0
    rw [hmk_eq]
    exact Submodule.add_mem_sup hSN_mem hdiff_mem
  have hjac : IsLocalRing.maximalIdeal O ≤ Ideal.jacobson (⊥ : Ideal O) := by
    rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
  have hMN_le_SN : MN ≤ SN :=
    Submodule.le_of_le_smul_of_le_jacobson_bot hMN_fg hjac hMN_le_nak
  have hA_fin : Module.Finite R A := by
    rw [Module.finite_def]
    have hfin_lt : Set.Finite {m : Fin (n + 1) →₀ ℕ | m.sum (fun _ e => e) < N} :=
      (finite_monomials_of_degree_le n N).subset fun m hm =>
        le_of_lt (show m.sum (fun _ e => e) < N from hm)
    let gens : Finset A := hfin_lt.toFinset.image fun m =>
      Ideal.Quotient.mk PO (MvPolynomial.monomial m 1)
    refine ⟨gens, ?_⟩
    let T : Submodule R A := Submodule.span R (gens : Set A)
    have hT_mul : ∀ (r : R) (a : A), a ∈ T → ι r * a ∈ T := fun r a ha =>
      T.smul_mem r ha
    have hmon_mem : ∀ (d : ℕ) (m : Fin (n + 1) →₀ ℕ), m.sum (fun _ e => e) = d →
        Ideal.Quotient.mk PO (MvPolynomial.monomial m 1) ∈ T := by
      intro d
      induction d using Nat.strong_induction_on with
      | h d ihd =>
        intro m hm
        by_cases hdN : d < N
        · have hm' : m.sum (fun _ e => e) < N := hm.symm ▸ hdN
          exact Submodule.subset_span
            (Finset.mem_image_of_mem _ (hfin_lt.mem_toFinset.mpr hm'))
        · have hNle : N ≤ m.sum (fun _ e => e) := by omega
          obtain ⟨m₁, m₂, hm_eq, hm₁_deg⟩ := finsupp_exists_split_degree m hNle
          have hm₂_deg : m₂.sum (fun _ e => e) = d - N := by
            have hadd := Finsupp.sum_add_index' (f := m₁) (g := m₂)
              (h := fun (_ : Fin (n + 1)) (e : ℕ) => e) (fun _ => rfl) (fun _ _ _ => rfl)
            rw [← hm_eq, hm, hm₁_deg] at hadd; omega
          have hsplit : MvPolynomial.monomial m (1 : O) =
              MvPolynomial.monomial m₁ 1 * MvPolynomial.monomial m₂ 1 := by
            rw [MvPolynomial.monomial_mul, mul_one, hm_eq]
          have hm₁_MN : mkO (MvPolynomial.monomial m₁ 1) ∈ MN :=
            ⟨MvPolynomial.monomial m₁ 1, MvPolynomial.isHomogeneous_monomial 1 hm₁_deg, rfl⟩
          have hm₁_SN : mkO (MvPolynomial.monomial m₁ 1) ∈ SN := hMN_le_SN hm₁_MN
          have hmul_T : ∀ a ∈ SN, a * (Ideal.Quotient.mk PO (MvPolynomial.monomial m₂ 1) : A) ∈ T := by
            let Ksub : Submodule O A :=
              { carrier := {a : A | a * (Ideal.Quotient.mk PO (MvPolynomial.monomial m₂ 1) : A) ∈ T}
                zero_mem' := by simp
                add_mem' := fun hx hy => by
                  change (_ + _) * _ ∈ T; rw [add_mul]; exact T.add_mem hx hy
                smul_mem' := fun r a ha => by
                  change (r • a) * _ ∈ T
                  have hr : r • a = ι (MvPolynomial.C r) * a := by
                    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
                    change Ideal.Quotient.mk PO (r • f) =
                      Ideal.Quotient.mk PO (MvPolynomial.aeval Ltilde (MvPolynomial.C r)) *
                        Ideal.Quotient.mk PO f
                    rw [MvPolynomial.aeval_C, ← map_mul, MvPolynomial.smul_eq_C_mul]
                    rfl
                  rw [hr, mul_assoc]
                  exact hT_mul (MvPolynomial.C r) _ ha }
            suffices SN ≤ Ksub from fun a ha => this ha
            refine iSup_le fun j => ?_
            rintro _ ⟨_, ⟨q, hq_hom, rfl⟩, rfl⟩
            change Ideal.Quotient.mk PO (Ltilde j * q) *
              (Ideal.Quotient.mk PO (MvPolynomial.monomial m₂ 1) : A) ∈ T
            rw [map_mul, mul_assoc]
            have hsmul : (Ideal.Quotient.mk PO (Ltilde j) : A) *
                ((Ideal.Quotient.mk PO q : A) * (Ideal.Quotient.mk PO (MvPolynomial.monomial m₂ 1) : A)) =
                ι (MvPolynomial.X j) *
                  (Ideal.Quotient.mk PO (q * MvPolynomial.monomial m₂ 1) : A) := by
              rw [map_mul]
              congr 1
              change Ideal.Quotient.mk PO (Ltilde j) =
                Ideal.Quotient.mk PO (MvPolynomial.aeval Ltilde (MvPolynomial.X j))
              rw [MvPolynomial.aeval_X]
            rw [hsmul]
            refine hT_mul (MvPolynomial.X j) _ ?_
            rw [q.as_sum, Finset.sum_mul, map_sum]
            refine Submodule.sum_mem T fun m' hm' => ?_
            have hm'_deg : m'.sum (fun _ e => e) = N - 1 := by
              simpa [Finsupp.weight_apply] using hq_hom (MvPolynomial.mem_support_iff.mp hm')
            rw [MvPolynomial.monomial_mul, mul_one]
            have hsm : (Ideal.Quotient.mk PO (MvPolynomial.monomial (m' + m₂) (MvPolynomial.coeff m' q)) : A) =
                ι (MvPolynomial.C (MvPolynomial.coeff m' q)) *
                  (Ideal.Quotient.mk PO (MvPolynomial.monomial (m' + m₂) 1) : A) := by
              change Ideal.Quotient.mk PO (MvPolynomial.monomial (m' + m₂) (MvPolynomial.coeff m' q)) =
                Ideal.Quotient.mk PO (MvPolynomial.aeval Ltilde (MvPolynomial.C (MvPolynomial.coeff m' q))) *
                  Ideal.Quotient.mk PO (MvPolynomial.monomial (m' + m₂) 1)
              rw [MvPolynomial.aeval_C, ← map_mul, show (algebraMap O (MvPolynomial (Fin (n + 1)) O))
                  (MvPolynomial.coeff m' q) = MvPolynomial.C (MvPolynomial.coeff m' q) from rfl,
                MvPolynomial.C_mul_monomial, mul_one]
            rw [hsm]
            refine hT_mul (MvPolynomial.C (MvPolynomial.coeff m' q)) _ (ihd (d - 1) (by omega) (m' + m₂) ?_)
            have hadd := Finsupp.sum_add_index' (f := m') (g := m₂)
              (h := fun (_ : Fin (n + 1)) (e : ℕ) => e) (fun _ => rfl) (fun _ _ _ => rfl)
            rw [hadd, hm'_deg, hm₂_deg]; omega
          rw [hsplit, map_mul]
          exact hmul_T _ hm₁_SN
    rw [eq_top_iff]
    intro a _
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [g.as_sum, map_sum]
    refine Submodule.sum_mem T fun m _ => ?_
    have hsm : (Ideal.Quotient.mk PO (MvPolynomial.monomial m (MvPolynomial.coeff m g)) : A) =
        ι (MvPolynomial.C (MvPolynomial.coeff m g)) *
          (Ideal.Quotient.mk PO (MvPolynomial.monomial m 1) : A) := by
      change Ideal.Quotient.mk PO (MvPolynomial.monomial m (MvPolynomial.coeff m g)) =
        Ideal.Quotient.mk PO (MvPolynomial.aeval Ltilde (MvPolynomial.C (MvPolynomial.coeff m g))) *
          Ideal.Quotient.mk PO (MvPolynomial.monomial m 1)
      rw [MvPolynomial.aeval_C, ← map_mul, show (algebraMap O (MvPolynomial (Fin (n + 1)) O))
          (MvPolynomial.coeff m g) = MvPolynomial.C (MvPolynomial.coeff m g) from rfl,
        MvPolynomial.C_mul_monomial, mul_one]
    rw [hsm]
    exact hT_mul (MvPolynomial.C (MvPolynomial.coeff m g)) _ (hmon_mem _ m rfl)
  have _ : Algebra.IsIntegral R A := Algebra.IsIntegral.of_finite R A
  have _ : IsIntegrallyClosed R := isIntegrallyClosed_mvPolynomial_fin O k
  have _ : Algebra.HasGoingDown R A := inferInstance
  let c : Fin k → ℂ := fun j => MvPolynomial.eval z (L j)
  let evc : R →+* O := MvPolynomial.eval (fun j => embedC e (c j))
  let q₁ : Ideal R := RingHom.ker evc
  have hq₁_prime : q₁.IsPrime := RingHom.ker_isPrime evc
  let ψ : A →+* ℂ := Ideal.Quotient.lift PO Φz hPO_le_ker
  let M : Ideal A := RingHom.ker ψ
  have hM_prime : M.IsPrime := RingHom.ker_isPrime ψ
  have hq₁_le : q₁ ≤ M.comap (algebraMap R A) := by
    intro F hF
    change ψ (ι F) = 0
    have hψι : ∀ G : R, ψ (ι G) = stHom e (evc G) := by
      intro G
      change Φz (MvPolynomial.aeval Ltilde G) =
        stHom e (MvPolynomial.eval (fun j => embedC e (c j)) G)
      induction G using MvPolynomial.induction_on with
      | C r => simp [Φz]
      | add p₁ p₂ ih₁ ih₂ => rw [map_add, map_add, map_add, map_add, ih₁, ih₂]
      | mul_X p j ihp =>
        rw [map_mul, map_mul, map_mul, map_mul, MvPolynomial.aeval_X,
          MvPolynomial.eval_X, ihp]
        congr 1
        change MvPolynomial.eval z (MvPolynomial.map (stHom e) (Ltilde j)) =
          stHom e (embedC e (c j))
        rw [hLtilde_st j, stHom_embedC e (c j)]
    rw [hψι F, RingHom.mem_ker.mp hF, map_zero]
  obtain ⟨P₁, hP₁_le, hP₁_prime, hP₁_over⟩ :=
    Ideal.exists_ideal_le_liesOver_of_le (R := R) (S := A) M hq₁_le
  let D₁ := A ⧸ P₁
  have _ : IsDomain D₁ := Ideal.Quotient.isDomain P₁
  let fO : O →+* D₁ := (Ideal.Quotient.mk P₁).comp ((Ideal.Quotient.mk PO).comp MvPolynomial.C)
  have hfO_inj : Function.Injective fO := by
    rw [injective_iff_map_eq_zero]
    intro r hr
    have hr_mk : Ideal.Quotient.mk P₁ (ι (MvPolynomial.C r)) = 0 := by
      change Ideal.Quotient.mk P₁ (Ideal.Quotient.mk PO (MvPolynomial.aeval Ltilde (MvPolynomial.C r))) = 0
      rw [MvPolynomial.aeval_C]
      exact hr
    have hr_P₁ : ι (MvPolynomial.C r) ∈ P₁ := Ideal.Quotient.eq_zero_iff_mem.mp hr_mk
    have hrq : MvPolynomial.C r ∈ q₁ := by
      rw [hP₁_over.over]
      exact hr_P₁
    have hrq' : evc (MvPolynomial.C r) = 0 := hrq
    change MvPolynomial.eval (fun j => embedC e (c j)) (MvPolynomial.C r) = 0 at hrq'
    rw [MvPolynomial.eval_C] at hrq'
    exact hrq'
  have hD₁_int : ∀ d : D₁, ∃ p : O[X], p.Monic ∧ Polynomial.eval₂ fO d p = 0 := by
    intro d
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective d
    obtain ⟨p, hpm, hpr⟩ := Algebra.IsIntegral.isIntegral (R := R) a
    refine ⟨p.map evc, hpm.map evc, ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomp : fO.comp evc = (Ideal.Quotient.mk P₁).comp ι := by
      apply RingHom.ext
      intro F
      have hsub : F - MvPolynomial.C (evc F) ∈ q₁ := by
        rw [RingHom.mem_ker, map_sub]
        change evc F - MvPolynomial.eval (fun j => embedC e (c j)) (MvPolynomial.C (evc F)) = 0
        rw [MvPolynomial.eval_C, sub_self]
      have hsub' : ι (F - MvPolynomial.C (evc F)) ∈ P₁ := by
        rw [hP₁_over.over] at hsub
        exact hsub
      have hmk : Ideal.Quotient.mk P₁ (ι F) = Ideal.Quotient.mk P₁ (ι (MvPolynomial.C (evc F))) :=
        sub_eq_zero.mp (by rw [← map_sub, ← map_sub]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hsub')
      have hC : Ideal.Quotient.mk P₁ (ι (MvPolynomial.C (evc F))) = fO (evc F) := by
        change Ideal.Quotient.mk P₁ (Ideal.Quotient.mk PO (MvPolynomial.aeval Ltilde (MvPolynomial.C (evc F)))) =
          fO (evc F)
        rw [MvPolynomial.aeval_C]; rfl
      exact (hmk.trans hC).symm
    change Polynomial.eval₂ (fO.comp evc) (Ideal.Quotient.mk P₁ a) p = 0
    rw [hcomp]
    have h0 := congr_arg (Ideal.Quotient.mk P₁) hpr
    rw [map_zero, Polynomial.hom_eval₂] at h0
    exact h0
  have hex_wO : ∀ i : Fin (n + 1), ∃ r : O,
      Ideal.Quotient.mk P₁ (Ideal.Quotient.mk PO (MvPolynomial.X i)) = fO r := fun i =>
    exists_mem_of_integral_over_valuationSubring O fO hfO_inj
      (hD₁_int (Ideal.Quotient.mk P₁ (Ideal.Quotient.mk PO (MvPolynomial.X i))))
  choose wO hwO using hex_wO
  let w : Fin (n + 1) → (AlgebraicClosure H) := fun i => (wO i : (AlgebraicClosure H))
  let ψbar : D₁ →+* ℂ := Ideal.Quotient.lift P₁ ψ (fun a ha => hP₁_le ha)
  have hwO_st : ∀ i, stHom e (wO i) = z i := by
    intro i
    have h1 := congr_arg ψbar (hwO i)
    have hlhs : ψbar (Ideal.Quotient.mk P₁ (Ideal.Quotient.mk PO (MvPolynomial.X i))) = z i := by
      change ψ (Ideal.Quotient.mk PO (MvPolynomial.X i)) = z i
      change Φz (MvPolynomial.X i) = z i
      simp [Φz]
    have hrhs : ψbar (fO (wO i)) = stHom e (wO i) := by
      change ψ (Ideal.Quotient.mk PO (MvPolynomial.C (wO i))) = stHom e (wO i)
      change Φz (MvPolynomial.C (wO i)) = stHom e (wO i)
      simp [Φz]
    rw [hlhs, hrhs] at h1
    exact h1.symm
  have hw : w ≠ 0 := by
    intro hw0
    apply hz
    ext i
    have hwi0 : wO i = 0 := Subtype.ext (congr_fun hw0 i)
    rw [← hwO_st i, hwi0, map_zero, Pi.zero_apply]
  refine ⟨w, hw, ?_, fun i => (infinitesimallyClose_iff e (z i) (w i)).mpr ⟨(wO i).2, hwO_st i⟩⟩
  intro g hgP
  exact eval_eq_zero_of_mem_prime_lift O P fO hfO_inj
    ((Ideal.Quotient.mk P₁).comp (Ideal.Quotient.mk PO))
    (fun q hq => by
      have hqPO : q ∈ PO := hq
      change Ideal.Quotient.mk P₁ (Ideal.Quotient.mk PO q) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hqPO, map_zero])
    (fun _ => rfl) wO hwO hgP

theorem shadow_isProjectiveZeroLocus (e : ℝ →+*o H) (n : ℕ)
    (V : Set (ProjectiveSpace (AlgebraicClosure H) n)) (hV : IsProjectiveZeroLocus V) :
    IsProjectiveZeroLocus (shadow e V) := by
  let O := finiteVal e
  let IV := projectiveVanishingIdeal V
  have hIV_hom : IsHomogeneousIdeal IV := projectiveVanishingIdeal_isHomogeneous V
  have hIV_rad : IV.IsRadical := projectiveVanishingIdeal_isRadical V
  let IVal : Ideal (MvPolynomial (Fin (n + 1)) O) := IV.comap (MvPolynomial.map O.subtype)
  have hIVal_hom : IsHomogeneousIdeal IVal := isHomogeneousIdeal_comap O.subtype hIV_hom
  let J : Ideal (MvPolynomial (Fin (n + 1)) ℂ) := IVal.map (MvPolynomial.map (stHom e))
  have hJ_hom : IsHomogeneousIdeal J := isHomogeneousIdeal_map_of_surjective (stHom_surjective e) hIVal_hom
  have hJ_fg : J.FG := IsNoetherian.noetherian J
  obtain ⟨Sgen, hSgen⟩ := hJ_fg
  classical
  let Hgen : Finset (MvPolynomial (Fin (n + 1)) ℂ) :=
    Sgen.biUnion fun g => (Finset.range (g.totalDegree + 1)).image
      fun d => MvPolynomial.homogeneousComponent d g
  have hHgen_sub : (Hgen : Set (MvPolynomial (Fin (n + 1)) ℂ)) ⊆ J := by
    intro f hf
    rw [Finset.mem_coe, Finset.mem_biUnion] at hf
    rcases hf with ⟨g, hgS, hfg⟩
    rw [Finset.mem_image] at hfg
    rcases hfg with ⟨d, _, rfl⟩
    exact hJ_hom g (hSgen ▸ Ideal.subset_span hgS) d
  have hHgen_span : Ideal.span (Hgen : Set (MvPolynomial (Fin (n + 1)) ℂ)) = J := by
    apply le_antisymm (Ideal.span_le.mpr hHgen_sub)
    rw [← hSgen, Ideal.span_le]
    intro g hgS
    rw [← MvPolynomial.sum_homogeneousComponent g]
    refine Ideal.sum_mem _ fun d hd => Ideal.subset_span ?_
    rw [Finset.mem_coe, Finset.mem_biUnion]
    exact ⟨g, hgS, Finset.mem_image.mpr ⟨d, hd, rfl⟩⟩
  let eqv := Hgen.equivFin
  let h : Fin Hgen.card → MvPolynomial (Fin (n + 1)) ℂ := fun j => (eqv.symm j).1
  refine ⟨Hgen.card, h, ?_, ?_⟩
  · intro j
    have hmem := (eqv.symm j).2
    rw [Finset.mem_biUnion] at hmem
    rcases hmem with ⟨g, _, hfg⟩
    rw [Finset.mem_image] at hfg
    rcases hfg with ⟨d, _, hd⟩
    refine ⟨d, ?_⟩
    change (eqv.symm j).1.IsHomogeneous d
    rw [← hd]
    exact MvPolynomial.homogeneousComponent_isHomogeneous d g
  · intro p
    constructor
    · rintro ⟨z, hz, rfl, w, hw, hwV, hclose⟩ j
      have hhj : h j ∈ J := hHgen_sub (eqv.symm j).2
      have hsurj : Function.Surjective (MvPolynomial.map (σ := Fin (n + 1)) (stHom e)) :=
        MvPolynomial.map_surjective _ (stHom_surjective e)
      rw [Ideal.mem_map_iff_of_surjective _ hsurj] at hhj
      rcases hhj with ⟨g, hgIVal, hgst⟩
      choose hw_mem hw_st using fun i => (infinitesimallyClose_iff e (z i) (w i)).mp (hclose i)
      let wO : Fin (n + 1) → O := fun i => ⟨w i, hw_mem i⟩
      have hev_O : MvPolynomial.eval wO g = 0 := by
        apply Subtype.val_injective
        change O.subtype (MvPolynomial.eval wO g) = 0
        have hev_map : ∀ q : MvPolynomial (Fin (n + 1)) O,
            O.subtype (MvPolynomial.eval wO q) = MvPolynomial.eval w (MvPolynomial.map O.subtype q) := by
          intro q
          induction q using MvPolynomial.induction_on with
          | C r => simp
          | add p₁ p₂ ih₁ ih₂ => rw [map_add, map_add, map_add, map_add, ih₁, ih₂]
          | mul_X p i ihp =>
            rw [map_mul, map_mul, map_mul, map_mul, ihp, MvPolynomial.eval_X,
              MvPolynomial.map_X, MvPolynomial.eval_X]
            rfl
        rw [hev_map g]
        exact hgIVal w hw hwV
      have hev_z : MvPolynomial.eval z (h j) = 0 := by
        rw [← hgst]
        have hev_map : ∀ q : MvPolynomial (Fin (n + 1)) O,
            MvPolynomial.eval z (MvPolynomial.map (stHom e) q) =
              stHom e (MvPolynomial.eval wO q) := by
          intro q
          induction q using MvPolynomial.induction_on with
          | C r => simp
          | add p₁ p₂ ih₁ ih₂ => rw [map_add, map_add, map_add, map_add, ih₁, ih₂]
          | mul_X p i ihp =>
            rw [map_mul, map_mul, map_mul, map_mul, ihp, MvPolynomial.map_X,
              MvPolynomial.eval_X, MvPolynomial.eval_X, hw_st i]
        rw [hev_map g, hev_O, map_zero]
      have hhom : ∃ d, (h j).IsHomogeneous d := by
        have hmem := (eqv.symm j).2
        rw [Finset.mem_biUnion] at hmem
        rcases hmem with ⟨g', _, hfg'⟩
        rw [Finset.mem_image] at hfg'
        rcases hfg' with ⟨d, _, hd⟩
        refine ⟨d, ?_⟩
        change (eqv.symm j).1.IsHomogeneous d
        rw [← hd]
        exact MvPolynomial.homogeneousComponent_isHomogeneous d g'
      rcases hhom with ⟨d, hd⟩
      exact (eval_rep_eq_zero_iff hd hz).mpr hev_z
    · intro hp_van
      set z : Fin (n + 1) → ℂ := p.rep
      have hz : z ≠ 0 := Projectivization.rep_nonzero p
      have hJ_van : ∀ f ∈ J, MvPolynomial.eval z f = 0 := by
        intro f hf
        rw [← hHgen_span] at hf
        have hle : Ideal.span (Hgen : Set (MvPolynomial (Fin (n + 1)) ℂ)) ≤
            RingHom.ker (MvPolynomial.eval z) := by
          rw [Ideal.span_le]
          intro g hg
          change MvPolynomial.eval z g = 0
          have := hp_van (eqv ⟨g, hg⟩)
          simpa [h, z] using this
        exact hle hf
      let Φz : MvPolynomial (Fin (n + 1)) O →+* ℂ :=
        (MvPolynomial.eval z).comp (MvPolynomial.map (stHom e))
      have hIVal_le_ker : IVal ≤ RingHom.ker Φz := fun f hf =>
        hJ_van _ (Ideal.mem_map_of_mem _ hf)
      have hIV_ne_top : IV ≠ ⊤ := by
        intro htop
        have h1 : (1 : MvPolynomial (Fin (n + 1)) O) ∈ IVal := by
          change MvPolynomial.map O.subtype 1 ∈ IV
          rw [map_one, htop]; exact Submodule.mem_top
        have h0 : Φz 1 = 0 := hIVal_le_ker h1
        rw [map_one] at h0
        exact one_ne_zero h0
      have hmin_fin : IV.minimalPrimes.Finite := IV.finite_minimalPrimes_of_isNoetherianRing
      have hIV_eq_sInf : IV = sInf IV.minimalPrimes := by
        rw [Ideal.sInf_minimalPrimes, hIV_rad.radical]
      have hex_P : ∃ P ∈ IV.minimalPrimes, P.comap (MvPolynomial.map O.subtype) ≤ RingHom.ker Φz := by
        have hker_prime : (RingHom.ker Φz).IsPrime := by
          have : Function.Surjective Φz := fun c => ⟨MvPolynomial.C (embedC e c), by
            simp only [Φz, RingHom.comp_apply, MvPolynomial.map_C, MvPolynomial.eval_C]
            exact stHom_embedC e c⟩
          exact (RingHom.ker_isMaximal_of_surjective Φz this).isPrime
        have hinf_le : ⨅ P ∈ hmin_fin.toFinset, P.comap (MvPolynomial.map O.subtype) ≤
            RingHom.ker Φz := by
          intro f hf
          apply hIVal_le_ker
          change MvPolynomial.map O.subtype f ∈ IV
          rw [hIV_eq_sInf, Ideal.mem_sInf]
          intro P hP
          have hf' := Ideal.mem_iInf.mp hf P
          exact Ideal.mem_iInf.mp hf' (hmin_fin.mem_toFinset.mpr hP)
        have hrec : ∀ (S : Finset (Ideal (MvPolynomial (Fin (n + 1)) (AlgebraicClosure H)))),
            S.Nonempty →
            (⨅ P ∈ S, P.comap (MvPolynomial.map O.subtype)) ≤ RingHom.ker Φz →
            ∃ P ∈ S, P.comap (MvPolynomial.map O.subtype) ≤ RingHom.ker Φz := by
          intro S
          induction S using Finset.induction_on with
          | empty => intro hne; exact absurd hne Finset.not_nonempty_empty
          | insert Q S hQ ihS =>
            intro _ hle
            by_cases hS : S.Nonempty
            · rw [Finset.iInf_insert] at hle
              rcases hker_prime.inf_le.mp hle with h1 | h2
              · exact ⟨Q, Finset.mem_insert_self Q S, h1⟩
              · obtain ⟨P, hPS, hPle⟩ := ihS hS h2
                exact ⟨P, Finset.mem_insert_of_mem hPS, hPle⟩
            · rw [Finset.not_nonempty_iff_eq_empty] at hS
              subst hS
              refine ⟨Q, Finset.mem_singleton_self Q, fun f hf => hle ?_⟩
              exact Ideal.mem_iInf.mpr fun P => Ideal.mem_iInf.mpr fun hP => by
                rcases Finset.mem_singleton.mp hP with rfl
                exact hf
        have hne : hmin_fin.toFinset.Nonempty := by
          obtain ⟨P, hP⟩ := Ideal.nonempty_minimalPrimes hIV_ne_top
          exact ⟨P, hmin_fin.mem_toFinset.mpr hP⟩
        obtain ⟨P, hPmem, hPle⟩ := hrec hmin_fin.toFinset hne hinf_le
        exact ⟨P, hmin_fin.mem_toFinset.mp hPmem, hPle⟩
      obtain ⟨P, hP_min, hPO_le_ker⟩ := hex_P
      have hP_prime : P.IsPrime := hP_min.1.1
      have hIV_le_P : IV ≤ P := hP_min.1.2
      have hP_hom : IsHomogeneousIdeal P := isHomogeneousIdeal_of_mem_minimalPrimes hIV_hom hP_min
      obtain ⟨w, hw, hwP, hclose⟩ := exists_shadow_lift_of_prime e z hz P hP_prime hP_hom hPO_le_ker
      have hwV : Projectivization.mk (AlgebraicClosure H) w hw ∈ V := by
        rcases hV with ⟨mV, fV, hfV_hom, hfV_iff⟩
        rw [hfV_iff]
        intro j
        rcases hfV_hom j with ⟨dj, hdj⟩
        rw [eval_rep_eq_zero_iff hdj hw]
        have hfV_IV : fV j ∈ IV := fun u hu huV =>
          (eval_rep_eq_zero_iff hdj hu).mp ((hfV_iff _).mp huV j)
        exact hwP (fV j) (hIV_le_P hfV_IV)
      exact ⟨z, hz, Projectivization.mk_rep p, w, hw, hwV, hclose⟩

end MainProof

end Mo81205Proof

theorem OMA.solution : type_of% @OMA.S_mo_81205.main := by
  intro H _ _ _ _ e _ n V hV
  exact Mo81205Proof.shadow_isProjectiveZeroLocus e n V hV

