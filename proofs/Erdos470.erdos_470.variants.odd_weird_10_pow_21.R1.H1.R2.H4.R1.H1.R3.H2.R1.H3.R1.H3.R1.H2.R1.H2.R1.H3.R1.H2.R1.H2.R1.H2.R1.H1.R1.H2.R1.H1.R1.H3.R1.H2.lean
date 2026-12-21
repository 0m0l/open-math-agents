import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1

-- Proof of Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2
-- Credit: @para1lel (adapting our H1 PR #317567 engine and standard Erdos470 sigmaPE/complement helpers)

namespace Erdos470H3R1H2

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

private lemma sigmaPE_pos (p e : ℕ) : 0 < sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => simp only [sigmaPE]; exact Nat.add_pos_left ih _

private lemma sigmaPE_ge_pow (p e : ℕ) : p ^ e ≤ sigmaPE p e := by
  cases e with
  | zero => simp [sigmaPE]
  | succ e => simp only [sigmaPE]; exact Nat.le_add_left _ _

private lemma sigmaPE_eq_sum (p e : ℕ) :
    sigmaPE p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => rw [sigmaPE, Finset.sum_range_succ, ih]

private lemma sigmaPE_succ_eq (p e : ℕ) :
    sigmaPE p (e + 1) = 1 + p * sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih =>
    change sigmaPE p (e + 1) + p ^ (e + 2) = 1 + p * (sigmaPE p e + p ^ (e + 1))
    rw [ih]
    have hpow : p * p ^ (e + 1) = p ^ (e + 2) := by rw [← pow_succ']
    rw [mul_add, hpow]; ring

private lemma sigmaPE_ge_add_one {p e : ℕ} (he : 1 ≤ e) : p + 1 ≤ sigmaPE p e := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  rw [sigmaPE_succ_eq]
  have h1 : 1 ≤ sigmaPE p k := sigmaPE_pos p k
  have h2 : p * 1 ≤ p * sigmaPE p k := Nat.mul_le_mul_left p h1
  omega

private lemma sigmaPE_mul_pred_lt {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
    (p - 1) * sigmaPE p e < p * p ^ e := by
  induction e with
  | zero => simp [sigmaPE]; omega
  | succ e ih =>
    rw [sigmaPE, mul_add]
    have h1 : (p - 1) * p ^ (e + 1) + p ^ (e + 1) = p * p ^ (e + 1) := by
      have : p - 1 + 1 = p := by omega
      calc (p - 1) * p ^ (e + 1) + p ^ (e + 1)
          = (p - 1 + 1) * p ^ (e + 1) := by ring
        _ = p * p ^ (e + 1) := by rw [this]
    have h2 : p * p ^ e = p ^ (e + 1) := by rw [← pow_succ']
    omega

private lemma sigmaPE_mul_78_lt {p : ℕ} (hp : 79 ≤ p) (e : ℕ) :
    78 * sigmaPE p e < 79 * p ^ e := by
  have hlt := sigmaPE_mul_pred_lt (p := p) (by omega) e
  have h1 : 78 * p ≤ 79 * (p - 1) := by omega
  have h2 : 78 * sigmaPE p e * p < 79 * p ^ e * p := by
    calc 78 * sigmaPE p e * p
        = 78 * p * sigmaPE p e := by ring
      _ ≤ 79 * (p - 1) * sigmaPE p e := Nat.mul_le_mul_right _ h1
      _ = 79 * ((p - 1) * sigmaPE p e) := by ring
      _ < 79 * (p * p ^ e) := Nat.mul_lt_mul_of_pos_left hlt (by decide)
      _ = 79 * p ^ e * p := by ring
  exact Nat.lt_of_mul_lt_mul_right h2

private lemma sum_divisors_prime_pow_eq_sigmaPE {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∑ d ∈ (p ^ e).divisors, d = sigmaPE p e := by
  rw [Nat.sum_divisors_prime_pow hp, sigmaPE_eq_sum]

private lemma sum_divisors_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * (∑ d ∈ b.divisors, d) := by
  have h1 : (ArithmeticFunction.sigma 1) (a * b) =
      (ArithmeticFunction.sigma 1) a * (ArithmeticFunction.sigma 1) b :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h
  simpa [ArithmeticFunction.sigma_apply] using h1

private lemma sum_div_split {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
  rw [← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
  omega

private lemma pseudoperfect_of_complement {n : ℕ} (hn : 0 < n)
    (hAb : 2 * n < ∑ d ∈ n.divisors, d)
    {T : Finset ℕ} (hT : T ⊆ n.properDivisors)
    (hsum : ∑ d ∈ T, d = (∑ d ∈ n.divisors, d) - 2 * n) :
    n.Pseudoperfect := by
  have hsplit := sum_div_split hn
  refine ⟨hn, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hsdiff := Finset.sum_sdiff (f := fun d : ℕ => d) hT
  omega

-- Subset-sum reachability inside m.properDivisors
private def Reach (m k : ℕ) : Prop :=
  ∃ T ⊆ m.properDivisors, ∑ d ∈ T, d = k

private def HasCov (m R : ℕ) : Prop :=
  ∀ k ≤ R, k ≠ 2 → k ≠ 5 → k ≠ 6 → k ≠ 26 → Reach m k

private lemma reach_of_dvd {m n k : ℕ} (hmn : m ∣ n) (hn : 0 < n) (hr : Reach m k) :
    Reach n k := by
  rcases hr with ⟨T, hT, hsum⟩
  refine ⟨T, fun d hd => ?_, hsum⟩
  have hdm := Nat.mem_properDivisors.mp (hT hd)
  exact Nat.mem_properDivisors.mpr ⟨hdm.1.trans hmn, lt_of_lt_of_le hdm.2 (Nat.le_of_dvd hn hmn)⟩

-- Step 1: Base coverage of 2079 = 3^3 * 7 * 11 up to 1734 (holes only 2, 5, 6, 26)
private def maskOfList : List ℕ → ℕ
  | [] => 1
  | d :: ds => let m := maskOfList ds; m ||| (m <<< d)

private lemma maskOfList_sound (L : List ℕ) (hnd : L.Nodup) :
    ∀ k, (maskOfList L).testBit k = true → ∃ T ⊆ L.toFinset, ∑ d ∈ T, d = k := by
  induction L with
  | nil =>
    intro k hk
    cases k with
    | zero => exact ⟨∅, by simp, by simp⟩
    | succ k => simp [maskOfList, Nat.testBit_succ] at hk
  | cons d ds ih =>
    intro k hk
    rw [List.nodup_cons] at hnd
    simp only [maskOfList, Nat.testBit_or, Bool.or_eq_true] at hk
    rcases hk with h1 | h2
    · obtain ⟨T, hT, hsum⟩ := ih hnd.2 k h1
      exact ⟨T, hT.trans (by intro x hx; simp [List.mem_toFinset.mp hx]), hsum⟩
    · rw [Nat.testBit_shiftLeft] at h2
      simp only [ge_iff_le, decide_eq_true_eq, Bool.and_eq_true] at h2
      obtain ⟨T, hT, hsum⟩ := ih hnd.2 (k - d) h2.2
      have hdT : d ∉ T := fun h => hnd.1 (List.mem_toFinset.mp (hT h))
      refine ⟨insert d T, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxT
        · simp
        · exact List.mem_toFinset.mpr (List.mem_cons_of_mem d (List.mem_toFinset.mp (hT hxT)))
      · rw [Finset.sum_insert hdT, hsum]; omega

private def divs2079 : List ℕ :=
  [1, 3, 7, 9, 11, 21, 27, 33, 63, 77, 99, 189, 231, 297, 693]

private lemma divs2079_nodup : divs2079.Nodup := by decide

private lemma divs2079_sub : ∀ d ∈ divs2079, d ∈ (2079 : ℕ).properDivisors := by decide

private lemma mask2079_ok :
    ∀ k : Fin 1735, k.1 ≠ 2 → k.1 ≠ 5 → k.1 ≠ 6 → k.1 ≠ 26 →
      (maskOfList divs2079).testBit k.1 = true := by decide +kernel

private lemma hasCov_2079 : HasCov 2079 1734 := by
  intro k hk h2 h5 h6 h26
  have hbit := mask2079_ok ⟨k, by omega⟩ h2 h5 h6 h26
  obtain ⟨T, hT, hsum⟩ := maskOfList_sound divs2079 divs2079_nodup k hbit
  exact ⟨T, fun d hd => divs2079_sub d (List.mem_toFinset.mp (hT hd)), hsum⟩

-- Step 2: Residue promotion by 3 and 11, and coprime prime-power promotion
private lemma image_mul_properDivisors {m p : ℕ} (hp : 0 < p) {T : Finset ℕ}
    (hT : T ⊆ m.properDivisors) :
    T.image (p * ·) ⊆ (p * m).properDivisors ∧ ∑ d ∈ T.image (p * ·), d = p * ∑ d ∈ T, d := by
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
    have hdm := Nat.mem_properDivisors.mp (hT hd)
    exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul_left p hdm.1, Nat.mul_lt_mul_of_pos_left hdm.2 hp⟩
  · rw [Finset.sum_image (fun a _ b _ hab => Nat.eq_of_mul_eq_mul_left hp hab), ← Finset.mul_sum]

private lemma hasCov_mul_3 {m R : ℕ} (h2079 : 2079 ∣ m) (hm : 0 < m) (hR : 1734 ≤ R)
    (hcov : HasCov m R) : HasCov (3 * m) (3 * R) := by
  intro k hk h2 h5 h6 h26
  by_cases hle : k ≤ R
  · exact reach_of_dvd (dvd_mul_left m 3) (by omega) (hcov k hle h2 h5 h6 h26)
  · have hk92 : 92 ≤ k := by omega
    have h3m_gt11 : 11 < 3 * m := by have := Nat.le_of_dvd hm h2079; omega
    have h11_dvd : 11 ∣ 3 * m := ((by decide : 11 ∣ 2079).trans h2079).trans (dvd_mul_left m 3)
    have hmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases hmod with h0 | h1 | h2m
    · have hq : 27 ≤ k / 3 ∧ k / 3 ≤ R := by omega
      obtain ⟨T, hT, hsum⟩ := hcov (k / 3) hq.2 (by omega) (by omega) (by omega) (by omega)
      have ⟨himg, himg_sum⟩ := image_mul_properDivisors (by decide : 0 < 3) hT
      exact ⟨T.image (3 * ·), himg, by rw [himg_sum, hsum]; omega⟩
    · have hq : 27 ≤ (k - 1) / 3 ∧ (k - 1) / 3 ≤ R := by omega
      obtain ⟨T, hT, hsum⟩ := hcov ((k - 1) / 3) hq.2 (by omega) (by omega) (by omega) (by omega)
      have ⟨himg, himg_sum⟩ := image_mul_properDivisors (by decide : 0 < 3) hT
      have h1not : 1 ∉ T.image (3 * ·) := by
        intro hx; obtain ⟨d, _, hd⟩ := Finset.mem_image.mp hx; omega
      refine ⟨insert 1 (T.image (3 * ·)), ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Nat.mem_properDivisors.mpr ⟨one_dvd _, by omega⟩
        · exact himg hx'
      · rw [Finset.sum_insert h1not, himg_sum, hsum]; omega
    · have hq : 27 ≤ (k - 11) / 3 ∧ (k - 11) / 3 ≤ R := by omega
      obtain ⟨T, hT, hsum⟩ := hcov ((k - 11) / 3) hq.2 (by omega) (by omega) (by omega) (by omega)
      have ⟨himg, himg_sum⟩ := image_mul_properDivisors (by decide : 0 < 3) hT
      have h11not : 11 ∉ T.image (3 * ·) := by
        intro hx; obtain ⟨d, _, hd⟩ := Finset.mem_image.mp hx; omega
      refine ⟨insert 11 (T.image (3 * ·)), ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Nat.mem_properDivisors.mpr ⟨h11_dvd, h3m_gt11⟩
        · exact himg hx'
      · rw [Finset.sum_insert h11not, himg_sum, hsum]; omega

private def rep11 : ℕ → Finset ℕ
  | 0 => ∅
  | 1 => {1}
  | 2 => {3, 21}
  | 3 => {3}
  | 4 => {1, 3}
  | 5 => {27}
  | 6 => {1, 27}
  | 7 => {7}
  | 8 => {1, 7}
  | 9 => {9}
  | _ => {1, 9}

private lemma rep11_props :
    ∀ r : Fin 11, (∑ x ∈ rep11 r.1, x) % 11 = r.1 ∧
      (∑ x ∈ rep11 r.1, x) ≤ 28 ∧
      (∀ x ∈ rep11 r.1, x ∣ 189 ∧ ¬ 11 ∣ x ∧ x ≤ 27) := by decide

private lemma hasCov_mul_11 {m R : ℕ} (h2079 : 2079 ∣ m) (hm : 0 < m) (hR : 1734 ≤ R)
    (hcov : HasCov m R) : HasCov (11 * m) (11 * R) := by
  intro k hk h2 h5 h6 h26
  by_cases hle : k ≤ R
  · exact reach_of_dvd (dvd_mul_left m 11) (by omega) (hcov k hle h2 h5 h6 h26)
  · have hk325 : 325 ≤ k := by omega
    have h189 : 189 ∣ 11 * m := ((by decide : 189 ∣ 2079).trans h2079).trans (dvd_mul_left m 11)
    have h11m_gt27 : 27 < 11 * m := by have := Nat.le_of_dvd hm h2079; omega
    let r : Fin 11 := ⟨k % 11, Nat.mod_lt k (by decide)⟩
    have ⟨hrmod, hrle, hrel⟩ := rep11_props r
    let s := ∑ x ∈ rep11 r.1, x
    have hq : 27 ≤ (k - s) / 11 ∧ (k - s) / 11 ≤ R := by
      have : s ≤ 28 := hrle
      omega
    have hks_dvd : 11 ∣ k - s := by
      have : s % 11 = k % 11 := hrmod
      have : s ≤ k := by omega
      omega
    obtain ⟨T, hT, hsum⟩ := hcov ((k - s) / 11) hq.2 (by omega) (by omega) (by omega) (by omega)
    have ⟨himg, himg_sum⟩ := image_mul_properDivisors (by decide : 0 < 11) hT
    have hdisj : Disjoint (rep11 r.1) (T.image (11 * ·)) := by
      rw [Finset.disjoint_left]
      intro x hxA hxB
      obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hxB
      exact (hrel (11 * d) hxA).2.1 (dvd_mul_right 11 d)
    refine ⟨rep11 r.1 ∪ T.image (11 * ·), ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_union.mp hx with hxA | hxB
      · have hxp := hrel x hxA
        exact Nat.mem_properDivisors.mpr ⟨hxp.1.trans h189, by omega⟩
      · exact himg hxB
    · rw [Finset.sum_union hdisj, himg_sum, hsum]
      change s + 11 * ((k - s) / 11) = k
      rw [Nat.mul_div_cancel' hks_dvd]
      have : s ≤ k := by omega
      omega

private lemma hasCov_3_7_11 {a b : ℕ} (ha : 3 ≤ a) (hb : 1 ≤ b) :
    HasCov (3 ^ a * 7 * 11 ^ b) (1734 * 3 ^ (a - 3) * 11 ^ (b - 1)) := by
  obtain ⟨da, rfl⟩ : ∃ da, a = da + 3 := ⟨a - 3, by omega⟩
  obtain ⟨db, rfl⟩ : ∃ db, b = db + 1 := ⟨b - 1, by omega⟩
  have h1 : ∀ x : ℕ, HasCov (3 ^ (x + 3) * 7 * 11) (1734 * 3 ^ x) := by
    intro x
    induction x with
    | zero => simpa using hasCov_2079
    | succ x ih =>
      have h2079 : 2079 ∣ 3 ^ (x + 3) * 7 * 11 := by
        refine ⟨3 ^ x, ?_⟩
        calc 3 ^ (x + 3) * 7 * 11 = (3 ^ 3 * 7 * 11) * 3 ^ x := by rw [pow_add]; ring
          _ = 2079 * 3 ^ x := by norm_num
      have hR : 1734 ≤ 1734 * 3 ^ x := Nat.le_mul_of_pos_right 1734 (by positivity)
      have hstep := hasCov_mul_3 h2079 (by positivity) hR ih
      have hm : 3 * (3 ^ (x + 3) * 7 * 11) = 3 ^ (x + 1 + 3) * 7 * 11 := by rw [pow_add, pow_add]; ring
      have hR' : 3 * (1734 * 3 ^ x) = 1734 * 3 ^ (x + 1) := by rw [pow_succ]; ring
      rwa [hm, hR'] at hstep
  have h2 : ∀ y : ℕ, HasCov (3 ^ (da + 3) * 7 * 11 ^ (y + 1)) (1734 * 3 ^ da * 11 ^ y) := by
    intro y
    induction y with
    | zero => simpa using h1 da
    | succ y ih =>
      have h2079 : 2079 ∣ 3 ^ (da + 3) * 7 * 11 ^ (y + 1) := by
        refine ⟨3 ^ da * 11 ^ y, ?_⟩
        calc 3 ^ (da + 3) * 7 * 11 ^ (y + 1)
            = (3 ^ 3 * 7 * 11) * (3 ^ da * 11 ^ y) := by rw [pow_add, pow_succ]; ring
          _ = 2079 * (3 ^ da * 11 ^ y) := by norm_num
      have hR : 1734 ≤ 1734 * 3 ^ da * 11 ^ y := by
        have h3 : 1 ≤ 3 ^ da := Nat.one_le_pow _ _ (by decide)
        have h11 : 1 ≤ 11 ^ y := Nat.one_le_pow _ _ (by decide)
        calc 1734 = 1734 * 1 * 1 := by decide
          _ ≤ 1734 * 3 ^ da * 11 ^ y := Nat.mul_le_mul (Nat.mul_le_mul_left 1734 h3) h11
      have hstep := hasCov_mul_11 h2079 (by positivity) hR ih
      have hm : 11 * (3 ^ (da + 3) * 7 * 11 ^ (y + 1)) = 3 ^ (da + 3) * 7 * 11 ^ (y + 1 + 1) := by
        rw [pow_succ]; ring
      have hR' : 11 * (1734 * 3 ^ da * 11 ^ y) = 1734 * 3 ^ da * 11 ^ (y + 1) := by
        rw [pow_succ]; ring
      rwa [hm, hR'] at hstep
  simpa using h2 db

private lemma hasCov_mul_coprime_prime_pow {m p R : ℕ} (hm : 0 < m) (hp : p.Prime)
    (hndvd : ¬ p ∣ m) (hR : 1734 ≤ R) (hgap : 3 * p + 26 ≤ R) (hcov : HasCov m R) :
    ∀ e : ℕ, HasCov (m * p ^ e) (R * sigmaPE p e) := by
  intro e
  induction e with
  | zero => simpa [sigmaPE] using hcov
  | succ e ih =>
    intro k hk h2 h5 h6 h26
    have hppos : 0 < p := hp.pos
    have hpe_pos : 0 < p ^ (e + 1) := pow_pos hppos (e + 1)
    have hRe_ge : R ≤ R * sigmaPE p e := Nat.le_mul_of_pos_right R (sigmaPE_pos p e)
    have hRsucc : R * sigmaPE p (e + 1) = R + p * (R * sigmaPE p e) := by
      rw [sigmaPE_succ_eq]; ring
    rw [hRsucc] at hk
    by_cases hle : k ≤ R
    · exact reach_of_dvd (dvd_mul_right m (p ^ (e + 1))) (Nat.mul_pos hm hpe_pos)
        (hcov k hle h2 h5 h6 h26)
    · let Re := R * sigmaPE p e
      let y0 := (k - 27) / p
      let y : ℕ :=
        if Re < y0 then Re
        else if y0 = 2 then 1
        else if y0 = 5 then 4
        else if y0 = 6 then 4
        else if y0 = 26 then 25
        else y0
      have hy_le : y ≤ Re := by
        dsimp only [y]; split_ifs <;> omega
      have hy_ok : y ≠ 2 ∧ y ≠ 5 ∧ y ≠ 6 ∧ y ≠ 26 := by
        dsimp only [y]; split_ifs <;> omega
      have hrem : 27 ≤ k - p * y ∧ k - p * y ≤ R := by
        have hdiv : p * y0 ≤ k - 27 ∧ k - 27 < p * y0 + p := by
          have h1 := Nat.mul_div_le (k - 27) p
          have h2' := Nat.lt_div_mul_add (a := k - 27) hppos
          rw [Nat.mul_comm] at h2'
          exact ⟨h1, by omega⟩
        dsimp only [y]
        split_ifs with hgt hy2 hy5 hy6 hy26
        · have h1 : p * (Re + 1) ≤ p * y0 := Nat.mul_le_mul_left p (by omega)
          have h2' : p * (Re + 1) = p * Re + p := by ring
          have hk' : k ≤ R + p * Re := hk
          exact ⟨by omega, by omega⟩
        · rw [hy2] at hdiv; exact ⟨by omega, by omega⟩
        · rw [hy5] at hdiv; exact ⟨by omega, by omega⟩
        · rw [hy6] at hdiv; exact ⟨by omega, by omega⟩
        · rw [hy26] at hdiv; exact ⟨by omega, by omega⟩
        · exact ⟨by omega, by omega⟩
      have hpy_le : p * y ≤ k := by omega
      obtain ⟨T0, hT0, hsum0⟩ := hcov (k - p * y) hrem.2 (by omega) (by omega) (by omega) (by omega)
      obtain ⟨T1, hT1, hsum1⟩ := ih y hy_le hy_ok.1 hy_ok.2.1 hy_ok.2.2.1 hy_ok.2.2.2
      have ⟨himg, himg_sum⟩ := image_mul_properDivisors hppos hT1
      have hpm_eq : p * (m * p ^ e) = m * p ^ (e + 1) := by rw [pow_succ]; ring
      rw [hpm_eq] at himg
      have hdisj : Disjoint T0 (T1.image (p * ·)) := by
        rw [Finset.disjoint_left]
        intro x hx0 hx1
        obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hx1
        have hdm := (Nat.mem_properDivisors.mp (hT0 hx0)).1
        exact hndvd ((dvd_mul_right p d).trans hdm)
      refine ⟨T0 ∪ T1.image (p * ·), ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_union.mp hx with hx0 | hx1
        · have hxm := Nat.mem_properDivisors.mp (hT0 hx0)
          exact Nat.mem_properDivisors.mpr
            ⟨hxm.1.trans (dvd_mul_right m (p ^ (e + 1))),
             lt_of_lt_of_le hxm.2 (Nat.le_mul_of_pos_right m hpe_pos)⟩
        · exact himg hx1
      · rw [Finset.sum_union hdisj, hsum0, himg_sum, hsum1]; omega

-- Step 3: Prime lower bounds and coprimality helpers
private lemma primes_ge_75 {p0 p1 p2 p3 p4 : ℕ}
    (hp0 : p0.Prime) (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (h0 : 75 ≤ p0) (h01 : p0 < p1) (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4) :
    79 ≤ p0 ∧ 83 ≤ p1 ∧ 89 ≤ p2 ∧ 97 ≤ p3 ∧ 101 ≤ p4 := by
  have hcheck : ∀ x : Fin 101, 75 ≤ x.1 → x.1.Prime → x.1 = 79 ∨ x.1 = 83 ∨ x.1 = 89 ∨ x.1 = 97 := by
    decide +kernel
  have hchk : ∀ x, x < 101 → 75 ≤ x → x.Prime → x = 79 ∨ x = 83 ∨ x = 89 ∨ x = 97 :=
    fun x hx => hcheck ⟨x, hx⟩
  have hp0' : 79 ≤ p0 := by
    by_contra hlt; push Not at hlt
    have := hchk p0 (by omega) h0 hp0; omega
  have hp1' : 83 ≤ p1 := by
    by_contra hlt; push Not at hlt
    have := hchk p1 (by omega) (by omega) hp1; omega
  have hp2' : 89 ≤ p2 := by
    by_contra hlt; push Not at hlt
    have := hchk p2 (by omega) (by omega) hp2; omega
  have hp3' : 97 ≤ p3 := by
    by_contra hlt; push Not at hlt
    have := hchk p3 (by omega) (by omega) hp3; omega
  have hp4' : 101 ≤ p4 := by
    by_contra hlt; push Not at hlt
    have := hchk p4 (by omega) (by omega) hp4; omega
  exact ⟨hp0', hp1', hp2', hp3', hp4'⟩

private lemma primes_1mod3_4_ge_79 {r0 r1 r2 r3 : ℕ}
    (_hr0 : r0.Prime) (hr1 : r1.Prime) (hr2 : r2.Prime) (hr3 : r3.Prime)
    (hm0 : r0 % 3 = 1) (hm1 : r1 % 3 = 1) (hm2 : r2 % 3 = 1) (hm3 : r3 % 3 = 1)
    (h0 : 79 ≤ r0) (h01 : r0 < r1) (h12 : r1 < r2) (h23 : r2 < r3) :
    79 ≤ r0 ∧ 97 ≤ r1 ∧ 103 ≤ r2 ∧ 109 ≤ r3 := by
  have hcheck : ∀ x : Fin 109, 79 ≤ x.1 → x.1 % 3 = 1 → x.1.Prime →
      x.1 = 79 ∨ x.1 = 97 ∨ x.1 = 103 := by decide +kernel
  have hchk : ∀ x, x < 109 → 79 ≤ x → x % 3 = 1 → x.Prime →
      x = 79 ∨ x = 97 ∨ x = 103 := fun x hx => hcheck ⟨x, hx⟩
  have h1 : 97 ≤ r1 := by
    by_contra hlt; push Not at hlt
    have := hchk r1 (by omega) (by omega) hm1 hr1; omega
  have h2 : 103 ≤ r2 := by
    by_contra hlt; push Not at hlt
    have := hchk r2 (by omega) (by omega) hm2 hr2; omega
  have h3 : 109 ≤ r3 := by
    by_contra hlt; push Not at hlt
    have := hchk r3 (by omega) (by omega) hm3 hr3; omega
  exact ⟨h0, h1, h2, h3⟩

private lemma prime_1mod3_ge_211 {p3 p4 : ℕ}
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hm3 : p3 % 3 = 1) (hm4 : p4 % 3 = 1)
    (h3 : 211 ≤ p3) (h34 : p3 < p4) : 223 ≤ p4 := by
  have hcheck : ∀ x : Fin 223, 211 ≤ x.1 → x.1 % 3 = 1 → x.1.Prime → x.1 = 211 := by decide +kernel
  have hchk : ∀ x, x < 223 → 211 ≤ x → x % 3 = 1 → x.Prime → x = 211 := fun x hx => hcheck ⟨x, hx⟩
  by_contra hlt; push Not at hlt
  have h4 := hchk p4 hlt (by omega) hm4 hp4
  have h3' := hchk p3 (by omega) h3 hm3 hp3
  omega

private lemma coprime_pow_of_ne_prime {p q e : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    Nat.Coprime (p ^ e) q :=
  ((Nat.coprime_primes hp hq).mpr hne).pow_left e

private lemma not_dvd_of_coprime {p m : ℕ} (hp : p.Prime) (h : Nat.Coprime m p) : ¬ p ∣ m := by
  intro hd
  have := Nat.dvd_gcd hd (dvd_refl p)
  rw [h.gcd_eq_one] at this
  exact hp.ne_one (Nat.dvd_one.mp this)

-- Step 4: Prefix gcd filter over all 70 valid (a, b, c, d) tuples
private def prefixB (a b c d : ℕ) : ℕ := 3 ^ a * 7 * 11 ^ b * 29 ^ c * 73 ^ d

private def prefixSig (a b c d : ℕ) : ℕ :=
  sigmaPE 3 a * 8 * sigmaPE 11 b * sigmaPE 29 c * sigmaPE 73 d

private def isAMGM6 (a b c d : ℕ) : Bool :=
  (a == 3 && b == 1 && c == 4 && d == 1) ||
  (a == 3 && b == 3 && c == 2 && d == 1) ||
  (a == 3 && b == 4 && c == 2 && d == 1) ||
  (a == 6 && b == 4 && c == 1 && d == 1) ||
  (a == 7 && b == 1 && c == 2 && d == 1) ||
  (a == 8 && b == 1 && c == 2 && d == 1)

private def isDelta6Surv (a b c d : ℕ) : Bool :=
  (a == 6 && b == 1 && c == 2 && d == 1) ||
  (a == 3 && b == 4 && c == 1 && d == 1) ||
  (a == 3 && b == 1 && c == 2 && d == 1)

private def prefixTupleOk (a b c d : ℕ) : Bool :=
  let B := prefixB a b c d
  if B * 5717264681 < 10 ^ 21 then
    let g := Nat.gcd (prefixSig a b c d) (2 * B)
    (2 % g != 0 && 6 % g != 0 && 26 % g != 0) ||
    isAMGM6 a b c d ||
    (isDelta6Surv a b c d && 2 % g != 0 && 26 % g != 0)
  else true

private lemma prefix_all_ok :
    ∀ a : Fin 10, ∀ b : Fin 5, ∀ c : Fin 4, ∀ d : Fin 3,
      prefixTupleOk (a.1 + 3) (b.1 + 1) (c.1 + 1) (d.1 + 1) = true := by decide +kernel

-- Step 5: Pure integer 4-variable AM-GM closing 7 of the 9 surviving tuples
private lemma amgm4 (a b c d : ℕ) : 256 * (a * b * c * d) ≤ (a + b + c + d) ^ 4 := by
  have h1 : 4 * (a * b) ≤ (a + b) ^ 2 := by nlinarith [sq_nonneg ((a : ℤ) - b)]
  have h2 : 4 * (c * d) ≤ (c + d) ^ 2 := by nlinarith [sq_nonneg ((c : ℤ) - d)]
  have h3 : 4 * ((a + b) * (c + d)) ≤ ((a + b) + (c + d)) ^ 2 := by
    nlinarith [sq_nonneg ((a + b : ℤ) - (c + d))]
  have h4 : 16 * (a * b * c * d) ≤ ((a + b) * (c + d)) ^ 2 := by
    calc 16 * (a * b * c * d) = (4 * (a * b)) * (4 * (c * d)) := by ring
      _ ≤ (a + b) ^ 2 * (c + d) ^ 2 := Nat.mul_le_mul h1 h2
      _ = ((a + b) * (c + d)) ^ 2 := by ring
  have h5 : 16 * ((a + b) * (c + d)) ^ 2 ≤ ((a + b) + (c + d)) ^ 4 := by
    calc 16 * ((a + b) * (c + d)) ^ 2 = (4 * ((a + b) * (c + d))) ^ 2 := by ring
      _ ≤ (((a + b) + (c + d)) ^ 2) ^ 2 := Nat.pow_le_pow_left h3 2
      _ = ((a + b) + (c + d)) ^ 4 := by ring
  calc 256 * (a * b * c * d) = 16 * (16 * (a * b * c * d)) := by ring
    _ ≤ 16 * ((a + b) * (c + d)) ^ 2 := Nat.mul_le_mul_left 16 h4
    _ ≤ ((a + b) + (c + d)) ^ 4 := h5
    _ = (a + b + c + d) ^ 4 := by ring

private lemma amgm_prod4_bound {p0 p1 p2 p3 M u1 u2 d : ℕ}
    (hP : p0 * p1 * p2 * p3 ≤ M)
    (hu1 : M * u1 ^ 4 ≤ 256 * d ^ 4)
    (hu2 : M * u2 ^ 2 ≤ 36 * d ^ 2) :
    (d + u1 + u2) * (p0 * p1 * p2 * p3) ≤
      d * ((p0 + 1) * (p1 + 1) * (p2 + 1) * (p3 + 1)) := by
  set P := p0 * p1 * p2 * p3
  set Q1 := p1 * p2 * p3 + p0 * p2 * p3 + p0 * p1 * p3 + p0 * p1 * p2
  set Q2 := (p0 * p1 + p2 * p3) + (p0 * p2 + p1 * p3) + (p0 * p3 + p1 * p2)
  have hexp : P + Q1 + Q2 ≤ (p0 + 1) * (p1 + 1) * (p2 + 1) * (p3 + 1) := by
    dsimp only [P, Q1, Q2]; linarith
  have hQ1_pow : 256 * P ^ 3 ≤ Q1 ^ 4 := by
    have h := amgm4 (p1 * p2 * p3) (p0 * p2 * p3) (p0 * p1 * p3) (p0 * p1 * p2)
    have heq : (p1 * p2 * p3) * (p0 * p2 * p3) * (p0 * p1 * p3) * (p0 * p1 * p2) = P ^ 3 := by
      dsimp only [P]; ring
    rwa [heq] at h
  have hQ1_lin : u1 * P ≤ d * Q1 := by
    have h4 : (u1 * P) ^ 4 ≤ (d * Q1) ^ 4 := by
      calc (u1 * P) ^ 4 = u1 ^ 4 * P * P ^ 3 := by ring
        _ ≤ u1 ^ 4 * M * P ^ 3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hP)
        _ = (M * u1 ^ 4) * P ^ 3 := by ring
        _ ≤ (256 * d ^ 4) * P ^ 3 := Nat.mul_le_mul_right _ hu1
        _ = d ^ 4 * (256 * P ^ 3) := by ring
        _ ≤ d ^ 4 * Q1 ^ 4 := Nat.mul_le_mul_left _ hQ1_pow
        _ = (d * Q1) ^ 4 := by ring
    by_contra hlt; push Not at hlt
    have := Nat.pow_lt_pow_left hlt (by decide : 4 ≠ 0)
    omega
  have hQ2_sq : 36 * P ≤ Q2 ^ 2 := by
    set x := p0 * p1 + p2 * p3
    set y := p0 * p2 + p1 * p3
    set z := p0 * p3 + p1 * p2
    have hx : 4 * P ≤ x ^ 2 := by
      have : 4 * (p0 * p1 * (p2 * p3)) ≤ (p0 * p1 + p2 * p3) ^ 2 := by
        nlinarith [sq_nonneg ((p0 * p1 : ℤ) - p2 * p3)]
      calc 4 * P = 4 * (p0 * p1 * (p2 * p3)) := by dsimp only [P]; ring
        _ ≤ x ^ 2 := this
    have hy : 4 * P ≤ y ^ 2 := by
      have : 4 * (p0 * p2 * (p1 * p3)) ≤ (p0 * p2 + p1 * p3) ^ 2 := by
        nlinarith [sq_nonneg ((p0 * p2 : ℤ) - p1 * p3)]
      calc 4 * P = 4 * (p0 * p2 * (p1 * p3)) := by dsimp only [P]; ring
        _ ≤ y ^ 2 := this
    have hz : 4 * P ≤ z ^ 2 := by
      have : 4 * (p0 * p3 * (p1 * p2)) ≤ (p0 * p3 + p1 * p2) ^ 2 := by
        nlinarith [sq_nonneg ((p0 * p3 : ℤ) - p1 * p2)]
      calc 4 * P = 4 * (p0 * p3 * (p1 * p2)) := by dsimp only [P]; ring
        _ ≤ z ^ 2 := this
    have hxy : 4 * P ≤ x * y := by
      by_contra hlt; push Not at hlt
      have : (x * y) ^ 2 < (4 * P) ^ 2 := Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)
      have : (4 * P) ^ 2 ≤ x ^ 2 * y ^ 2 := by
        calc (4 * P) ^ 2 = (4 * P) * (4 * P) := by ring
          _ ≤ x ^ 2 * y ^ 2 := Nat.mul_le_mul hx hy
      have : (x * y) ^ 2 = x ^ 2 * y ^ 2 := by ring
      omega
    have hyz : 4 * P ≤ y * z := by
      by_contra hlt; push Not at hlt
      have : (y * z) ^ 2 < (4 * P) ^ 2 := Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)
      have : (4 * P) ^ 2 ≤ y ^ 2 * z ^ 2 := by
        calc (4 * P) ^ 2 = (4 * P) * (4 * P) := by ring
          _ ≤ y ^ 2 * z ^ 2 := Nat.mul_le_mul hy hz
      have : (y * z) ^ 2 = y ^ 2 * z ^ 2 := by ring
      omega
    have hzx : 4 * P ≤ z * x := by
      by_contra hlt; push Not at hlt
      have : (z * x) ^ 2 < (4 * P) ^ 2 := Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)
      have : (4 * P) ^ 2 ≤ z ^ 2 * x ^ 2 := by
        calc (4 * P) ^ 2 = (4 * P) * (4 * P) := by ring
          _ ≤ z ^ 2 * x ^ 2 := Nat.mul_le_mul hz hx
      have : (z * x) ^ 2 = z ^ 2 * x ^ 2 := by ring
      omega
    have hsq : Q2 ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 + 2 * (x * y + y * z + z * x) := by
      dsimp only [Q2, x, y, z]; ring
    omega
  have hQ2_lin : u2 * P ≤ d * Q2 := by
    have h2 : (u2 * P) ^ 2 ≤ (d * Q2) ^ 2 := by
      calc (u2 * P) ^ 2 = u2 ^ 2 * P * P := by ring
        _ ≤ u2 ^ 2 * M * P := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hP)
        _ = (M * u2 ^ 2) * P := by ring
        _ ≤ (36 * d ^ 2) * P := Nat.mul_le_mul_right _ hu2
        _ = d ^ 2 * (36 * P) := by ring
        _ ≤ d ^ 2 * Q2 ^ 2 := Nat.mul_le_mul_left _ hQ2_sq
        _ = (d * Q2) ^ 2 := by ring
    by_contra hlt; push Not at hlt
    have := Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)
    omega
  calc (d + u1 + u2) * P = d * P + u1 * P + u2 * P := by ring
    _ ≤ d * P + d * Q1 + d * Q2 := Nat.add_le_add (Nat.add_le_add_left hQ1_lin _) hQ2_lin
    _ = d * (P + Q1 + Q2) := by ring
    _ ≤ d * ((p0 + 1) * (p1 + 1) * (p2 + 1) * (p3 + 1)) := Nat.mul_le_mul_left d hexp

private lemma small_p3_bound {p0 p1 p2 p3 C : ℕ}
    (h01 : p0 < p1) (h12 : p1 < p2) (h23 : p2 < p3) (hle : p3 ≤ C) :
    (C + 1) ^ 4 * (p0 * p1 * p2 * p3) ≤ C ^ 4 * ((p0 + 1) * (p1 + 1) * (p2 + 1) * (p3 + 1)) := by
  have f0 : (C + 1) * p0 ≤ C * (p0 + 1) := by nlinarith
  have f1 : (C + 1) * p1 ≤ C * (p1 + 1) := by nlinarith
  have f2 : (C + 1) * p2 ≤ C * (p2 + 1) := by nlinarith
  have f3 : (C + 1) * p3 ≤ C * (p3 + 1) := by nlinarith
  calc (C + 1) ^ 4 * (p0 * p1 * p2 * p3)
      = ((C + 1) * p0) * ((C + 1) * p1) * ((C + 1) * p2) * ((C + 1) * p3) := by ring
    _ ≤ (C * (p0 + 1)) * (C * (p1 + 1)) * (C * (p2 + 1)) * (C * (p3 + 1)) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul f0 f1) f2) f3
    _ = C ^ 4 * ((p0 + 1) * (p1 + 1) * (p2 + 1) * (p3 + 1)) := by ring

private lemma close_amgm {B S p0 p1 p2 p3 M u1 u2 d : ℕ}
    (hd : 0 < d) (hP : p0 * p1 * p2 * p3 ≤ M)
    (hu1 : M * u1 ^ 4 ≤ 256 * d ^ 4) (hu2 : M * u2 ^ 2 ≤ 36 * d ^ 2)
    (hrat : 2 * B * d ≤ S * (d + u1 + u2))
    (hdef : S * ((p0 + 1) * (p1 + 1) * (p2 + 1) * (p3 + 1)) < 2 * B * (p0 * p1 * p2 * p3)) :
    False := by
  have ham := amgm_prod4_bound hP hu1 hu2
  have h1 : 2 * B * (p0 * p1 * p2 * p3) * d ≤ S * ((p0 + 1) * (p1 + 1) * (p2 + 1) * (p3 + 1)) * d := by
    calc 2 * B * (p0 * p1 * p2 * p3) * d
        = (2 * B * d) * (p0 * p1 * p2 * p3) := by ring
      _ ≤ (S * (d + u1 + u2)) * (p0 * p1 * p2 * p3) := Nat.mul_le_mul_right _ hrat
      _ = S * ((d + u1 + u2) * (p0 * p1 * p2 * p3)) := by ring
      _ ≤ S * (d * ((p0 + 1) * (p1 + 1) * (p2 + 1) * (p3 + 1))) := Nat.mul_le_mul_left S ham
      _ = S * ((p0 + 1) * (p1 + 1) * (p2 + 1) * (p3 + 1)) * d := by ring
  have h2 := Nat.mul_lt_mul_of_pos_right hdef hd
  omega

-- Step 6: Step-6 modular checker for (3, 4, 1, 1) and (3, 1, 2, 1)
private def isCand1 (p : ℕ) : Bool :=
  p % 5 != 0 && p % 7 != 0 && p % 11 != 0 && p % 13 != 0 && p % 17 != 0 &&
  p % 19 != 0 && p % 23 != 0 && p % 29 != 0 && p % 31 != 0 && p % 37 != 0 &&
  p % 41 != 0 && p % 43 != 0 && p % 47 != 0 && p % 53 != 0

private def isCand2 (q : ℕ) : Bool :=
  q % 5 != 0 && q % 7 != 0 && q % 11 != 0 && q % 13 != 0 && q % 17 != 0

private lemma isCand1_of_prime {p : ℕ} (hp : p.Prime) (h79 : 79 ≤ p) : isCand1 p = true := by
  have hnd : ∀ d : ℕ, d.Prime → d < 79 → p % d != 0 := by
    intro d hd hlt
    simp only [bne_iff_ne, ne_eq]
    intro h0
    have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero h0
    have := (Nat.prime_dvd_prime_iff_eq hd hp).mp hdvd
    omega
  unfold isCand1
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;>
    exact hnd _ (by decide) (by decide)

private lemma isCand2_of_prime {q : ℕ} (hq : q.Prime) (h79 : 79 ≤ q) : isCand2 q = true := by
  have hnd : ∀ d : ℕ, d.Prime → d < 79 → q % d != 0 := by
    intro d hd hlt
    simp only [bne_iff_ne, ne_eq]
    intro h0
    have hdvd : d ∣ q := Nat.dvd_of_mod_eq_zero h0
    have := (Nat.prime_dvd_prime_iff_eq hd hq).mp hdvd
    omega
  unfold isCand2
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> exact hnd _ (by decide) (by decide)

private def chkLeaf (B lim p3 P Sig : ℕ) : Bool :=
  if Nat.ble (2 * B * P) Sig then true
  else
    let m := p3 + 6
    if Nat.blt lim (P * m) || Nat.ble (Sig * (m + 1)) (2 * B * P * m) then true
    else (Sig - 6) % (2 * B * P - Sig) != 0

private lemma chkLeaf_sound {B lim p3 p4 P Sig : ℕ}
    (hchk : chkLeaf B lim p3 P Sig = true)
    (hp34 : p3 + 6 ≤ p4) (hlim : P * p4 ≤ lim)
    (hdef : Sig < 2 * B * P) (_hab : 2 * B * P * p4 < Sig * (p4 + 1))
    (heq : Sig * (p4 + 1) = 2 * B * P * p4 + 6) : False := by
  unfold chkLeaf at hchk
  have h1 : Nat.ble (2 * B * P) Sig = false := by
    rw [Bool.eq_false_iff, ne_eq, Nat.ble_eq]; omega
  rw [h1] at hchk
  dsimp only at hchk
  have h2 : Nat.blt lim (P * (p3 + 6)) = false := by
    rw [Bool.eq_false_iff, ne_eq, Nat.blt_eq]
    have : P * (p3 + 6) ≤ P * p4 := Nat.mul_le_mul_left P hp34
    omega
  have h3 : Nat.ble (Sig * (p3 + 6 + 1)) (2 * B * P * (p3 + 6)) = false := by
    rw [Bool.eq_false_iff, ne_eq, Nat.ble_eq]
    intro hle
    have hcross : (p4 + 1) * (p3 + 6) ≤ p4 * (p3 + 6 + 1) := by nlinarith
    have hmul : Sig * (p4 + 1) * (p3 + 6) ≤ 2 * B * P * p4 * (p3 + 6) := by
      calc Sig * (p4 + 1) * (p3 + 6)
          = Sig * ((p4 + 1) * (p3 + 6)) := by ring
        _ ≤ Sig * (p4 * (p3 + 6 + 1)) := Nat.mul_le_mul_left Sig hcross
        _ = p4 * (Sig * (p3 + 6 + 1)) := by ring
        _ ≤ p4 * (2 * B * P * (p3 + 6)) := Nat.mul_le_mul_left p4 hle
        _ = 2 * B * P * p4 * (p3 + 6) := by ring
    have := Nat.le_of_mul_le_mul_right hmul (by omega : 0 < p3 + 6)
    omega
  rw [h2, h3] at hchk
  simp only [Bool.or_false, Bool.false_eq_true, ↓reduceIte, bne_iff_ne, ne_eq] at hchk
  have hdvd : (2 * B * P - Sig) ∣ (Sig - 6) := by
    refine ⟨p4, ?_⟩
    have hmul : (2 * B * P - Sig) * p4 + Sig * p4 = 2 * B * P * p4 := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hdef.le]
    have hS : Sig * (p4 + 1) = Sig * p4 + Sig := by ring
    omega
  exact hchk (Nat.mod_eq_zero_of_dvd hdvd)

private def chkLoop (B lim rem : ℕ) (body : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | fuel + 1, p, P, Sig =>
    if Nat.blt lim (P * p ^ rem) || Nat.ble (Sig * (p + 1) ^ rem) (2 * B * P * p ^ rem) then true
    else (if isCand1 p then body p else true) && chkLoop B lim rem body fuel (p + 6) P Sig

private lemma chkLoop_sound {B lim rem : ℕ} {body : ℕ → Bool}
    {fuel p0 P Sig : ℕ} (hp0 : 0 < p0)
    (hchk : chkLoop B lim rem body fuel p0 P Sig = true) :
    ∀ p, p0 ≤ p → p % 6 = p0 % 6 → isCand1 p = true →
      P * p ^ rem ≤ lim → 2 * B * P * p ^ rem < Sig * (p + 1) ^ rem → body p = true := by
  induction fuel generalizing p0 with
  | zero => simp [chkLoop] at hchk
  | succ fuel ih =>
    intro p hle hmod hcand hlim hab
    unfold chkLoop at hchk
    have hnot1 : Nat.blt lim (P * p0 ^ rem) = false := by
      rw [Bool.eq_false_iff, ne_eq, Nat.blt_eq]
      have : P * p0 ^ rem ≤ P * p ^ rem := Nat.mul_le_mul_left P (Nat.pow_le_pow_left hle rem)
      omega
    have hnot2 : Nat.ble (Sig * (p0 + 1) ^ rem) (2 * B * P * p0 ^ rem) = false := by
      rw [Bool.eq_false_iff, ne_eq, Nat.ble_eq]
      intro hle'
      have hcross1 : (p + 1) * p0 ≤ p * (p0 + 1) := by nlinarith
      have hcross : (p + 1) ^ rem * p0 ^ rem ≤ p ^ rem * (p0 + 1) ^ rem := by
        calc (p + 1) ^ rem * p0 ^ rem = ((p + 1) * p0) ^ rem := by rw [← mul_pow]
          _ ≤ (p * (p0 + 1)) ^ rem := Nat.pow_le_pow_left hcross1 rem
          _ = p ^ rem * (p0 + 1) ^ rem := by rw [mul_pow]
      have hmul : Sig * (p + 1) ^ rem * p0 ^ rem ≤ 2 * B * P * p ^ rem * p0 ^ rem := by
        calc Sig * (p + 1) ^ rem * p0 ^ rem
            = Sig * ((p + 1) ^ rem * p0 ^ rem) := by ring
          _ ≤ Sig * (p ^ rem * (p0 + 1) ^ rem) := Nat.mul_le_mul_left Sig hcross
          _ = p ^ rem * (Sig * (p0 + 1) ^ rem) := by ring
          _ ≤ p ^ rem * (2 * B * P * p0 ^ rem) := Nat.mul_le_mul_left (p ^ rem) hle'
          _ = 2 * B * P * p ^ rem * p0 ^ rem := by ring
      have := Nat.le_of_mul_le_mul_right hmul (pow_pos hp0 rem)
      omega
    rw [hnot1, hnot2] at hchk
    simp only [Bool.or_false, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
    by_cases heq : p = p0
    · subst heq
      rw [hcand] at hchk
      exact hchk.1
    · have hle6 : p0 + 6 ≤ p := by omega
      exact ih (by omega) hchk.2 p hle6 (by omega) hcand hlim hab

private def checkE1 (B S lim f0 f1 f2 f3 : ℕ) : Bool :=
  chkLoop B lim 5 (fun p0 =>
    chkLoop B lim 4 (fun p1 =>
      chkLoop B lim 3 (fun p2 =>
        chkLoop B lim 2 (fun p3 =>
          chkLeaf B lim p3 (p0 * p1 * p2 * p3) (S * (p0 + 1) * (p1 + 1) * (p2 + 1) * (p3 + 1))
        ) f3 (p2 + 6) (p0 * p1 * p2) (S * (p0 + 1) * (p1 + 1) * (p2 + 1))
      ) f2 (p1 + 6) (p0 * p1) (S * (p0 + 1) * (p1 + 1))
    ) f1 (p0 + 6) p0 (S * (p0 + 1))
  ) f0 79 1 S

private lemma ab_pow_bound {B P Sig q0 q1 : ℕ} (hq0 : 0 < q0) (hq : q0 ≤ q1)
    (h1 : 2 * B * P * (q0 * q1) < Sig * ((q0 + 1) * (q1 + 1))) :
    2 * B * P * q0 ^ 2 < Sig * (q0 + 1) ^ 2 := by
  have hc : (q1 + 1) * q0 ≤ q1 * (q0 + 1) := by nlinarith
  have hm : 2 * B * P * q0 ^ 2 * q1 < Sig * (q0 + 1) ^ 2 * q1 := by
    calc 2 * B * P * q0 ^ 2 * q1
        = 2 * B * P * (q0 * q1) * q0 := by ring
      _ < Sig * ((q0 + 1) * (q1 + 1)) * q0 := Nat.mul_lt_mul_of_pos_right h1 hq0
      _ = Sig * (q0 + 1) * ((q1 + 1) * q0) := by ring
      _ ≤ Sig * (q0 + 1) * (q1 * (q0 + 1)) := Nat.mul_le_mul_left _ hc
      _ = Sig * (q0 + 1) ^ 2 * q1 := by ring
  exact Nat.lt_of_mul_lt_mul_right hm

private lemma ab_pow_bound_gen {B P Sig m r prodR sigR : ℕ}
    (hm : 0 < m)
    (hrat : sigR * m ^ r ≤ prodR * (m + 1) ^ r)
    (hab : 2 * B * P * prodR < Sig * sigR) :
    2 * B * P * m ^ r < Sig * (m + 1) ^ r := by
  have h1 : 2 * B * P * m ^ r * prodR < Sig * (m + 1) ^ r * prodR := by
    calc 2 * B * P * m ^ r * prodR
        = 2 * B * P * prodR * m ^ r := by ring
      _ < Sig * sigR * m ^ r := Nat.mul_lt_mul_of_pos_right hab (pow_pos hm r)
      _ = Sig * (sigR * m ^ r) := by ring
      _ ≤ Sig * (prodR * (m + 1) ^ r) := Nat.mul_le_mul_left Sig hrat
      _ = Sig * (m + 1) ^ r * prodR := by ring
  exact Nat.lt_of_mul_lt_mul_right h1

private lemma checkE1_sound {B S lim f0 f1 f2 f3 p0 p1 p2 p3 p4 : ℕ}
    (hchk : checkE1 B S lim f0 f1 f2 f3 = true)
    (hp0 : p0.Prime) (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (h79 : 79 ≤ p0) (h01 : p0 < p1) (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (hm0 : p0 % 6 = 1) (hm1 : p1 % 6 = 1) (hm2 : p2 % 6 = 1) (hm3 : p3 % 6 = 1) (hm4 : p4 % 6 = 1)
    (hlim : p0 * p1 * p2 * p3 * p4 ≤ lim)
    (hdef : S * ((p0 + 1) * (p1 + 1) * (p2 + 1) * (p3 + 1)) < 2 * B * (p0 * p1 * p2 * p3))
    (hab : 2 * B * (p0 * p1 * p2 * p3 * p4) < S * ((p0 + 1) * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1)))
    (heq : S * ((p0 + 1) * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1)) = 2 * B * (p0 * p1 * p2 * p3 * p4) + 6) :
    False := by
  have hstep {x y : ℕ} (hlt : x < y) (hx : x % 6 = 1) (hy : y % 6 = 1) : x + 6 ≤ y := by omega
  have r1 : ∀ a b, a ≤ b → (b + 1) * a ≤ b * (a + 1) := fun a b h => by nlinarith
  have h1_p0 : 1 * p0 ^ 5 ≤ lim := by
    have : p0 ^ 5 ≤ p0 * p1 * p2 * p3 * p4 := by
      calc p0 ^ 5 = p0 * p0 * p0 * p0 * p0 := by ring
        _ ≤ p0 * p1 * p2 * p3 * p4 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl h01.le) (by omega)) (by omega)) (by omega)
    omega
  have ha_p0 : 2 * B * 1 * p0 ^ 5 < S * (p0 + 1) ^ 5 := by
    have hr5 : ((p0 + 1) * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1)) * p0 ^ 5 ≤
        (p0 * p1 * p2 * p3 * p4) * (p0 + 1) ^ 5 := by
      have c0 : (p0 + 1) * p0 ≤ p0 * (p0 + 1) := (Nat.mul_comm _ _).le
      have c1 : (p1 + 1) * p0 ≤ p1 * (p0 + 1) := r1 p0 p1 h01.le
      have c2 : (p2 + 1) * p0 ≤ p2 * (p0 + 1) := r1 p0 p2 (by omega)
      have c3 : (p3 + 1) * p0 ≤ p3 * (p0 + 1) := r1 p0 p3 (by omega)
      have c4 : (p4 + 1) * p0 ≤ p4 * (p0 + 1) := r1 p0 p4 (by omega)
      calc ((p0 + 1) * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1)) * p0 ^ 5
          = ((p0 + 1) * p0) * ((p1 + 1) * p0) * ((p2 + 1) * p0) * ((p3 + 1) * p0) * ((p4 + 1) * p0) := by ring
        _ ≤ (p0 * (p0 + 1)) * (p1 * (p0 + 1)) * (p2 * (p0 + 1)) * (p3 * (p0 + 1)) * (p4 * (p0 + 1)) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul c0 c1) c2) c3) c4
        _ = (p0 * p1 * p2 * p3 * p4) * (p0 + 1) ^ 5 := by ring
    exact ab_pow_bound_gen (by omega) hr5 (by simpa [mul_assoc] using hab)
  have hL1 := chkLoop_sound (by decide) hchk p0 h79 (by omega) (isCand1_of_prime hp0 h79) h1_p0 ha_p0
  have h1_p1 : p0 * p1 ^ 4 ≤ lim := by
    have : p0 * p1 ^ 4 ≤ p0 * p1 * p2 * p3 * p4 := by
      calc p0 * p1 ^ 4 = p0 * p1 * p1 * p1 * p1 := by ring
        _ ≤ p0 * p1 * p2 * p3 * p4 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl h12.le) (by omega)) (by omega)
    omega
  have ha_p1 : 2 * B * p0 * p1 ^ 4 < S * (p0 + 1) * (p1 + 1) ^ 4 := by
    have hr4 : ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1)) * p1 ^ 4 ≤
        (p1 * p2 * p3 * p4) * (p1 + 1) ^ 4 := by
      have c1 : (p1 + 1) * p1 ≤ p1 * (p1 + 1) := (Nat.mul_comm _ _).le
      have c2 : (p2 + 1) * p1 ≤ p2 * (p1 + 1) := r1 p1 p2 h12.le
      have c3 : (p3 + 1) * p1 ≤ p3 * (p1 + 1) := r1 p1 p3 (by omega)
      have c4 : (p4 + 1) * p1 ≤ p4 * (p1 + 1) := r1 p1 p4 (by omega)
      calc ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1)) * p1 ^ 4
          = ((p1 + 1) * p1) * ((p2 + 1) * p1) * ((p3 + 1) * p1) * ((p4 + 1) * p1) := by ring
        _ ≤ (p1 * (p1 + 1)) * (p2 * (p1 + 1)) * (p3 * (p1 + 1)) * (p4 * (p1 + 1)) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul c1 c2) c3) c4
        _ = (p1 * p2 * p3 * p4) * (p1 + 1) ^ 4 := by ring
    exact ab_pow_bound_gen (by omega) hr4 (by
      have h1 : 2 * B * p0 * (p1 * p2 * p3 * p4) = 2 * B * (p0 * p1 * p2 * p3 * p4) := by ring
      have h2 : S * (p0 + 1) * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1)) =
          S * ((p0 + 1) * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1)) := by ring
      omega)
  have hL2 := chkLoop_sound (by omega) hL1 p1 (hstep h01 hm0 hm1) (by omega) (isCand1_of_prime hp1 (by omega)) h1_p1 ha_p1
  have h1_p2 : p0 * p1 * p2 ^ 3 ≤ lim := by
    have : p0 * p1 * p2 ^ 3 ≤ p0 * p1 * p2 * p3 * p4 := by
      calc p0 * p1 * p2 ^ 3 = p0 * p1 * p2 * p2 * p2 := by ring
        _ ≤ p0 * p1 * p2 * p3 * p4 := Nat.mul_le_mul (Nat.mul_le_mul le_rfl h23.le) (by omega)
    omega
  have ha_p2 : 2 * B * (p0 * p1) * p2 ^ 3 < S * (p0 + 1) * (p1 + 1) * (p2 + 1) ^ 3 := by
    have hr3 : ((p2 + 1) * (p3 + 1) * (p4 + 1)) * p2 ^ 3 ≤ (p2 * p3 * p4) * (p2 + 1) ^ 3 := by
      have c2 : (p2 + 1) * p2 ≤ p2 * (p2 + 1) := (Nat.mul_comm _ _).le
      have c3 : (p3 + 1) * p2 ≤ p3 * (p2 + 1) := r1 p2 p3 h23.le
      have c4 : (p4 + 1) * p2 ≤ p4 * (p2 + 1) := r1 p2 p4 (by omega)
      calc ((p2 + 1) * (p3 + 1) * (p4 + 1)) * p2 ^ 3
          = ((p2 + 1) * p2) * ((p3 + 1) * p2) * ((p4 + 1) * p2) := by ring
        _ ≤ (p2 * (p2 + 1)) * (p3 * (p2 + 1)) * (p4 * (p2 + 1)) := Nat.mul_le_mul (Nat.mul_le_mul c2 c3) c4
        _ = (p2 * p3 * p4) * (p2 + 1) ^ 3 := by ring
    exact ab_pow_bound_gen (by omega) hr3 (by
      have h1 : 2 * B * (p0 * p1) * (p2 * p3 * p4) = 2 * B * (p0 * p1 * p2 * p3 * p4) := by ring
      have h2 : S * (p0 + 1) * (p1 + 1) * ((p2 + 1) * (p3 + 1) * (p4 + 1)) =
          S * ((p0 + 1) * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1)) := by ring
      omega)
  have hL3 := chkLoop_sound (by omega) hL2 p2 (hstep h12 hm1 hm2) (by omega) (isCand1_of_prime hp2 (by omega)) h1_p2 ha_p2
  have h1_p3 : p0 * p1 * p2 * p3 ^ 2 ≤ lim := by
    have : p0 * p1 * p2 * p3 ^ 2 ≤ p0 * p1 * p2 * p3 * p4 := by
      calc p0 * p1 * p2 * p3 ^ 2 = p0 * p1 * p2 * p3 * p3 := by ring
        _ ≤ p0 * p1 * p2 * p3 * p4 := Nat.mul_le_mul_left _ h34.le
    omega
  have ha_p3 : 2 * B * (p0 * p1 * p2) * p3 ^ 2 < S * (p0 + 1) * (p1 + 1) * (p2 + 1) * (p3 + 1) ^ 2 := by
    exact ab_pow_bound hp3.pos h34.le (by
      have h1 : 2 * B * (p0 * p1 * p2) * (p3 * p4) = 2 * B * (p0 * p1 * p2 * p3 * p4) := by ring
      have h2 : S * (p0 + 1) * (p1 + 1) * (p2 + 1) * ((p3 + 1) * (p4 + 1)) =
          S * ((p0 + 1) * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1)) := by ring
      omega)
  have hLeaf := chkLoop_sound (by omega) hL3 p3 (hstep h23 hm2 hm3) (by omega) (isCand1_of_prime hp3 (by omega)) h1_p3 ha_p3
  exact chkLeaf_sound hLeaf (hstep h34 hm3 hm4) hlim
    (by
      have h1 : S * (p0 + 1) * (p1 + 1) * (p2 + 1) * (p3 + 1) =
          S * ((p0 + 1) * (p1 + 1) * (p2 + 1) * (p3 + 1)) := by ring
      omega)
    (by
      have h1 : S * (p0 + 1) * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) =
          S * ((p0 + 1) * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1)) := by ring
      have h2 : 2 * B * (p0 * p1 * p2 * p3) * p4 = 2 * B * (p0 * p1 * p2 * p3 * p4) := by ring
      omega)
    (by
      have h1 : S * (p0 + 1) * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) =
          S * ((p0 + 1) * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1)) := by ring
      have h2 : 2 * B * (p0 * p1 * p2 * p3) * p4 = 2 * B * (p0 * p1 * p2 * p3 * p4) := by ring
      omega)

private def checkSQ1 (B S lim q : ℕ) : Bool :=
  let P0 := q * q
  let S0 := S * (1 + q + q * q)
  chkLoop B lim 4 (fun r0 =>
    chkLoop B lim 3 (fun r1 =>
      chkLoop B lim 2 (fun r2 =>
        chkLeaf B lim r2 (P0 * r0 * r1 * r2) (S0 * (r0 + 1) * (r1 + 1) * (r2 + 1))
      ) 60 (r1 + 6) (P0 * r0 * r1) (S0 * (r0 + 1) * (r1 + 1))
    ) 35 (r0 + 6) (P0 * r0) (S0 * (r0 + 1))
  ) 25 79 P0 S0

private lemma checkSQ1_sound {B S lim q r0 r1 r2 r3 : ℕ}
    (hchk : checkSQ1 B S lim q = true)
    (hr0 : r0.Prime) (hr1 : r1.Prime) (hr2 : r2.Prime)
    (h79 : 79 ≤ r0) (h01 : r0 < r1) (h12 : r1 < r2) (h23 : r2 < r3)
    (hm0 : r0 % 6 = 1) (hm1 : r1 % 6 = 1) (hm2 : r2 % 6 = 1) (hm3 : r3 % 6 = 1)
    (hlim : q * q * r0 * r1 * r2 * r3 ≤ lim)
    (hdef : S * (1 + q + q * q) * ((r0 + 1) * (r1 + 1) * (r2 + 1)) < 2 * B * (q * q * r0 * r1 * r2))
    (hab : 2 * B * (q * q * r0 * r1 * r2 * r3) < S * (1 + q + q * q) * ((r0 + 1) * (r1 + 1) * (r2 + 1) * (r3 + 1)))
    (heq : S * (1 + q + q * q) * ((r0 + 1) * (r1 + 1) * (r2 + 1) * (r3 + 1)) = 2 * B * (q * q * r0 * r1 * r2 * r3) + 6) :
    False := by
  have hstep {x y : ℕ} (hlt : x < y) (hx : x % 6 = 1) (hy : y % 6 = 1) : x + 6 ≤ y := by omega
  have rf : ∀ a b, a ≤ b → (b + 1) * a ≤ b * (a + 1) := fun a b h => by nlinarith
  set P0 := q * q
  set S0 := S * (1 + q + q * q)
  have h1_r0 : P0 * r0 ^ 4 ≤ lim := by
    have : P0 * r0 ^ 4 ≤ P0 * r0 * r1 * r2 * r3 := by
      calc P0 * r0 ^ 4 = P0 * r0 * r0 * r0 * r0 := by ring
        _ ≤ P0 * r0 * r1 * r2 * r3 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl h01.le) (by omega)) (by omega)
    omega
  have ha_r0 : 2 * B * P0 * r0 ^ 4 < S0 * (r0 + 1) ^ 4 := by
    have hr4 : ((r0 + 1) * (r1 + 1) * (r2 + 1) * (r3 + 1)) * r0 ^ 4 ≤
        (r0 * r1 * r2 * r3) * (r0 + 1) ^ 4 := by
      have c0 : (r0 + 1) * r0 ≤ r0 * (r0 + 1) := (Nat.mul_comm _ _).le
      have c1 : (r1 + 1) * r0 ≤ r1 * (r0 + 1) := rf r0 r1 h01.le
      have c2 : (r2 + 1) * r0 ≤ r2 * (r0 + 1) := rf r0 r2 (by omega)
      have c3 : (r3 + 1) * r0 ≤ r3 * (r0 + 1) := rf r0 r3 (by omega)
      calc ((r0 + 1) * (r1 + 1) * (r2 + 1) * (r3 + 1)) * r0 ^ 4
          = ((r0 + 1) * r0) * ((r1 + 1) * r0) * ((r2 + 1) * r0) * ((r3 + 1) * r0) := by ring
        _ ≤ (r0 * (r0 + 1)) * (r1 * (r0 + 1)) * (r2 * (r0 + 1)) * (r3 * (r0 + 1)) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul c0 c1) c2) c3
        _ = (r0 * r1 * r2 * r3) * (r0 + 1) ^ 4 := by ring
    exact ab_pow_bound_gen (by omega) hr4 (by
      rw [show 2 * B * P0 * (r0 * r1 * r2 * r3) = 2 * B * (q * q * r0 * r1 * r2 * r3) by dsimp only [P0]; ring]
      exact hab)
  have hL1 := chkLoop_sound (by decide) hchk r0 h79 (by omega) (isCand1_of_prime hr0 h79) h1_r0 ha_r0
  have h1_r1 : P0 * r0 * r1 ^ 3 ≤ lim := by
    have : P0 * r0 * r1 ^ 3 ≤ P0 * r0 * r1 * r2 * r3 := by
      calc P0 * r0 * r1 ^ 3 = P0 * r0 * r1 * r1 * r1 := by ring
        _ ≤ P0 * r0 * r1 * r2 * r3 := Nat.mul_le_mul (Nat.mul_le_mul le_rfl h12.le) (by omega)
    omega
  have ha_r1 : 2 * B * (P0 * r0) * r1 ^ 3 < S0 * (r0 + 1) * (r1 + 1) ^ 3 := by
    have hr3 : ((r1 + 1) * (r2 + 1) * (r3 + 1)) * r1 ^ 3 ≤ (r1 * r2 * r3) * (r1 + 1) ^ 3 := by
      have c1 : (r1 + 1) * r1 ≤ r1 * (r1 + 1) := (Nat.mul_comm _ _).le
      have c2 : (r2 + 1) * r1 ≤ r2 * (r1 + 1) := rf r1 r2 h12.le
      have c3 : (r3 + 1) * r1 ≤ r3 * (r1 + 1) := rf r1 r3 (by omega)
      calc ((r1 + 1) * (r2 + 1) * (r3 + 1)) * r1 ^ 3
          = ((r1 + 1) * r1) * ((r2 + 1) * r1) * ((r3 + 1) * r1) := by ring
        _ ≤ (r1 * (r1 + 1)) * (r2 * (r1 + 1)) * (r3 * (r1 + 1)) := Nat.mul_le_mul (Nat.mul_le_mul c1 c2) c3
        _ = (r1 * r2 * r3) * (r1 + 1) ^ 3 := by ring
    exact ab_pow_bound_gen (by omega) hr3 (by
      rw [show 2 * B * (P0 * r0) * (r1 * r2 * r3) = 2 * B * (q * q * r0 * r1 * r2 * r3) by dsimp only [P0]; ring,
          show S0 * (r0 + 1) * ((r1 + 1) * (r2 + 1) * (r3 + 1)) =
            S * (1 + q + q * q) * ((r0 + 1) * (r1 + 1) * (r2 + 1) * (r3 + 1)) by dsimp only [S0]; ring]
      exact hab)
  have hL2 := chkLoop_sound (by omega) hL1 r1 (hstep h01 hm0 hm1) (by omega) (isCand1_of_prime hr1 (by omega)) h1_r1 ha_r1
  have h1_r2 : P0 * r0 * r1 * r2 ^ 2 ≤ lim := by
    have : P0 * r0 * r1 * r2 ^ 2 ≤ P0 * r0 * r1 * r2 * r3 := by
      calc P0 * r0 * r1 * r2 ^ 2 = P0 * r0 * r1 * r2 * r2 := by ring
        _ ≤ P0 * r0 * r1 * r2 * r3 := Nat.mul_le_mul_left _ h23.le
    omega
  have ha_r2 : 2 * B * (P0 * r0 * r1) * r2 ^ 2 < S0 * (r0 + 1) * (r1 + 1) * (r2 + 1) ^ 2 := by
    exact ab_pow_bound hr2.pos h23.le (by
      rw [show 2 * B * (P0 * r0 * r1) * (r2 * r3) = 2 * B * (q * q * r0 * r1 * r2 * r3) by dsimp only [P0]; ring,
          show S0 * (r0 + 1) * (r1 + 1) * ((r2 + 1) * (r3 + 1)) =
            S * (1 + q + q * q) * ((r0 + 1) * (r1 + 1) * (r2 + 1) * (r3 + 1)) by dsimp only [S0]; ring]
      exact hab)
  have hLeaf := chkLoop_sound (by omega) hL2 r2 (hstep h12 hm1 hm2) (by omega) (isCand1_of_prime hr2 (by omega)) h1_r2 ha_r2
  exact chkLeaf_sound hLeaf (hstep h23 hm2 hm3) hlim
    (by
      rw [show S * (1 + q + q * q) * (r0 + 1) * (r1 + 1) * (r2 + 1) =
          S * (1 + q + q * q) * ((r0 + 1) * (r1 + 1) * (r2 + 1)) by ring]
      exact hdef)
    (by
      rw [show 2 * B * (q * q * r0 * r1 * r2) * r3 = 2 * B * (q * q * r0 * r1 * r2 * r3) by ring,
          show S * (1 + q + q * q) * (r0 + 1) * (r1 + 1) * (r2 + 1) * (r3 + 1) =
            S * (1 + q + q * q) * ((r0 + 1) * (r1 + 1) * (r2 + 1) * (r3 + 1)) by ring]
      exact hab)
    (by
      rw [show S * (1 + q + q * q) * (r0 + 1) * (r1 + 1) * (r2 + 1) * (r3 + 1) =
            S * (1 + q + q * q) * ((r0 + 1) * (r1 + 1) * (r2 + 1) * (r3 + 1)) by ring,
          show 2 * B * (q * q * r0 * r1 * r2) * r3 = 2 * B * (q * q * r0 * r1 * r2 * r3) by ring]
      exact heq)

private lemma chk_3411_ok :
    checkE1 5858054433 11440992000 170705139639 25 30 40 80 = true := by decide +kernel

private lemma chk_3121_e1_ok :
    checkE1 127636047 247503360 7834777271032 20 30 60 550 = true := by decide +kernel

private lemma chk_3121_sq_ok :
    ∀ i : Fin 37, let q := 83 + 6 * i.1
      isCand2 q = true → checkSQ1 127636047 247503360 7834777271032 q = true := by decide +kernel

private lemma mod6_eq_one_of_not_dvd {q : ℕ} (h2 : ¬ 2 ∣ q) (h3 : ¬ 3 ∣ q) (h31 : ¬ 3 ∣ (q + 1)) :
    q % 6 = 1 := by
  set k := q / 6
  have hq : q = 6 * k + q % 6 := (Nat.div_add_mod q 6).symm
  have hlt : q % 6 < 6 := Nat.mod_lt q (by decide)
  interval_cases hr : q % 6
  · exact absurd ⟨3 * k, by omega⟩ h2
  · rfl
  · exact absurd ⟨3 * k + 1, by omega⟩ h2
  · exact absurd ⟨2 * k + 1, by omega⟩ h3
  · exact absurd ⟨3 * k + 2, by omega⟩ h2
  · exact absurd ⟨2 * k + 2, by omega⟩ h31

private lemma mod6_eq_five_of_not_dvd {q : ℕ} (h2 : ¬ 2 ∣ q) (h3 : ¬ 3 ∣ q) (h32 : ¬ 3 ∣ (1 + q + q * q)) :
    q % 6 = 5 := by
  have h2' : q % 2 ≠ 0 := fun h => h2 (Nat.dvd_of_mod_eq_zero h)
  have h3' : q % 3 ≠ 0 := fun h => h3 (Nat.dvd_of_mod_eq_zero h)
  have hq6 : q % 6 = 1 ∨ q % 6 = 5 := by omega
  rcases hq6 with h1 | h5
  · exfalso; apply h32
    obtain ⟨k, hk⟩ : ∃ k, q = 3 * k + 1 := ⟨q / 3, by omega⟩
    rw [hk]
    exact ⟨1 + 3 * k + 3 * k * k, by ring⟩
  · exact h5

-- Helper for closing Case B of (3, 1, 2, 1): one squared prime q and 4 distinct primes r0 < r1 < r2 < r3
private lemma close_3121_sq {q r0 r1 r2 r3 : ℕ}
    (hq : q.Prime) (hr0 : r0.Prime) (hr1 : r1.Prime) (hr2 : r2.Prime) (hr3 : r3.Prime)
    (hq79 : 79 ≤ q) (h79 : 79 ≤ r0) (h01 : r0 < r1) (h12 : r1 < r2) (h23 : r2 < r3)
    (hq5 : q % 6 = 5) (hm0 : r0 % 6 = 1) (hm1 : r1 % 6 = 1) (hm2 : r2 % 6 = 1) (hm3 : r3 % 6 = 1)
    (hlim : q * q * r0 * r1 * r2 * r3 ≤ 7834777271032)
    (hdef : 247503360 * (1 + q + q * q) * ((r0 + 1) * (r1 + 1) * (r2 + 1)) < 2 * 127636047 * (q * q * r0 * r1 * r2))
    (hab : 2 * 127636047 * (q * q * r0 * r1 * r2 * r3) < 247503360 * (1 + q + q * q) * ((r0 + 1) * (r1 + 1) * (r2 + 1) * (r3 + 1)))
    (heq : 247503360 * (1 + q + q * q) * ((r0 + 1) * (r1 + 1) * (r2 + 1) * (r3 + 1)) = 2 * 127636047 * (q * q * r0 * r1 * r2 * r3) + 6) :
    False := by
  have ⟨_, hr1_97, hr2_103, hr3_109⟩ :=
    primes_1mod3_4_ge_79 hr0 hr1 hr2 hr3 (by omega) (by omega) (by omega) (by omega) h79 h01 h12 h23
  have hq83 : 83 ≤ q := by omega
  have hq_le : q ≤ 301 := by
    by_contra hgt; push Not at hgt
    have h1 : 302 * 302 ≤ q * q := Nat.mul_le_mul (by omega) (by omega)
    have h2 : 79 * 97 * 103 * 109 ≤ r0 * r1 * r2 * r3 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h79 hr1_97) hr2_103) hr3_109
    have h3 : (302 * 302) * (79 * 97 * 103 * 109) ≤ q * q * r0 * r1 * r2 * r3 := by
      calc (302 * 302) * (79 * 97 * 103 * 109)
          ≤ (q * q) * (r0 * r1 * r2 * r3) := Nat.mul_le_mul h1 h2
        _ = q * q * r0 * r1 * r2 * r3 := by ring
    omega
  have hi : (q - 83) / 6 < 37 := by omega
  have hqeq : 83 + 6 * ((q - 83) / 6) = q := by omega
  have hchk := chk_3121_sq_ok ⟨(q - 83) / 6, hi⟩
  dsimp only at hchk
  rw [hqeq] at hchk
  exact checkSQ1_sound (hchk (isCand2_of_prime hq hq79)) hr0 hr1 hr2 h79 h01 h12 h23
    hm0 hm1 hm2 hm3 hlim hdef hab heq

private lemma close_3411 {p0 p1 p2 p3 p4 : ℕ}
    (hp0 : p0.Prime) (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (hp0_79 : 79 ≤ p0) (h01 : p0 < p1) (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (hm0 : p0 % 6 = 1) (hm1 : p1 % 6 = 1) (hm2 : p2 % 6 = 1) (hm3 : p3 % 6 = 1) (hm4 : p4 % 6 = 1)
    (hlt : 5858054433 * p0 ^ 1 * p1 ^ 1 * p2 ^ 1 * p3 ^ 1 * p4 ^ 1 < 10 ^ 21)
    (hsig_eq_n : 11440992000 * sigmaPE p0 1 * sigmaPE p1 1 * sigmaPE p2 1 * sigmaPE p3 1 * sigmaPE p4 1 =
      2 * (5858054433 * p0 ^ 1 * p1 ^ 1 * p2 ^ 1 * p3 ^ 1 * p4 ^ 1) + 6)
    (hdef4 : 11440992000 * ((p0 + 1) * (p1 + 1) * (p2 + 1) * (p3 + 1)) <
      2 * 5858054433 * (p0 * p1 * p2 * p3)) : False := by
  have hsp1 : ∀ q : ℕ, sigmaPE q 1 = q + 1 := fun q => by simp [sigmaPE]; ring
  have hlim : p0 * p1 * p2 * p3 * p4 ≤ 170705139639 := by
    have h1 : 5858054433 * (p0 * p1 * p2 * p3 * p4) < 10 ^ 21 := by
      rw [show 5858054433 * (p0 * p1 * p2 * p3 * p4) =
          5858054433 * p0 ^ 1 * p1 ^ 1 * p2 ^ 1 * p3 ^ 1 * p4 ^ 1 by ring]
      exact hlt
    exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left
      (lt_trans h1 (by decide +kernel : 10 ^ 21 < 5858054433 * 170705139640)))
  have hsig_eq : 11440992000 * ((p0 + 1) * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1)) =
      2 * 5858054433 * (p0 * p1 * p2 * p3 * p4) + 6 := by
    rw [hsp1 p0, hsp1 p1, hsp1 p2, hsp1 p3, hsp1 p4] at hsig_eq_n
    rw [show 11440992000 * ((p0 + 1) * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1)) =
          11440992000 * (p0 + 1) * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) by ring,
        show 2 * 5858054433 * (p0 * p1 * p2 * p3 * p4) =
          2 * (5858054433 * p0 ^ 1 * p1 ^ 1 * p2 ^ 1 * p3 ^ 1 * p4 ^ 1) by ring]
    exact hsig_eq_n
  have hab : 2 * 5858054433 * (p0 * p1 * p2 * p3 * p4) <
      11440992000 * ((p0 + 1) * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1)) := by
    rw [hsig_eq]; exact Nat.lt_add_of_pos_right (by decide)
  exact checkE1_sound chk_3411_ok hp0 hp1 hp2 hp3 hp0_79 h01 h12 h23 h34
    hm0 hm1 hm2 hm3 hm4 hlim hdef4 hab hsig_eq

private lemma close_3121 {p0 p1 p2 p3 p4 e0 e1 e2 e3 e4 : ℕ}
    (hp0 : p0.Prime) (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp0_79 : 79 ≤ p0) (hp1_83 : 83 ≤ p1) (hp2_89 : 89 ≤ p2) (hp3_97 : 97 ≤ p3) (hp4_101 : 101 ≤ p4)
    (h01 : p0 < p1) (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (he0 : 0 < e0) (he1 : 0 < e1) (he2 : 0 < e2) (he3 : 0 < e3) (he4 : 0 < e4)
    (hlt : 127636047 * p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 < 10 ^ 21)
    (hdef : ∀ x ∈ (127636047 * p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4).properDivisors,
      x.Deficient)
    (hsig_B : ∑ x ∈ (127636047 : ℕ).divisors, x = 247503360)
    (hsig_n4 : ∑ x ∈ (127636047 * p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3).divisors, x =
      247503360 * sigmaPE p0 e0 * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3)
    (hsig_n : ∑ x ∈ (127636047 * p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4).divisors, x =
      247503360 * sigmaPE p0 e0 * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4)
    (hcop_base : ∀ q : ℕ, q.Prime → 74 ≤ q → Nat.Coprime 127636047 q)
    (hcop_p0 : Nat.Coprime 127636047 p0)
    (hcop_p1 : (127636047 * p0 ^ e0).Coprime p1)
    (hcop_p2 : (127636047 * p0 ^ e0 * p1 ^ e1).Coprime p2)
    (h9_ndvd_sig : ¬ 9 ∣ ∑ x ∈ (127636047 * p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4).divisors, x)
    (hsig_eq_n : ∑ x ∈ (127636047 * p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4).divisors, x =
      2 * (127636047 * p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) + 6)
    (mk_def4 : e0 = 1 → e1 = 1 → e2 = 1 → e3 = 1 → e4 = 1 →
      247503360 * ((p0 + 1) * (p1 + 1) * (p2 + 1) * (p3 + 1)) <
        2 * 127636047 * (p0 * p1 * p2 * p3)) : False := by
  set n := 127636047 * p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4
  have h3S : 3 ∣ (247503360 : ℕ) := by decide
  have hp3_prime : Nat.Prime 3 := by decide
  have hsp1 : ∀ q : ℕ, sigmaPE q 1 = q + 1 := fun q => by simp [sigmaPE]; ring
  have hsp2 : ∀ q : ℕ, sigmaPE q 2 = 1 + q + q * q := fun q => by simp [sigmaPE]; ring
  have hno_79sq : 79 * 79 * 5717264681 ≤ p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 → False := by
    intro hbig
    have hle : 127636047 * (79 * 79 * 5717264681) ≤ n := by
      calc 127636047 * (79 * 79 * 5717264681)
          ≤ 127636047 * (p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) := Nat.mul_le_mul_left _ hbig
        _ = n := by dsimp only [n]; ring
    exact absurd (lt_of_le_of_lt hle hlt) (by decide +kernel)
  have he_sum_le : e0 + e1 + e2 + e3 + e4 ≤ 6 := by
    by_contra hgt; push Not at hgt
    have hpow_ge : ∀ q e : ℕ, 79 ≤ q → 1 ≤ e → 79 ^ (e - 1) * q ≤ q ^ e := by
      intro q e hq he
      obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
      simp only [Nat.add_sub_cancel, pow_succ]
      exact Nat.mul_le_mul_right q (Nat.pow_le_pow_left hq k)
    have hprod_ge : 79 ^ ((e0 - 1) + (e1 - 1) + (e2 - 1) + (e3 - 1) + (e4 - 1)) * 5717264681 ≤
        p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 := by
      have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (hpow_ge p0 e0 hp0_79 he0) (hpow_ge p1 e1 (by omega) he1))
        (hpow_ge p2 e2 (by omega) he2)) (hpow_ge p3 e3 (by omega) he3)) (hpow_ge p4 e4 (by omega) he4)
      have h5 : 5717264681 ≤ p0 * p1 * p2 * p3 * p4 := by
        have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp0_79 hp1_83) hp2_89) hp3_97) hp4_101
        exact le_trans (by decide +kernel : 5717264681 ≤ 79 * 83 * 89 * 97 * 101) this
      calc 79 ^ ((e0 - 1) + (e1 - 1) + (e2 - 1) + (e3 - 1) + (e4 - 1)) * 5717264681
          ≤ 79 ^ ((e0 - 1) + (e1 - 1) + (e2 - 1) + (e3 - 1) + (e4 - 1)) * (p0 * p1 * p2 * p3 * p4) :=
            Nat.mul_le_mul_left _ h5
        _ = (79 ^ (e0 - 1) * p0) * (79 ^ (e1 - 1) * p1) * (79 ^ (e2 - 1) * p2) *
            (79 ^ (e3 - 1) * p3) * (79 ^ (e4 - 1) * p4) := by
            simp only [pow_add]; ring
        _ ≤ p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 := hm
    have h2le : 2 ≤ (e0 - 1) + (e1 - 1) + (e2 - 1) + (e3 - 1) + (e4 - 1) := by omega
    have h79p : 79 * 79 ≤ 79 ^ ((e0 - 1) + (e1 - 1) + (e2 - 1) + (e3 - 1) + (e4 - 1)) := by
      calc 79 * 79 = 79 ^ 2 := by ring
        _ ≤ _ := Nat.pow_le_pow_right (by decide) h2le
    exact hno_79sq ((Nat.mul_le_mul_right _ h79p).trans hprod_ge)
  have hmod_gen : ∀ q e : ℕ, q.Prime → 79 ≤ q → (e = 1 ∨ e = 2) →
      sigmaPE q e ∣ (sigmaPE p0 e0 * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4) →
      (e = 1 → q % 6 = 1) ∧ (e = 2 → q % 6 = 5) := by
    intro q e hq hq79 he12 hqdvd
    have hnd3 : ¬ 3 ∣ q := fun h => by
      have := (Nat.prime_dvd_prime_iff_eq hp3_prime hq).mp h; omega
    have hnd2 : ¬ 2 ∣ q := fun h => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h; omega
    have hnd3s : ¬ 3 ∣ sigmaPE q e := by
      intro h3q
      have h9 : 9 ∣ ∑ x ∈ n.divisors, x := by
        rw [hsig_n]
        have : 3 * 3 ∣ 247503360 * (sigmaPE p0 e0 * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4) :=
          Nat.mul_dvd_mul h3S (h3q.trans hqdvd)
        simpa [mul_assoc] using this
      exact h9_ndvd_sig h9
    constructor
    · intro he1; subst he1; rw [hsp1 q] at hnd3s
      exact mod6_eq_one_of_not_dvd hnd2 hnd3 hnd3s
    · intro he2; subst he2; rw [hsp2 q] at hnd3s
      exact mod6_eq_five_of_not_dvd hnd2 hnd3 hnd3s
  have hmg0 := hmod_gen p0 e0 hp0 hp0_79 (by omega) ⟨sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4, by ring⟩
  have hmg1 := hmod_gen p1 e1 hp1 (by omega) (by omega) ⟨sigmaPE p0 e0 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4, by ring⟩
  have hmg2 := hmod_gen p2 e2 hp2 (by omega) (by omega) ⟨sigmaPE p0 e0 * sigmaPE p1 e1 * sigmaPE p3 e3 * sigmaPE p4 e4, by ring⟩
  have hmg3 := hmod_gen p3 e3 hp3 (by omega) (by omega) ⟨sigmaPE p0 e0 * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p4 e4, by ring⟩
  have hmg4 := hmod_gen p4 e4 hp4 (by omega) (by omega) ⟨sigmaPE p0 e0 * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3, by ring⟩
  have mk_def_sq : ∀ d_sub r_last : ℕ, 0 < d_sub → 1 < r_last → d_sub * r_last = n →
      ∑ x ∈ d_sub.divisors, x < 2 * d_sub := by
    intro d_sub r_last hd_pos hr_gt hprod_eq
    have hd_mem : d_sub ∈ n.properDivisors := by
      refine Nat.mem_properDivisors.mpr ⟨⟨r_last, hprod_eq.symm⟩, ?_⟩
      have : d_sub * 1 < d_sub * r_last := Nat.mul_lt_mul_of_pos_left hr_gt hd_pos
      omega
    have hd_def := hdef d_sub hd_mem
    unfold Nat.Deficient at hd_def
    have hsp := sum_div_split hd_pos
    omega
  have mk_lim : ∀ P : ℕ, 127636047 * P = n → P ≤ 7834777271032 := fun P hP => by
    have h1 : 127636047 * P < 10 ^ 21 := by rw [hP]; exact hlt
    exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left
      (lt_trans h1 (by decide +kernel : 10 ^ 21 < 127636047 * 7834777271033)))
  have hcases : (e0 = 1 ∧ e1 = 1 ∧ e2 = 1 ∧ e3 = 1 ∧ e4 = 1) ∨
      (e0 = 2 ∧ e1 = 1 ∧ e2 = 1 ∧ e3 = 1 ∧ e4 = 1) ∨
      (e0 = 1 ∧ e1 = 2 ∧ e2 = 1 ∧ e3 = 1 ∧ e4 = 1) ∨
      (e0 = 1 ∧ e1 = 1 ∧ e2 = 2 ∧ e3 = 1 ∧ e4 = 1) ∨
      (e0 = 1 ∧ e1 = 1 ∧ e2 = 1 ∧ e3 = 2 ∧ e4 = 1) ∨
      (e0 = 1 ∧ e1 = 1 ∧ e2 = 1 ∧ e3 = 1 ∧ e4 = 2) := by omega
  clear h3S hp3_prime hno_79sq he_sum_le hmod_gen h9_ndvd_sig hdef hp1_83 hp2_89 hp3_97 hp4_101 he0 he1 he2 he3 he4
  rcases hcases with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
  · -- e = (1,1,1,1,1)
    have hdef4 := mk_def4 rfl rfl rfl rfl rfl
    have hlim := mk_lim (p0 * p1 * p2 * p3 * p4) (by dsimp only [n]; ring)
    have hsig_eq : 247503360 * ((p0 + 1) * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1)) =
        2 * 127636047 * (p0 * p1 * p2 * p3 * p4) + 6 := by
      have hs := hsig_eq_n
      rw [hsig_n, hsp1 p0, hsp1 p1, hsp1 p2, hsp1 p3, hsp1 p4] at hs
      rw [show 247503360 * ((p0 + 1) * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1)) =
            247503360 * (p0 + 1) * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) by ring,
          show 2 * 127636047 * (p0 * p1 * p2 * p3 * p4) = 2 * n by dsimp only [n]; ring]
      exact hs
    exact checkE1_sound chk_3121_e1_ok hp0 hp1 hp2 hp3 hp0_79 h01 h12 h23 h34
      (hmg0.1 rfl) (hmg1.1 rfl) (hmg2.1 rfl) (hmg3.1 rfl) (hmg4.1 rfl) hlim hdef4
      (by rw [hsig_eq]; exact Nat.lt_add_of_pos_right (by decide)) hsig_eq
  · -- e = (2,1,1,1,1): q = p0, r = (p1, p2, p3, p4)
    have hlim := mk_lim (p0 * p0 * p1 * p2 * p3 * p4) (by dsimp only [n]; ring)
    have hdef4 : 247503360 * (1 + p0 + p0 * p0) * ((p1 + 1) * (p2 + 1) * (p3 + 1)) <
        2 * 127636047 * (p0 * p0 * p1 * p2 * p3) := by
      have hd := mk_def_sq (127636047 * p0 ^ 2 * p1 ^ 1 * p2 ^ 1 * p3 ^ 1) p4
        (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos hp0.pos 2))
          (pow_pos hp1.pos 1)) (pow_pos hp2.pos 1)) (pow_pos hp3.pos 1))
        hp4.one_lt (by dsimp only [n]; ring)
      rw [hsig_n4, hsp2 p0, hsp1 p1, hsp1 p2, hsp1 p3] at hd
      rw [show 247503360 * (1 + p0 + p0 * p0) * ((p1 + 1) * (p2 + 1) * (p3 + 1)) =
            247503360 * (1 + p0 + p0 * p0) * (p1 + 1) * (p2 + 1) * (p3 + 1) by ring,
          show 2 * 127636047 * (p0 * p0 * p1 * p2 * p3) =
            2 * (127636047 * p0 ^ 2 * p1 ^ 1 * p2 ^ 1 * p3 ^ 1) by ring]
      exact hd
    have hsig_eq : 247503360 * (1 + p0 + p0 * p0) * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1)) =
        2 * 127636047 * (p0 * p0 * p1 * p2 * p3 * p4) + 6 := by
      have hs := hsig_eq_n
      rw [hsig_n, hsp2 p0, hsp1 p1, hsp1 p2, hsp1 p3, hsp1 p4] at hs
      rw [show 247503360 * (1 + p0 + p0 * p0) * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1)) =
            247503360 * (1 + p0 + p0 * p0) * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) by ring,
          show 2 * 127636047 * (p0 * p0 * p1 * p2 * p3 * p4) = 2 * n by dsimp only [n]; ring]
      exact hs
    exact close_3121_sq hp0 hp1 hp2 hp3 hp4 hp0_79 (by omega) h12 h23 h34
      (hmg0.2 rfl) (hmg1.1 rfl) (hmg2.1 rfl) (hmg3.1 rfl) (hmg4.1 rfl) hlim hdef4
      (by rw [hsig_eq]; exact Nat.lt_add_of_pos_right (by decide)) hsig_eq
  · -- e = (1,2,1,1,1): q = p1, r = (p0, p2, p3, p4)
    have hlim := mk_lim (p1 * p1 * p0 * p2 * p3 * p4) (by dsimp only [n]; ring)
    have hdef4 : 247503360 * (1 + p1 + p1 * p1) * ((p0 + 1) * (p2 + 1) * (p3 + 1)) <
        2 * 127636047 * (p1 * p1 * p0 * p2 * p3) := by
      have hd := mk_def_sq (127636047 * p0 ^ 1 * p1 ^ 2 * p2 ^ 1 * p3 ^ 1) p4
        (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos hp0.pos 1))
          (pow_pos hp1.pos 2)) (pow_pos hp2.pos 1)) (pow_pos hp3.pos 1))
        hp4.one_lt (by dsimp only [n]; ring)
      rw [hsig_n4, hsp1 p0, hsp2 p1, hsp1 p2, hsp1 p3] at hd
      rw [show 247503360 * (1 + p1 + p1 * p1) * ((p0 + 1) * (p2 + 1) * (p3 + 1)) =
            247503360 * (p0 + 1) * (1 + p1 + p1 * p1) * (p2 + 1) * (p3 + 1) by ring,
          show 2 * 127636047 * (p1 * p1 * p0 * p2 * p3) =
            2 * (127636047 * p0 ^ 1 * p1 ^ 2 * p2 ^ 1 * p3 ^ 1) by ring]
      exact hd
    have hsig_eq : 247503360 * (1 + p1 + p1 * p1) * ((p0 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1)) =
        2 * 127636047 * (p1 * p1 * p0 * p2 * p3 * p4) + 6 := by
      have hs := hsig_eq_n
      rw [hsig_n, hsp1 p0, hsp2 p1, hsp1 p2, hsp1 p3, hsp1 p4] at hs
      rw [show 247503360 * (1 + p1 + p1 * p1) * ((p0 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1)) =
            247503360 * (p0 + 1) * (1 + p1 + p1 * p1) * (p2 + 1) * (p3 + 1) * (p4 + 1) by ring,
          show 2 * 127636047 * (p1 * p1 * p0 * p2 * p3 * p4) = 2 * n by dsimp only [n]; ring]
      exact hs
    exact close_3121_sq hp1 hp0 hp2 hp3 hp4 (by omega) hp0_79 (by omega) h23 h34
      (hmg1.2 rfl) (hmg0.1 rfl) (hmg2.1 rfl) (hmg3.1 rfl) (hmg4.1 rfl) hlim hdef4
      (by rw [hsig_eq]; exact Nat.lt_add_of_pos_right (by decide)) hsig_eq
  · -- e = (1,1,2,1,1): q = p2, r = (p0, p1, p3, p4)
    have hlim := mk_lim (p2 * p2 * p0 * p1 * p3 * p4) (by dsimp only [n]; ring)
    have hdef4 : 247503360 * (1 + p2 + p2 * p2) * ((p0 + 1) * (p1 + 1) * (p3 + 1)) <
        2 * 127636047 * (p2 * p2 * p0 * p1 * p3) := by
      have hd := mk_def_sq (127636047 * p0 ^ 1 * p1 ^ 1 * p2 ^ 2 * p3 ^ 1) p4
        (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos hp0.pos 1))
          (pow_pos hp1.pos 1)) (pow_pos hp2.pos 2)) (pow_pos hp3.pos 1))
        hp4.one_lt (by dsimp only [n]; ring)
      rw [hsig_n4, hsp1 p0, hsp1 p1, hsp2 p2, hsp1 p3] at hd
      rw [show 247503360 * (1 + p2 + p2 * p2) * ((p0 + 1) * (p1 + 1) * (p3 + 1)) =
            247503360 * (p0 + 1) * (p1 + 1) * (1 + p2 + p2 * p2) * (p3 + 1) by ring,
          show 2 * 127636047 * (p2 * p2 * p0 * p1 * p3) =
            2 * (127636047 * p0 ^ 1 * p1 ^ 1 * p2 ^ 2 * p3 ^ 1) by ring]
      exact hd
    have hsig_eq : 247503360 * (1 + p2 + p2 * p2) * ((p0 + 1) * (p1 + 1) * (p3 + 1) * (p4 + 1)) =
        2 * 127636047 * (p2 * p2 * p0 * p1 * p3 * p4) + 6 := by
      have hs := hsig_eq_n
      rw [hsig_n, hsp1 p0, hsp1 p1, hsp2 p2, hsp1 p3, hsp1 p4] at hs
      rw [show 247503360 * (1 + p2 + p2 * p2) * ((p0 + 1) * (p1 + 1) * (p3 + 1) * (p4 + 1)) =
            247503360 * (p0 + 1) * (p1 + 1) * (1 + p2 + p2 * p2) * (p3 + 1) * (p4 + 1) by ring,
          show 2 * 127636047 * (p2 * p2 * p0 * p1 * p3 * p4) = 2 * n by dsimp only [n]; ring]
      exact hs
    exact close_3121_sq hp2 hp0 hp1 hp3 hp4 (by omega) hp0_79 h01 (by omega) h34
      (hmg2.2 rfl) (hmg0.1 rfl) (hmg1.1 rfl) (hmg3.1 rfl) (hmg4.1 rfl) hlim hdef4
      (by rw [hsig_eq]; exact Nat.lt_add_of_pos_right (by decide)) hsig_eq
  · -- e = (1,1,1,2,1): q = p3, r = (p0, p1, p2, p4)
    have hlim := mk_lim (p3 * p3 * p0 * p1 * p2 * p4) (by dsimp only [n]; ring)
    have hdef4 : 247503360 * (1 + p3 + p3 * p3) * ((p0 + 1) * (p1 + 1) * (p2 + 1)) <
        2 * 127636047 * (p3 * p3 * p0 * p1 * p2) := by
      have hd := mk_def_sq (127636047 * p0 ^ 1 * p1 ^ 1 * p2 ^ 1 * p3 ^ 2) p4
        (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos hp0.pos 1))
          (pow_pos hp1.pos 1)) (pow_pos hp2.pos 1)) (pow_pos hp3.pos 2))
        hp4.one_lt (by dsimp only [n]; ring)
      rw [hsig_n4, hsp1 p0, hsp1 p1, hsp1 p2, hsp2 p3] at hd
      rw [show 247503360 * (1 + p3 + p3 * p3) * ((p0 + 1) * (p1 + 1) * (p2 + 1)) =
            247503360 * (p0 + 1) * (p1 + 1) * (p2 + 1) * (1 + p3 + p3 * p3) by ring,
          show 2 * 127636047 * (p3 * p3 * p0 * p1 * p2) =
            2 * (127636047 * p0 ^ 1 * p1 ^ 1 * p2 ^ 1 * p3 ^ 2) by ring]
      exact hd
    have hsig_eq : 247503360 * (1 + p3 + p3 * p3) * ((p0 + 1) * (p1 + 1) * (p2 + 1) * (p4 + 1)) =
        2 * 127636047 * (p3 * p3 * p0 * p1 * p2 * p4) + 6 := by
      have hs := hsig_eq_n
      rw [hsig_n, hsp1 p0, hsp1 p1, hsp1 p2, hsp2 p3, hsp1 p4] at hs
      rw [show 247503360 * (1 + p3 + p3 * p3) * ((p0 + 1) * (p1 + 1) * (p2 + 1) * (p4 + 1)) =
            247503360 * (p0 + 1) * (p1 + 1) * (p2 + 1) * (1 + p3 + p3 * p3) * (p4 + 1) by ring,
          show 2 * 127636047 * (p3 * p3 * p0 * p1 * p2 * p4) = 2 * n by dsimp only [n]; ring]
      exact hs
    exact close_3121_sq hp3 hp0 hp1 hp2 hp4 (by omega) hp0_79 h01 h12 (by omega)
      (hmg3.2 rfl) (hmg0.1 rfl) (hmg1.1 rfl) (hmg2.1 rfl) (hmg4.1 rfl) hlim hdef4
      (by rw [hsig_eq]; exact Nat.lt_add_of_pos_right (by decide)) hsig_eq
  · -- e = (1,1,1,1,2): q = p4, r = (p0, p1, p2, p3); proper divisor drops r3 = p3!
    have hlim := mk_lim (p4 * p4 * p0 * p1 * p2 * p3) (by dsimp only [n]; ring)
    have hdef4 : 247503360 * (1 + p4 + p4 * p4) * ((p0 + 1) * (p1 + 1) * (p2 + 1)) <
        2 * 127636047 * (p4 * p4 * p0 * p1 * p2) := by
      set d_sub := 127636047 * p0 ^ 1 * p1 ^ 1 * p2 ^ 1 * p4 ^ 2
      have hd := mk_def_sq d_sub p3
        (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos hp0.pos 1))
          (pow_pos hp1.pos 1)) (pow_pos hp2.pos 1)) (pow_pos hp4.pos 2))
        hp3.one_lt (by dsimp only [d_sub, n]; ring)
      have hcop_sub : Nat.Coprime (127636047 * p0 ^ 1 * p1 ^ 1 * p2 ^ 1) (p4 ^ 2) :=
        (((hcop_base p4 hp4 (by omega)).mul_left (coprime_pow_of_ne_prime hp0 hp4 (by omega))).mul_left
          (coprime_pow_of_ne_prime hp1 hp4 (by omega))).mul_left
          (coprime_pow_of_ne_prime hp2 hp4 (by omega)) |>.pow_right 2
      have hsig_sub : ∑ x ∈ d_sub.divisors, x =
          247503360 * sigmaPE p0 1 * sigmaPE p1 1 * sigmaPE p2 1 * sigmaPE p4 2 := by
        dsimp only [d_sub]
        rw [sum_divisors_mul_coprime hcop_sub,
            sum_divisors_mul_coprime (hcop_p2.pow_right 1),
            sum_divisors_mul_coprime (hcop_p1.pow_right 1),
            sum_divisors_mul_coprime (hcop_p0.pow_right 1),
            hsig_B,
            sum_divisors_prime_pow_eq_sigmaPE hp0 1,
            sum_divisors_prime_pow_eq_sigmaPE hp1 1,
            sum_divisors_prime_pow_eq_sigmaPE hp2 1,
            sum_divisors_prime_pow_eq_sigmaPE hp4 2]
      rw [hsig_sub, hsp1 p0, hsp1 p1, hsp1 p2, hsp2 p4] at hd
      rw [show 247503360 * (1 + p4 + p4 * p4) * ((p0 + 1) * (p1 + 1) * (p2 + 1)) =
            247503360 * (p0 + 1) * (p1 + 1) * (p2 + 1) * (1 + p4 + p4 * p4) by ring,
          show 2 * 127636047 * (p4 * p4 * p0 * p1 * p2) = 2 * d_sub by dsimp only [d_sub]; ring]
      exact hd
    have hsig_eq : 247503360 * (1 + p4 + p4 * p4) * ((p0 + 1) * (p1 + 1) * (p2 + 1) * (p3 + 1)) =
        2 * 127636047 * (p4 * p4 * p0 * p1 * p2 * p3) + 6 := by
      have hs := hsig_eq_n
      rw [hsig_n, hsp1 p0, hsp1 p1, hsp1 p2, hsp1 p3, hsp2 p4] at hs
      rw [show 247503360 * (1 + p4 + p4 * p4) * ((p0 + 1) * (p1 + 1) * (p2 + 1) * (p3 + 1)) =
            247503360 * (p0 + 1) * (p1 + 1) * (p2 + 1) * (p3 + 1) * (1 + p4 + p4 * p4) by ring,
          show 2 * 127636047 * (p4 * p4 * p0 * p1 * p2 * p3) = 2 * n by dsimp only [n]; ring]
      exact hs
    exact close_3121_sq hp4 hp0 hp1 hp2 hp3 (by omega) hp0_79 h01 h12 h23
      (hmg4.2 rfl) (hmg0.1 rfl) (hmg1.1 rfl) (hmg2.1 rfl) (hmg3.1 rfl) hlim hdef4
      (by rw [hsig_eq]; exact Nat.lt_add_of_pos_right (by decide)) hsig_eq

-- Main core theorem on explicit exponents and primes
private lemma core {a b c d p0 p1 p2 p3 p4 e0 e1 e2 e3 e4 : ℕ}
    (ha : 3 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hp0 : p0.Prime) (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (h75 : 75 ≤ p0) (h01 : p0 < p1) (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (he0 : 0 < e0) (he1 : 0 < e1) (he2 : 0 < e2) (he3 : 0 < e3) (he4 : 0 < e4)
    (hlt : prefixB a b c d * p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 < 10 ^ 21)
    (hw : (prefixB a b c d * p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4).Weird)
    (hdef : ∀ x ∈ (prefixB a b c d * p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4).properDivisors,
      x.Deficient) : False := by
  have ⟨hp0_79, hp1_83, hp2_89, hp3_97, hp4_101⟩ :=
    primes_ge_75 hp0 hp1 hp2 hp3 hp4 h75 h01 h12 h23 h34
  set B := prefixB a b c d
  set n := B * p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4
  have hpe0 : p0 ≤ p0 ^ e0 := Nat.le_self_pow he0.ne' p0
  have hpe1 : p1 ≤ p1 ^ e1 := Nat.le_self_pow he1.ne' p1
  have hpe2 : p2 ≤ p2 ^ e2 := Nat.le_self_pow he2.ne' p2
  have hpe3 : p3 ≤ p3 ^ e3 := Nat.le_self_pow he3.ne' p3
  have hpe4 : p4 ≤ p4 ^ e4 := Nat.le_self_pow he4.ne' p4
  have h5min : 5717264681 ≤ p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 := by
    have h1 : 79 * 83 * 89 * 97 * 101 ≤ p0 * p1 * p2 * p3 * p4 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp0_79 hp1_83) hp2_89) hp3_97) hp4_101
    have h2 : p0 * p1 * p2 * p3 * p4 ≤ p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hpe0 hpe1) hpe2) hpe3) hpe4
    omega
  have hB_ge : 4401243 ≤ B := by
    have h3 : 3 ^ 3 ≤ 3 ^ a := Nat.pow_le_pow_right (by decide) ha
    have h11 : 11 ^ 1 ≤ 11 ^ b := Nat.pow_le_pow_right (by decide) hb
    have h29 : 29 ^ 1 ≤ 29 ^ c := Nat.pow_le_pow_right (by decide) hc
    have h73 : 73 ^ 1 ≤ 73 ^ d := Nat.pow_le_pow_right (by decide) hd
    have hmul : 3 ^ 3 * 7 * 11 ^ 1 * 29 ^ 1 * 73 ^ 1 ≤ B :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right 7 h3) h11) h29) h73
    simpa [B, prefixB] using hmul
  have hB_prod_lt : B * 5717264681 < 10 ^ 21 := by
    have h1 : B * 5717264681 ≤ n := by
      have : B * 5717264681 ≤ B * (p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) :=
        Nat.mul_le_mul_left B h5min
      have heq : B * (p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) = n := by dsimp only [n]; ring
      omega
    omega
  have hB_le : B ≤ 174908816679 := by omega
  have hp0_le : p0 ≤ 743 := by
    by_contra hgt; push Not at hgt
    have hpow : 744 ^ 5 ≤ p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 := by
      have h0' : 744 ≤ p0 ^ e0 := by omega
      have h1' : 744 ≤ p1 ^ e1 := by omega
      have h2' : 744 ≤ p2 ^ e2 := by omega
      have h3' : 744 ≤ p3 ^ e3 := by omega
      have h4' : 744 ≤ p4 ^ e4 := by omega
      calc 744 ^ 5 = 744 * 744 * 744 * 744 * 744 := by ring
        _ ≤ p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h0' h1') h2') h3') h4'
    have hbig : 4401243 * 744 ^ 5 ≤ n := by
      calc 4401243 * 744 ^ 5
          ≤ B * (p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) := Nat.mul_le_mul hB_ge hpow
        _ = n := by dsimp only [n]; ring
    omega
  have hp4_le : p4 ≤ 4013818 := by
    by_contra hgt; push Not at hgt
    have h4min : 79 * 83 * 89 * 97 ≤ p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 := by
      have h1 : 79 * 83 * 89 * 97 ≤ p0 * p1 * p2 * p3 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp0_79 hp1_83) hp2_89) hp3_97
      have h2 : p0 * p1 * p2 * p3 ≤ p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hpe0 hpe1) hpe2) hpe3
      omega
    have hbig : 4401243 * (79 * 83 * 89 * 97) * 4013819 ≤ n := by
      calc 4401243 * (79 * 83 * 89 * 97) * 4013819
          ≤ B * (p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3) * p4 ^ e4 :=
            Nat.mul_le_mul (Nat.mul_le_mul hB_ge h4min) (by omega)
        _ = n := by dsimp only [n]; ring
    omega
  -- Coprimality chain
  have hp3_prime : Nat.Prime 3 := by decide
  have hp7_prime : Nat.Prime 7 := by decide
  have hp11_prime : Nat.Prime 11 := by decide
  have hp29_prime : Nat.Prime 29 := by decide
  have hp73_prime : Nat.Prime 73 := by decide
  have hcop_base : ∀ q : ℕ, q.Prime → 74 ≤ q → Nat.Coprime B q := by
    intro q hq hq74
    have c3 := coprime_pow_of_ne_prime (e := a) hp3_prime hq (by omega)
    have c7 := (Nat.coprime_primes hp7_prime hq).mpr (by omega)
    have c11 := coprime_pow_of_ne_prime (e := b) hp11_prime hq (by omega)
    have c29 := coprime_pow_of_ne_prime (e := c) hp29_prime hq (by omega)
    have c73 := coprime_pow_of_ne_prime (e := d) hp73_prime hq (by omega)
    exact (((c3.mul_left c7).mul_left c11).mul_left c29).mul_left c73
  -- Compute sigma(n) explicitly
  have hsig_B : ∑ x ∈ B.divisors, x = prefixSig a b c d := by
    have c37 : Nat.Coprime (3 ^ a) 7 := coprime_pow_of_ne_prime hp3_prime hp7_prime (by decide)
    have c37_11 : Nat.Coprime (3 ^ a * 7) (11 ^ b) :=
      ((coprime_pow_of_ne_prime hp3_prime hp11_prime (by decide)).mul_left
        ((Nat.coprime_primes hp7_prime hp11_prime).mpr (by decide))).pow_right b
    have c3711_29 : Nat.Coprime (3 ^ a * 7 * 11 ^ b) (29 ^ c) :=
      (((coprime_pow_of_ne_prime hp3_prime hp29_prime (by decide)).mul_left
        ((Nat.coprime_primes hp7_prime hp29_prime).mpr (by decide))).mul_left
        (coprime_pow_of_ne_prime hp11_prime hp29_prime (by decide))).pow_right c
    have c371129_73 : Nat.Coprime (3 ^ a * 7 * 11 ^ b * 29 ^ c) (73 ^ d) :=
      ((((coprime_pow_of_ne_prime hp3_prime hp73_prime (by decide)).mul_left
        ((Nat.coprime_primes hp7_prime hp73_prime).mpr (by decide))).mul_left
        (coprime_pow_of_ne_prime hp11_prime hp73_prime (by decide))).mul_left
        (coprime_pow_of_ne_prime hp29_prime hp73_prime (by decide))).pow_right d
    dsimp only [B, prefixB, prefixSig]
    rw [sum_divisors_mul_coprime c371129_73, sum_divisors_mul_coprime c3711_29,
        sum_divisors_mul_coprime c37_11, sum_divisors_mul_coprime c37,
        sum_divisors_prime_pow_eq_sigmaPE hp3_prime a,
        sum_divisors_prime_pow_eq_sigmaPE hp11_prime b,
        sum_divisors_prime_pow_eq_sigmaPE hp29_prime c,
        sum_divisors_prime_pow_eq_sigmaPE hp73_prime d]
    have h7 : ∑ x ∈ (7 : ℕ).divisors, x = 8 := by decide
    rw [h7]
  have hcop_p0 : Nat.Coprime B p0 := hcop_base p0 hp0 (by omega)
  have hcop_p1 : Nat.Coprime (B * p0 ^ e0) p1 :=
    (hcop_base p1 hp1 (by omega)).mul_left (coprime_pow_of_ne_prime hp0 hp1 (by omega))
  have hcop_p2 : Nat.Coprime (B * p0 ^ e0 * p1 ^ e1) p2 :=
    ((hcop_base p2 hp2 (by omega)).mul_left (coprime_pow_of_ne_prime hp0 hp2 (by omega))).mul_left
      (coprime_pow_of_ne_prime hp1 hp2 (by omega))
  have hcop_p3 : Nat.Coprime (B * p0 ^ e0 * p1 ^ e1 * p2 ^ e2) p3 :=
    (((hcop_base p3 hp3 (by omega)).mul_left (coprime_pow_of_ne_prime hp0 hp3 (by omega))).mul_left
      (coprime_pow_of_ne_prime hp1 hp3 (by omega))).mul_left (coprime_pow_of_ne_prime hp2 hp3 (by omega))
  have hcop_p4 : Nat.Coprime (B * p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3) p4 :=
    ((((hcop_base p4 hp4 (by omega)).mul_left (coprime_pow_of_ne_prime hp0 hp4 (by omega))).mul_left
      (coprime_pow_of_ne_prime hp1 hp4 (by omega))).mul_left
      (coprime_pow_of_ne_prime hp2 hp4 (by omega))).mul_left (coprime_pow_of_ne_prime hp3 hp4 (by omega))
  have hsig_n4 : ∑ x ∈ (B * p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3).divisors, x =
      prefixSig a b c d * sigmaPE p0 e0 * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 := by
    rw [sum_divisors_mul_coprime (hcop_p3.pow_right e3),
        sum_divisors_mul_coprime (hcop_p2.pow_right e2),
        sum_divisors_mul_coprime (hcop_p1.pow_right e1),
        sum_divisors_mul_coprime (hcop_p0.pow_right e0),
        hsig_B,
        sum_divisors_prime_pow_eq_sigmaPE hp0 e0,
        sum_divisors_prime_pow_eq_sigmaPE hp1 e1,
        sum_divisors_prime_pow_eq_sigmaPE hp2 e2,
        sum_divisors_prime_pow_eq_sigmaPE hp3 e3]
  have hsig_n : ∑ x ∈ n.divisors, x =
      prefixSig a b c d * sigmaPE p0 e0 * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4 := by
    dsimp only [n]
    rw [sum_divisors_mul_coprime (hcop_p4.pow_right e4), hsig_n4,
        sum_divisors_prime_pow_eq_sigmaPE hp4 e4]
  -- Build subset-sum coverage of n up to R_n
  set R0 := 1734 * 3 ^ (a - 3) * 11 ^ (b - 1)
  have hR0_ge : 1734 ≤ R0 := by
    have h1 : 1 ≤ 3 ^ (a - 3) := Nat.one_le_pow _ _ (by decide)
    have h2 : 1 ≤ 11 ^ (b - 1) := Nat.one_le_pow _ _ (by decide)
    calc 1734 = 1734 * 1 * 1 := by decide
      _ ≤ 1734 * 3 ^ (a - 3) * 11 ^ (b - 1) := Nat.mul_le_mul (Nat.mul_le_mul_left 1734 h1) h2
  have hcov0 : HasCov (3 ^ a * 7 * 11 ^ b) R0 := hasCov_3_7_11 ha hb
  have hnd29 : ¬ 29 ∣ 3 ^ a * 7 * 11 ^ b := not_dvd_of_coprime hp29_prime
    (((coprime_pow_of_ne_prime hp3_prime hp29_prime (by decide)).mul_left
      ((Nat.coprime_primes hp7_prime hp29_prime).mpr (by decide))).mul_left
      (coprime_pow_of_ne_prime hp11_prime hp29_prime (by decide)))
  have hcov1 : HasCov (3 ^ a * 7 * 11 ^ b * 29 ^ c) (R0 * sigmaPE 29 c) :=
    hasCov_mul_coprime_prime_pow (by positivity) hp29_prime hnd29 hR0_ge (by omega) hcov0 c
  have hR1_ge : 52020 ≤ R0 * sigmaPE 29 c := by
    have hs29 : 30 ≤ sigmaPE 29 c := sigmaPE_ge_add_one hc
    calc 52020 = 1734 * 30 := by decide
      _ ≤ R0 * sigmaPE 29 c := Nat.mul_le_mul hR0_ge hs29
  have hnd73 : ¬ 73 ∣ 3 ^ a * 7 * 11 ^ b * 29 ^ c := not_dvd_of_coprime hp73_prime
    ((((coprime_pow_of_ne_prime hp3_prime hp73_prime (by decide)).mul_left
      ((Nat.coprime_primes hp7_prime hp73_prime).mpr (by decide))).mul_left
      (coprime_pow_of_ne_prime hp11_prime hp73_prime (by decide))).mul_left
      (coprime_pow_of_ne_prime hp29_prime hp73_prime (by decide)))
  have hcov2 : HasCov B (R0 * sigmaPE 29 c * sigmaPE 73 d) :=
    hasCov_mul_coprime_prime_pow (by positivity) hp73_prime hnd73 (by omega) (by omega) hcov1 d
  have hR2_ge : 3849480 ≤ R0 * sigmaPE 29 c * sigmaPE 73 d := by
    have hs73 : 74 ≤ sigmaPE 73 d := sigmaPE_ge_add_one hd
    calc 3849480 = 52020 * 74 := by decide
      _ ≤ R0 * sigmaPE 29 c * sigmaPE 73 d := Nat.mul_le_mul hR1_ge hs73
  have hcov3 : HasCov (B * p0 ^ e0) (R0 * sigmaPE 29 c * sigmaPE 73 d * sigmaPE p0 e0) :=
    hasCov_mul_coprime_prime_pow (by omega) hp0 (not_dvd_of_coprime hp0 hcop_p0) (by omega) (by omega) hcov2 e0
  have hR3_ge : 307958400 ≤ R0 * sigmaPE 29 c * sigmaPE 73 d * sigmaPE p0 e0 := by
    have hsp0 : 80 ≤ sigmaPE p0 e0 := by have := sigmaPE_ge_add_one (p := p0) he0; omega
    calc 307958400 = 3849480 * 80 := by decide
      _ ≤ R0 * sigmaPE 29 c * sigmaPE 73 d * sigmaPE p0 e0 := Nat.mul_le_mul hR2_ge hsp0
  have hcov4 : HasCov (B * p0 ^ e0 * p1 ^ e1)
      (R0 * sigmaPE 29 c * sigmaPE 73 d * sigmaPE p0 e0 * sigmaPE p1 e1) :=
    hasCov_mul_coprime_prime_pow (Nat.mul_pos (by omega) (pow_pos hp0.pos e0)) hp1
      (not_dvd_of_coprime hp1 hcop_p1) (by omega) (by omega) hcov3 e1
  have hR4_ge : 307958400 ≤ R0 * sigmaPE 29 c * sigmaPE 73 d * sigmaPE p0 e0 * sigmaPE p1 e1 :=
    hR3_ge.trans (Nat.le_mul_of_pos_right _ (sigmaPE_pos p1 e1))
  have hcov5 : HasCov (B * p0 ^ e0 * p1 ^ e1 * p2 ^ e2)
      (R0 * sigmaPE 29 c * sigmaPE 73 d * sigmaPE p0 e0 * sigmaPE p1 e1 * sigmaPE p2 e2) :=
    hasCov_mul_coprime_prime_pow (Nat.mul_pos (Nat.mul_pos (by omega) (pow_pos hp0.pos e0)) (pow_pos hp1.pos e1))
      hp2 (not_dvd_of_coprime hp2 hcop_p2) (by omega) (by omega) hcov4 e2
  have hR5_ge : 307958400 ≤ R0 * sigmaPE 29 c * sigmaPE 73 d * sigmaPE p0 e0 * sigmaPE p1 e1 * sigmaPE p2 e2 :=
    hR4_ge.trans (Nat.le_mul_of_pos_right _ (sigmaPE_pos p2 e2))
  have hcov6 : HasCov (B * p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3)
      (R0 * sigmaPE 29 c * sigmaPE 73 d * sigmaPE p0 e0 * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3) :=
    hasCov_mul_coprime_prime_pow
      (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (pow_pos hp0.pos e0)) (pow_pos hp1.pos e1)) (pow_pos hp2.pos e2))
      hp3 (not_dvd_of_coprime hp3 hcop_p3) (by omega) (by omega) hcov5 e3
  have hR6_ge : 307958400 ≤ R0 * sigmaPE 29 c * sigmaPE 73 d * sigmaPE p0 e0 * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 :=
    hR5_ge.trans (Nat.le_mul_of_pos_right _ (sigmaPE_pos p3 e3))
  set Rn := R0 * sigmaPE 29 c * sigmaPE 73 d * sigmaPE p0 e0 * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4
  have hcov_n : HasCov n Rn :=
    hasCov_mul_coprime_prime_pow
      (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (pow_pos hp0.pos e0)) (pow_pos hp1.pos e1)) (pow_pos hp2.pos e2)) (pow_pos hp3.pos e3))
      hp4 (not_dvd_of_coprime hp4 hcop_p4) (by omega) (by omega) hcov6 e4
  -- Compare Delta = sigma(n) - 2*n against Rn
  have hRn_ge : 1734 * n ≤ 2079 * Rn := by
    have h2079_R0 : 2079 * R0 = 1734 * (3 ^ a * 7 * 11 ^ b) := by
      dsimp only [R0]
      have h3a : 3 ^ 3 * 3 ^ (a - 3) = 3 ^ a := by rw [← pow_add, Nat.add_sub_of_le ha]
      have h11b : 11 * 11 ^ (b - 1) = 11 ^ b := by rw [← pow_succ', Nat.sub_add_cancel hb]
      calc 2079 * (1734 * 3 ^ (a - 3) * 11 ^ (b - 1))
          = 1734 * ((3 ^ 3 * 3 ^ (a - 3)) * 7 * (11 * 11 ^ (b - 1))) := by ring
        _ = 1734 * (3 ^ a * 7 * 11 ^ b) := by rw [h3a, h11b]
    have hmul := Nat.mul_le_mul
      (Nat.mul_le_mul
        (Nat.mul_le_mul
          (Nat.mul_le_mul
            (Nat.mul_le_mul
              (Nat.mul_le_mul (sigmaPE_ge_pow 29 c) (sigmaPE_ge_pow 73 d))
              (sigmaPE_ge_pow p0 e0))
            (sigmaPE_ge_pow p1 e1))
          (sigmaPE_ge_pow p2 e2))
        (sigmaPE_ge_pow p3 e3))
      (sigmaPE_ge_pow p4 e4)
    calc 1734 * n
        = 1734 * (3 ^ a * 7 * 11 ^ b) * (29 ^ c * 73 ^ d * p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) := by
          dsimp only [n, B, prefixB]; ring
      _ = 2079 * R0 * (29 ^ c * 73 ^ d * p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) := by
          rw [h2079_R0]
      _ ≤ 2079 * R0 * (sigmaPE 29 c * sigmaPE 73 d * sigmaPE p0 e0 * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4) :=
          Nat.mul_le_mul_left _ hmul
      _ = 2079 * Rn := by dsimp only [Rn]; ring
  have hsig_upper : ∑ x ∈ n.divisors, x ≤ 2 * n + Rn := by
    have b3 : 2 * sigmaPE 3 a < 3 * 3 ^ a := sigmaPE_mul_pred_lt (p := 3) (by decide) a
    have b11 : 10 * sigmaPE 11 b < 11 * 11 ^ b := sigmaPE_mul_pred_lt (p := 11) (by decide) b
    have b29 : 28 * sigmaPE 29 c < 29 * 29 ^ c := sigmaPE_mul_pred_lt (p := 29) (by decide) c
    have b73 : 72 * sigmaPE 73 d < 73 * 73 ^ d := sigmaPE_mul_pred_lt (p := 73) (by decide) d
    have bp0 : 78 * sigmaPE p0 e0 < 79 * p0 ^ e0 := sigmaPE_mul_78_lt hp0_79 e0
    have bp1 : 78 * sigmaPE p1 e1 < 79 * p1 ^ e1 := sigmaPE_mul_78_lt (by omega) e1
    have bp2 : 78 * sigmaPE p2 e2 < 79 * p2 ^ e2 := sigmaPE_mul_78_lt (by omega) e2
    have bp3 : 78 * sigmaPE p3 e3 < 79 * p3 ^ e3 := sigmaPE_mul_78_lt (by omega) e3
    have bp4 : 78 * sigmaPE p4 e4 < 79 * p4 ^ e4 := sigmaPE_mul_78_lt (by omega) e4
    have hcomb : (2 * 7 * 10 * 28 * 72 * 78 ^ 5) * ∑ x ∈ n.divisors, x ≤
        (3 * 8 * 11 * 29 * 73 * 79 ^ 5) * n := by
      rw [hsig_n]
      dsimp only [prefixSig, n, B, prefixB]
      have hB_up : (2 * 7 * 10 * 28 * 72) * (sigmaPE 3 a * 8 * sigmaPE 11 b * sigmaPE 29 c * sigmaPE 73 d) ≤
          (3 * 8 * 11 * 29 * 73) * (3 ^ a * 7 * 11 ^ b * 29 ^ c * 73 ^ d) := by
        calc (2 * 7 * 10 * 28 * 72) * (sigmaPE 3 a * 8 * sigmaPE 11 b * sigmaPE 29 c * sigmaPE 73 d)
            = (2 * sigmaPE 3 a) * (7 * 8) * (10 * sigmaPE 11 b) * (28 * sigmaPE 29 c) * (72 * sigmaPE 73 d) := by ring
          _ ≤ (3 * 3 ^ a) * (7 * 8) * (11 * 11 ^ b) * (29 * 29 ^ c) * (73 * 73 ^ d) :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right _ b3.le) b11.le) b29.le) b73.le
          _ = (3 * 8 * 11 * 29 * 73) * (3 ^ a * 7 * 11 ^ b * 29 ^ c * 73 ^ d) := by ring
      have hP_up : 78 ^ 5 * (sigmaPE p0 e0 * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4) ≤
          79 ^ 5 * (p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) := by
        calc 78 ^ 5 * (sigmaPE p0 e0 * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4)
            = (78 * sigmaPE p0 e0) * (78 * sigmaPE p1 e1) * (78 * sigmaPE p2 e2) * (78 * sigmaPE p3 e3) * (78 * sigmaPE p4 e4) := by ring
          _ ≤ (79 * p0 ^ e0) * (79 * p1 ^ e1) * (79 * p2 ^ e2) * (79 * p3 ^ e3) * (79 * p4 ^ e4) :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul bp0.le bp1.le) bp2.le) bp3.le) bp4.le
          _ = 79 ^ 5 * (p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) := by ring
      calc (2 * 7 * 10 * 28 * 72 * 78 ^ 5) *
              (sigmaPE 3 a * 8 * sigmaPE 11 b * sigmaPE 29 c * sigmaPE 73 d *
               sigmaPE p0 e0 * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4)
          = ((2 * 7 * 10 * 28 * 72) * (sigmaPE 3 a * 8 * sigmaPE 11 b * sigmaPE 29 c * sigmaPE 73 d)) *
            (78 ^ 5 * (sigmaPE p0 e0 * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4)) := by ring
        _ ≤ ((3 * 8 * 11 * 29 * 73) * (3 ^ a * 7 * 11 ^ b * 29 ^ c * 73 ^ d)) *
            (79 ^ 5 * (p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4)) := Nat.mul_le_mul hB_up hP_up
        _ = (3 * 8 * 11 * 29 * 73 * 79 ^ 5) *
            (3 ^ a * 7 * 11 ^ b * 29 ^ c * 73 ^ d * p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) := by ring
    have hconst : 2079 * (3 * 8 * 11 * 29 * 73 * 79 ^ 5) ≤ (2 * 2079 + 1734) * (2 * 7 * 10 * 28 * 72 * 78 ^ 5) := by
      decide +kernel
    have hfin : (2079 * (2 * 7 * 10 * 28 * 72 * 78 ^ 5)) * ∑ x ∈ n.divisors, x ≤
        (2079 * (2 * 7 * 10 * 28 * 72 * 78 ^ 5)) * (2 * n + Rn) := by
      calc (2079 * (2 * 7 * 10 * 28 * 72 * 78 ^ 5)) * ∑ x ∈ n.divisors, x
          = 2079 * ((2 * 7 * 10 * 28 * 72 * 78 ^ 5) * ∑ x ∈ n.divisors, x) := by ring
        _ ≤ 2079 * ((3 * 8 * 11 * 29 * 73 * 79 ^ 5) * n) := Nat.mul_le_mul_left 2079 hcomb
        _ = (2079 * (3 * 8 * 11 * 29 * 73 * 79 ^ 5)) * n := by ring
        _ ≤ ((2 * 2079 + 1734) * (2 * 7 * 10 * 28 * 72 * 78 ^ 5)) * n := Nat.mul_le_mul_right n hconst
        _ = (2 * 7 * 10 * 28 * 72 * 78 ^ 5) * (2 * 2079 * n + 1734 * n) := by ring
        _ ≤ (2 * 7 * 10 * 28 * 72 * 78 ^ 5) * (2 * 2079 * n + 2079 * Rn) :=
            Nat.mul_le_mul_left _ (Nat.add_le_add_left hRn_ge _)
        _ = (2079 * (2 * 7 * 10 * 28 * 72 * 78 ^ 5)) * (2 * n + Rn) := by ring
    exact Nat.le_of_mul_le_mul_left hfin (by decide)
  -- Weird => Delta in {2, 6, 26}
  have hn_pos : 0 < n := by
    have heq : n = B * (p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) := by dsimp only [n]; ring
    rw [heq]; exact Nat.mul_pos (by omega) (by omega)
  have hAb : 2 * n < ∑ x ∈ n.divisors, x := by
    have h1 : n < ∑ x ∈ n.properDivisors, x := hw.1
    have hsp := sum_div_split hn_pos
    omega
  set Delta := (∑ x ∈ n.divisors, x) - 2 * n
  have hD_le : Delta ≤ Rn := by omega
  have hD_hole : Delta = 2 ∨ Delta = 5 ∨ Delta = 6 ∨ Delta = 26 := by
    by_contra hnot
    push Not at hnot
    obtain ⟨T, hT, hsum⟩ := hcov_n Delta hD_le hnot.1 hnot.2.1 hnot.2.2.1 hnot.2.2.2
    exact hw.2 (pseudoperfect_of_complement hn_pos hAb hT hsum)
  have h2_dvd_sig : 2 ∣ ∑ x ∈ n.divisors, x := by
    rw [hsig_n]
    dsimp only [prefixSig]
    exact ⟨sigmaPE 3 a * 4 * sigmaPE 11 b * sigmaPE 29 c * sigmaPE 73 d *
      sigmaPE p0 e0 * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4, by ring⟩
  have h2_dvd_D : 2 ∣ Delta := by
    obtain ⟨k, hk⟩ := h2_dvd_sig
    exact ⟨k - n, by omega⟩
  have hD_26 : Delta = 2 ∨ Delta = 6 ∨ Delta = 26 := by
    rcases hD_hole with h | h | h | h
    · exact Or.inl h
    · rw [h] at h2_dvd_D; exact absurd h2_dvd_D (by decide)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  -- Prefix exponent bounds and gcd filter
  have ha_le : a ≤ 12 := by
    by_contra hgt; push Not at hgt
    have h1 : 3 ^ 13 ≤ 3 ^ a := Nat.pow_le_pow_right (by decide) hgt
    have h2 : 11 ≤ 11 ^ b := by simpa using Nat.pow_le_pow_right (by decide : 0 < 11) hb
    have h3 : 29 ≤ 29 ^ c := by simpa using Nat.pow_le_pow_right (by decide : 0 < 29) hc
    have h4 : 73 ≤ 73 ^ d := by simpa using Nat.pow_le_pow_right (by decide : 0 < 73) hd
    have : 3 ^ 13 * 7 * 11 * 29 * 73 ≤ B :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right 7 h1) h2) h3) h4
    omega
  have hb_le : b ≤ 5 := by
    by_contra hgt; push Not at hgt
    have h1 : 3 ^ 3 ≤ 3 ^ a := Nat.pow_le_pow_right (by decide) ha
    have h2 : 11 ^ 6 ≤ 11 ^ b := Nat.pow_le_pow_right (by decide) hgt
    have h3 : 29 ≤ 29 ^ c := by simpa using Nat.pow_le_pow_right (by decide : 0 < 29) hc
    have h4 : 73 ≤ 73 ^ d := by simpa using Nat.pow_le_pow_right (by decide : 0 < 73) hd
    have : 3 ^ 3 * 7 * 11 ^ 6 * 29 * 73 ≤ B :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right 7 h1) h2) h3) h4
    omega
  have hc_le : c ≤ 4 := by
    by_contra hgt; push Not at hgt
    have h1 : 3 ^ 3 ≤ 3 ^ a := Nat.pow_le_pow_right (by decide) ha
    have h2 : 11 ≤ 11 ^ b := by simpa using Nat.pow_le_pow_right (by decide : 0 < 11) hb
    have h3 : 29 ^ 5 ≤ 29 ^ c := Nat.pow_le_pow_right (by decide) hgt
    have h4 : 73 ≤ 73 ^ d := by simpa using Nat.pow_le_pow_right (by decide : 0 < 73) hd
    have : 3 ^ 3 * 7 * 11 * 29 ^ 5 * 73 ≤ B :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right 7 h1) h2) h3) h4
    omega
  have hd_le : d ≤ 3 := by
    by_contra hgt; push Not at hgt
    have h1 : 3 ^ 3 ≤ 3 ^ a := Nat.pow_le_pow_right (by decide) ha
    have h2 : 11 ≤ 11 ^ b := by simpa using Nat.pow_le_pow_right (by decide : 0 < 11) hb
    have h3 : 29 ≤ 29 ^ c := by simpa using Nat.pow_le_pow_right (by decide : 0 < 29) hc
    have h4 : 73 ^ 4 ≤ 73 ^ d := Nat.pow_le_pow_right (by decide) hgt
    have : 3 ^ 3 * 7 * 11 * 29 * 73 ^ 4 ≤ B :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right 7 h1) h2) h3) h4
    omega
  set g := Nat.gcd (prefixSig a b c d) (2 * B)
  have hg_dvd_D : g ∣ Delta := by
    have hg1 : g ∣ ∑ x ∈ n.divisors, x := by
      rw [hsig_n]
      exact (Nat.gcd_dvd_left _ _).trans ⟨sigmaPE p0 e0 * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4, by ring⟩
    have hg2 : g ∣ 2 * n := by
      exact (Nat.gcd_dvd_right _ _).trans ⟨p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4, by dsimp only [n]; ring⟩
    exact Nat.dvd_sub hg1 hg2
  have hpok := prefix_all_ok ⟨a - 3, by omega⟩ ⟨b - 1, by omega⟩ ⟨c - 1, by omega⟩ ⟨d - 1, by omega⟩
  rw [show a - 3 + 3 = a by omega, show b - 1 + 1 = b by omega,
      show c - 1 + 1 = c by omega, show d - 1 + 1 = d by omega] at hpok
  unfold prefixTupleOk at hpok
  rw [if_pos hB_prod_lt] at hpok
  simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq] at hpok
  -- Helper: when B >= 3446173269, all e_i = 1
  have force_e1 : 3446173269 ≤ B → e0 = 1 ∧ e1 = 1 ∧ e2 = 1 ∧ e3 = 1 ∧ e4 = 1 := by
    intro hBbig
    have hcontra_ge2 : 79 * 5717264681 ≤ p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 → False := by
      intro hbig
      have : 3446173269 * (79 * 5717264681) ≤ n := by
        calc 3446173269 * (79 * 5717264681)
            ≤ B * (p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) := Nat.mul_le_mul hBbig hbig
          _ = n := by dsimp only [n]; ring
      omega
    have he0_1 : e0 = 1 := by
      by_contra hne
      have hsq : 79 * 79 ≤ p0 ^ e0 := by
        calc 79 * 79 = 79 ^ 2 := by ring
          _ ≤ p0 ^ 2 := Nat.pow_le_pow_left hp0_79 2
          _ ≤ p0 ^ e0 := Nat.pow_le_pow_right hp0.pos (by omega)
      exact hcontra_ge2 (by
        calc 79 * 5717264681 = (79 * 79) * 83 * 89 * 97 * 101 := by decide
          _ ≤ p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hsq (hp1_83.trans hpe1))
              (hp2_89.trans hpe2)) (hp3_97.trans hpe3)) (hp4_101.trans hpe4))
    have he1_1 : e1 = 1 := by
      by_contra hne
      have hsq : 79 * 83 ≤ p1 ^ e1 := by
        calc 79 * 83 ≤ 83 ^ 2 := by decide
          _ ≤ p1 ^ 2 := Nat.pow_le_pow_left hp1_83 2
          _ ≤ p1 ^ e1 := Nat.pow_le_pow_right hp1.pos (by omega)
      exact hcontra_ge2 (by
        calc 79 * 5717264681 = 79 * (79 * 83) * 89 * 97 * 101 := by decide
          _ ≤ p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (hp0_79.trans hpe0) hsq)
              (hp2_89.trans hpe2)) (hp3_97.trans hpe3)) (hp4_101.trans hpe4))
    have he2_1 : e2 = 1 := by
      by_contra hne
      have hsq : 79 * 89 ≤ p2 ^ e2 := by
        calc 79 * 89 ≤ 89 ^ 2 := by decide
          _ ≤ p2 ^ 2 := Nat.pow_le_pow_left hp2_89 2
          _ ≤ p2 ^ e2 := Nat.pow_le_pow_right hp2.pos (by omega)
      exact hcontra_ge2 (by
        calc 79 * 5717264681 = 79 * 83 * (79 * 89) * 97 * 101 := by decide
          _ ≤ p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (hp0_79.trans hpe0) (hp1_83.trans hpe1))
              hsq) (hp3_97.trans hpe3)) (hp4_101.trans hpe4))
    have he3_1 : e3 = 1 := by
      by_contra hne
      have hsq : 79 * 97 ≤ p3 ^ e3 := by
        calc 79 * 97 ≤ 97 ^ 2 := by decide
          _ ≤ p3 ^ 2 := Nat.pow_le_pow_left hp3_97 2
          _ ≤ p3 ^ e3 := Nat.pow_le_pow_right hp3.pos (by omega)
      exact hcontra_ge2 (by
        calc 79 * 5717264681 = 79 * 83 * 89 * (79 * 97) * 101 := by decide
          _ ≤ p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (hp0_79.trans hpe0) (hp1_83.trans hpe1))
              (hp2_89.trans hpe2)) hsq) (hp4_101.trans hpe4))
    have he4_1 : e4 = 1 := by
      by_contra hne
      have hsq : 79 * 101 ≤ p4 ^ e4 := by
        calc 79 * 101 ≤ 101 ^ 2 := by decide
          _ ≤ p4 ^ 2 := Nat.pow_le_pow_left hp4_101 2
          _ ≤ p4 ^ e4 := Nat.pow_le_pow_right hp4.pos (by omega)
      exact hcontra_ge2 (by
        calc 79 * 5717264681 = 79 * 83 * 89 * 97 * (79 * 101) := by decide
          _ ≤ p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (hp0_79.trans hpe0) (hp1_83.trans hpe1))
              (hp2_89.trans hpe2)) (hp3_97.trans hpe3)) hsq)
    exact ⟨he0_1, he1_1, he2_1, he3_1, he4_1⟩
  -- Helper: when e_i = 1, B*p0*p1*p2*p3 is deficient
  have hsp1 (q : ℕ) : sigmaPE q 1 = q + 1 := by simp [sigmaPE]; ring
  have mk_def4 : e0 = 1 → e1 = 1 → e2 = 1 → e3 = 1 → e4 = 1 →
      prefixSig a b c d * ((p0 + 1) * (p1 + 1) * (p2 + 1) * (p3 + 1)) < 2 * B * (p0 * p1 * p2 * p3) := by
    rintro rfl rfl rfl rfl rfl
    set d4 := B * p0 ^ 1 * p1 ^ 1 * p2 ^ 1 * p3 ^ 1
    have hd4_pos : 0 < d4 := by
      dsimp only [d4]
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)) (by omega)
    have hd4_mem : d4 ∈ n.properDivisors := by
      refine Nat.mem_properDivisors.mpr ⟨⟨p4 ^ 1, rfl⟩, ?_⟩
      have : d4 * 1 < d4 * p4 := Nat.mul_lt_mul_of_pos_left (by omega) hd4_pos
      simpa [n, d4] using this
    have hd4_def := hdef d4 hd4_mem
    unfold Nat.Deficient at hd4_def
    have hsp := sum_div_split hd4_pos
    have hlt_sig : ∑ x ∈ d4.divisors, x < 2 * d4 := by omega
    rw [hsig_n4, hsp1 p0, hsp1 p1, hsp1 p2, hsp1 p3] at hlt_sig
    have hlhs : prefixSig a b c d * (p0 + 1) * (p1 + 1) * (p2 + 1) * (p3 + 1) =
        prefixSig a b c d * ((p0 + 1) * (p1 + 1) * (p2 + 1) * (p3 + 1)) := by ring
    have hrhs : 2 * d4 = 2 * B * (p0 * p1 * p2 * p3) := by dsimp only [d4]; ring
    omega
  -- Dispatch on prefix_all_ok
  rcases hpok with (⟨⟨h2n, h6n⟩, h26n⟩ | ham6) | ⟨⟨hds, h2n⟩, h26n⟩
  · -- Killed immediately by gcd
    rcases hD_26 with h | h | h
    · rw [h] at hg_dvd_D; exact absurd (Nat.mod_eq_zero_of_dvd hg_dvd_D) h2n
    · rw [h] at hg_dvd_D; exact absurd (Nat.mod_eq_zero_of_dvd hg_dvd_D) h6n
    · rw [h] at hg_dvd_D; exact absurd (Nat.mod_eq_zero_of_dvd hg_dvd_D) h26n
  · -- 6 unconditional AM-GM tuples (all have B >= 10338519807 and p4 >= 101)
    unfold isAMGM6 at ham6
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at ham6
    have close6 : ∀ Bv M u1 u2 : ℕ, B = Bv →
        M * u1 ^ 4 ≤ 256 * 1000000 ^ 4 → M * u2 ^ 2 ≤ 36 * 1000000 ^ 2 →
        2 * Bv * 1000000 ≤ prefixSig a b c d * (1000000 + u1 + u2) →
        3446173269 ≤ Bv → Bv * (M + 1) * 101 ≥ 10 ^ 21 → False := by
      intro Bv M u1 u2 hBv hu1 hu2 hrat hbig hMbound
      have ⟨he0', he1', he2', he3', he4'⟩ := force_e1 (by omega)
      have hdef4 := mk_def4 he0' he1' he2' he3' he4'
      have hP_lt : Bv * (p0 * p1 * p2 * p3) * p4 < 10 ^ 21 := by
        have : B * (p0 * p1 * p2 * p3) * p4 = n := by dsimp only [n]; rw [he0', he1', he2', he3', he4']; ring
        rw [hBv] at this; omega
      have hP_le : p0 * p1 * p2 * p3 ≤ M := by
        have h1 : Bv * (p0 * p1 * p2 * p3) * 101 ≤ Bv * (p0 * p1 * p2 * p3) * p4 :=
          Nat.mul_le_mul_left _ hp4_101
        by_contra hgt; push Not at hgt
        have h2 : Bv * (M + 1) * 101 ≤ Bv * (p0 * p1 * p2 * p3) * 101 :=
          Nat.mul_le_mul_right 101 (Nat.mul_le_mul_left Bv hgt)
        omega
      rw [hBv] at hdef4
      exact close_amgm (d := 1000000) (by decide) hP_le hu1 hu2 hrat hdef4
    rcases ham6 with ((((⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ | ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩) | ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩) |
        ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩) | ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩) | ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
    · exact close6 107341915527 92237874 40816 624 (by dsimp only [B]; decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
    · exact close6 15443961687 641091340 25137 236 (by dsimp only [B]; decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
    · exact close6 169883578557 58281030 45780 785 (by dsimp only [B]; decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
    · exact close6 158167469691 62598144 44969 758 (by dsimp only [B]; decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
    · exact close6 10338519807 957679656 22738 193 (by dsimp only [B]; decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
    · exact close6 31015559421 319226552 29925 335 (by dsimp only [B]; decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
  · -- Remaining 3 tuples: (6, 1, 2, 1), (3, 4, 1, 1), (3, 1, 2, 1) — all have Delta = 6 and 3 | prefixSig
    have hD6 : Delta = 6 := by
      rcases hD_26 with h | h | h
      · rw [h] at hg_dvd_D; exact absurd (Nat.mod_eq_zero_of_dvd hg_dvd_D) h2n
      · exact h
      · rw [h] at hg_dvd_D; exact absurd (Nat.mod_eq_zero_of_dvd hg_dvd_D) h26n
    have h9_ndvd_sig : ¬ 9 ∣ ∑ x ∈ n.divisors, x := by
      have h9n : 9 ∣ n := by
        have h93 : 9 ∣ 3 ^ a := (by decide : 9 ∣ 3 ^ 3).trans (Nat.pow_dvd_pow 3 ha)
        exact h93.trans ⟨7 * 11 ^ b * 29 ^ c * 73 ^ d * p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4, by
          dsimp only [n, B, prefixB]; ring⟩
      have hsig_eq : ∑ x ∈ n.divisors, x = 2 * n + 6 := by omega
      rw [hsig_eq]
      intro h9
      obtain ⟨k, hk⟩ := h9n
      obtain ⟨m, hm⟩ := h9
      omega
    have hmod_of_e1 : 3 ∣ prefixSig a b c d → e0 = 1 → e1 = 1 → e2 = 1 → e3 = 1 → e4 = 1 →
        p0 % 6 = 1 ∧ p1 % 6 = 1 ∧ p2 % 6 = 1 ∧ p3 % 6 = 1 ∧ p4 % 6 = 1 := by
      rintro h3S rfl rfl rfl rfl rfl
      have hmod1 : ∀ q : ℕ, q.Prime → 79 ≤ q →
          (q + 1) ∣ (sigmaPE p0 1 * sigmaPE p1 1 * sigmaPE p2 1 * sigmaPE p3 1 * sigmaPE p4 1) → q % 6 = 1 := by
        intro q hq hq79 hqdvd
        have hnd3 : ¬ 3 ∣ q := fun h => by
          have := (Nat.prime_dvd_prime_iff_eq hp3_prime hq).mp h; omega
        have hnd2 : ¬ 2 ∣ q := fun h => by
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h; omega
        have hnd3_1 : ¬ 3 ∣ (q + 1) := by
          intro h3q
          have h9 : 9 ∣ ∑ x ∈ n.divisors, x := by
            rw [hsig_n]
            have : 3 * 3 ∣ prefixSig a b c d * (sigmaPE p0 1 * sigmaPE p1 1 * sigmaPE p2 1 * sigmaPE p3 1 * sigmaPE p4 1) :=
              Nat.mul_dvd_mul h3S (h3q.trans hqdvd)
            simpa [mul_assoc] using this
          exact h9_ndvd_sig h9
        exact mod6_eq_one_of_not_dvd hnd2 hnd3 hnd3_1
      refine ⟨
        hmod1 p0 hp0 hp0_79 (by rw [hsp1 p0]; exact ⟨sigmaPE p1 1 * sigmaPE p2 1 * sigmaPE p3 1 * sigmaPE p4 1, by ring⟩),
        hmod1 p1 hp1 (by omega) (by rw [hsp1 p1]; exact ⟨sigmaPE p0 1 * sigmaPE p2 1 * sigmaPE p3 1 * sigmaPE p4 1, by ring⟩),
        hmod1 p2 hp2 (by omega) (by rw [hsp1 p2]; exact ⟨sigmaPE p0 1 * sigmaPE p1 1 * sigmaPE p3 1 * sigmaPE p4 1, by ring⟩),
        hmod1 p3 hp3 (by omega) (by rw [hsp1 p3]; exact ⟨sigmaPE p0 1 * sigmaPE p1 1 * sigmaPE p2 1 * sigmaPE p4 1, by ring⟩),
        hmod1 p4 hp4 (by omega) (by rw [hsp1 p4]; exact ⟨sigmaPE p0 1 * sigmaPE p1 1 * sigmaPE p2 1 * sigmaPE p3 1, by ring⟩)⟩
    unfold isDelta6Surv at hds
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hds
    rcases hds with (⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ | ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩) | ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
    · -- (6, 1, 2, 1): 2-case AM-GM (p3 <= 210 vs p3 >= 211 => p4 >= 223)
      have hBval : B = 3446173269 := by dsimp only [B]; decide +kernel
      rcases force_e1 (by omega) with ⟨rfl, rfl, rfl, rfl, rfl⟩
      have ⟨_, _, _, hm3, hm4⟩ := hmod_of_e1 (by decide +kernel) rfl rfl rfl rfl rfl
      have hdef4 := mk_def4 rfl rfl rfl rfl rfl
      by_cases h210 : p3 ≤ 210
      · have hs := small_p3_bound (C := 210) h01 h12 h23 h210
        have hrat : 2 * B * 210 ^ 4 ≤ prefixSig 6 1 2 1 * 211 ^ 4 := by dsimp only [B]; decide +kernel
        have h1 : 2 * B * (p0 * p1 * p2 * p3) * 210 ^ 4 ≤
            prefixSig 6 1 2 1 * ((p0 + 1) * (p1 + 1) * (p2 + 1) * (p3 + 1)) * 210 ^ 4 := by
          calc 2 * B * (p0 * p1 * p2 * p3) * 210 ^ 4
              = (2 * B * 210 ^ 4) * (p0 * p1 * p2 * p3) := by ring
            _ ≤ (prefixSig 6 1 2 1 * 211 ^ 4) * (p0 * p1 * p2 * p3) := Nat.mul_le_mul_right _ hrat
            _ = prefixSig 6 1 2 1 * (211 ^ 4 * (p0 * p1 * p2 * p3)) := by ring
            _ ≤ prefixSig 6 1 2 1 * (210 ^ 4 * ((p0 + 1) * (p1 + 1) * (p2 + 1) * (p3 + 1))) :=
                Nat.mul_le_mul_left _ hs
            _ = prefixSig 6 1 2 1 * ((p0 + 1) * (p1 + 1) * (p2 + 1) * (p3 + 1)) * 210 ^ 4 := by ring
        have h2 := Nat.mul_lt_mul_of_pos_right hdef4 (by decide : 0 < 210 ^ 4)
        omega
      · have hp4_223 : 223 ≤ p4 := prime_1mod3_ge_211 hp3 hp4 (by omega) (by omega) (by omega) h34
        have hP_lt : B * (p0 * p1 * p2 * p3) * p4 < 10 ^ 21 := by
          have : B * (p0 * p1 * p2 * p3) * p4 = n := by dsimp only [n]; ring
          omega
        have hP_le : p0 * p1 * p2 * p3 ≤ 1301241865 := by
          have h1 : B * (p0 * p1 * p2 * p3) * 223 ≤ B * (p0 * p1 * p2 * p3) * p4 :=
            Nat.mul_le_mul_left _ hp4_223
          rw [hBval] at h1 hP_lt
          omega
        exact close_amgm (d := 1000000) (M := 1301241865) (u1 := 21060) (u2 := 166)
          (by decide) hP_le (by decide +kernel) (by decide +kernel) (by dsimp only [B]; decide +kernel) hdef4
    · -- (3, 4, 1, 1): closed by checkE1
      have hBval : B = 5858054433 := by dsimp only [B]; decide +kernel
      have hSval : prefixSig 3 4 1 1 = 11440992000 := by decide +kernel
      rcases force_e1 (by omega) with ⟨rfl, rfl, rfl, rfl, rfl⟩
      have ⟨hm0, hm1, hm2, hm3, hm4⟩ := hmod_of_e1 (by decide +kernel) rfl rfl rfl rfl rfl
      have hdef4 := mk_def4 rfl rfl rfl rfl rfl
      have hsig_eq_n : ∑ x ∈ n.divisors, x = 2 * n + 6 :=
        calc ∑ x ∈ n.divisors, x = 2 * n + Delta := (Nat.add_sub_of_le hAb.le).symm
          _ = 2 * n + 6 := by rw [hD6]
      rw [hsig_n] at hsig_eq_n
      dsimp only [n] at hlt hsig_eq_n
      rw [hBval] at hlt hsig_eq_n hdef4
      rw [hSval] at hsig_eq_n hdef4
      exact close_3411 hp0 hp1 hp2 hp3 hp0_79 h01 h12 h23 h34 hm0 hm1 hm2 hm3 hm4 hlt hsig_eq_n hdef4
    · -- (3, 1, 2, 1): B = 127636047, S = 247503360, e_i <= 2 and at most one e_k = 2
      have hBval : B = 127636047 := by dsimp only [B]; decide +kernel
      have hSval : prefixSig 3 1 2 1 = 247503360 := by decide +kernel
      have hsig_eq_n : ∑ x ∈ n.divisors, x = 2 * n + 6 :=
        calc ∑ x ∈ n.divisors, x = 2 * n + Delta := (Nat.add_sub_of_le hAb.le).symm
          _ = 2 * n + 6 := by rw [hD6]
      dsimp only [n] at hlt hdef h9_ndvd_sig hsig_eq_n hsig_n
      rw [hBval] at hlt hdef hsig_B hsig_n4 hsig_n hcop_base hcop_p0 hcop_p1 hcop_p2 h9_ndvd_sig hsig_eq_n mk_def4
      rw [hSval] at hsig_B hsig_n4 hsig_n mk_def4
      exact close_3121 hp0 hp1 hp2 hp3 hp4 hp0_79 hp1_83 hp2_89 hp3_97 hp4_101 h01 h12 h23 h34
        he0 he1 he2 he3 he4 hlt hdef hsig_B hsig_n4 hsig_n hcop_base hcop_p0 hcop_p1 hcop_p2
        h9_ndvd_sig hsig_eq_n mk_def4

end Erdos470H3R1H2

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro xs ys ⟨hxs, hys, hlen⟩ _ n hlt hw hdef
  rcases xs with _ | ⟨⟨p3, a⟩, xs⟩; · simp at hxs
  rcases xs with _ | ⟨⟨p7, e7⟩, xs⟩; · simp at hxs
  rcases xs with _ | ⟨⟨p11, b⟩, xs⟩; · simp at hxs
  rcases xs with _ | ⟨⟨p29, c⟩, xs⟩; · simp at hxs
  rcases xs with _ | ⟨⟨p73, d⟩, xs⟩; · simp at hxs
  rcases xs with _ | ⟨_, _⟩; swap; · simp at hxs
  rcases ys with _ | ⟨⟨p0, e0⟩, ys⟩; · simp at hlen
  rcases ys with _ | ⟨⟨p1, e1⟩, ys⟩; · simp at hlen
  rcases ys with _ | ⟨⟨p2, e2⟩, ys⟩; · simp at hlen
  rcases ys with _ | ⟨⟨p3', e3⟩, ys⟩; · simp at hlen
  rcases ys with _ | ⟨⟨p4, e4⟩, ys⟩; · simp at hlen
  rcases ys with _ | ⟨_, _⟩; swap; · simp at hlen
  simp only [List.forall₂_cons, List.Forall₂.nil, and_true] at hxs
  rcases hxs with ⟨⟨_, rfl, ha, _⟩, ⟨_, rfl, _, he7⟩, ⟨_, rfl, hb, _⟩, ⟨_, rfl, hc, _⟩, ⟨_, rfl, hd, _⟩⟩
  have he7_eq : e7 = 1 := (he7 trivial).symm
  subst he7_eq
  simp only [List.foldr] at hys
  rcases hys with ⟨h75, _, hp0, _, he0, h01, _, hp1, _, he1, h12, _, hp2, _, he2,
    h23, _, hp3, _, he3, h34, _, hp4, _, he4, _⟩
  have hn : n = Erdos470H3R1H2.prefixB a b c d * p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3' ^ e3 * p4 ^ e4 := by
    dsimp only [n, Erdos470H3R1H2.prefixB]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    ring
  rw [hn] at hlt hw hdef
  exact Erdos470H3R1H2.core ha hb hc hd hp0 hp1 hp2 hp3 hp4 h75
    (by omega) (by omega) (by omega) (by omega) he0 he1 he2 he3 he4 hlt hw hdef
