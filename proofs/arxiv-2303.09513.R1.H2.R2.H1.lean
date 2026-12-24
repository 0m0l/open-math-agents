import OMAReductions.R_arxiv_2303_09513_R1_H2_R2

-- Step arxiv-2303.09513.R1.H2.R2.H1: hypothesis H1 of reduction arxiv-2303.09513.R1.H2.R2
-- Credit: @pankajarm

namespace OMA_2303_09513_H2_R2_H1

private abbrev Pt := Fin 3 → ℚ

private def sqNorm (v : Pt) : ℚ :=
  (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2

private def dot3 (u v : Pt) : ℚ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

private def distSq (u v : Pt) : ℚ :=
  (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 + (u 2 - v 2) ^ 2

private def mkPt (x y z : ℤ) : Pt :=
  ![(x : ℚ), (y : ℚ), (z : ℚ)]

/-! Part 1: Representation `k = a^2 + 3 * b^2` -/

private lemma sq_mod4 (x : ℤ) : x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := by
  set q := x / 2
  have h2 : x = 2 * q + x % 2 := by omega
  have hr : x % 2 = 0 ∨ x % 2 = 1 := by omega
  rcases hr with h0 | h1
  · left
    have hsq : x ^ 2 = 4 * q ^ 2 := by rw [h2, h0]; ring
    omega
  · right
    have hsq : x ^ 2 = 4 * (q ^ 2 + q) + 1 := by rw [h2, h1]; ring
    omega

private lemma exists_sq_add_three_eq_prime {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) :
    ∃ x y : ℤ, (p : ℤ) = x ^ 2 + 3 * y ^ 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have h3p : Nat.Prime 3 := by decide
  have hcard : Fintype.card (ZMod p)ˣ = p - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hp]
  have hdvd3 : 3 ∣ Fintype.card (ZMod p)ˣ := by rw [hcard]; omega
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card 3 hdvd3
  let t : ZMod p := (u : ZMod p)
  have ht3 : t ^ 3 = 1 := by
    have h1 : u ^ 3 = 1 := by rw [← hu]; exact pow_orderOf_eq_one u
    have h2 : ((u ^ 3 : (ZMod p)ˣ) : ZMod p) = 1 := by rw [h1]; rfl
    simpa [t] using h2
  have ht1 : t ≠ 1 := by
    intro h
    have hu1 : u = 1 := Units.ext h
    rw [hu1, orderOf_one] at hu
    omega
  have ht2 : t ^ 2 + t + 1 = 0 := by
    have hfac : (t - 1) * (t ^ 2 + t + 1) = 0 := by
      calc (t - 1) * (t ^ 2 + t + 1) = t ^ 3 - 1 := by ring
        _ = 1 - 1 := by rw [ht3]
        _ = 0 := sub_self 1
    rcases mul_eq_zero.mp hfac with h0 | h0
    · exact absurd (sub_eq_zero.mp h0) ht1
    · exact h0
  let r : ℤ := ((2 * t + 1).val : ℤ)
  have hr : ((r ^ 2 + 3 : ℤ) : ZMod p) = 0 := by
    have hcast : (r : ZMod p) = 2 * t + 1 := by
      simp only [r, Int.cast_natCast, ZMod.natCast_zmod_val]
    push_cast
    rw [hcast]
    calc (2 * t + 1) ^ 2 + 3 = 4 * (t ^ 2 + t + 1) := by ring
      _ = 4 * 0 := by rw [ht2]
      _ = 0 := mul_zero 4
  let M : ℕ := Nat.sqrt p
  have hMlt : p < (M + 1) ^ 2 := by
    have := Nat.lt_succ_sqrt p
    simpa [M, sq] using this
  have hMle : M ^ 2 ≤ p := by
    have := Nat.sqrt_le p
    simpa [M, sq] using this
  have hMstrict : M ^ 2 < p := by
    by_contra h
    have heq : M ^ 2 = p := le_antisymm hMle (not_lt.mp h)
    have hdvdM : M ∣ p := ⟨M, by rw [← heq, sq]⟩
    rcases hp.eq_one_or_self_of_dvd M hdvdM with h1 | h2
    · rw [h1, one_pow] at heq
      have := hp.two_le; omega
    · rw [h2] at heq
      have := hp.two_le
      nlinarith
  let f : Fin (M + 1) × Fin (M + 1) → ZMod p := fun q =>
    (q.1.val : ZMod p) + (r : ZMod p) * (q.2.val : ZMod p)
  have hcardlt : Fintype.card (ZMod p) < Fintype.card (Fin (M + 1) × Fin (M + 1)) := by
    simp only [ZMod.card, Fintype.card_prod, Fintype.card_fin]
    simpa [sq] using hMlt
  obtain ⟨⟨i₁, j₁⟩, ⟨i₂, j₂⟩, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcardlt
  let x : ℤ := (i₁.val : ℤ) - (i₂.val : ℤ)
  let y : ℤ := (j₁.val : ℤ) - (j₂.val : ℤ)
  have hxy_ne : x ≠ 0 ∨ y ≠ 0 := by
    by_contra h
    push Not at h
    rcases h with ⟨hx0, hy0⟩
    have hi : i₁ = i₂ := Fin.ext (by dsimp only [x] at hx0; omega)
    have hj : j₁ = j₂ := Fin.ext (by dsimp only [y] at hy0; omega)
    exact hne (Prod.ext hi hj)
  have hpos : 0 < x ^ 2 + 3 * y ^ 2 := by
    rcases hxy_ne with hx | hy
    · have : 0 < x ^ 2 := sq_pos_of_ne_zero hx
      nlinarith [sq_nonneg y]
    · have : 0 < y ^ 2 := sq_pos_of_ne_zero hy
      nlinarith [sq_nonneg x]
  have hx_bd : x ^ 2 ≤ (M : ℤ) ^ 2 := by
    have hi1 : i₁.val ≤ M := by omega
    have hi2 : i₂.val ≤ M := by omega
    have h1 : -(M : ℤ) ≤ x := by omega
    have h2 : x ≤ (M : ℤ) := by omega
    nlinarith
  have hy_bd : y ^ 2 ≤ (M : ℤ) ^ 2 := by
    have hj1 : j₁.val ≤ M := by omega
    have hj2 : j₂.val ≤ M := by omega
    have h1 : -(M : ℤ) ≤ y := by omega
    have h2 : y ≤ (M : ℤ) := by omega
    nlinarith
  have hlt4p : x ^ 2 + 3 * y ^ 2 < 4 * (p : ℤ) := by
    have hMp : (M : ℤ) ^ 2 < (p : ℤ) := by exact_mod_cast hMstrict
    linarith
  have hmod0 : ((x ^ 2 + 3 * y ^ 2 : ℤ) : ZMod p) = 0 := by
    have hlin : (x : ZMod p) = -(r : ZMod p) * (y : ZMod p) := by
      have h1 : ((i₁.val : ZMod p) - (i₂.val : ZMod p)) =
          -(r : ZMod p) * ((j₁.val : ZMod p) - (j₂.val : ZMod p)) := by
        have hfeq' : (i₁.val : ZMod p) + (r : ZMod p) * (j₁.val : ZMod p) =
            (i₂.val : ZMod p) + (r : ZMod p) * (j₂.val : ZMod p) := hfeq
        linear_combination hfeq'
      simpa [x, y] using h1
    have hr' : (r : ZMod p) ^ 2 + 3 = 0 := by simpa using hr
    push_cast
    rw [hlin]
    calc (-(r : ZMod p) * (y : ZMod p)) ^ 2 + 3 * (y : ZMod p) ^ 2
        = ((r : ZMod p) ^ 2 + 3) * (y : ZMod p) ^ 2 := by ring
      _ = 0 * (y : ZMod p) ^ 2 := by rw [hr']
      _ = 0 := zero_mul _
  have hdvd : (p : ℤ) ∣ x ^ 2 + 3 * y ^ 2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hmod0
  rcases hdvd with ⟨c, hc⟩
  have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
  have hc_ge1 : 1 ≤ c := by nlinarith
  have hc_le3 : c ≤ 3 := by nlinarith
  have hc_cases : c = 1 ∨ c = 2 ∨ c = 3 := by omega
  rcases hc_cases with rfl | rfl | rfl
  · exact ⟨x, y, by linarith⟩
  · exfalso
    have hp_odd : p % 2 = 1 := by
      have h2 : p ≠ 2 := by omega
      rcases hp.eq_two_or_odd with rfl | hodd
      · exact absurd rfl h2
      · exact hodd
    have hx4 := sq_mod4 x
    have hy4 := sq_mod4 y
    omega
  · have h3x : 3 ∣ x := by
      set qx := x / 3
      have hq : x = 3 * qx + x % 3 := by omega
      have hcases : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
      rcases hcases with hr0 | hr1 | hr2
      · exact ⟨qx, by omega⟩
      · exfalso
        have hsq : x ^ 2 = 3 * (3 * qx ^ 2 + 2 * qx) + 1 := by rw [hq, hr1]; ring
        omega
      · exfalso
        have hsq : x ^ 2 = 3 * (3 * qx ^ 2 + 4 * qx + 1) + 1 := by rw [hq, hr2]; ring
        omega
    rcases h3x with ⟨x', hx'⟩
    rw [hx'] at hc
    refine ⟨y, x', ?_⟩
    linarith

private lemma exists_sq_add_three_eq_nat :
    ∀ k : ℕ, 1 ≤ k → Odd k → (∀ p : ℕ, p.Prime → p ∣ k → p % 3 ≠ 2) →
      ∃ a b : ℤ, (k : ℤ) = a ^ 2 + 3 * b ^ 2 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk1 hodd hno2
    by_cases hk_eq1 : k = 1
    · subst hk_eq1
      exact ⟨1, 0, by norm_num⟩
    · have hp : k.minFac.Prime := Nat.minFac_prime hk_eq1
      have hpdvd : k.minFac ∣ k := Nat.minFac_dvd k
      rcases hpdvd with ⟨k', hk'⟩
      have hp_pos : 0 < k.minFac := hp.pos
      have hk'1 : 1 ≤ k' := by
        by_contra h0
        have : k' = 0 := by omega
        rw [this, mul_zero] at hk'
        omega
      have hk'_lt : k' < k := by
        have h2 : 2 ≤ k.minFac := hp.two_le
        nlinarith
      have hk'_odd : Odd k' := by
        rcases hodd with ⟨m, hm⟩
        rcases Nat.even_or_odd k' with ⟨t, ht⟩ | ho
        · exfalso
          rw [ht] at hk'
          have : k = 2 * (k.minFac * t) := by linarith
          omega
        · exact ho
      have hk'_no2 : ∀ q : ℕ, q.Prime → q ∣ k' → q % 3 ≠ 2 := by
        intro q hq hqk'
        exact hno2 q hq (dvd_trans hqk' ⟨k.minFac, by linarith⟩)
      obtain ⟨c, d, hcd⟩ := ih k' hk'_lt hk'1 hk'_odd hk'_no2
      have hp_repr : ∃ x y : ℤ, (k.minFac : ℤ) = x ^ 2 + 3 * y ^ 2 := by
        have hne2 : k.minFac % 3 ≠ 2 := hno2 k.minFac hp ⟨k', hk'⟩
        by_cases h0 : k.minFac % 3 = 0
        · have hd3 : 3 ∣ k.minFac := Nat.dvd_of_mod_eq_zero h0
          rcases hp.eq_one_or_self_of_dvd 3 hd3 with h1 | h3
          · omega
          · rw [← h3]
            exact ⟨0, 1, by norm_num⟩
        · exact exists_sq_add_three_eq_prime hp (by omega)
      obtain ⟨x, y, hxy⟩ := hp_repr
      refine ⟨x * c - 3 * y * d, x * d + y * c, ?_⟩
      have hcast : (k : ℤ) = (k.minFac : ℤ) * (k' : ℤ) := by exact_mod_cast hk'
      rw [hcast, hxy, hcd]
      ring

/-! Part 2: Forced-Color Relation and Householder Reflections -/

private def Proper3 (n : ℕ) (c : Pt → Fin 3) : Prop :=
  ∀ p q : Pt, distSq p q = (n : ℚ) → c p ≠ c q

private def SameColor (n : ℕ) (x y : Pt) : Prop :=
  ∀ c : Pt → Fin 3, Proper3 n c → c x = c y

private lemma sameColor_refl (n : ℕ) (x : Pt) : SameColor n x x :=
  fun _ _ => rfl

private lemma sameColor_symm {n : ℕ} {x y : Pt} (h : SameColor n x y) : SameColor n y x :=
  fun c hc => (h c hc).symm

private lemma sameColor_trans {n : ℕ} {x y z : Pt}
    (h1 : SameColor n x y) (h2 : SameColor n y z) : SameColor n x z :=
  fun c hc => (h1 c hc).trans (h2 c hc)

private lemma sameColor_map {n : ℕ} {x y : Pt} (f : Pt → Pt)
    (hiso : ∀ p q : Pt, distSq (f p) (f q) = distSq p q)
    (h : SameColor n x y) : SameColor n (f x) (f y) :=
  fun c hc => h (fun p => c (f p)) (fun p q hd => hc (f p) (f q) (by rw [hiso, hd]))

private lemma sameColor_translate {n : ℕ} {x y : Pt} (t : Pt) (h : SameColor n x y) :
    SameColor n (x + t) (y + t) := by
  apply sameColor_map (fun p => p + t) _ h
  intro p q
  simp only [distSq, Pi.add_apply]
  ring

private lemma fin3_diamond (a b c d : Fin 3)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hdb : d ≠ b) (hdc : d ≠ c) : a = d := by
  apply Fin.ext
  have := a.isLt
  have := b.isLt
  have := c.isLt
  have := d.isLt
  simp only [ne_eq, Fin.ext_iff] at hab hac hbc hdb hdc
  omega

private lemma sameColor_diamond {n : ℕ} {A B : Pt}
    (hA : sqNorm A = (n : ℚ)) (hB : sqNorm B = (n : ℚ)) (hAB : distSq A B = (n : ℚ)) :
    SameColor n 0 (A + B) := by
  intro c hc
  have h0A : distSq 0 A = (n : ℚ) := by
    have : distSq 0 A = sqNorm A := by simp only [distSq, sqNorm, Pi.zero_apply]; ring
    rw [this, hA]
  have h0B : distSq 0 B = (n : ℚ) := by
    have : distSq 0 B = sqNorm B := by simp only [distSq, sqNorm, Pi.zero_apply]; ring
    rw [this, hB]
  have hA_AB : distSq (A + B) A = (n : ℚ) := by
    have : distSq (A + B) A = sqNorm B := by simp only [distSq, sqNorm, Pi.add_apply]; ring
    rw [this, hB]
  have hB_AB : distSq (A + B) B = (n : ℚ) := by
    have : distSq (A + B) B = sqNorm A := by simp only [distSq, sqNorm, Pi.add_apply]; ring
    rw [this, hA]
  exact fin3_diamond (c 0) (c A) (c B) (c (A + B))
    (hc 0 A h0A) (hc 0 B h0B) (hc A B hAB) (hc (A + B) A hA_AB) (hc (A + B) B hB_AB)

private lemma sqNorm_ne_zero_of_ne_zero {u : Pt} (hu : u ≠ 0) : sqNorm u ≠ 0 := by
  intro h0
  apply hu
  ext i
  have h0' : (u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 = 0 := h0
  have hu0 : u 0 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
  have hu1 : u 1 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
  have hu2 : u 2 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
  fin_cases i
  · exact hu0
  · exact hu1
  · exact hu2

private lemma sqNorm_sub_smul (x u : Pt) (t : ℚ) :
    sqNorm (x - t • u) = sqNorm x - 2 * t * dot3 x u + t ^ 2 * sqNorm u := by
  simp only [sqNorm, dot3, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma exists_isometry_of_eq_sqNorm (v0 v : Pt) (hv : sqNorm v = sqNorm v0) :
    ∃ f : Pt → Pt, f 0 = 0 ∧ f v0 = v ∧ ∀ p q : Pt, distSq (f p) (f q) = distSq p q := by
  by_cases heq : v = v0
  · subst heq
    exact ⟨id, rfl, rfl, fun _ _ => rfl⟩
  · let u : Pt := v0 - v
    have hu_ne : u ≠ 0 := sub_ne_zero.mpr (Ne.symm heq)
    have hnu : sqNorm u ≠ 0 := sqNorm_ne_zero_of_ne_zero hu_ne
    let f : Pt → Pt := fun x => x - (2 * dot3 x u / sqNorm u) • u
    refine ⟨f, ?_, ?_, ?_⟩
    · ext i
      simp only [f, dot3, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, zero_mul,
        add_zero, mul_zero, zero_div, sub_zero]
    · ext i
      have h2dot : 2 * dot3 v0 u = sqNorm u := by
        have h1 : sqNorm v = sqNorm v0 := hv
        simp only [dot3, sqNorm, u, Pi.sub_apply] at h1 ⊢
        linarith
      simp only [f, h2dot, div_self hnu, one_smul, u, Pi.sub_apply]
      ring
    · intro p q
      have hsub : f p - f q = (p - q) - (2 * dot3 (p - q) u / sqNorm u) • u := by
        ext i
        simp only [f, dot3, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      have hdist : distSq (f p) (f q) = sqNorm (f p - f q) := rfl
      have hdist0 : distSq p q = sqNorm (p - q) := rfl
      rw [hdist, hdist0, hsub, sqNorm_sub_smul]
      set d := dot3 (p - q) u
      set s := sqNorm u
      field_simp [hnu]
      ring

private def colorGroup (n : ℕ) : AddSubgroup Pt where
  carrier := {v : Pt | SameColor n 0 v}
  zero_mem' := sameColor_refl n 0
  add_mem' := by
    intro u v hu hv
    exact sameColor_trans hu (by simpa [add_comm] using sameColor_translate u hv)
  neg_mem' := by
    intro u hu
    have h1 := sameColor_translate (-u) hu
    simp only [zero_add, add_neg_cancel] at h1
    exact sameColor_symm h1

private lemma mem_colorGroup_of_sqNorm {k : ℕ} {a b : ℤ} (hk : (k : ℤ) = a ^ 2 + 3 * b ^ 2)
    (v : Pt) (hv : sqNorm v = (6 * k : ℚ)) : v ∈ colorGroup (2 * k) := by
  let P1 : Pt := mkPt (a + b) (-a + b) (-2 * b)
  let P2 : Pt := mkPt (a - b) (2 * b) (-a - b)
  have hk_q : (k : ℚ) = (a : ℚ) ^ 2 + 3 * (b : ℚ) ^ 2 := by exact_mod_cast hk
  have hP1 : sqNorm P1 = ((2 * k : ℕ) : ℚ) := by
    simp only [sqNorm, P1, mkPt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    push_cast; rw [hk_q]; ring
  have hP2 : sqNorm P2 = ((2 * k : ℕ) : ℚ) := by
    simp only [sqNorm, P2, mkPt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    push_cast; rw [hk_q]; ring
  have hP12 : distSq P1 P2 = ((2 * k : ℕ) : ℚ) := by
    simp only [distSq, P1, P2, mkPt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    push_cast; rw [hk_q]; ring
  have hv0_norm : sqNorm (P1 + P2) = (6 * k : ℚ) := by
    simp only [sqNorm, P1, P2, mkPt, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    push_cast; rw [hk_q]; ring
  have hdiam : SameColor (2 * k) 0 (P1 + P2) := sameColor_diamond hP1 hP2 hP12
  obtain ⟨f, hf0, hfv, hiso⟩ := exists_isometry_of_eq_sqNorm (P1 + P2) v (hv.trans hv0_norm.symm)
  have hmapped := sameColor_map f hiso hdiam
  rw [hf0, hfv] at hmapped
  exact hmapped

private lemma mkPt_add (x1 y1 z1 x2 y2 z2 : ℤ) :
    mkPt x1 y1 z1 + mkPt x2 y2 z2 = mkPt (x1 + x2) (y1 + y2) (z1 + z2) := by
  ext i
  fin_cases i <;> simp [mkPt]

private lemma mkPt_zsmul (m x y z : ℤ) :
    m • mkPt x y z = mkPt (m * x) (m * y) (m * z) := by
  ext i
  fin_cases i <;> simp [mkPt, zsmul_eq_mul]

private lemma mkPt_sqNorm (x y z : ℤ) :
    sqNorm (mkPt x y z) = ((x ^ 2 + y ^ 2 + z ^ 2 : ℤ) : ℚ) := by
  simp only [sqNorm, mkPt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  push_cast; ring

private lemma colorGroup_neg1 {n : ℕ} {x y z : ℤ} (h : mkPt x y z ∈ colorGroup n) :
    mkPt x (-y) z ∈ colorGroup n := by
  let f : Pt → Pt := fun p => ![p 0, -p 1, p 2]
  have hiso : ∀ p q : Pt, distSq (f p) (f q) = distSq p q := by
    intro p q; simp only [distSq, f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have hm := sameColor_map f hiso h
  have hf0 : f 0 = 0 := by ext i; fin_cases i <;> simp [f]
  have hfp : f (mkPt x y z) = mkPt x (-y) z := by ext i; fin_cases i <;> simp [f, mkPt]
  rw [hf0, hfp] at hm
  exact hm

private lemma colorGroup_swap12 {n : ℕ} {x y z : ℤ} (h : mkPt x y z ∈ colorGroup n) :
    mkPt x z y ∈ colorGroup n := by
  let f : Pt → Pt := fun p => ![p 0, p 2, p 1]
  have hiso : ∀ p q : Pt, distSq (f p) (f q) = distSq p q := by
    intro p q; simp only [distSq, f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have hm := sameColor_map f hiso h
  have hf0 : f 0 = 0 := by ext i; fin_cases i <;> simp [f]
  have hfp : f (mkPt x y z) = mkPt x z y := by ext i; fin_cases i <;> simp [f, mkPt]
  rw [hf0, hfp] at hm
  exact hm

private lemma mkPt_pair_mem_of_sq {k : ℕ} {a b : ℤ} (hk : (k : ℤ) = a ^ 2 + 3 * b ^ 2)
    {x y z : ℤ} (hxyz : x ^ 2 + y ^ 2 + z ^ 2 = 6 * (k : ℤ)) :
    mkPt (x + y) (x + y) 0 ∈ colorGroup (2 * k) ∧
    mkPt (2 * x) (2 * x) 0 ∈ colorGroup (2 * k) ∧
    mkPt (2 * y) (2 * y) 0 ∈ colorGroup (2 * k) ∧
    mkPt (2 * z) (2 * z) 0 ∈ colorGroup (2 * k) ∧
    mkPt (y + z) (y + z) 0 ∈ colorGroup (2 * k) ∧
    mkPt (y - z) (y - z) 0 ∈ colorGroup (2 * k) := by
  have hmem : ∀ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = 6 * (k : ℤ) →
      mkPt u v w ∈ colorGroup (2 * k) := by
    intro u v w huvw
    apply mem_colorGroup_of_sqNorm hk
    rw [mkPt_sqNorm, huvw]
    push_cast; ring
  have h1 : mkPt (x + y) (x + y) 0 ∈ colorGroup (2 * k) := by
    have := (colorGroup (2 * k)).add_mem
      (hmem x y z hxyz) (hmem y x (-z) (by linarith))
    rwa [mkPt_add, add_comm y x, add_neg_cancel] at this
  have h2x0 : mkPt (2 * x) 0 0 ∈ colorGroup (2 * k) := by
    have := (colorGroup (2 * k)).add_mem
      (hmem x y z hxyz) (hmem x (-y) (-z) (by linarith))
    rw [mkPt_add] at this
    simpa [two_mul] using this
  have h02x : mkPt 0 (2 * x) 0 ∈ colorGroup (2 * k) := by
    have := (colorGroup (2 * k)).add_mem
      (hmem y x z (by linarith)) (hmem (-y) x (-z) (by linarith))
    rw [mkPt_add] at this
    simpa [two_mul] using this
  have h2x : mkPt (2 * x) (2 * x) 0 ∈ colorGroup (2 * k) := by
    have := (colorGroup (2 * k)).add_mem h2x0 h02x
    rw [mkPt_add] at this
    simpa using this
  have h2y0 : mkPt (2 * y) 0 0 ∈ colorGroup (2 * k) := by
    have := (colorGroup (2 * k)).add_mem
      (hmem y x z (by linarith)) (hmem y (-x) (-z) (by linarith))
    rw [mkPt_add] at this
    simpa [two_mul] using this
  have h02y : mkPt 0 (2 * y) 0 ∈ colorGroup (2 * k) := by
    have := (colorGroup (2 * k)).add_mem
      (hmem x y z hxyz) (hmem (-x) y (-z) (by linarith))
    rw [mkPt_add] at this
    simpa [two_mul] using this
  have h2y : mkPt (2 * y) (2 * y) 0 ∈ colorGroup (2 * k) := by
    have := (colorGroup (2 * k)).add_mem h2y0 h02y
    rw [mkPt_add] at this
    simpa using this
  have h2z0 : mkPt (2 * z) 0 0 ∈ colorGroup (2 * k) := by
    have := (colorGroup (2 * k)).add_mem
      (hmem z x y (by linarith)) (hmem z (-x) (-y) (by linarith))
    rw [mkPt_add] at this
    simpa [two_mul] using this
  have h02z : mkPt 0 (2 * z) 0 ∈ colorGroup (2 * k) := by
    have := (colorGroup (2 * k)).add_mem
      (hmem x z y (by linarith)) (hmem (-x) z (-y) (by linarith))
    rw [mkPt_add] at this
    simpa [two_mul] using this
  have h2z : mkPt (2 * z) (2 * z) 0 ∈ colorGroup (2 * k) := by
    have := (colorGroup (2 * k)).add_mem h2z0 h02z
    rw [mkPt_add] at this
    simpa using this
  have hyz1 : mkPt (y + z) (y + z) 0 ∈ colorGroup (2 * k) := by
    have := (colorGroup (2 * k)).add_mem
      (hmem y z x (by linarith)) (hmem z y (-x) (by linarith))
    rwa [mkPt_add, add_comm z y, add_neg_cancel] at this
  have hyz2 : mkPt (y - z) (y - z) 0 ∈ colorGroup (2 * k) := by
    have := (colorGroup (2 * k)).add_mem
      (hmem y (-z) x (by linarith)) (hmem (-z) y (-x) (by linarith))
    rw [mkPt_add] at this
    simpa [sub_eq_add_neg, add_comm] using this
  exact ⟨h1, h2x, h2y, h2z, hyz1, hyz2⟩

/-! Part 3: Main Proof -/

theorem main_H1 : OMA.R_arxiv_2303_09513_R1_H2_R2.H1 := by
  intro k hk3 hsq hk4 hno
  have hno2 : ∀ p : ℕ, p.Prime → p ∣ k → p % 3 ≠ 2 := fun p hp hd h2 => hno ⟨p, hp, h2, hd⟩
  have hk_odd : Odd k := ⟨k / 2, by omega⟩
  obtain ⟨a, b, hk⟩ := exists_sq_add_three_eq_nat k (by omega) hk_odd hno2
  have hcop : Int.gcd a b = 1 := by
    set d := Int.gcd a b
    have hda : (d : ℤ) ∣ a := Int.gcd_dvd_left a b
    have hdb : (d : ℤ) ∣ b := Int.gcd_dvd_right a b
    rcases hda with ⟨a', ha'⟩
    rcases hdb with ⟨b', hb'⟩
    have hd2 : d * d ∣ 2 * k := by
      have hz : ((d : ℤ) * (d : ℤ)) ∣ (k : ℤ) := by
        refine ⟨a' ^ 2 + 3 * b' ^ 2, ?_⟩
        rw [hk, ha', hb']; ring
      have hn : d * d ∣ k := by exact_mod_cast hz
      exact dvd_mul_of_dvd_right hn 2
    have hunit : IsUnit d := hsq d hd2
    exact Nat.isUnit_iff.mp hunit
  have ha_even : ∃ a' : ℤ, a = 2 * a' := by
    have h1 := sq_mod4 a
    have h2 := sq_mod4 b
    have ha2_0 : (a ^ 2) % 4 = 0 := by omega
    have ha_mod2 : a % 2 = 0 := by
      set qa := a / 2
      have hq : a = 2 * qa + a % 2 := by omega
      have : a % 2 = 0 ∨ a % 2 = 1 := by omega
      rcases this with h | h
      · exact h
      · exfalso
        have hsq : a ^ 2 = 4 * (qa ^ 2 + qa) + 1 := by rw [hq, h]; ring
        omega
    exact ⟨a / 2, by omega⟩
  rcases ha_even with ⟨a', ha'⟩
  -- Define the integer subgroup I = {n : ℤ | mkPt n n 0 ∈ colorGroup (2 * k)}
  let I : AddSubgroup ℤ := {
    carrier := {n : ℤ | mkPt n n 0 ∈ colorGroup (2 * k)}
    zero_mem' := by
      change mkPt 0 0 0 ∈ colorGroup (2 * k)
      have : mkPt 0 0 0 = 0 := by ext i; fin_cases i <;> simp [mkPt]
      rw [this]; exact (colorGroup (2 * k)).zero_mem
    add_mem' := by
      intro x y hx hy
      have := (colorGroup (2 * k)).add_mem hx hy
      rwa [mkPt_add, add_zero] at this
    neg_mem' := by
      intro x hx
      have := (colorGroup (2 * k)).neg_mem hx
      have heq : -mkPt x x 0 = mkPt (-x) (-x) 0 := by ext i; fin_cases i <;> simp [mkPt]
      rwa [heq] at this
  }
  have hv0_sq : (2 * a) ^ 2 + (-a + 3 * b) ^ 2 + (-a - 3 * b) ^ 2 = 6 * (k : ℤ) := by
    rw [hk]; ring
  obtain ⟨h_ap3b, _, _, _, h_neg2a, h_6b⟩ := mkPt_pair_mem_of_sq hk hv0_sq
  have hI_ap3b : a + 3 * b ∈ I := by
    have heq : 2 * a + (-a + 3 * b) = a + 3 * b := by ring
    rwa [heq] at h_ap3b
  have hI_2a : 2 * a ∈ I := by
    have heq : (-a + 3 * b) + (-a - 3 * b) = -(2 * a) := by ring
    rw [heq] at h_neg2a
    exact I.neg_mem_iff.mp h_neg2a
  have hI_6b : 6 * b ∈ I := by
    have heq : (-a + 3 * b) - (-a - 3 * b) = 6 * b := by ring
    rwa [heq] at h_6b
  set uB : ℤ := Int.gcdA a b
  set vB : ℤ := Int.gcdB a b
  have hbez : (1 : ℤ) = a * uB + b * vB := by
    have h := Int.gcd_eq_gcd_ab a b
    rw [hcop] at h
    simpa [uB, vB] using h
  have hI_6 : (6 : ℤ) ∈ I := by
    have h6a : 6 * a ∈ I := by
      have heq : (3 : ℤ) • (2 * a) = 6 * a := by simp only [zsmul_eq_mul]; ring
      rw [← heq]
      exact I.zsmul_mem hI_2a 3
    have hlin : (6 : ℤ) = uB • (6 * a) + vB • (6 * b) := by
      simp only [zsmul_eq_mul]
      linear_combination 6 * hbez
    rw [hlin]
    exact I.add_mem (I.zsmul_mem h6a _) (I.zsmul_mem hI_6b _)
  have hI_3 : (3 : ℤ) ∈ I := by
    have h3a : 3 * a ∈ I := by
      have : 3 * a = a' • (6 : ℤ) := by rw [ha']; simp only [zsmul_eq_mul, Int.cast_id]; ring
      rw [this]; exact I.zsmul_mem hI_6 a'
    have h3b : 3 * b ∈ I := by
      have : 3 * b = (3 : ℤ) • (a + 3 * b) - 3 * a - 6 * b := by
        simp only [zsmul_eq_mul, Int.cast_id]; ring
      rw [this]; exact I.sub_mem (I.sub_mem (I.zsmul_mem hI_ap3b 3) h3a) hI_6b
    have hlin : (3 : ℤ) = uB • (3 * a) + vB • (3 * b) := by
      simp only [zsmul_eq_mul, Int.cast_id]
      linear_combination 3 * hbez
    rw [hlin]
    exact I.add_mem (I.zsmul_mem h3a _) (I.zsmul_mem h3b _)
  have one_mem_of_not_dvd3 : ∀ m : ℤ, m ∈ I → m % 3 ≠ 0 → (1 : ℤ) ∈ I := by
    intro m hm hm3
    have hcases : m % 3 = 1 ∨ m % 3 = 2 := by omega
    rcases hcases with h1 | h2
    · have : (1 : ℤ) = m - (m / 3) • (3 : ℤ) := by simp only [zsmul_eq_mul, Int.cast_id]; omega
      rw [this]; exact I.sub_mem hm (I.zsmul_mem hI_3 _)
    · have : (1 : ℤ) = (m / 3 + 1) • (3 : ℤ) - m := by simp only [zsmul_eq_mul, Int.cast_id]; omega
      rw [this]; exact I.sub_mem (I.zsmul_mem hI_3 _) hm
  have hI_1 : (1 : ℤ) ∈ I := by
    by_cases ha3 : a % 3 = 0
    · let c : ℤ := a / 3
      have hac : a = 3 * c := by omega
      have hv1_sq : (2 * c + 4 * b) ^ 2 + (c - b) ^ 2 + (-7 * c + b) ^ 2 = 6 * (k : ℤ) := by
        rw [hk, hac]; ring
      have hv2_sq : (2 * c - 4 * b) ^ 2 + (-7 * c - b) ^ 2 + (c + b) ^ 2 = 6 * (k : ℤ) := by
        rw [hk, hac]; ring
      have hI_m1 : 2 * (c - b) ∈ I := (mkPt_pair_mem_of_sq hk hv1_sq).2.2.1
      have hI_m2 : 2 * (c + b) ∈ I := (mkPt_pair_mem_of_sq hk hv2_sq).2.2.2.1
      have hb3 : b % 3 ≠ 0 := by
        intro hb0
        have h3a : 3 ∣ a := ⟨c, hac⟩
        have h3b : 3 ∣ b := ⟨b / 3, by omega⟩
        rcases h3a with ⟨qa, hqa⟩
        rcases h3b with ⟨qb, hqb⟩
        have h1eq : (1 : ℤ) = 3 * (qa * uB + qb * vB) := by
          rw [hqa, hqb] at hbez; linarith
        omega
      by_cases hm1 : (2 * (c - b)) % 3 ≠ 0
      · exact one_mem_of_not_dvd3 (2 * (c - b)) hI_m1 hm1
      · push Not at hm1
        have hm2 : (2 * (c + b)) % 3 ≠ 0 := by omega
        exact one_mem_of_not_dvd3 (2 * (c + b)) hI_m2 hm2
    · exact one_mem_of_not_dvd3 (2 * a) hI_2a (by omega)
  have h110 : mkPt 1 1 0 ∈ colorGroup (2 * k) := hI_1
  have h1m10 : mkPt 1 (-1) 0 ∈ colorGroup (2 * k) := colorGroup_neg1 h110
  have h101 : mkPt 1 0 1 ∈ colorGroup (2 * k) := colorGroup_swap12 h110
  let P1 : Pt := mkPt (a + b) (-a + b) (-2 * b)
  have hP1_eq : P1 = (2 * b) • mkPt 1 1 0 + (a + b) • mkPt 1 (-1) 0 + (-2 * b) • mkPt 1 0 1 := by
    simp only [mkPt_zsmul, mkPt_add]
    ext i
    fin_cases i <;> simp [P1, mkPt] <;> ring
  have hP1_mem : P1 ∈ colorGroup (2 * k) := by
    rw [hP1_eq]
    exact (colorGroup (2 * k)).add_mem
      ((colorGroup (2 * k)).add_mem ((colorGroup (2 * k)).zsmul_mem h110 _)
        ((colorGroup (2 * k)).zsmul_mem h1m10 _))
      ((colorGroup (2 * k)).zsmul_mem h101 _)
  -- Contradict 3-chromaticity using SameColor (2 * k) 0 P1
  intro hχ
  have hle : (OMA.S_arxiv_2303_09513.distGraph (Real.sqrt ((2 * k : ℕ) : ℝ))).chromaticNumber ≤ (3 : ℕ) := by
    exact_mod_cast hχ.le
  obtain ⟨c⟩ := SimpleGraph.chromaticNumber_le_iff_colorable.mp hle
  have hvalid : Proper3 (2 * k) (fun p => c p) := by
    intro p q hd
    apply c.valid
    have hpos : (0 : ℚ) < ((2 * k : ℕ) : ℚ) := by
      exact_mod_cast (show 0 < 2 * k by omega)
    have hne : p ≠ q := by
      intro heq
      subst heq
      have h0 : distSq p p = 0 := by simp only [distSq]; ring
      rw [h0] at hd
      linarith
    unfold OMA.S_arxiv_2303_09513.distGraph
    rw [SimpleGraph.fromRel_adj, Real.sq_sqrt (Nat.cast_nonneg (2 * k))]
    refine ⟨hne, Or.inl ?_⟩
    simp only [Fin.sum_univ_three]
    have hd_real : (((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 + (p 2 - q 2) ^ 2 : ℚ) : ℝ) =
        (((2 * k : ℕ) : ℚ) : ℝ) := congrArg (fun r : ℚ => (r : ℝ)) hd
    push_cast at hd_real ⊢
    exact hd_real
  have heq_col : c 0 = c P1 := hP1_mem (fun p => c p) hvalid
  have hdist0P1 : distSq 0 P1 = ((2 * k : ℕ) : ℚ) := by
    have hk_q : (k : ℚ) = (a : ℚ) ^ 2 + 3 * (b : ℚ) ^ 2 := by exact_mod_cast hk
    simp only [distSq, P1, mkPt, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    push_cast; rw [hk_q]; ring
  exact hvalid 0 P1 hdist0P1 heq_col

end OMA_2303_09513_H2_R2_H1

theorem OMA.solution : OMA.R_arxiv_2303_09513_R1_H2_R2.H1 :=
  OMA_2303_09513_H2_R2_H1.main_H1
