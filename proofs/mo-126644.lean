import OMAStatements.S_mo_126644

open OMA.S_mo_126644

namespace OMA.P_mo_126644

private noncomputable abbrev L2 (m : ℕ) := lp (fun _ : FreeGroup (Fin m) => ℂ) 2

private def gen (m : ℕ) (x : Fin m × Bool) : FreeGroup (Fin m) :=
  FreeGroup.mk [x]

private def flipGen {m : ℕ} (x : Fin m × Bool) : Fin m × Bool :=
  (x.1, !x.2)

private lemma gen_true (m : ℕ) (l : Fin m) : gen m (l, true) = FreeGroup.of l := rfl

private lemma gen_false (m : ℕ) (l : Fin m) : gen m (l, false) = (FreeGroup.of l)⁻¹ := by
  simp [gen, FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]

private lemma gen_flip (m : ℕ) (x : Fin m × Bool) : gen m (flipGen x) = (gen m x)⁻¹ := by
  cases x with
  | mk l b =>
    cases b <;> simp [gen, flipGen, FreeGroup.inv_mk, FreeGroup.invRev]

private lemma flipGen_involutive {m : ℕ} (x : Fin m × Bool) : flipGen (flipGen x) = x := by
  cases x with
  | mk l b => simp [flipGen]

private def wordLen {m : ℕ} (g : FreeGroup (Fin m)) : ℕ :=
  (FreeGroup.toWord g).length

private lemma toWord_gen_mul {m : ℕ} (x : Fin m × Bool) (g : FreeGroup (Fin m)) :
    (gen m x * g).toWord =
      match g.toWord with
      | [] => [x]
      | hd :: tl => if x.1 = hd.1 ∧ x.2 = !hd.2 then tl else x :: hd :: tl := by
  rw [FreeGroup.toWord_mul, gen, FreeGroup.toWord_mk, FreeGroup.reduce_singleton,
    List.singleton_append, FreeGroup.reduce.cons, FreeGroup.reduce_toWord]
  cases h : g.toWord <;> rfl

private lemma wordLen_gen_mul_lt_iff {m : ℕ} (x : Fin m × Bool) (g : FreeGroup (Fin m)) :
    wordLen g < wordLen (gen m x * g) ↔
      match g.toWord with
      | [] => True
      | hd :: _ => x ≠ flipGen hd := by
  unfold wordLen
  rw [toWord_gen_mul]
  cases h : g.toWord with
  | nil => simp
  | cons hd tl =>
    dsimp only
    split_ifs with hc
    · have hxeq : x = flipGen hd := by
        cases x; cases hd; simp [flipGen] at hc ⊢; exact hc
      simp [hxeq]
    · have hxne : x ≠ flipGen hd := by
        intro hxeq
        apply hc
        rw [hxeq]
        simp [flipGen]
      simp [hxne]

private lemma wordLen_gen_mul_ne {m : ℕ} (x : Fin m × Bool) (g : FreeGroup (Fin m)) :
    wordLen (gen m x * g) ≠ wordLen g := by
  unfold wordLen
  rw [toWord_gen_mul]
  cases h : g.toWord with
  | nil => simp
  | cons hd tl =>
    dsimp only
    split_ifs <;> simp <;> omega

private lemma wordLen_lt_iff_not_lt_inv {m : ℕ} (x : Fin m × Bool) (g : FreeGroup (Fin m)) :
    wordLen g < wordLen (gen m x * g) ↔
      ¬ (wordLen (gen m x * g) < wordLen (gen m (flipGen x) * (gen m x * g))) := by
  have hback : gen m (flipGen x) * (gen m x * g) = g := by
    rw [gen_flip, inv_mul_cancel_left]
  rw [hback]
  have hne := wordLen_gen_mul_ne x g
  omega

private noncomputable def edgeWeight (m : ℕ) (g : FreeGroup (Fin m)) (x : Fin m × Bool) : ℝ :=
  let c := Real.sqrt (2 * (m : ℝ) - 1)
  if wordLen g < wordLen (gen m x * g) then (2 * c)⁻¹ else c / 2

private lemma edgeWeight_nonneg {m : ℕ} (hm : 1 ≤ m) (g : FreeGroup (Fin m)) (x : Fin m × Bool) :
    0 ≤ edgeWeight m g x := by
  unfold edgeWeight
  have hc : 0 ≤ Real.sqrt (2 * (m : ℝ) - 1) := Real.sqrt_nonneg _
  split_ifs <;> positivity

private lemma edgeWeight_le {m : ℕ} (g : FreeGroup (Fin m)) (x : Fin m × Bool) :
    edgeWeight m g x ≤ max (2 * Real.sqrt (2 * (m : ℝ) - 1))⁻¹ (Real.sqrt (2 * (m : ℝ) - 1) / 2) := by
  unfold edgeWeight
  split_ifs
  · exact le_max_left _ _
  · exact le_max_right _ _

private lemma amgm_edge {m : ℕ} (hm : 1 ≤ m) (g : FreeGroup (Fin m)) (x : Fin m × Bool)
    (a b : ℝ) :
    a * b ≤ edgeWeight m g x * a ^ 2 +
      edgeWeight m (gen m x * g) (flipGen x) * b ^ 2 := by
  set c := Real.sqrt (2 * (m : ℝ) - 1)
  have h2m : (0 : ℝ) < 2 * (m : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hc : 0 < c := Real.sqrt_pos.mpr h2m
  unfold edgeWeight
  dsimp only
  by_cases hlt : wordLen g < wordLen (gen m x * g)
  · have hnot : ¬ (wordLen (gen m x * g) < wordLen (gen m (flipGen x) * (gen m x * g))) :=
      (wordLen_lt_iff_not_lt_inv x g).mp hlt
    rw [if_pos hlt, if_neg hnot]
    have hsq : 0 ≤ (a - c * b) ^ 2 := sq_nonneg _
    have h2c : 0 < 2 * c := by positivity
    rw [← mul_le_mul_iff_right₀ h2c]
    field_simp [hc.ne']
    nlinarith
  · have hlt2 : wordLen (gen m x * g) < wordLen (gen m (flipGen x) * (gen m x * g)) := by
      have := (wordLen_lt_iff_not_lt_inv x g).not.mp hlt
      push_neg at this
      exact this
    rw [if_neg hlt, if_pos hlt2]
    have hsq : 0 ≤ (c * a - b) ^ 2 := sq_nonneg _
    have h2c : 0 < 2 * c := by positivity
    rw [← mul_le_mul_iff_right₀ h2c]
    field_simp [hc.ne']
    nlinarith

private lemma sum_edgeWeight_le {m : ℕ} (hm : 1 ≤ m) (g : FreeGroup (Fin m)) :
    2 * ∑ x : Fin m × Bool, edgeWeight m g x ≤ 2 * Real.sqrt (2 * (m : ℝ) - 1) := by
  set c := Real.sqrt (2 * (m : ℝ) - 1)
  have h2m : (0 : ℝ) < 2 * (m : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hc : 0 < c := Real.sqrt_pos.mpr h2m
  have hcsq : c ^ 2 = 2 * (m : ℝ) - 1 := Real.sq_sqrt h2m.le
  cases hw : g.toWord with
  | nil =>
    have hterm : ∀ x : Fin m × Bool, edgeWeight m g x = (2 * c)⁻¹ := by
      intro x
      unfold edgeWeight
      have hlt : wordLen g < wordLen (gen m x * g) := by
        rw [wordLen_gen_mul_lt_iff, hw]
        trivial
      rw [if_pos hlt]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    simp only [nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    have hm1 : (m : ℝ) ≤ 2 * (m : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    rw [← mul_le_mul_iff_right₀ hc]
    field_simp [hc.ne']
    nlinarith [hcsq, hm1]
  | cons hd tl =>
    let x0 : Fin m × Bool := flipGen hd
    have hterm : ∀ x : Fin m × Bool,
        edgeWeight m g x = if x = x0 then c / 2 else (2 * c)⁻¹ := by
      intro x
      unfold edgeWeight
      have hiff : wordLen g < wordLen (gen m x * g) ↔ x ≠ x0 := by
        rw [wordLen_gen_mul_lt_iff, hw]
      by_cases hx : x = x0
      · rw [if_neg (by rw [hiff]; exact not_not.mpr hx), if_pos hx]
      · rw [if_pos (hiff.mpr hx), if_neg hx]
    simp_rw [hterm]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const]
    have hcard1 : (Finset.univ.filter (fun x : Fin m × Bool => x = x0)).card = 1 := by
      simp [Finset.filter_eq']
    have hcard2 : (Finset.univ.filter (fun x : Fin m × Bool => x ≠ x0)).card = 2 * m - 1 := by
      have htot : Fintype.card (Fin m × Bool) = 2 * m := by
        rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]
      have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m × Bool)))
        (p := fun x => x = x0)
      rw [Finset.card_univ, htot, hcard1] at hadd
      simp only [ne_eq]
      omega
    rw [hcard1, hcard2]
    simp only [nsmul_eq_mul, Nat.cast_one, one_mul]
    have hcast : ((2 * m - 1 : ℕ) : ℝ) = 2 * (m : ℝ) - 1 := by
      have : 1 ≤ 2 * m := by omega
      rw [Nat.cast_sub this]
      push_cast
      ring
    rw [hcast]
    have hle : 2 * (c / 2 + (2 * (m : ℝ) - 1) * (2 * c)⁻¹) = 2 * c := by
      field_simp [hc.ne']
      nlinarith [hcsq]
    exact hle.le

private def diagShift {m : ℕ} (a : FreeGroup (Fin m)) :
    (FreeGroup (Fin m) × FreeGroup (Fin m)) ≃ (FreeGroup (Fin m) × FreeGroup (Fin m)) where
  toFun p := (a * p.1, a * p.2)
  invFun p := (a⁻¹ * p.1, a⁻¹ * p.2)
  left_inv p := by cases p; simp
  right_inv p := by cases p; simp

set_option maxHeartbeats 400000 in
private lemma kesten_prod_bound {m : ℕ} (hm : 1 ≤ m)
    (u : FreeGroup (Fin m) × FreeGroup (Fin m) → ℝ)
    (hu_nonneg : ∀ p, 0 ≤ u p)
    (hu_sq : Summable (fun p => u p ^ 2)) :
    ∑ l : Fin m, ∑' p, u p * u (diagShift (gen m (l, false)) p) ≤
      Real.sqrt (2 * (m : ℝ) - 1) * ∑' p, u p ^ 2 := by
  set c := Real.sqrt (2 * (m : ℝ) - 1)
  set M := max (2 * c)⁻¹ (c / 2)
  have hsum_sq_shift : ∀ x : Fin m × Bool, Summable (fun p => u (diagShift (gen m x) p) ^ 2) :=
    fun x => (Equiv.summable_iff (diagShift (gen m x))).mpr hu_sq
  have hsum_w1 : ∀ x : Fin m × Bool, Summable (fun p => edgeWeight m p.1 x * u p ^ 2) := by
    intro x
    refine Summable.of_nonneg_of_le (fun p => mul_nonneg (edgeWeight_nonneg hm _ _) (sq_nonneg _))
      (fun p => mul_le_mul_of_nonneg_right (edgeWeight_le p.1 x) (sq_nonneg _))
      (hu_sq.mul_left M)
  have hsum_w2 : ∀ x : Fin m × Bool,
      Summable (fun p => edgeWeight m (diagShift (gen m x) p).1 (flipGen x) * u (diagShift (gen m x) p) ^ 2) :=
    fun x => (Equiv.summable_iff (diagShift (gen m x))).mpr (hsum_w1 (flipGen x))
  have hsum_prod : ∀ x : Fin m × Bool, Summable (fun p => u p * u (diagShift (gen m x) p)) := by
    intro x
    refine Summable.of_nonneg_of_le
      (fun p => mul_nonneg (hu_nonneg p) (hu_nonneg _))
      (fun p => amgm_edge hm p.1 x (u p) (u (diagShift (gen m x) p)))
      ((hsum_w1 x).add (hsum_w2 x))
  have hstep1 : ∀ x : Fin m × Bool,
      ∑' p, u p * u (diagShift (gen m x) p) ≤
        (∑' p, edgeWeight m p.1 x * u p ^ 2) +
        (∑' p, edgeWeight m p.1 (flipGen x) * u p ^ 2) := by
    intro x
    calc
      ∑' p, u p * u (diagShift (gen m x) p)
          ≤ ∑' p, (edgeWeight m p.1 x * u p ^ 2 +
              edgeWeight m (diagShift (gen m x) p).1 (flipGen x) * u (diagShift (gen m x) p) ^ 2) :=
        Summable.tsum_le_tsum (fun p => amgm_edge hm p.1 x (u p) (u (diagShift (gen m x) p)))
          (hsum_prod x) ((hsum_w1 x).add (hsum_w2 x))
      _ = (∑' p, edgeWeight m p.1 x * u p ^ 2) +
          (∑' p, edgeWeight m (diagShift (gen m x) p).1 (flipGen x) * u (diagShift (gen m x) p) ^ 2) :=
        (hsum_w1 x).tsum_add (hsum_w2 x)
      _ = (∑' p, edgeWeight m p.1 x * u p ^ 2) +
          (∑' p, edgeWeight m p.1 (flipGen x) * u p ^ 2) := by
        congr 1
        exact Equiv.tsum_eq (diagShift (gen m x)) (fun p => edgeWeight m p.1 (flipGen x) * u p ^ 2)
  have hflip_sum :
      ∑ x : Fin m × Bool, ∑' p, edgeWeight m p.1 (flipGen x) * u p ^ 2 =
      ∑ x : Fin m × Bool, ∑' p, edgeWeight m p.1 x * u p ^ 2 := by
    let e : (Fin m × Bool) ≃ (Fin m × Bool) :=
      ⟨flipGen, flipGen, flipGen_involutive, flipGen_involutive⟩
    exact Equiv.sum_comp e (fun x => ∑' p, edgeWeight m p.1 x * u p ^ 2)
  have hsum_all :
      ∑ x : Fin m × Bool, ∑' p, u p * u (diagShift (gen m x) p) ≤
        2 * c * ∑' p, u p ^ 2 := by
    calc
      ∑ x : Fin m × Bool, ∑' p, u p * u (diagShift (gen m x) p)
          ≤ ∑ x : Fin m × Bool,
              ((∑' p, edgeWeight m p.1 x * u p ^ 2) +
               (∑' p, edgeWeight m p.1 (flipGen x) * u p ^ 2)) :=
        Finset.sum_le_sum (fun x _ => hstep1 x)
      _ = (∑ x : Fin m × Bool, ∑' p, edgeWeight m p.1 x * u p ^ 2) +
          (∑ x : Fin m × Bool, ∑' p, edgeWeight m p.1 (flipGen x) * u p ^ 2) :=
        Finset.sum_add_distrib
      _ = 2 * ∑ x : Fin m × Bool, ∑' p, edgeWeight m p.1 x * u p ^ 2 := by
        rw [hflip_sum, two_mul]
      _ = 2 * ∑' p, ∑ x : Fin m × Bool, edgeWeight m p.1 x * u p ^ 2 := by
        rw [← Summable.tsum_finsetSum (fun x _ => hsum_w1 x)]
      _ = ∑' p, (2 * ∑ x : Fin m × Bool, edgeWeight m p.1 x) * u p ^ 2 := by
        rw [← tsum_mul_left]
        congr 1
        ext p
        rw [← Finset.sum_mul, ← mul_assoc]
      _ ≤ ∑' p, (2 * c) * u p ^ 2 := by
        refine Summable.tsum_le_tsum
          (fun p => mul_le_mul_of_nonneg_right (sum_edgeWeight_le hm p.1) (sq_nonneg _))
          ?_ (hu_sq.mul_left (2 * c))
        have h1 : Summable (fun p => ∑ x : Fin m × Bool, edgeWeight m p.1 x * u p ^ 2) :=
          summable_sum (fun x _ => hsum_w1 x)
        have h2 : (fun p => (2 * ∑ x : Fin m × Bool, edgeWeight m p.1 x) * u p ^ 2) =
            fun p => 2 * (∑ x : Fin m × Bool, edgeWeight m p.1 x * u p ^ 2) := by
          ext p
          rw [mul_assoc, Finset.sum_mul]
        rw [h2]
        exact h1.mul_left 2
      _ = 2 * c * ∑' p, u p ^ 2 := tsum_mul_left
  have hpair : ∀ l : Fin m,
      ∑' p, u p * u (diagShift (gen m (l, true)) p) =
      ∑' p, u p * u (diagShift (gen m (l, false)) p) := by
    intro l
    have heq := Equiv.tsum_eq (diagShift (gen m (l, false)))
      (fun p => u p * u (diagShift (gen m (l, true)) p))
    rw [← heq]
    congr 1
    ext p
    have hinv : diagShift (gen m (l, true)) (diagShift (gen m (l, false)) p) = p := by
      cases p with
      | mk g h =>
        simp [diagShift, gen_true, gen_false]
    rw [hinv, mul_comm]
  have hsplit :
      ∑ x : Fin m × Bool, ∑' p, u p * u (diagShift (gen m x) p) =
      2 * ∑ l : Fin m, ∑' p, u p * u (diagShift (gen m (l, false)) p) := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_bool, hpair, ← two_mul, ← Finset.mul_sum]
  linarith

private lemma summable_norm_mul_lp {m : ℕ} (f g : L2 m) :
    Summable (fun x : FreeGroup (Fin m) => ‖starRingEnd ℂ (f x) * g x‖) := by
  have h := lp.summable_mul (p := 2) (q := 2) (by rw [Real.holderConjugate_iff]; norm_num) f g
  refine h.congr (fun x => ?_)
  simp [norm_mul]

private lemma sum_inner_sq_eq_tsum {m k : ℕ} (ξ : Fin k → L2 m) (a : FreeGroup (Fin m)) :
    ((∑ i : Fin k, ∑ j : Fin k,
        ‖@inner ℂ (L2 m) _ (ξ i) (leftShift m a (ξ j))‖ ^ 2 : ℝ) : ℂ) =
      ∑' p : FreeGroup (Fin m) × FreeGroup (Fin m),
        (∑ i : Fin k, ξ i p.1 * starRingEnd ℂ (ξ i p.2)) *
        starRingEnd ℂ (∑ j : Fin k, ξ j (a⁻¹ * p.1) * starRingEnd ℂ (ξ j (a⁻¹ * p.2))) ∧
    Summable (fun p : FreeGroup (Fin m) × FreeGroup (Fin m) =>
      ‖(∑ i : Fin k, ξ i p.1 * starRingEnd ℂ (ξ i p.2)) *
        starRingEnd ℂ (∑ j : Fin k, ξ j (a⁻¹ * p.1) * starRingEnd ℂ (ξ j (a⁻¹ * p.2)))‖) := by
  have hterm : ∀ i j : Fin k,
      ((‖@inner ℂ (L2 m) _ (ξ i) (leftShift m a (ξ j))‖ : ℂ) ^ 2) =
        ∑' p : FreeGroup (Fin m) × FreeGroup (Fin m),
          (ξ i p.1 * starRingEnd ℂ (ξ i p.2)) *
          (starRingEnd ℂ (ξ j (a⁻¹ * p.1)) * ξ j (a⁻¹ * p.2)) ∧
      Summable (fun p : FreeGroup (Fin m) × FreeGroup (Fin m) =>
        ‖(ξ i p.1 * starRingEnd ℂ (ξ i p.2)) *
          (starRingEnd ℂ (ξ j (a⁻¹ * p.1)) * ξ j (a⁻¹ * p.2))‖) := by
    intro i j
    set f : FreeGroup (Fin m) → ℂ := fun g => starRingEnd ℂ (ξ i g) * ξ j (a⁻¹ * g)
    have hf : Summable (fun g => ‖f g‖) := summable_norm_mul_lp (ξ i) (leftShift m a (ξ j))
    have hfc : Summable (fun g => ‖starRingEnd ℂ (f g)‖) := by
      refine hf.congr (fun g => ?_)
      simp
    have hprod_norm : Summable (fun p : FreeGroup (Fin m) × FreeGroup (Fin m) =>
        ‖starRingEnd ℂ (f p.1) * f p.2‖) := by
      have h := summable_mul_of_summable_norm hfc hf
      have h2 := h.norm
      exact h2
    have hmul := tsum_mul_tsum_of_summable_norm hfc hf
    have hinner : @inner ℂ (L2 m) _ (ξ i) (leftShift m a (ξ j)) = ∑' g, f g := by
      rw [lp.inner_eq_tsum]
      congr 1
      ext g
      simp [f, leftShift, RCLike.inner_apply, mul_comm]
    have hconj : starRingEnd ℂ (∑' g, f g) = ∑' g, starRingEnd ℂ (f g) := by
      exact Complex.conjCLE.map_tsum
    have hrearr : ∀ p : FreeGroup (Fin m) × FreeGroup (Fin m),
        starRingEnd ℂ (f p.1) * f p.2 =
          (ξ i p.1 * starRingEnd ℂ (ξ i p.2)) *
          (starRingEnd ℂ (ξ j (a⁻¹ * p.1)) * ξ j (a⁻¹ * p.2)) := by
      intro p
      simp only [f, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
      ring
    constructor
    · rw [← Complex.conj_mul', hinner, hconj, hmul]
      congr 1
      ext p
      exact hrearr p
    · exact hprod_norm.congr (fun p => by rw [hrearr p])
  have hsum_ij : ∀ i j : Fin k,
      Summable (fun p : FreeGroup (Fin m) × FreeGroup (Fin m) =>
        (ξ i p.1 * starRingEnd ℂ (ξ i p.2)) *
        (starRingEnd ℂ (ξ j (a⁻¹ * p.1)) * ξ j (a⁻¹ * p.2))) :=
    fun i j => (hterm i j).2.of_norm
  have hsum_i : ∀ i : Fin k,
      Summable (fun p : FreeGroup (Fin m) × FreeGroup (Fin m) =>
        ∑ j : Fin k,
          (ξ i p.1 * starRingEnd ℂ (ξ i p.2)) *
          (starRingEnd ℂ (ξ j (a⁻¹ * p.1)) * ξ j (a⁻¹ * p.2))) :=
    fun i => summable_sum (fun j _ => hsum_ij i j)
  have hident : ∀ p : FreeGroup (Fin m) × FreeGroup (Fin m),
      (∑ i : Fin k, ∑ j : Fin k,
        (ξ i p.1 * starRingEnd ℂ (ξ i p.2)) *
        (starRingEnd ℂ (ξ j (a⁻¹ * p.1)) * ξ j (a⁻¹ * p.2))) =
      (∑ i : Fin k, ξ i p.1 * starRingEnd ℂ (ξ i p.2)) *
      starRingEnd ℂ (∑ j : Fin k, ξ j (a⁻¹ * p.1) * starRingEnd ℂ (ξ j (a⁻¹ * p.2))) := by
    intro p
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
  constructor
  · push_cast
    simp_rw [(hterm _ _).1]
    have h1 : ∀ i : Fin k,
        (∑ j : Fin k, ∑' p : FreeGroup (Fin m) × FreeGroup (Fin m),
          (ξ i p.1 * starRingEnd ℂ (ξ i p.2)) *
          (starRingEnd ℂ (ξ j (a⁻¹ * p.1)) * ξ j (a⁻¹ * p.2))) =
        ∑' p : FreeGroup (Fin m) × FreeGroup (Fin m),
          ∑ j : Fin k,
            (ξ i p.1 * starRingEnd ℂ (ξ i p.2)) *
            (starRingEnd ℂ (ξ j (a⁻¹ * p.1)) * ξ j (a⁻¹ * p.2)) :=
      fun i => (Summable.tsum_finsetSum (fun j _ => hsum_ij i j)).symm
    simp_rw [h1]
    rw [← Summable.tsum_finsetSum (fun i _ => hsum_i i)]
    congr 1
    ext p
    exact hident p
  · have hnorm_le : ∀ p : FreeGroup (Fin m) × FreeGroup (Fin m),
        ‖(∑ i : Fin k, ξ i p.1 * starRingEnd ℂ (ξ i p.2)) *
          starRingEnd ℂ (∑ j : Fin k, ξ j (a⁻¹ * p.1) * starRingEnd ℂ (ξ j (a⁻¹ * p.2)))‖ ≤
        ∑ i : Fin k, ∑ j : Fin k,
          ‖(ξ i p.1 * starRingEnd ℂ (ξ i p.2)) *
            (starRingEnd ℂ (ξ j (a⁻¹ * p.1)) * ξ j (a⁻¹ * p.2))‖ := by
      intro p
      rw [← hident p]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => norm_sum_le _ _))
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm_le
      (summable_sum (fun i _ => summable_sum (fun j _ => (hterm i j).2)))

private lemma leftShift_one {m : ℕ} (f : L2 m) : leftShift m 1 f = f := by
  ext g
  simp [leftShift]

private lemma QCond_lower_bound {m : ℕ} (hm : 2 ≤ m) {ε : ℝ} (hε : 0 < ε) (hQ : QCond m ε) :
    Real.sqrt (2 * (1 - Real.sqrt (2 * (m : ℝ) - 1) / (m : ℝ))) ≤ ε := by
  rcases hQ with ⟨k, hk, ξ, hortho, hcond⟩
  let P : FreeGroup (Fin m) × FreeGroup (Fin m) → ℂ :=
    fun p => ∑ i : Fin k, ξ i p.1 * starRingEnd ℂ (ξ i p.2)
  let u : FreeGroup (Fin m) × FreeGroup (Fin m) → ℝ := fun p => ‖P p‖
  have h1 := sum_inner_sq_eq_tsum ξ 1
  have hu_sq_summable : Summable (fun p => u p ^ 2) := by
    refine h1.2.congr (fun p => ?_)
    rw [norm_mul, RCLike.norm_conj]
    simp only [inv_one, one_mul, u, P, sq]
  have hu_sq_tsum : ∑' p, u p ^ 2 = (k : ℝ) := by
    have hsum1 : ∑ i : Fin k, ∑ j : Fin k,
        ‖@inner ℂ (L2 m) _ (ξ i) (leftShift m 1 (ξ j))‖ ^ 2 = (k : ℝ) := by
      simp_rw [leftShift_one]
      have hpair : ∀ i j : Fin k, ‖@inner ℂ (L2 m) _ (ξ i) (ξ j)‖ ^ 2 = if i = j then 1 else 0 := by
        intro i j
        by_cases hij : i = j
        · subst hij
          rw [if_pos rfl, inner_self_eq_norm_sq_to_K, hortho.1 i]
          simp
        · rw [if_neg hij, hortho.2 hij]
          simp
      simp [hpair]
    have hEq := h1.1
    rw [hsum1] at hEq
    have hre := congr_arg Complex.re hEq
    simp only [Complex.ofReal_re] at hre
    have hP : ∀ p : FreeGroup (Fin m) × FreeGroup (Fin m),
        P p * starRingEnd ℂ (P p) = ((u p ^ 2 : ℝ) : ℂ) := by
      intro p
      simpa [u, P] using Complex.mul_conj' (P p)
    have htsum_eq : ∑' p, (P p * starRingEnd ℂ (P p)) = ((∑' p, u p ^ 2 : ℝ) : ℂ) := by
      simp_rw [hP]
      exact (Complex.ofRealCLM.map_tsum hu_sq_summable).symm
    have h1' : ∀ p : FreeGroup (Fin m) × FreeGroup (Fin m),
        (∑ i : Fin k, ξ i p.1 * starRingEnd ℂ (ξ i p.2)) *
        starRingEnd ℂ (∑ j : Fin k, ξ j (1⁻¹ * p.1) * starRingEnd ℂ (ξ j (1⁻¹ * p.2))) =
        P p * starRingEnd ℂ (P p) := by
      intro p
      simp [P]
    simp_rw [h1'] at hre
    rw [htsum_eq, Complex.ofReal_re] at hre
    exact hre.symm
  have hle_l : ∀ l : Fin m,
      (k : ℝ) * (1 - ε ^ 2 / 2) ≤ ∑' p, u p * u (diagShift (gen m (l, false)) p) := by
    intro l
    have hql := (hcond l).1
    have hl := sum_inner_sq_eq_tsum ξ (FreeGroup.of l)
    have hnonneg : 0 ≤ ∑ i : Fin k, ∑ j : Fin k,
        ‖@inner ℂ (L2 m) _ (ξ i) (leftShift m (FreeGroup.of l) (ξ j))‖ ^ 2 :=
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    have hnorm_eq :
        ∑ i : Fin k, ∑ j : Fin k,
          ‖@inner ℂ (L2 m) _ (ξ i) (leftShift m (FreeGroup.of l) (ξ j))‖ ^ 2 =
        ‖((∑ i : Fin k, ∑ j : Fin k,
          ‖@inner ℂ (L2 m) _ (ξ i) (leftShift m (FreeGroup.of l) (ξ j))‖ ^ 2 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg hnonneg]
    calc
      (k : ℝ) * (1 - ε ^ 2 / 2)
          ≤ ∑ i : Fin k, ∑ j : Fin k,
              ‖@inner ℂ (L2 m) _ (ξ i) (leftShift m (FreeGroup.of l) (ξ j))‖ ^ 2 := hql
      _ = ‖∑' p : FreeGroup (Fin m) × FreeGroup (Fin m),
            (∑ i : Fin k, ξ i p.1 * starRingEnd ℂ (ξ i p.2)) *
            starRingEnd ℂ (∑ j : Fin k, ξ j ((FreeGroup.of l)⁻¹ * p.1) *
              starRingEnd ℂ (ξ j ((FreeGroup.of l)⁻¹ * p.2)))‖ := by
        rw [hnorm_eq, hl.1]
      _ ≤ ∑' p : FreeGroup (Fin m) × FreeGroup (Fin m),
            ‖(∑ i : Fin k, ξ i p.1 * starRingEnd ℂ (ξ i p.2)) *
              starRingEnd ℂ (∑ j : Fin k, ξ j ((FreeGroup.of l)⁻¹ * p.1) *
                starRingEnd ℂ (ξ j ((FreeGroup.of l)⁻¹ * p.2)))‖ :=
        norm_tsum_le_tsum_norm hl.2
      _ = ∑' p, u p * u (diagShift (gen m (l, false)) p) := by
        congr 1
        ext p
        rw [norm_mul, RCLike.norm_conj]
        simp only [u, P, diagShift, gen_false]
        rfl
  have hsum_m : (m : ℝ) * ((k : ℝ) * (1 - ε ^ 2 / 2)) ≤
      Real.sqrt (2 * (m : ℝ) - 1) * (k : ℝ) := by
    calc
      (m : ℝ) * ((k : ℝ) * (1 - ε ^ 2 / 2))
          = ∑ _l : Fin m, (k : ℝ) * (1 - ε ^ 2 / 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ l : Fin m, ∑' p, u p * u (diagShift (gen m (l, false)) p) :=
        Finset.sum_le_sum (fun l _ => hle_l l)
      _ ≤ Real.sqrt (2 * (m : ℝ) - 1) * ∑' p, u p ^ 2 :=
        kesten_prod_bound (by omega) u (fun _ => norm_nonneg _) hu_sq_summable
      _ = Real.sqrt (2 * (m : ℝ) - 1) * (k : ℝ) := by rw [hu_sq_tsum]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have h1 : (m : ℝ) * (1 - ε ^ 2 / 2) ≤ Real.sqrt (2 * (m : ℝ) - 1) := by
    nlinarith
  have h2 : 1 - ε ^ 2 / 2 ≤ Real.sqrt (2 * (m : ℝ) - 1) / (m : ℝ) := by
    rwa [le_div_iff₀ hm_pos, mul_comm]
  have h3 : 2 * (1 - Real.sqrt (2 * (m : ℝ) - 1) / (m : ℝ)) ≤ ε ^ 2 := by
    linarith
  calc
    Real.sqrt (2 * (1 - Real.sqrt (2 * (m : ℝ) - 1) / (m : ℝ)))
        ≤ Real.sqrt (ε ^ 2) := Real.sqrt_le_sqrt h3
    _ = ε := Real.sqrt_sq hε.le

private lemma of_ne_one {m : ℕ} (l : Fin m) : FreeGroup.of l ≠ (1 : FreeGroup (Fin m)) := by
  intro h
  have := congr_arg FreeGroup.toWord h
  simp at this

private lemma leftShift_single {m : ℕ} (a h : FreeGroup (Fin m)) :
    leftShift m a (lp.single 2 h (1 : ℂ)) = lp.single 2 (a * h) (1 : ℂ) := by
  ext g
  simp only [leftShift, lp.coeFn_single, Pi.single_apply]
  have hiff : a⁻¹ * g = h ↔ g = a * h := by
    constructor
    · intro heq; rw [← heq, mul_inv_cancel_left]
    · intro heq; rw [heq, inv_mul_cancel_left]
  by_cases hg : g = a * h
  · rw [if_pos (hiff.mpr hg), if_pos hg]
  · rw [if_neg (mt hiff.mp hg), if_neg hg]

private lemma inner_single_single {m : ℕ} (g h : FreeGroup (Fin m)) :
    @inner ℂ (L2 m) _ (lp.single 2 g (1 : ℂ)) (lp.single 2 h (1 : ℂ)) =
      if g = h then 1 else 0 := by
  rw [lp.inner_single_left]
  simp only [lp.coeFn_single, Pi.single_apply]
  by_cases hgh : g = h
  · subst hgh; simp
  · simp [hgh, Ne.symm hgh]

private lemma QCond_two_exists (m : ℕ) : QCond m 2 := by
  refine ⟨1, Nat.one_pos, fun _ => lp.single 2 (1 : FreeGroup (Fin m)) (1 : ℂ), ?_, ?_⟩
  · constructor
    · intro _
      rw [lp.norm_single (by norm_num)]
      simp
    · intro i j hij
      exact absurd (Subsingleton.elim i j) hij
  · intro l
    constructor
    · have hnonneg : (0 : ℝ) ≤ ∑ i : Fin 1, ∑ j : Fin 1,
          ‖@inner ℂ (L2 m) _ (lp.single 2 (1 : FreeGroup (Fin m)) (1 : ℂ))
            (leftShift m (FreeGroup.of l) (lp.single 2 (1 : FreeGroup (Fin m)) (1 : ℂ)))‖ ^ 2 :=
        Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
      linarith
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul]
      rw [leftShift_single, mul_one, inner_single_single, if_neg (of_ne_one l).symm]
      simp

private lemma sqrt_lower_pos {m : ℕ} (hm : 2 ≤ m) :
    0 < Real.sqrt (2 * (1 - Real.sqrt (2 * (m : ℝ) - 1) / (m : ℝ))) := by
  have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hlt : Real.sqrt (2 * (m : ℝ) - 1) < (m : ℝ) := by
    rw [Real.sqrt_lt' hm_pos]
    nlinarith
  have hdiv : Real.sqrt (2 * (m : ℝ) - 1) / (m : ℝ) < 1 := by
    rwa [div_lt_one hm_pos]
  exact Real.sqrt_pos.mpr (by linarith)

private lemma single_le_sum_sum {α β : Type*} [Fintype α] [Fintype β]
    (f : α → β → ℝ) (hf : ∀ i j, 0 ≤ f i j) (i0 : α) (j0 : β) :
    f i0 j0 ≤ ∑ i : α, ∑ j : β, f i j :=
  (Finset.single_le_sum (fun j _ => hf i0 j) (Finset.mem_univ j0)).trans
    (Finset.single_le_sum (fun i _ => Finset.sum_nonneg (fun j _ => hf i j)) (Finset.mem_univ i0))

private lemma QCond_rank2_five_fourths : QCond 2 (5 / 4 : ℝ) := by
  let g : Fin 3 → FreeGroup (Fin 2)
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => FreeGroup.of 0
    | ⟨2, _⟩ => FreeGroup.of 1
  have hginj : Function.Injective g := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij.symm (of_ne_one 0)
    · exact absurd hij.symm (of_ne_one 1)
    · exact absurd hij (of_ne_one 0)
    · rfl
    · have h := congr_arg FreeGroup.toWord hij
      simp [g] at h
    · exact absurd hij (of_ne_one 1)
    · have h := congr_arg FreeGroup.toWord hij
      simp [g] at h
    · rfl
  let ξ : Fin 3 → L2 2 := fun i => lp.single 2 (g i) (1 : ℂ)
  refine ⟨3, by decide, ξ, ?_, ?_⟩
  · constructor
    · intro i
      simp only [ξ]
      rw [lp.norm_single (by norm_num)]
      simp
    · intro i j hij
      simp only [ξ, inner_single_single]
      rw [if_neg (fun h => hij (hginj h))]
  · intro l
    constructor
    · have hterm_ge_one : (1 : ℝ) ≤ ∑ i : Fin 3, ∑ j : Fin 3,
          ‖@inner ℂ (L2 2) _ (ξ i) (leftShift 2 (FreeGroup.of l) (ξ j))‖ ^ 2 := by
        fin_cases l
        · have h1 : (1 : ℝ) =
              ‖@inner ℂ (L2 2) _ (ξ 1) (leftShift 2 (FreeGroup.of (0 : Fin 2)) (ξ 0))‖ ^ 2 := by
            change (1 : ℝ) =
              ‖@inner ℂ (L2 2) _ (lp.single 2 (FreeGroup.of (0 : Fin 2)) (1 : ℂ))
                (leftShift 2 (FreeGroup.of (0 : Fin 2)) (lp.single 2 (1 : FreeGroup (Fin 2)) (1 : ℂ)))‖ ^ 2
            rw [leftShift_single, mul_one, inner_single_single, if_pos rfl]
            norm_num
          rw [h1]
          exact single_le_sum_sum
            (fun i j : Fin 3 => ‖@inner ℂ (L2 2) _ (ξ i) (leftShift 2 (FreeGroup.of (0 : Fin 2)) (ξ j))‖ ^ 2)
            (fun _ _ => sq_nonneg _) 1 0
        · have h1 : (1 : ℝ) =
              ‖@inner ℂ (L2 2) _ (ξ 2) (leftShift 2 (FreeGroup.of (1 : Fin 2)) (ξ 0))‖ ^ 2 := by
            change (1 : ℝ) =
              ‖@inner ℂ (L2 2) _ (lp.single 2 (FreeGroup.of (1 : Fin 2)) (1 : ℂ))
                (leftShift 2 (FreeGroup.of (1 : Fin 2)) (lp.single 2 (1 : FreeGroup (Fin 2)) (1 : ℂ)))‖ ^ 2
            rw [leftShift_single, mul_one, inner_single_single, if_pos rfl]
            norm_num
          rw [h1]
          exact single_le_sum_sum
            (fun i j : Fin 3 => ‖@inner ℂ (L2 2) _ (ξ i) (leftShift 2 (FreeGroup.of (1 : Fin 2)) (ξ j))‖ ^ 2)
            (fun _ _ => sq_nonneg _) 2 0
      linarith
    · have hzero : ∀ i : Fin 3,
          @inner ℂ (L2 2) _ (ξ i) (leftShift 2 (FreeGroup.of l) (ξ i)) = 0 := by
        intro i
        simp only [ξ, leftShift_single, inner_single_single]
        rw [if_neg]
        intro heq
        simpa using heq.symm
      simp_rw [hzero]
      simp only [Finset.sum_const_zero, norm_zero]
      norm_num

end OMA.P_mo_126644

theorem OMA.solution : type_of% @OMA.S_mo_126644.main := by
  have hpart1 : ∀ m : ℕ, 2 ≤ m →
      0 < Real.sqrt (2 * (1 - Real.sqrt (2 * (m : ℝ) - 1) / (m : ℝ))) ∧
      Real.sqrt (2 * (1 - Real.sqrt (2 * (m : ℝ) - 1) / (m : ℝ))) ≤ folInvariant m := by
    intro m hm
    refine ⟨OMA.P_mo_126644.sqrt_lower_pos hm, ?_⟩
    unfold folInvariant
    refine le_csInf ⟨2, by norm_num, OMA.P_mo_126644.QCond_two_exists m⟩ ?_
    rintro ε ⟨hε, hQ⟩
    exact OMA.P_mo_126644.QCond_lower_bound hm hε hQ
  refine ⟨hpart1, ?_⟩
  have hupper : folInvariant 2 ≤ 5 / 4 := by
    unfold folInvariant
    refine csInf_le ⟨0, fun ε hε => hε.1.le⟩ ⟨by norm_num, OMA.P_mo_126644.QCond_rank2_five_fourths⟩
  have hlower : Real.sqrt (2 * (1 - Real.sqrt (2 * (162 : ℝ) - 1) / (162 : ℝ))) ≤
      folInvariant 162 := (hpart1 162 (by norm_num)).2
  have hnum : (5 / 4 : ℝ) < Real.sqrt (2 * (1 - Real.sqrt (2 * (162 : ℝ) - 1) / (162 : ℝ))) := by
    have hsqrt323 : Real.sqrt (2 * (162 : ℝ) - 1) < 18 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have hinside : (5 / 4 : ℝ) ^ 2 < 2 * (1 - Real.sqrt (2 * (162 : ℝ) - 1) / (162 : ℝ)) := by
      have hdiv : Real.sqrt (2 * (162 : ℝ) - 1) / (162 : ℝ) < 18 / 162 :=
        div_lt_div_of_pos_right hsqrt323 (by norm_num)
      have hsq : (5 / 4 : ℝ) ^ 2 = 25 / 16 := by norm_num
      linarith
    rw [Real.lt_sqrt (by norm_num)]
    exact hinside
  linarith
