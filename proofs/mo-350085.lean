import OMAStatements.S_mo_350085

namespace OMA.S_mo_350085
namespace D226

theorem bil_eq {r : ℕ} (G : Fin r → Fin r → ℚ) (x y : Fin r → ℚ) :
    bilinear G x y = ∑ p : Fin r, x p * ∑ q : Fin r, G p q * y q := by
  unfold bilinear
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  ring

theorem bil_sub_smul {r : ℕ} (G : Fin r → Fin r → ℚ) (x e y : Fin r → ℚ) (t : ℚ) :
    bilinear G (fun p => x p - t * e p) y = bilinear G x y - t * bilinear G e y := by
  rw [bil_eq, bil_eq, bil_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  ring

theorem bil_smul {r : ℕ} (G : Fin r → Fin r → ℚ) (x y : Fin r → ℚ) (t : ℚ) :
    bilinear G (fun p => t * x p) y = t * bilinear G x y := by
  rw [bil_eq, bil_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  ring

theorem bil_sub {r : ℕ} (G : Fin r → Fin r → ℚ) (x x' y : Fin r → ℚ) :
    bilinear G (x - x') y = bilinear G x y - bilinear G x' y := by
  rw [bil_eq, bil_eq, bil_eq, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [Pi.sub_apply]
  ring

theorem bil_neg_left {r : ℕ} (G : Fin r → Fin r → ℚ) (x y : Fin r → ℚ) :
    bilinear G (fun p => -x p) y = -bilinear G x y := by
  rw [bil_eq, bil_eq, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  ring

theorem bil_neg_neg {r : ℕ} (G : Fin r → Fin r → ℚ) (x : Fin r → ℚ) :
    bilinear G (fun p => -x p) (fun p => -x p) = bilinear G x x := by
  unfold bilinear
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  ring

theorem bil_sum {r : ℕ} (G : Fin r → Fin r → ℚ) {ι : Type} (s : Finset ι) (c : ι → ℚ)
    (v : ι → Fin r → ℚ) (y : Fin r → ℚ) :
    bilinear G (fun p => ∑ k ∈ s, c k * v k p) y = ∑ k ∈ s, c k * bilinear G (v k) y := by
  simp only [bil_eq]
  calc ∑ p : Fin r, (∑ k ∈ s, c k * v k p) * ∑ q : Fin r, G p q * y q
      = ∑ p : Fin r, ∑ k ∈ s, c k * (v k p * ∑ q : Fin r, G p q * y q) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
    _ = ∑ k ∈ s, ∑ p : Fin r, c k * (v k p * ∑ q : Fin r, G p q * y q) := Finset.sum_comm
    _ = ∑ k ∈ s, c k * ∑ p : Fin r, v k p * ∑ q : Fin r, G p q * y q := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]

theorem bil_symm {r : ℕ} (G : Fin r → Fin r → ℚ) (hG : ∀ p q, G p q = G q p)
    (x y : Fin r → ℚ) : bilinear G x y = bilinear G y x := by
  unfold bilinear
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
  rw [hG p q]
  ring

theorem bil_zero {r : ℕ} (G : Fin r → Fin r → ℚ) : bilinear G 0 0 = 0 := by
  unfold bilinear
  simp

variable (D : AffineRootDatum)

theorem bil_self_nonneg (u : Fin D.rank → ℚ) : 0 ≤ bilinear D.gram u u := by
  by_cases hu : u = 0
  · rw [hu, bil_zero]
  · exact le_of_lt (D.gram_pos u hu)

theorem hr_sum (y : Fin D.rank → ℚ) :
    bilinear D.gram (highestRoot D) y =
      ∑ k : Fin D.rank, (D.marks k : ℚ) * bilinear D.gram (D.simpleRoot k) y :=
  bil_sum D.gram Finset.univ (fun k => (D.marks k : ℚ)) D.simpleRoot y

theorem e_ne (j : Fin (D.rank + 1)) : extRoot D j ≠ 0 := by
  refine Fin.cases ?_ (fun k => ?_) j
  · intro h
    apply D.highestRoot_ne_zero
    funext p
    have h2 : -highestRoot D p = 0 := congrFun h p
    show highestRoot D p = 0
    rw [← neg_eq_zero]
    exact h2
  · exact D.simpleRoot_ne_zero k

theorem bpos (j : Fin (D.rank + 1)) :
    0 < bilinear D.gram (extRoot D j) (extRoot D j) :=
  D.gram_pos _ (e_ne D j)

theorem spec (j i : Fin (D.rank + 1)) :
    (D.cartan j i : ℚ) * bilinear D.gram (extRoot D j) (extRoot D j) =
      2 * bilinear D.gram (extRoot D i) (extRoot D j) :=
  D.cartan_spec j i

theorem cartan_jj (j : Fin (D.rank + 1)) : D.cartan j j = 2 := by
  have h := spec D j j
  have hq : (D.cartan j j : ℚ) = 2 := mul_right_cancel₀ (ne_of_gt (bpos D j)) h
  exact_mod_cast hq

theorem kac_eq (x : Fin D.rank → ℚ) (i : Fin (D.rank + 1)) :
    kacCoord D x i = (if i = 0 then 1 else 0) + bilinear D.gram x (extRoot D i) := by
  refine Fin.cases ?_ (fun k => ?_) i
  · show 1 - bilinear D.gram x (highestRoot D) =
      (if (0 : Fin (D.rank + 1)) = 0 then 1 else 0) +
        bilinear D.gram x (fun p => -highestRoot D p)
    rw [if_pos rfl, bil_symm D.gram D.gram_symm x (fun p => -highestRoot D p), bil_neg_left,
      bil_symm D.gram D.gram_symm (highestRoot D) x]
    ring
  · show bilinear D.gram x (D.simpleRoot k) =
      (if k.succ = 0 then 1 else 0) + bilinear D.gram x (D.simpleRoot k)
    rw [if_neg (Fin.succ_ne_zero k)]
    ring

theorem refl_eq (j : Fin (D.rank + 1)) (x : Fin D.rank → ℚ) :
    affineRefl D j x = fun p => x p - (2 * kacCoord D x j /
      bilinear D.gram (extRoot D j) (extRoot D j)) * extRoot D j p := by
  funext p
  refine Fin.cases ?_ (fun k => ?_) j
  · show x p + (2 * kacCoord D x 0 / bilinear D.gram (highestRoot D) (highestRoot D)) *
        highestRoot D p =
      x p - (2 * kacCoord D x 0 / bilinear D.gram (fun q => -highestRoot D q)
        (fun q => -highestRoot D q)) * (-highestRoot D p)
    rw [bil_neg_neg]
    ring
  · rfl

theorem kac_refl (j : Fin (D.rank + 1)) (x : Fin D.rank → ℚ) (i : Fin (D.rank + 1)) :
    kacCoord D (affineRefl D j x) i = kacCoord D x i - (D.cartan j i : ℚ) * kacCoord D x j := by
  have hc := spec D j i
  have hs : bilinear D.gram (extRoot D j) (extRoot D i) =
      bilinear D.gram (extRoot D i) (extRoot D j) := bil_symm D.gram D.gram_symm _ _
  have hB : bilinear D.gram (extRoot D j) (extRoot D j) ≠ 0 := ne_of_gt (bpos D j)
  have ht : 2 * kacCoord D x j / bilinear D.gram (extRoot D j) (extRoot D j) *
      bilinear D.gram (extRoot D i) (extRoot D j) = (D.cartan j i : ℚ) * kacCoord D x j := by
    rw [div_mul_eq_mul_div, div_eq_iff hB,
      mul_right_comm ((D.cartan j i : ℤ) : ℚ) (kacCoord D x j), hc]
    ring
  rw [kac_eq D (affineRefl D j x) i, refl_eq D j x, kac_eq D x i, bil_sub_smul, hs, ht]
  ring

theorem refl_invol (j : Fin (D.rank + 1)) (x : Fin D.rank → ℚ) :
    affineRefl D j (affineRefl D j x) = x := by
  have h2 := kac_refl D j x j
  have h3 : ((D.cartan j j : ℤ) : ℚ) = 2 := by rw [cartan_jj D j]; norm_num
  rw [h3] at h2
  funext p
  rw [refl_eq D j (affineRefl D j x)]
  dsimp only
  rw [h2, refl_eq D j x]
  dsimp only
  ring

theorem sum_kac_e (y : Fin D.rank → ℚ) :
    ∑ i : Fin (D.rank + 1), (kacMark D i : ℚ) * bilinear D.gram (extRoot D i) y = 0 := by
  rw [Fin.sum_univ_succ]
  show ((1 : ℕ) : ℚ) * bilinear D.gram (fun p => -highestRoot D p) y +
      ∑ k : Fin D.rank, (D.marks k : ℚ) * bilinear D.gram (D.simpleRoot k) y = 0
  rw [bil_neg_left, hr_sum]
  push_cast
  ring

theorem sum_cartan (j : Fin (D.rank + 1)) :
    ∑ i : Fin (D.rank + 1), (kacMark D i : ℤ) * D.cartan j i = 0 := by
  have hB : bilinear D.gram (extRoot D j) (extRoot D j) ≠ 0 := ne_of_gt (bpos D j)
  have key : (∑ i : Fin (D.rank + 1), (kacMark D i : ℚ) * (D.cartan j i : ℚ)) *
      bilinear D.gram (extRoot D j) (extRoot D j) = 0 := by
    rw [Finset.sum_mul]
    calc ∑ i : Fin (D.rank + 1), (kacMark D i : ℚ) * (D.cartan j i : ℚ) *
          bilinear D.gram (extRoot D j) (extRoot D j)
        = ∑ i : Fin (D.rank + 1), 2 * ((kacMark D i : ℚ) *
            bilinear D.gram (extRoot D i) (extRoot D j)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [mul_assoc, spec D j i]
          ring
      _ = 2 * ∑ i : Fin (D.rank + 1), (kacMark D i : ℚ) *
            bilinear D.gram (extRoot D i) (extRoot D j) := by rw [Finset.mul_sum]
      _ = 0 := by rw [sum_kac_e D (extRoot D j)]; ring
  have h0 : (∑ i : Fin (D.rank + 1), (kacMark D i : ℚ) * (D.cartan j i : ℚ)) = 0 := by
    rcases mul_eq_zero.mp key with h | h
    · exact h
    · exact absurd h hB
  exact_mod_cast h0

theorem sum_kac (x : Fin D.rank → ℚ) :
    ∑ i : Fin (D.rank + 1), (kacMark D i : ℚ) * kacCoord D x i = 1 := by
  rw [Fin.sum_univ_succ]
  show ((1 : ℕ) : ℚ) * (1 - bilinear D.gram x (highestRoot D)) +
      ∑ k : Fin D.rank, (D.marks k : ℚ) * bilinear D.gram x (D.simpleRoot k) = 1
  rw [bil_symm D.gram D.gram_symm x, hr_sum]
  simp only [bil_symm D.gram D.gram_symm x]
  push_cast
  ring

/-- `M = 1 + ∑ m_i`. -/
noncomputable def Mq : ℚ := ((1 + ∑ i : Fin D.rank, D.marks i : ℕ) : ℚ)

theorem Mq_pos : 0 < Mq D := by
  unfold Mq
  exact Nat.cast_pos.mpr (by omega)

theorem Mq_eq : Mq D = 1 + ∑ i : Fin D.rank, (D.marks i : ℚ) := by
  unfold Mq
  push_cast
  ring

theorem kac_bary (i : Fin (D.rank + 1)) : kacCoord D (alcoveBarycenter D) i = 1 / Mq D := by
  have hM : Mq D ≠ 0 := ne_of_gt (Mq_pos D)
  have hP : alcoveBarycenter D = fun p =>
      ∑ i : Fin D.rank, (1 / Mq D) * D.fundCoweight i p := by
    funext p
    show (1 / Mq D) * ∑ i : Fin D.rank, D.fundCoweight i p = _
    rw [Finset.mul_sum]
  have hα : ∀ k : Fin D.rank,
      bilinear D.gram (alcoveBarycenter D) (D.simpleRoot k) = 1 / Mq D := by
    intro k
    rw [hP, bil_sum]
    simp [D.dual_pairing, mul_ite]
  have hα' : ∀ k : Fin D.rank,
      bilinear D.gram (D.simpleRoot k) (alcoveBarycenter D) = 1 / Mq D := by
    intro k
    rw [bil_symm D.gram D.gram_symm]
    exact hα k
  refine Fin.cases ?_ (fun k => ?_) i
  · show 1 - bilinear D.gram (alcoveBarycenter D) (highestRoot D) = 1 / Mq D
    rw [bil_symm D.gram D.gram_symm _ (highestRoot D), hr_sum]
    simp only [hα']
    rw [← Finset.sum_mul]
    have hM' : (∑ k : Fin D.rank, (D.marks k : ℚ)) = Mq D - 1 := by rw [Mq_eq D]; ring
    rw [hM']
    first | (field_simp; ring) | field_simp
  · exact hα k

theorem bary (j : Fin (D.rank + 1)) (x : Fin D.rank → ℚ) :
    bilinear D.gram (affineRefl D j x - alcoveBarycenter D)
        (affineRefl D j x - alcoveBarycenter D) -
      bilinear D.gram (x - alcoveBarycenter D) (x - alcoveBarycenter D) =
      (4 / (Mq D * bilinear D.gram (extRoot D j) (extRoot D j))) * kacCoord D x j := by
  have hB : bilinear D.gram (extRoot D j) (extRoot D j) ≠ 0 := ne_of_gt (bpos D j)
  have hM : Mq D ≠ 0 := ne_of_gt (Mq_pos D)
  have hsymm := bil_symm D.gram D.gram_symm
  have h1 : affineRefl D j x - alcoveBarycenter D = fun p => (x - alcoveBarycenter D) p -
      (2 * kacCoord D x j / bilinear D.gram (extRoot D j) (extRoot D j)) * extRoot D j p := by
    funext p
    rw [refl_eq D j x]
    simp only [Pi.sub_apply]
    ring
  have hq : ∀ (u e : Fin D.rank → ℚ) (t : ℚ),
      bilinear D.gram (fun p => u p - t * e p) (fun p => u p - t * e p) =
        bilinear D.gram u u - 2 * t * bilinear D.gram u e + t ^ 2 * bilinear D.gram e e := by
    intro u e t
    rw [bil_sub_smul, hsymm u, bil_sub_smul, hsymm e (fun p => u p - t * e p), bil_sub_smul,
      hsymm e u]
    ring
  have hue : bilinear D.gram (x - alcoveBarycenter D) (extRoot D j) =
      kacCoord D x j - 1 / Mq D := by
    rw [bil_sub]
    have k1 := kac_eq D x j
    have k2 := kac_eq D (alcoveBarycenter D) j
    rw [kac_bary D j] at k2
    linarith
  rw [h1, hq, hue]
  first | (field_simp; ring) | field_simp

theorem order_refl (d : ℕ) (y : Fin D.rank → ℚ) (hy : hasOrderDiv D d y)
    (j : Fin (D.rank + 1)) : hasOrderDiv D d (affineRefl D j y) := by
  intro i
  obtain ⟨zi, hzi⟩ := hy i
  obtain ⟨zj, hzj⟩ := hy j
  refine ⟨zi - D.cartan j i * zj, ?_⟩
  rw [kac_refl]
  push_cast
  rw [← hzi, ← hzj]
  ring

theorem order_scale (d : ℕ) (x : Fin D.rank → ℚ) (hx : hasOrderDiv D d x) (k : ℤ) :
    hasOrderDiv D d (fun p => (k : ℚ) * x p) := by
  intro i
  obtain ⟨z, hz⟩ := hx i
  rw [kac_eq] at hz ⊢
  rw [bil_smul]
  by_cases hi : i = 0
  · rw [if_pos hi] at hz ⊢
    refine ⟨(d : ℤ) - k * d + k * z, ?_⟩
    push_cast
    rw [← hz]
    ring
  · rw [if_neg hi] at hz ⊢
    refine ⟨k * z, ?_⟩
    push_cast
    rw [← hz]
    ring

noncomputable def Ssum : ℚ :=
  ∑ j : Fin (D.rank + 1), bilinear D.gram (extRoot D j) (extRoot D j)

noncomputable def meas (d : ℕ) (y : Fin D.rank → ℚ) : ℚ :=
  (d : ℚ) * Mq D * Ssum D * bilinear D.gram (y - alcoveBarycenter D) (y - alcoveBarycenter D)

theorem fin_sum_nonneg : ∀ {m : ℕ} (f : Fin m → ℚ), (∀ i, 0 ≤ f i) → 0 ≤ ∑ i, f i
  | 0, f, _ => by simp
  | m + 1, f, h => by
    rw [Fin.sum_univ_succ]
    have := fin_sum_nonneg (fun i => f i.succ) (fun i => h _)
    linarith [h 0]

theorem fin_single_le : ∀ {m : ℕ} (f : Fin m → ℚ), (∀ i, 0 ≤ f i) → ∀ j, f j ≤ ∑ i, f i
  | 0, _, _, j => j.elim0
  | m + 1, f, h, j => by
    rw [Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun k => ?_) j
    · have := fin_sum_nonneg (fun i => f i.succ) (fun i => h _)
      linarith
    · have := fin_single_le (fun i => f i.succ) (fun i => h _) k
      linarith [h 0]

theorem Ssum_nonneg : 0 ≤ Ssum D :=
  fin_sum_nonneg _ fun j => le_of_lt (bpos D j)

theorem meas_nonneg (d : ℕ) (y : Fin D.rank → ℚ) : 0 ≤ meas D d y :=
  mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg d) (le_of_lt (Mq_pos D))) (Ssum_nonneg D))
    (bil_self_nonneg D _)

theorem meas_step (d : ℕ) (hd : 0 < d) (y : Fin D.rank → ℚ) (hy : hasOrderDiv D d y)
    (j : Fin (D.rank + 1)) (hj : kacCoord D y j < 0) :
    meas D d (affineRefl D j y) ≤ meas D d y - 4 := by
  obtain ⟨z, hz⟩ := hy j
  have hdq : (0 : ℚ) < d := by exact_mod_cast hd
  have hzneg : (z : ℚ) < 0 := by rw [← hz]; exact mul_neg_of_pos_of_neg hdq hj
  have hz1 : z ≤ -1 := by
    have : z < 0 := by exact_mod_cast hzneg
    omega
  have hda : (d : ℚ) * kacCoord D y j ≤ -1 := by rw [hz]; exact_mod_cast hz1
  have hB := bpos D j
  have hBS : bilinear D.gram (extRoot D j) (extRoot D j) ≤ Ssum D :=
    fin_single_le (fun i => bilinear D.gram (extRoot D i) (extRoot D i))
      (fun i => le_of_lt (bpos D i)) j
  have hS : 0 < Ssum D := lt_of_lt_of_le hB hBS
  have hM := Mq_pos D
  have hf := bary D j y
  have h1 : Mq D * bilinear D.gram (extRoot D j) (extRoot D j) *
      (bilinear D.gram (affineRefl D j y - alcoveBarycenter D)
        (affineRefl D j y - alcoveBarycenter D) -
      bilinear D.gram (y - alcoveBarycenter D) (y - alcoveBarycenter D)) =
      4 * kacCoord D y j := by
    rw [hf]
    first | (field_simp; ring) | field_simp
  unfold meas
  have k1 : bilinear D.gram (extRoot D j) (extRoot D j) * ((d : ℚ) * Mq D * Ssum D *
      (bilinear D.gram (affineRefl D j y - alcoveBarycenter D)
        (affineRefl D j y - alcoveBarycenter D) -
      bilinear D.gram (y - alcoveBarycenter D) (y - alcoveBarycenter D))) =
      4 * Ssum D * ((d : ℚ) * kacCoord D y j) := by
    calc _ = (d : ℚ) * Ssum D * (Mq D * bilinear D.gram (extRoot D j) (extRoot D j) *
          (bilinear D.gram (affineRefl D j y - alcoveBarycenter D)
            (affineRefl D j y - alcoveBarycenter D) -
          bilinear D.gram (y - alcoveBarycenter D) (y - alcoveBarycenter D))) := by ring
      _ = (d : ℚ) * Ssum D * (4 * kacCoord D y j) := by rw [h1]
      _ = _ := by ring
  have k2 : 4 * Ssum D * ((d : ℚ) * kacCoord D y j) ≤ 4 * Ssum D * (-1) :=
    mul_le_mul_of_nonneg_left hda (mul_nonneg (by norm_num) (le_of_lt hS))
  have k3 : bilinear D.gram (extRoot D j) (extRoot D j) * ((d : ℚ) * Mq D * Ssum D *
      (bilinear D.gram (affineRefl D j y - alcoveBarycenter D)
        (affineRefl D j y - alcoveBarycenter D) -
      bilinear D.gram (y - alcoveBarycenter D) (y - alcoveBarycenter D))) ≤
      bilinear D.gram (extRoot D j) (extRoot D j) * (-4) := by
    rw [k1]
    linarith
  have k4 := le_of_mul_le_mul_left k3 hB
  linarith

theorem reduce (d : ℕ) (hd : 0 < d) : ∀ (n : ℕ) (y : Fin D.rank → ℚ), hasOrderDiv D d y →
    meas D d y < 4 * n → ∃ w : List (Fin (D.rank + 1)),
      inAlcove D (applyReflWord D w y) ∧ hasOrderDiv D d (applyReflWord D w y)
  | 0, y, _, hm => by
      have := meas_nonneg D d y
      simp only [Nat.cast_zero, mul_zero] at hm
      exact absurd hm (not_lt.mpr this)
  | n + 1, y, hy, hm => by
      by_cases hin : inAlcove D y
      · exact ⟨[], hin, hy⟩
      · have hex : ∃ j, kacCoord D y j < 0 := by
          by_contra hne
          apply hin
          intro i
          by_contra hi
          exact hne ⟨i, not_le.mp hi⟩
        obtain ⟨j, hj⟩ := hex
        have hs := meas_step D d hd y hy j hj
        have hm' : meas D d (affineRefl D j y) < 4 * n := by
          push_cast at hm
          linarith
        obtain ⟨w, hw1, hw2⟩ := reduce d hd n (affineRefl D j y) (order_refl D d y hy j) hm'
        exact ⟨j :: w, hw1, hw2⟩

theorem part1 : ∀ D : AffineRootDatum,
      (∀ j : Fin (D.rank + 1), D.cartan j j = 2) ∧
      (∀ j : Fin (D.rank + 1), ∑ i : Fin (D.rank + 1), (kacMark D i : ℤ) * D.cartan j i = 0) ∧
      (∀ (j : Fin (D.rank + 1)) (x : Fin D.rank → ℚ) (i : Fin (D.rank + 1)),
        kacCoord D (affineRefl D j x) i = kacCoord D x i - (D.cartan j i : ℚ) * kacCoord D x j) ∧
      (∀ (j : Fin (D.rank + 1)) (x : Fin D.rank → ℚ),
        affineRefl D j (affineRefl D j x) = x) ∧
      (∀ x : Fin D.rank → ℚ, ∑ i : Fin (D.rank + 1), (kacMark D i : ℚ) * kacCoord D x i = 1) ∧
      (∀ (j : Fin (D.rank + 1)) (x : Fin D.rank → ℚ),
        bilinear D.gram (affineRefl D j x - alcoveBarycenter D)
            (affineRefl D j x - alcoveBarycenter D) -
          bilinear D.gram (x - alcoveBarycenter D) (x - alcoveBarycenter D) =
          (4 / (((1 + ∑ i : Fin D.rank, D.marks i : ℕ) : ℚ) *
            bilinear D.gram (extRoot D j) (extRoot D j))) * kacCoord D x j) ∧
      (∀ (d : ℕ), 0 < d → ∀ (x : Fin D.rank → ℚ), hasOrderDiv D d x → ∀ (k : ℤ),
        ∃ w : List (Fin (D.rank + 1)),
          inAlcove D (applyReflWord D w (fun p => (k : ℚ) * x p)) ∧
          hasOrderDiv D d (applyReflWord D w (fun p => (k : ℚ) * x p))) := by
  intro D
  refine ⟨cartan_jj D, sum_cartan D, kac_refl D, refl_invol D, sum_kac D, bary D, ?_⟩
  intro d hd x hx k
  have hc := Nat.le_ceil (meas D d (fun p => (k : ℚ) * x p) / 4)
  refine reduce D d hd (⌈meas D d (fun p => (k : ℚ) * x p) / 4⌉₊ + 1) _ (order_scale D d x hx k) ?_
  push_cast
  linarith

end D226
end OMA.S_mo_350085

namespace OMA.S_mo_350085
namespace D226

theorem exists_sort_perm {m : ℕ} (f : Fin m → ℚ) :
    ∃ σ : Equiv.Perm (Fin m), List.insertionSort (· ≤ ·) (List.ofFn f) = List.ofFn (f ∘ σ) := by
  have hperm : List.Perm (List.insertionSort (fun i j : Fin m => f i ≤ f j) (List.finRange m))
      (List.finRange m) := List.perm_insertionSort _ _
  have hlen : (List.insertionSort (fun i j : Fin m => f i ≤ f j) (List.finRange m)).length = m := by
    rw [hperm.length_eq, List.length_finRange]
  have hnd : (List.insertionSort (fun i j : Fin m => f i ≤ f j) (List.finRange m)).Nodup :=
    hperm.nodup_iff.2 (List.nodup_finRange m)
  let σ0 : Fin m → Fin m := fun k =>
    (List.insertionSort (fun i j : Fin m => f i ≤ f j) (List.finRange m))[k.val]'(by
      rw [hlen]; exact k.2)
  have hinj : Function.Injective σ0 := by
    intro a b h
    exact Fin.ext ((hnd.getElem_inj_iff).1 h)
  refine ⟨Equiv.ofBijective σ0 (Finite.injective_iff_bijective.1 hinj), ?_⟩
  have hmap : (List.insertionSort (fun i j : Fin m => f i ≤ f j) (List.finRange m)).map f =
      List.insertionSort (· ≤ ·) (List.ofFn f) := by
    rw [List.ofFn_eq_map]
    exact List.map_insertionSort _ _ f _ (fun _ _ _ _ => Iff.rfl)
  rw [← hmap]
  apply List.ext_getElem
  · simp [hlen]
  · intro k h1 h2
    simp only [List.getElem_map, List.getElem_ofFn, Function.comp_apply]
    rfl

theorem getD_ofFn {m : ℕ} (f : Fin m → ℚ) (k : ℕ) (hk : k < m) :
    (List.ofFn f).getD k 0 = f ⟨k, hk⟩ := by
  simp [List.getD_eq_getElem?_getD, hk]

variable (n : ℕ)

theorem count_lt_gen : ∀ (m r : ℕ),
    ∑ i : Fin m, (if i.val < r then (1 : ℤ) else 0) = ((min m r : ℕ) : ℤ)
  | 0, r => by simp
  | m + 1, r => by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.coe_castSucc, Fin.val_last]
    rw [count_lt_gen m r]
    split_ifs <;> omega

theorem count_lt (r : ℕ) (hr : r ≤ n + 2) :
    ∑ i : Fin (n + 2), (if i.val < r then (1 : ℤ) else 0) = r := by
  rw [count_lt_gen, Nat.min_eq_right hr]

theorem fin_sum_pos : ∀ {m : ℕ} (f : Fin (m + 1) → ℚ), (∀ i, 0 < f i) → 0 < ∑ i, f i
  | m, f, h => by
    rw [Fin.sum_univ_succ]
    have := fin_sum_nonneg (fun i => f i.succ) (fun i => le_of_lt (h _))
    linarith [h 0]

theorem fin_sum_lt_one : ∀ {m : ℕ} (f : Fin (m + 1) → ℚ), (∀ i, f i < 1) →
    ∑ i, f i < (m : ℚ) + 1
  | 0, f, h => by
    rw [Fin.sum_univ_succ]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, Nat.cast_zero, zero_add]
    exact h 0
  | m + 1, f, h => by
    rw [Fin.sum_univ_succ]
    have := fin_sum_lt_one (fun i => f i.succ) (fun i => h _)
    push_cast
    linarith [h 0]

theorem equiv_smul (c : ℤ) (x y : Fin (n + 2) → ℚ) (h : affWeylEquivA n x y) :
    affWeylEquivA n (fun i => (c : ℚ) * x i) (fun i => (c : ℚ) * y i) := by
  obtain ⟨σ, z, hz, hy⟩ := h
  refine ⟨σ, fun i => c * z i, ?_, fun i => ?_⟩
  · rw [← Finset.mul_sum, hz, mul_zero]
  · show (c : ℚ) * y i = (c : ℚ) * x (σ i) + ((c * z i : ℤ) : ℚ)
    rw [hy i]
    push_cast
    ring

theorem reduce_congr (x y : Fin (n + 2) → ℚ) (h : affWeylEquivA n x y) :
    reduceA n y = reduceA n x := by
  obtain ⟨σ, z, hz, hy⟩ := h
  have hf : (fun i => Int.fract (y i)) = (fun i => Int.fract (x i)) ∘ σ := by
    funext i
    simp only [Function.comp_apply, hy i, Int.fract_add_intCast]
  have hp : List.Perm (List.ofFn (fun i => Int.fract (y i))) (List.ofFn (fun i => Int.fract (x i))) := by
    rw [hf]
    exact σ.ofFn_comp_perm (fun i => Int.fract (x i))
  have h1 : List.insertionSort (· ≤ ·) (List.ofFn fun i => Int.fract (y i)) =
      List.insertionSort (· ≤ ·) (List.ofFn fun i => Int.fract (x i)) :=
    List.Perm.eq_of_sortedLE List.sortedLE_insertionSort List.sortedLE_insertionSort
      (((List.perm_insertionSort _ _).trans hp).trans (List.perm_insertionSort _ _).symm)
  have h2 : ∑ i, Int.floor (y i) = ∑ i, Int.floor (x i) := by
    simp only [hy, Int.floor_add_intCast]
    rw [Finset.sum_add_distrib, hz, add_zero]
    exact Equiv.sum_comp σ (fun i => Int.floor (x i))
  simp only [reduceA, h1, h2]

theorem reduce_spec (x : Fin (n + 2) → ℚ) (hx : sumZero n x) :
    inAlcoveA n (reduceA n x) ∧ affWeylEquivA n x (reduceA n x) := by
  have hx0 : ∑ i, x i = 0 := hx
  obtain ⟨σ, hs⟩ := exists_sort_perm (fun i => Int.fract (x i))
  -- floor sum
  have hF : ∑ i, ((Int.floor (x i) : ℤ) : ℚ) = -∑ i, Int.fract (x i) := by
    have h2 : ∑ i, ((Int.floor (x i) : ℚ) + Int.fract (x i)) = ∑ i, x i :=
      Finset.sum_congr rfl fun i _ => Int.floor_add_fract (x i)
    rw [Finset.sum_add_distrib, hx0] at h2
    linarith
  have hfn : 0 ≤ ∑ i, Int.fract (x i) := fin_sum_nonneg _ fun i => Int.fract_nonneg _
  have hfl : ∑ i, Int.fract (x i) < ((n + 1 : ℕ) : ℚ) + 1 :=
    fin_sum_lt_one (fun i => Int.fract (x i)) fun i => Int.fract_lt_one (x i)
  have hR0 : 0 ≤ -(∑ i, Int.floor (x i)) := by
    have : (0 : ℚ) ≤ ((-(∑ i, Int.floor (x i)) : ℤ) : ℚ) := by push_cast; linarith
    exact_mod_cast this
  have hRlt : -(∑ i, Int.floor (x i)) < ((n + 2 : ℕ) : ℤ) := by
    have : ((-(∑ i, Int.floor (x i)) : ℤ) : ℚ) < (((n + 2 : ℕ) : ℤ) : ℚ) := by
      push_cast; push_cast at hfl; linarith
    exact_mod_cast this
  obtain ⟨r, hrdef⟩ : ∃ r : ℕ, (-(∑ i, Int.floor (x i))).toNat = r := ⟨_, rfl⟩
  have hrZ : (r : ℤ) = -(∑ i, Int.floor (x i)) := by
    rw [← hrdef]
    exact Int.toNat_of_nonneg hR0
  have hrN : r < n + 2 := by omega
  -- rotation
  let rot : Fin (n + 2) → Fin (n + 2) := fun i =>
    if h : i.val < r then ⟨n + 2 - r + i.val, by omega⟩ else ⟨i.val - r, by omega⟩
  have hrotv : ∀ i : Fin (n + 2), (rot i).val = if i.val < r then n + 2 - r + i.val else i.val - r := by
    intro i
    by_cases h : i.val < r
    · simp only [rot, dif_pos h, if_pos h]
    · simp only [rot, dif_neg h, if_neg h]
  have hrot_inj : Function.Injective rot := by
    intro a b hab
    have h1 := hrotv a
    have h2 := hrotv b
    rw [hab] at h1
    apply Fin.ext
    have ha := a.2
    have hb := b.2
    split_ifs at h1 h2 <;> omega
  let rotE : Equiv.Perm (Fin (n + 2)) := Equiv.ofBijective rot (Finite.injective_iff_bijective.1 hrot_inj)
  let τ : Equiv.Perm (Fin (n + 2)) := rotE.trans σ
  have hτ : ∀ i, τ i = σ (rot i) := fun i => rfl
  -- values of the sorted list
  have hget : ∀ (m : ℕ) (hm : m < n + 2),
      (List.ofFn ((fun i => Int.fract (x i)) ∘ σ)).getD m 0 = Int.fract (x (σ ⟨m, hm⟩)) := by
    intro m hm
    exact getD_ofFn _ m hm
  have hval : ∀ i : Fin (n + 2), reduceA n x i =
      Int.fract (x (σ (rot i))) - (if i.val < r then 1 else 0) := by
    intro i
    simp only [reduceA, hs]
    rw [hrdef]
    by_cases h : i.val < r
    · rw [if_pos h, if_pos h, hget (n + 2 - r + i.val) (by omega)]
      have : rot i = ⟨n + 2 - r + i.val, by omega⟩ := Fin.ext (by rw [hrotv, if_pos h])
      rw [this]
    · rw [if_neg h, if_neg h, hget (i.val - r) (by omega)]
      have : rot i = ⟨i.val - r, by omega⟩ := Fin.ext (by rw [hrotv, if_neg h])
      rw [this]
      ring
  have hmono : ∀ a b : Fin (n + 2), a ≤ b →
      Int.fract (x (σ a)) ≤ Int.fract (x (σ b)) := by
    have hsl : (List.ofFn ((fun i => Int.fract (x i)) ∘ σ)).SortedLE := by
      rw [← hs]
      exact List.sortedLE_insertionSort
    intro a b hab
    have h1 := List.sortedLE_iff_getElem_le_getElem_of_le.1 hsl (i := a.val) (j := b.val)
      (hi := by rw [List.length_ofFn]; exact a.2) (hj := by rw [List.length_ofFn]; exact b.2) hab
    rw [List.getElem_ofFn, List.getElem_ofFn] at h1
    exact h1
  -- the equivalence
  have hz : ∑ i : Fin (n + 2), (-(Int.floor (x (τ i))) - (if i.val < r then (1 : ℤ) else 0)) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, count_lt n r (le_of_lt hrN)]
    have : ∑ i, Int.floor (x (τ i)) = ∑ i, Int.floor (x i) :=
      Equiv.sum_comp τ (fun i => Int.floor (x i))
    rw [this]
    omega
  have hrep : ∀ i, reduceA n x i = x (τ i) +
      ((-(Int.floor (x (τ i))) - (if i.val < r then (1 : ℤ) else 0) : ℤ) : ℚ) := by
    intro i
    rw [hval i, hτ i, ← Int.self_sub_floor]
    split_ifs <;> push_cast <;> ring
  refine ⟨⟨?_, ?_, ?_⟩, ⟨τ, _, hz, hrep⟩⟩
  · show ∑ i, reduceA n x i = 0
    simp only [hrep]
    rw [Finset.sum_add_distrib, Equiv.sum_comp τ x, hx0, zero_add]
    exact_mod_cast hz
  · intro i j hij
    rw [hval i, hval j]
    have hij' : i.val ≤ j.val := hij
    have f1 := Int.fract_nonneg (x (σ (rot j)))
    have f2 := Int.fract_lt_one (x (σ (rot i)))
    by_cases hi : i.val < r
    · by_cases hj : j.val < r
      · rw [if_pos hi, if_pos hj]
        have := hmono (rot i) (rot j) (by
          show (rot i).val ≤ (rot j).val
          rw [hrotv, hrotv, if_pos hi, if_pos hj]; omega)
        linarith
      · rw [if_pos hi, if_neg hj]
        linarith
    · have hj : ¬ j.val < r := by omega
      rw [if_neg hi, if_neg hj]
      have := hmono (rot i) (rot j) (by
        show (rot i).val ≤ (rot j).val
        rw [hrotv, hrotv, if_neg hi, if_neg hj]; omega)
      linarith
  · rw [hval, hval]
    have f1 := Int.fract_nonneg (x (σ (rot ⟨0, Nat.zero_lt_succ (n + 1)⟩)))
    have f2 := Int.fract_lt_one (x (σ (rot ⟨n + 1, Nat.lt_succ_self (n + 1)⟩)))
    have f3 := Int.fract_nonneg (x (σ (rot ⟨n + 1, Nat.lt_succ_self (n + 1)⟩)))
    have f4 := Int.fract_lt_one (x (σ (rot ⟨0, Nat.zero_lt_succ (n + 1)⟩)))
    by_cases h0 : (0 : ℕ) < r
    · have hl : ¬ (n + 1 < r) := by omega
      simp only [Fin.val_mk, if_pos h0, if_neg hl]
      have := hmono (rot ⟨n + 1, Nat.lt_succ_self (n + 1)⟩) (rot ⟨0, Nat.zero_lt_succ (n + 1)⟩)
        (by
          show (rot ⟨n + 1, _⟩).val ≤ (rot ⟨0, _⟩).val
          rw [hrotv, hrotv]
          simp only [Fin.val_mk, if_pos h0, if_neg hl]
          omega)
      linarith
    · have hl : ¬ (n + 1 < r) := by omega
      simp only [Fin.val_mk, if_neg h0, if_neg hl]
      linarith

theorem fixed (x : Fin (n + 2) → ℚ) (hx : inAlcoveA n x) : reduceA n x = x := by
  obtain ⟨hsum, hsort, hspread⟩ := hx
  have hx0 : ∑ i, x i = 0 := hsum
  have hlo : ∀ i, x ⟨0, Nat.zero_lt_succ (n + 1)⟩ ≤ x i := fun i => hsort ⟨0, Nat.zero_lt_succ (n + 1)⟩ i (Nat.zero_le _)
  have hhi : ∀ i, x i ≤ x ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ := fun i => hsort i ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ (Nat.le_of_lt_succ i.2)
  have h0le : x ⟨0, Nat.zero_lt_succ (n + 1)⟩ ≤ 0 := by
    by_contra hc
    push_neg at hc
    have : 0 < ∑ i, x i := fin_sum_pos x (fun i => lt_of_lt_of_le hc (hlo i))
    linarith
  have hNge : 0 ≤ x ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ := by
    by_contra hc
    push_neg at hc
    have h3 : 0 < ∑ i, -x i := fin_sum_pos (fun i => -x i) (fun i => by linarith [hhi i])
    rw [Finset.sum_neg_distrib, hx0] at h3
    linarith
  have hlt1 : ∀ i, x i < 1 := by
    intro i
    by_contra hc
    push_neg at hc
    have h1 : 1 ≤ x ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ := le_trans hc (hhi i)
    have h2 : 0 ≤ x ⟨0, Nat.zero_lt_succ (n + 1)⟩ := by linarith
    have hall : ∀ j, 0 ≤ x j := fun j => le_trans h2 (hlo j)
    have hz := fin_single_le x hall ⟨n + 1, Nat.lt_succ_self (n + 1)⟩
    linarith
  have hgem1 : ∀ i, -1 ≤ x i := fun i => by linarith [hlo i]
  -- threshold
  have hex : ∃ k, ∃ hk : k < n + 2, 0 ≤ x ⟨k, hk⟩ := ⟨n + 1, Nat.lt_succ_self _, hNge⟩
  classical
  let r0 := Nat.find hex
  have hr0spec : ∃ hk : r0 < n + 2, 0 ≤ x ⟨r0, hk⟩ := Nat.find_spec hex
  obtain ⟨hr0N, hr0x⟩ := hr0spec
  have hneg : ∀ i : Fin (n + 2), x i < 0 ↔ i.val < r0 := by
    intro i
    constructor
    · intro h
      by_contra hc
      push_neg at hc
      have := hsort ⟨r0, hr0N⟩ i hc
      linarith
    · intro h
      have := Nat.find_min hex h
      push_neg at this
      exact this i.2
  have hfloor : ∀ i : Fin (n + 2), Int.floor (x i) = if i.val < r0 then -1 else 0 := by
    intro i
    by_cases h : i.val < r0
    · rw [if_pos h, Int.floor_eq_iff]
      have := (hneg i).2 h
      constructor
      · push_cast; linarith [hgem1 i]
      · push_cast; linarith
    · rw [if_neg h, Int.floor_eq_iff]
      have : ¬ x i < 0 := fun hc => h ((hneg i).1 hc)
      push_neg at this
      constructor
      · push_cast; linarith
      · push_cast; linarith [hlt1 i]
  have hfract : ∀ i : Fin (n + 2), Int.fract (x i) = x i + (if i.val < r0 then 1 else 0) := by
    intro i
    rw [← Int.self_sub_floor, hfloor i]
    split_ifs <;> push_cast <;> ring
  have hr : (-(∑ i, Int.floor (x i))).toNat = r0 := by
    have : ∑ i, Int.floor (x i) = -(r0 : ℤ) := by
      simp only [hfloor]
      have hc := count_lt n r0 (le_of_lt hr0N)
      have : ∑ i : Fin (n + 2), (if i.val < r0 then (-1 : ℤ) else 0) =
          -∑ i : Fin (n + 2), (if i.val < r0 then (1 : ℤ) else 0) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> simp
      rw [this, hc]
    rw [this, neg_neg]
    simp
  -- rotation permutation
  let rotP : Fin (n + 2) → Fin (n + 2) := fun k =>
    if h : k.val + r0 < n + 2 then ⟨k.val + r0, h⟩ else ⟨k.val + r0 - (n + 2), by omega⟩
  have hrotPv : ∀ k : Fin (n + 2), (rotP k).val =
      if k.val + r0 < n + 2 then k.val + r0 else k.val + r0 - (n + 2) := by
    intro k
    by_cases h : k.val + r0 < n + 2
    · simp only [rotP, dif_pos h, if_pos h]
    · simp only [rotP, dif_neg h, if_neg h]
  have hrotP_inj : Function.Injective rotP := by
    intro a b hab
    have h1 := hrotPv a
    have h2 := hrotPv b
    rw [hab] at h1
    apply Fin.ext
    have ha := a.2
    have hb := b.2
    split_ifs at h1 h2 <;> omega
  let rotPE : Equiv.Perm (Fin (n + 2)) :=
    Equiv.ofBijective rotP (Finite.injective_iff_bijective.1 hrotP_inj)
  let g : Fin (n + 2) → ℚ := fun k => Int.fract (x (rotP k))
  have hgv : ∀ k : Fin (n + 2), g k = x (rotP k) + (if k.val + r0 < n + 2 then 0 else 1) := by
    intro k
    show Int.fract (x (rotP k)) = _
    rw [hfract]
    have := hrotPv k
    by_cases h : k.val + r0 < n + 2
    · rw [if_neg (show ¬ (rotP k).val < r0 by rw [this, if_pos h]; omega), if_pos h]
    · rw [if_pos (show (rotP k).val < r0 by rw [this, if_neg h]; omega), if_neg h]
  have hgmono : ∀ a b : Fin (n + 2), a ≤ b → g a ≤ g b := by
    intro a b hab
    have hab' : a.val ≤ b.val := hab
    rw [hgv, hgv]
    have ha := hrotPv a
    have hb := hrotPv b
    by_cases h1 : a.val + r0 < n + 2
    · by_cases h2 : b.val + r0 < n + 2
      · rw [if_pos h1, if_pos h2]
        have := hsort (rotP a) (rotP b) (by
          show (rotP a).val ≤ (rotP b).val
          rw [ha, hb, if_pos h1, if_pos h2]; omega)
        linarith
      · rw [if_pos h1, if_neg h2]
        have := hhi (rotP a)
        have := hlo (rotP b)
        linarith
    · have h2 : ¬ b.val + r0 < n + 2 := by omega
      rw [if_neg h1, if_neg h2]
      have := hsort (rotP a) (rotP b) (by
        show (rotP a).val ≤ (rotP b).val
        rw [ha, hb, if_neg h1, if_neg h2]; omega)
      linarith
  have hsorted : List.insertionSort (· ≤ ·) (List.ofFn fun i => Int.fract (x i)) = List.ofFn g := by
    apply List.Perm.eq_of_sortedLE List.sortedLE_insertionSort
    · rw [List.sortedLE_iff_getElem_le_getElem_of_le]
      intro i j hi hj hij
      simp only [List.getElem_ofFn]
      exact hgmono _ _ hij
    · exact (List.perm_insertionSort _ _).trans
        (rotPE.ofFn_comp_perm (fun i => Int.fract (x i))).symm
  funext i
  simp only [reduceA, hsorted, hr]
  by_cases h : i.val < r0
  · rw [if_pos h, getD_ofFn g (n + 2 - r0 + i.val) (by omega), hgv]
    have hk : ¬ ((n + 2 - r0 + i.val) + r0 < n + 2) := by omega
    simp only [Fin.val_mk, if_neg hk]
    have : rotP ⟨n + 2 - r0 + i.val, by omega⟩ = i := by
      apply Fin.ext
      rw [hrotPv]
      simp only [Fin.val_mk, if_neg hk]
      omega
    rw [this]
    ring
  · rw [if_neg h, getD_ofFn g (i.val - r0) (by omega), hgv]
    have hk : (i.val - r0) + r0 < n + 2 := by omega
    simp only [Fin.val_mk, if_pos hk]
    have : rotP ⟨i.val - r0, by omega⟩ = i := by
      apply Fin.ext
      rw [hrotPv]
      simp only [Fin.val_mk, if_pos hk]
      omega
    rw [this]
    ring

theorem alcove_zero : inAlcoveA n (0 : Fin (n + 2) → ℚ) := by
  refine ⟨?_, fun i j _ => le_refl _, ?_⟩
  · show ∑ i : Fin (n + 2), (0 : Fin (n + 2) → ℚ) i = 0
    simp
  · simp

theorem part2 :
    (∀ x : Fin (n + 2) → ℚ, sumZero n x →
        inAlcoveA n (reduceA n x) ∧ affWeylEquivA n x (reduceA n x)) ∧
      (∀ x y : Fin (n + 2) → ℚ,
        inAlcoveA n x → inAlcoveA n y → affWeylEquivA n x y → x = y) ∧
      (∀ x : Fin (n + 2) → ℚ, inAlcoveA n x →
        (∀ k : ℤ, inAlcoveA n (powerA n k x) ∧
          affWeylEquivA n (fun i => (k : ℚ) * x i) (powerA n k x)) ∧
        powerA n 1 x = x ∧
        powerA n 0 x = 0 ∧
        (∀ m k : ℤ, powerA n (m * k) x = powerA n m (powerA n k x)) ∧
        (∀ d : ℕ, 0 < d → (∀ i : Fin (n + 2), ∃ z : ℤ, (d : ℚ) * x i = z) →
          (∀ k : ℤ, powerA n (k + (d : ℤ)) x = powerA n k x) ∧
          powerA n (d : ℤ) x = 0)) := by
  refine ⟨fun x hx => reduce_spec n x hx, fun x y hx hy hxy => ?_, fun x hx => ?_⟩
  · calc x = reduceA n x := (fixed n x hx).symm
      _ = reduceA n y := (reduce_congr n x y hxy).symm
      _ = y := fixed n y hy
  · have hx0 : ∑ i, x i = 0 := hx.1
    have hsz : ∀ k : ℤ, sumZero n (fun i => (k : ℚ) * x i) := by
      intro k
      show ∑ i, (k : ℚ) * x i = 0
      rw [← Finset.mul_sum, hx0, mul_zero]
    refine ⟨fun k => reduce_spec n _ (hsz k), ?_, ?_, ?_, ?_⟩
    · show reduceA n (fun i => ((1 : ℤ) : ℚ) * x i) = x
      have : (fun i => ((1 : ℤ) : ℚ) * x i) = x := by
        funext i
        simp
      rw [this]
      exact fixed n x hx
    · show reduceA n (fun i => ((0 : ℤ) : ℚ) * x i) = 0
      have : (fun i => ((0 : ℤ) : ℚ) * x i) = (0 : Fin (n + 2) → ℚ) := by
        funext i
        simp
      rw [this]
      exact fixed n 0 (alcove_zero n)
    · intro m k
      have e1 : affWeylEquivA n (fun i => (k : ℚ) * x i) (powerA n k x) :=
        (reduce_spec n _ (hsz k)).2
      have e2 := equiv_smul n m _ _ e1
      show reduceA n (fun i => ((m * k : ℤ) : ℚ) * x i) =
        reduceA n (fun i => (m : ℚ) * powerA n k x i)
      rw [reduce_congr n _ _ e2]
      congr 1
      funext i
      push_cast
      ring
    · intro d hd hdx
      choose zz hzz using hdx
      have hzsum : ∑ i, zz i = 0 := by
        have : ((∑ i, zz i : ℤ) : ℚ) = 0 := by
          push_cast
          simp only [← hzz]
          rw [← Finset.mul_sum, hx0, mul_zero]
        exact_mod_cast this
      constructor
      · intro k
        have e : affWeylEquivA n (fun i => (k : ℚ) * x i)
            (fun i => ((k + (d : ℤ) : ℤ) : ℚ) * x i) := by
          refine ⟨Equiv.refl _, zz, hzsum, fun i => ?_⟩
          show ((k + (d : ℤ) : ℤ) : ℚ) * x i = (k : ℚ) * x i + (zz i : ℚ)
          rw [← hzz i]
          push_cast
          ring
        exact reduce_congr n _ _ e
      · have e : affWeylEquivA n (0 : Fin (n + 2) → ℚ) (fun i => ((d : ℤ) : ℚ) * x i) := by
          refine ⟨Equiv.refl _, zz, hzsum, fun i => ?_⟩
          show ((d : ℤ) : ℚ) * x i = (0 : Fin (n + 2) → ℚ) i + (zz i : ℚ)
          rw [← hzz i]
          push_cast
          simp
        show reduceA n (fun i => ((d : ℤ) : ℚ) * x i) = 0
        rw [reduce_congr n _ _ e]
        exact fixed n 0 (alcove_zero n)

end D226
end OMA.S_mo_350085

theorem OMA.solution : type_of% @OMA.S_mo_350085.main :=
  ⟨OMA.S_mo_350085.D226.part1, fun n => OMA.S_mo_350085.D226.part2 n⟩
