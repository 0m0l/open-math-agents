import OMAStatements.S_mo_191486
import Mathlib

namespace OMA.W6106

open Filter MeasureTheory Set Topology

theorem step_abs (z : UnitAddCircle) : |OMA.S_mo_191486.step z| ≤ 1 := by
  unfold OMA.S_mo_191486.step
  split_ifs <;> norm_num

theorem memH (y : ℝ) :
    ((y : UnitAddCircle) ∈ Metric.closedBall ((1 / 4 : ℝ) : UnitAddCircle) (1 / 4)) ↔
      ∃ n : ℤ, |y - (1 / 4 + n)| ≤ 1 / 4 := by
  have h := Set.ext_iff.mp
    (AddCircle.coe_real_preimage_closedBall_eq_iUnion (p := (1 : ℝ)) (1 / 4) (1 / 4)) y
  simp only [mem_preimage, mem_iUnion, Metric.mem_closedBall, Real.dist_eq, zsmul_eq_mul,
    mul_one] at h
  exact h

theorem stepG (c : ℤ) (u : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 1 / 2) :
    OMA.S_mo_191486.step (((c : ℝ) + u : ℝ) : UnitAddCircle) = 1 := by
  unfold OMA.S_mo_191486.step
  rw [if_pos]
  rw [memH]
  refine ⟨c, ?_⟩
  rw [abs_le]
  constructor <;> linarith

theorem stepB (c : ℤ) (u : ℝ) (h0 : 1 / 2 < u) (h1 : u < 1) :
    OMA.S_mo_191486.step (((c : ℝ) + u : ℝ) : UnitAddCircle) = -1 := by
  unfold OMA.S_mo_191486.step
  rw [if_neg]
  rw [memH]
  rintro ⟨n, hn⟩
  rw [abs_le] at hn
  rcases le_or_gt n c with h | h
  · have : (n : ℝ) ≤ c := by exact_mod_cast h
    linarith [hn.2]
  · have : (c : ℝ) + 1 ≤ n := by exact_mod_cast h
    linarith [hn.1]

theorem card_comp (Q : ℕ) (R : ℕ → ℕ) (hR : ∀ k < Q, R k < Q)
    (hinj : ∀ k < Q, ∀ k' < Q, R k = R k' → k = k') (p : ℕ → Prop) [DecidablePred p] :
    ((Finset.range Q).filter (fun k => p (R k))).card = ((Finset.range Q).filter p).card := by
  have hinj' : Set.InjOn R (Finset.range Q : Set ℕ) := by
    intro k hk k' hk' h
    simp only [Finset.coe_range, Set.mem_Iio] at hk hk'
    exact hinj k hk k' hk' h
  have himg : (Finset.range Q).image R = Finset.range Q := by
    apply Finset.eq_of_subset_of_card_le
    · intro j hj
      simp only [Finset.mem_image, Finset.mem_range] at hj ⊢
      obtain ⟨k, hk, rfl⟩ := hj
      exact hR k hk
    · rw [Finset.card_image_of_injOn hinj']
  conv_rhs => rw [← himg]
  rw [Finset.filter_image, Finset.card_image_of_injOn]
  intro k hk k' hk' h
  simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hk hk'
  exact hinj k hk.1 k' hk'.1 h

theorem sum_part (Q : ℕ) (s : ℕ → ℝ) (hs : ∀ k < Q, |s k| ≤ 1) (p : ℕ → Prop) [DecidablePred p] :
    |∑ k ∈ (Finset.range Q).filter p, s k| ≤ ((Finset.range Q).filter p).card := by
  calc _ ≤ ∑ k ∈ (Finset.range Q).filter p, |s k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ (Finset.range Q).filter p, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_range] at hk
        exact hs k hk.1
    _ = _ := by simp

theorem count_core (Q : ℕ) (R : ℕ → ℕ) (hR : ∀ k < Q, R k < Q)
    (hinj : ∀ k < Q, ∀ k' < Q, R k = R k' → k = k') (s : ℕ → ℝ) (hs : ∀ k < Q, |s k| ≤ 1)
    (hG : ∀ k < Q, 1 ≤ R k → 2 * R k + 4 ≤ Q → s k = 1)
    (hB : ∀ k < Q, Q + 2 ≤ 2 * R k → R k + 2 ≤ Q → s k = -1) :
    |∑ k ∈ Finset.range Q, s k| ≤ 8 := by
  -- good part
  have cA := card_comp Q R hR hinj (fun j => 1 ≤ j ∧ 2 * j + 4 ≤ Q)
  have cB := card_comp Q R hR hinj (fun j => Q + 2 ≤ 2 * j ∧ j + 2 ≤ Q)
  have lA : Q / 2 - 2 ≤ ((Finset.range Q).filter (fun j => 1 ≤ j ∧ 2 * j + 4 ≤ Q)).card := by
    have : Finset.Icc 1 (Q / 2 - 2) ⊆ (Finset.range Q).filter (fun j => 1 ≤ j ∧ 2 * j + 4 ≤ Q) := by
      intro j hj
      simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range] at hj ⊢
      omega
    have h2 := Finset.card_le_card this
    simp only [Nat.card_Icc] at h2
    omega
  have lB : Q - 2 + 1 - (Q / 2 + 2) ≤
      ((Finset.range Q).filter (fun j => Q + 2 ≤ 2 * j ∧ j + 2 ≤ Q)).card := by
    have : Finset.Icc (Q / 2 + 2) (Q - 2) ⊆
        (Finset.range Q).filter (fun j => Q + 2 ≤ 2 * j ∧ j + 2 ≤ Q) := by
      intro j hj
      simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range] at hj ⊢
      omega
    have h2 := Finset.card_le_card this
    simp only [Nat.card_Icc] at h2
    exact h2
  set A := (Finset.range Q).filter (fun k => 1 ≤ R k ∧ 2 * R k + 4 ≤ Q) with hAdef
  set A' := (Finset.range Q).filter (fun k => ¬ (1 ≤ R k ∧ 2 * R k + 4 ≤ Q)) with hA'def
  set B := (Finset.range Q).filter (fun k => Q + 2 ≤ 2 * R k ∧ R k + 2 ≤ Q) with hBdef
  set B' := (Finset.range Q).filter (fun k => ¬ (Q + 2 ≤ 2 * R k ∧ R k + 2 ≤ Q)) with hB'def
  have cardA := Finset.card_filter_add_card_filter_not (s := Finset.range Q)
    (fun k => 1 ≤ R k ∧ 2 * R k + 4 ≤ Q)
  have cardB := Finset.card_filter_add_card_filter_not (s := Finset.range Q)
    (fun k => Q + 2 ≤ 2 * R k ∧ R k + 2 ≤ Q)
  rw [← hAdef, ← hA'def, Finset.card_range] at cardA
  rw [← hBdef, ← hB'def, Finset.card_range] at cardB
  have sA := Finset.sum_filter_add_sum_filter_not (Finset.range Q)
    (fun k => 1 ≤ R k ∧ 2 * R k + 4 ≤ Q) s
  have sB := Finset.sum_filter_add_sum_filter_not (Finset.range Q)
    (fun k => Q + 2 ≤ 2 * R k ∧ R k + 2 ≤ Q) s
  rw [← hAdef, ← hA'def] at sA
  rw [← hBdef, ← hB'def] at sB
  have vA : ∑ k ∈ A, s k = A.card := by
    rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ))]
    · simp
    · intro k hk
      rw [hAdef, Finset.mem_filter, Finset.mem_range] at hk
      exact hG k hk.1 hk.2.1 hk.2.2
  have vB : ∑ k ∈ B, s k = -(B.card : ℝ) := by
    rw [Finset.sum_congr rfl (g := fun _ => (-1 : ℝ))]
    · simp
    · intro k hk
      rw [hBdef, Finset.mem_filter, Finset.mem_range] at hk
      exact hB k hk.1 hk.2.1 hk.2.2
  have eA' := sum_part Q s hs (fun k => ¬ (1 ≤ R k ∧ 2 * R k + 4 ≤ Q))
  have eB' := sum_part Q s hs (fun k => ¬ (Q + 2 ≤ 2 * R k ∧ R k + 2 ≤ Q))
  rw [← hA'def] at eA'
  rw [← hB'def] at eB'
  have nA : (Q : ℝ) ≤ 2 * A.card + 5 := by
    have : Q ≤ 2 * A.card + 5 := by omega
    exact_mod_cast this
  have nB : (Q : ℝ) ≤ 2 * B.card + 7 := by
    have : Q ≤ 2 * B.card + 7 := by omega
    exact_mod_cast this
  have cA' : (A.card : ℝ) + A'.card = Q := by exact_mod_cast cardA
  have cB' : (B.card : ℝ) + B'.card = Q := by exact_mod_cast cardB
  rw [abs_le] at eA' eB' ⊢
  constructor
  · linarith [eA'.1]
  · linarith [eB'.2]

theorem dk (α : ℝ) (Q : ℕ) (P : ℤ) (hQ : 0 < Q) (hcop : IsCoprime (Q : ℤ) P)
    (hδ : |(Q : ℝ) * α - P| < 1 / Q) (z : UnitAddCircle) :
    |∑ k ∈ Finset.range Q, OMA.S_mo_191486.step (z + (((k : ℝ) * α : ℝ) : UnitAddCircle))| ≤ 8 := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hQz : (0 : ℤ) < Q := by exact_mod_cast hQ
  set m : ℤ := ⌊(Q : ℝ) * x⌋ with hm
  have hθ0 : (0 : ℝ) ≤ (Q : ℝ) * x - m := by linarith [Int.floor_le ((Q : ℝ) * x)]
  have hθ1 : (Q : ℝ) * x - m < 1 := by linarith [Int.lt_floor_add_one ((Q : ℝ) * x)]
  set δ : ℝ := (Q : ℝ) * α - P with hδdef
  have hr0 : ∀ k : ℕ, 0 ≤ (m + (k : ℤ) * P) % (Q : ℤ) := fun k => Int.emod_nonneg _ hQz.ne'
  have hrQ : ∀ k : ℕ, (m + (k : ℤ) * P) % (Q : ℤ) < Q := fun k => Int.emod_lt_of_pos _ hQz
  have hdiv : ∀ k : ℕ, (Q : ℤ) * ((m + (k : ℤ) * P) / (Q : ℤ)) + (m + (k : ℤ) * P) % (Q : ℤ)
      = m + (k : ℤ) * P := fun k => Int.mul_ediv_add_emod _ _
  set R : ℕ → ℕ := fun k => ((m + (k : ℤ) * P) % (Q : ℤ)).toNat with hRdef
  set c : ℕ → ℤ := fun k => (m + (k : ℤ) * P) / (Q : ℤ) with hcdef
  have hRr : ∀ k, ((R k : ℕ) : ℤ) = (m + (k : ℤ) * P) % (Q : ℤ) :=
    fun k => Int.toNat_of_nonneg (hr0 k)
  have hR : ∀ k < Q, R k < Q := by
    intro k _
    have h1 := hRr k
    have h2 := hrQ k
    omega
  have hinj : ∀ k < Q, ∀ k' < Q, R k = R k' → k = k' := by
    intro k hk k' hk' he
    have he' : (m + (k : ℤ) * P) % (Q : ℤ) = (m + (k' : ℤ) * P) % (Q : ℤ) := by
      rw [← hRr, ← hRr, he]
    have hd := Int.ModEq.dvd (n := (Q : ℤ)) he'
    have e : (m + (k' : ℤ) * P) - (m + (k : ℤ) * P) = ((k' : ℤ) - k) * P := by ring
    rw [e] at hd
    have hd2 := hcop.dvd_of_dvd_mul_right hd
    have := Int.eq_zero_of_abs_lt_dvd hd2 (by rw [abs_lt]; constructor <;> omega)
    omega
  have hkδ : ∀ k : ℕ, k < Q → |(k : ℝ) * δ| < 1 := by
    intro k hk
    rw [abs_mul, Nat.abs_cast]
    calc (k : ℝ) * |δ| ≤ Q * |δ| :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) (abs_nonneg _)
      _ < Q * (1 / Q) := mul_lt_mul_of_pos_left hδ hQr
      _ = 1 := by field_simp
  have hx : ∀ k : ℕ, x + k * α = (c k : ℝ) + ((R k : ℝ) + (((Q : ℝ) * x - m) + k * δ)) / Q := by
    intro k
    have h2 : (Q : ℝ) * (c k : ℝ) + (R k : ℝ) = m + k * P := by
      have h1 := congrArg (fun t : ℤ => (t : ℝ)) (hdiv k)
      have h3 := congrArg (fun t : ℤ => (t : ℝ)) (hRr k)
      simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast] at h1 h3
      simp only [hcdef]
      linarith
    have : ((R k : ℝ) + (((Q : ℝ) * x - m) + k * δ)) / Q = x + k * α - c k := by
      rw [div_eq_iff hQr.ne', hδdef]
      linear_combination h2
    linarith
  apply count_core Q R hR hinj _ (fun k _ => step_abs _)
  · intro k hk h1 h2
    show OMA.S_mo_191486.step (((x : ℝ) : UnitAddCircle) + (((k : ℝ) * α : ℝ) : UnitAddCircle)) = 1
    rw [← AddCircle.coe_add, hx k]
    have hk1 := abs_lt.mp (hkδ k hk)
    have h1' : (1 : ℝ) ≤ R k := by exact_mod_cast h1
    have h2' : (2 : ℝ) * R k + 4 ≤ Q := by exact_mod_cast h2
    apply stepG
    · apply div_nonneg _ hQr.le
      linarith
    · rw [div_le_iff₀ hQr]
      linarith
  · intro k hk h1 h2
    show OMA.S_mo_191486.step (((x : ℝ) : UnitAddCircle) + (((k : ℝ) * α : ℝ) : UnitAddCircle)) = -1
    rw [← AddCircle.coe_add, hx k]
    have hk1 := abs_lt.mp (hkδ k hk)
    have h1' : (Q : ℝ) + 2 ≤ 2 * R k := by exact_mod_cast h1
    have h2' : (R k : ℝ) + 2 ≤ Q := by exact_mod_cast h2
    apply stepB
    · rw [lt_div_iff₀ hQr]
      linarith
    · rw [div_lt_iff₀ hQr]
      linarith


theorem fin_den (ξ : ℝ) (d : ℕ) : {r : ℚ | r.den = d ∧ |ξ - r| < 1}.Finite := by
  refine ((Set.finite_Icc (⌊ξ * d⌋ - d) (⌈ξ * d⌉ + d)).image (fun n : ℤ => (n : ℚ) / d)).subset ?_
  rintro r ⟨hd, hr⟩
  have hdpos : (0 : ℝ) < d := by rw [← hd]; exact_mod_cast r.pos
  have hcast : (r : ℝ) = r.num / d := by rw [Rat.cast_def, hd]
  rw [hcast, abs_lt] at hr
  have h1 : (r.num : ℝ) < ξ * d + d := by
    have : (r.num : ℝ) / d < ξ + 1 := by linarith [hr.1]
    rw [div_lt_iff₀ hdpos] at this
    linarith
  have h2 : ξ * d - d < (r.num : ℝ) := by
    have : ξ - 1 < (r.num : ℝ) / d := by linarith [hr.2]
    rw [lt_div_iff₀ hdpos] at this
    linarith
  refine ⟨r.num, ⟨?_, ?_⟩, ?_⟩
  · have hf := Int.floor_le (ξ * d)
    have h : ((⌊ξ * d⌋ - d : ℤ) : ℝ) ≤ (r.num : ℝ) := by push_cast; linarith
    exact_mod_cast h
  · have hc := Int.le_ceil (ξ * d)
    have h : (r.num : ℝ) ≤ ((⌈ξ * d⌉ + d : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast h
  · simp only
    rw [← hd]
    exact Rat.num_div_den r

theorem good_rat (α : ℝ) (hα : Irrational α) (D : ℕ) :
    ∃ Q : ℕ, D < Q ∧ ∃ P : ℤ, IsCoprime (Q : ℤ) P ∧ |(Q : ℝ) * α - P| < 1 / Q := by
  by_contra h
  push Not at h
  apply Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational hα
  refine (Set.Finite.biUnion (Set.finite_Iic D) (fun d _ => fin_den α d)).subset ?_
  intro r hr
  simp only [Set.mem_ofPred_eq] at hr
  simp only [Set.mem_iUnion, Set.mem_Iic, Set.mem_ofPred_eq, exists_prop]
  have hQr : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  have hcop : IsCoprime (r.den : ℤ) r.num := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    show Nat.gcd ((r.den : ℤ).natAbs) r.num.natAbs = 1
    rw [Int.natAbs_natCast]
    exact r.reduced.symm
  have key : |(r.den : ℝ) * α - r.num| < 1 / r.den := by
    have e : (r.den : ℝ) * α - r.num = r.den * (α - r) := by
      rw [Rat.cast_def]
      field_simp
    rw [e, abs_mul, abs_of_pos hQr]
    calc (r.den : ℝ) * |α - r| < r.den * (1 / (r.den : ℝ) ^ 2) := mul_lt_mul_of_pos_left hr hQr
      _ = 1 / r.den := by field_simp
  refine ⟨r.den, ?_, rfl, ?_⟩
  · by_contra hD
    push Not at hD
    exact absurd key (not_lt.mpr (h r.den hD r.num hcop))
  · have h1 : (1 : ℝ) ≤ r.den := by exact_mod_cast r.pos
    calc |α - r| < 1 / (r.den : ℝ) ^ 2 := hr
      _ ≤ 1 := by
        rw [div_le_one (by positivity)]
        nlinarith

theorem ord_tail (α : ℝ) (Q : ℕ) (P : ℤ) (hQ : 0 < Q) (hcop : IsCoprime (Q : ℤ) P)
    (hδ : |(Q : ℝ) * α - P| < 1 / Q) (z : UnitAddCircle) (s : ℝ) (hs : (Q : ℝ) ≤ s) :
    |OMA.S_mo_191486.ordinate α z s| ≤ 9 + (s - Q) := by
  unfold OMA.S_mo_191486.ordinate
  have hs0 : (0 : ℝ) ≤ s := le_trans (Nat.cast_nonneg _) hs
  have hQs : Q ≤ ⌊s⌋₊ + 1 := by have := Nat.le_floor hs; omega
  rw [← Finset.sum_range_add_sum_Ico _ hQs]
  have h1 : ∑ k ∈ Finset.range Q, max 0 (min 1 (s - (k : ℝ))) *
      OMA.S_mo_191486.step (z + (((k : ℝ) * α : ℝ) : UnitAddCircle)) =
      ∑ k ∈ Finset.range Q, OMA.S_mo_191486.step (z + (((k : ℝ) * α : ℝ) : UnitAddCircle)) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    have : (k : ℝ) + 1 ≤ Q := by exact_mod_cast hk
    rw [min_eq_left (by linarith), max_eq_right (by norm_num), one_mul]
  rw [h1]
  have h2 := dk α Q P hQ hcop hδ z
  have h3 : |∑ k ∈ Finset.Ico Q (⌊s⌋₊ + 1), max 0 (min 1 (s - (k : ℝ))) *
      OMA.S_mo_191486.step (z + (((k : ℝ) * α : ℝ) : UnitAddCircle))| ≤
      ((⌊s⌋₊ + 1 - Q : ℕ) : ℝ) := by
    calc _ ≤ ∑ k ∈ Finset.Ico Q (⌊s⌋₊ + 1), |max 0 (min 1 (s - (k : ℝ))) *
          OMA.S_mo_191486.step (z + (((k : ℝ) * α : ℝ) : UnitAddCircle))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Ico Q (⌊s⌋₊ + 1), (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro k _
          rw [abs_mul]
          have hb := step_abs (z + (((k : ℝ) * α : ℝ) : UnitAddCircle))
          have h0 : |max 0 (min 1 (s - (k : ℝ)))| ≤ 1 := by
            rw [abs_le]
            constructor
            · exact le_trans (by norm_num) (le_max_left _ _)
            · exact max_le (by norm_num) (min_le_left _ _)
          calc _ ≤ (1 : ℝ) * 1 := mul_le_mul h0 hb (abs_nonneg _) zero_le_one
            _ = 1 := one_mul 1
      _ = _ := by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
  rw [Nat.cast_sub hQs] at h3
  push_cast at h3
  have h4 := Nat.floor_le hs0
  rw [abs_le] at h2 h3 ⊢
  constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]

noncomputable def G (v : ℕ → ℝ) (s : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (⌊s⌋₊ + 1), max 0 (min 1 (s - (k : ℝ))) * v k

theorem G_eq (v : ℕ → ℝ) (s : ℝ) (M : ℕ) (hM : 0 < M) (hs : s < M) :
    G v s = ∑ k ∈ Finset.range M, max 0 (min 1 (s - (k : ℝ))) * v k := by
  unfold G
  apply Finset.sum_subset
  · intro k hk
    simp only [Finset.mem_range] at hk ⊢
    rcases le_or_gt 0 s with h0 | h0
    · have := (Nat.floor_lt h0).mpr hs
      omega
    · rw [Nat.floor_of_nonpos h0.le] at hk
      omega
  · intro k _ hk
    simp only [Finset.mem_range, not_lt] at hk
    have : s < k := by
      have h5 := Nat.lt_floor_add_one s
      have h6 : ((⌊s⌋₊ + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast hk
      push_cast at h6
      linarith
    rw [min_eq_right (by linarith), max_eq_left (by linarith), zero_mul]

theorem G_cont : Continuous (fun p : (ℕ → ℝ) × ℝ => G p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨v0, s0⟩
  have hM : s0 < ((⌊s0⌋₊ + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one s0
  have hc : Continuous (fun p : (ℕ → ℝ) × ℝ =>
      ∑ k ∈ Finset.range (⌊s0⌋₊ + 1), max 0 (min 1 (p.2 - (k : ℝ))) * p.1 k) := by
    apply continuous_finsetSum
    intro k _
    exact (continuous_const.max (continuous_const.min (continuous_snd.sub continuous_const))).mul
      ((continuous_apply k).comp continuous_fst)
  apply hc.continuousAt.congr
  have : {p : (ℕ → ℝ) × ℝ | p.2 < ((⌊s0⌋₊ + 1 : ℕ) : ℝ)} ∈ 𝓝 (v0, s0) :=
    (isOpen_lt continuous_snd continuous_const).mem_nhds hM
  filter_upwards [this] with p hp
  exact (G_eq p.1 p.2 _ (Nat.succ_pos _) hp).symm

theorem step_meas : Measurable OMA.S_mo_191486.step := by
  unfold OMA.S_mo_191486.step
  exact Measurable.ite Metric.isClosed_closedBall.measurableSet measurable_const measurable_const

theorem ord_zero (α : ℝ) (z : UnitAddCircle) : OMA.S_mo_191486.ordinate α z 0 = 0 := by
  unfold OMA.S_mo_191486.ordinate
  simp

theorem seq_exists (α : ℝ) (hα : Irrational α) (a : ℕ → ℝ) (ha_pos : ∀ N, 0 < a N)
    (ha_lim : Tendsto a atTop atTop) (t : ℝ) (ht : 0 ≤ t) (ε : ℝ) (hε : 0 < ε) :
    ∃ Ns : ℕ → ℕ, Tendsto Ns atTop atTop ∧ ∀ᶠ j in atTop, ∀ z : UnitAddCircle,
      |OMA.S_mo_191486.ordinate α z ((Ns j : ℝ) * t)| / a (Ns j) < ε := by
  rcases ht.eq_or_lt with h0 | hpos
  · refine ⟨id, tendsto_id, Eventually.of_forall (fun j z => ?_)⟩
    rw [← h0, mul_zero, ord_zero, abs_zero, zero_div]
    exact hε
  · choose Qf hQf Pf hcop hδ using good_rat α hα
    let Ns : ℕ → ℕ := fun j => ⌈(Qf j : ℝ) / t⌉₊
    have hNs : Tendsto Ns atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      refine ⟨⌈(b : ℝ) * t⌉₊, fun j hj => ?_⟩
      have h1 : (b : ℝ) * t ≤ j := le_trans (Nat.le_ceil _) (by exact_mod_cast hj)
      have h2 : (j : ℝ) < Qf j := by exact_mod_cast hQf j
      have h3 : (b : ℝ) ≤ (Qf j : ℝ) / t := by rw [le_div_iff₀ hpos]; linarith
      have h4 := le_trans h3 (Nat.le_ceil _)
      exact_mod_cast h4
    refine ⟨Ns, hNs, ?_⟩
    have ha2 := ha_lim.comp hNs
    filter_upwards [ha2.eventually_gt_atTop ((9 + t) / ε)] with j hj z
    simp only [Function.comp] at hj
    have hQpos : 0 < Qf j := lt_of_le_of_lt (Nat.zero_le j) (hQf j)
    have hlow : (Qf j : ℝ) ≤ Ns j * t := by
      have := Nat.le_ceil ((Qf j : ℝ) / t)
      rw [div_le_iff₀ hpos] at this
      exact this
    have hup : (Ns j : ℝ) * t < Qf j + t := by
      have := Nat.ceil_lt_add_one (div_nonneg (Nat.cast_nonneg (Qf j)) hpos.le)
      calc (Ns j : ℝ) * t < ((Qf j : ℝ) / t + 1) * t := mul_lt_mul_of_pos_right this hpos
        _ = Qf j + t := by field_simp
    have hb := ord_tail α (Qf j) (Pf j) hQpos (hcop j) (hδ j) z _ hlow
    have hapos := ha_pos (Ns j)
    rw [div_lt_iff₀ hapos]
    have : (9 + t) < ε * a (Ns j) := by rw [div_lt_iff₀ hε] at hj; linarith
    linarith

instance instLCIci : LocallyCompactSpace (Ici (0 : ℝ)) := isClosed_Ici.locallyCompactSpace

theorem aux : type_of% @OMA.S_mo_191486.main := by
  let _ : MeasurableSpace OMA.S_mo_191486.Path := OMA.S_mo_191486.instMeasurableSpacePath
  have : BorelSpace OMA.S_mo_191486.Path := ⟨rfl⟩
  intro α hα a ha_pos ha_lim
  let Φ : ℕ → C((ℕ → ℝ), OMA.S_mo_191486.Path) := fun N => ContinuousMap.curry
    ⟨fun p : (ℕ → ℝ) × Ici (0 : ℝ) => G p.1 ((N : ℝ) * (p.2 : ℝ)) / a N,
      (G_cont.comp (continuous_fst.prodMk
        (continuous_const.mul (continuous_subtype_val.comp continuous_snd)))).div_const _⟩
  let V : UnitAddCircle → (ℕ → ℝ) := fun z k =>
    OMA.S_mo_191486.step (z + (((k : ℝ) * α : ℝ) : UnitAddCircle))
  have hV : Measurable V := by
    apply measurable_pi_lambda
    intro k
    exact step_meas.comp (measurable_add_const _)
  have hBm : ∀ N, Measurable (fun z => Φ N (V z)) := fun N => (Φ N).continuous.measurable.comp hV
  refine ⟨fun N z => Φ N (V z), hBm, fun N z t => rfl, ?_⟩
  intro μ hμ
  have key : ∀ (t : Ici (0 : ℝ)) (ε : ℝ), 0 < ε →
      (μ : Measure OMA.S_mo_191486.Path) {f : OMA.S_mo_191486.Path | ε < |f t|} = 0 := by
    intro t ε hε
    have hU : IsOpen {f : OMA.S_mo_191486.Path | ε < |f t|} :=
      isOpen_lt continuous_const (continuous_eval_const t).abs
    obtain ⟨Ns, hNs, hev⟩ := seq_exists α hα a ha_pos ha_lim t t.2 ε hε
    have hlim2 := hμ.comp hNs
    have hle := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim2 hU
    refine le_antisymm (le_trans hle ?_) (by simp)
    apply Filter.liminf_le_of_frequently_le'
    apply Filter.Eventually.frequently
    filter_upwards [hev] with j hj
    have : (fun z => Φ (Ns j) (V z)) ⁻¹' {f : OMA.S_mo_191486.Path | ε < |f t|} = ∅ := by
      ext z
      simp only [mem_preimage, mem_setOf_eq, mem_empty_iff_false, iff_false, not_lt]
      show |G (V z) ((Ns j : ℝ) * (t : ℝ)) / a (Ns j)| ≤ ε
      rw [abs_div, abs_of_pos (ha_pos _)]
      exact (hj z).le
    have e := Measure.map_apply (μ := (volume : Measure UnitAddCircle)) (hBm (Ns j))
      hU.measurableSet
    rw [this, measure_empty] at e
    exact le_of_eq e
  have hnz : (μ : Measure OMA.S_mo_191486.Path) {f : OMA.S_mo_191486.Path | f ≠ 0} = 0 := by
    obtain ⟨T, hTc, hTeq⟩ := TopologicalSpace.isOpen_iUnion_countable
      (fun p : Ici (0 : ℝ) × ℕ => {f : OMA.S_mo_191486.Path | 1 / ((p.2 : ℝ) + 1) < |f p.1|})
      (fun p => isOpen_lt continuous_const (continuous_eval_const p.1).abs)
    have hsub : {f : OMA.S_mo_191486.Path | f ≠ 0} ⊆
        ⋃ p ∈ T, {f : OMA.S_mo_191486.Path | 1 / ((p.2 : ℝ) + 1) < |f p.1|} := by
      rw [hTeq]
      intro f hf
      simp only [mem_setOf_eq] at hf
      obtain ⟨t, ht⟩ : ∃ t, f t ≠ 0 := by
        by_contra h
        push Not at h
        exact hf (ContinuousMap.ext (fun t => by simpa using h t))
      obtain ⟨l, hl⟩ := exists_nat_one_div_lt (abs_pos.mpr ht)
      exact mem_iUnion.mpr ⟨(t, l), hl⟩
    apply measure_mono_null hsub
    rw [measure_biUnion_null_iff hTc]
    intro p _
    exact key p.1 _ (by positivity)
  ext s hs
  by_cases h0 : (0 : OMA.S_mo_191486.Path) ∈ s
  · rw [Measure.dirac_apply_of_mem h0]
    have : (μ : Measure OMA.S_mo_191486.Path) sᶜ = 0 := by
      apply measure_mono_null _ hnz
      intro f hf hf0
      exact hf (by rw [hf0]; exact h0)
    exact (prob_compl_eq_zero_iff hs).mp this
  · rw [Measure.dirac_apply' _ hs]
    simp only [Set.indicator, h0, if_false]
    apply measure_mono_null _ hnz
    intro f hf hf0
    exact h0 (by rw [← hf0]; exact hf)

end OMA.W6106

theorem OMA.solution : type_of% @OMA.S_mo_191486.main := OMA.W6106.aux
