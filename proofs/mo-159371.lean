import OMAStatements.S_mo_159371

open OMA.S_mo_159371 Matrix
open scoped Matrix

namespace OMA.P_mo_159371

/-! ### Basic properties of `parameter`, `embed`, `evenSeries`, and `oddSeries` -/

lemma parameter_ne_zero : parameter ≠ 0 := by
  intro h
  have h1 : parameter.coeff 1 = (0 : L).coeff 1 := congrArg (fun x : L => x.coeff 1) h
  simp [parameter] at h1

lemma parameter_mul_inv : parameter * parameter⁻¹ = 1 :=
  mul_inv_cancel₀ parameter_ne_zero

lemma parameter_inv_mul : parameter⁻¹ * parameter = 1 :=
  inv_mul_cancel₀ parameter_ne_zero

lemma parameter_inv : parameter⁻¹ = HahnSeries.single (-1 : ℤ) (1 : ℂ) := by
  apply mul_left_cancel₀ parameter_ne_zero
  rw [parameter_mul_inv]
  change (1 : L) = HahnSeries.single (1 : ℤ) (1 : ℂ) * HahnSeries.single (-1 : ℤ) (1 : ℂ)
  rw [HahnSeries.single_mul_single]
  simp

lemma coeff_parameter_mul (x : L) (n : ℤ) :
    (parameter * x).coeff n = x.coeff (n - 1) := by
  change (HahnSeries.single (1 : ℤ) (1 : ℂ) * x).coeff n = x.coeff (n - 1)
  rw [HahnSeries.coeff_single_mul]
  simp

lemma coeff_parameter_inv_mul (x : L) (n : ℤ) :
    (parameter⁻¹ * x).coeff n = x.coeff (n + 1) := by
  rw [parameter_inv, HahnSeries.coeff_single_mul]
  simp [sub_neg_eq_add]

lemma embed_coeff_even (x : L) (n : ℤ) : (embed x).coeff (2 * n) = x.coeff n := by
  change (HahnSeries.embDomain
    ⟨⟨doubling, _⟩, _⟩ x).coeff (doubling n) = x.coeff n
  exact HahnSeries.embDomain_coeff

lemma embed_coeff_odd (x : L) (n : ℤ) (hn : n % 2 = 1) : (embed x).coeff n = 0 := by
  change (HahnSeries.embDomain
    ⟨⟨doubling, _⟩, _⟩ x).coeff n = 0
  apply HahnSeries.embDomain_notin_image_support
  rintro ⟨k, -, hk⟩
  change 2 * k = n at hk
  omega

lemma evenSeries_embed (x : L) : evenSeries (embed x) :=
  fun n hn => embed_coeff_odd x n hn

lemma embed_injective : Function.Injective embed := by
  intro x y h
  ext n
  have h1 := congrArg (fun z : L => z.coeff (2 * n)) h
  simpa [embed_coeff_even] using h1

lemma evenSeries_zero : evenSeries 0 := fun _ _ => rfl

lemma oddSeries_zero : oddSeries 0 := fun _ _ => rfl

lemma evenSeries_add {x y : L} (hx : evenSeries x) (hy : evenSeries y) :
    evenSeries (x + y) := by
  intro n hn
  simp [hx n hn, hy n hn]

lemma oddSeries_add {x y : L} (hx : oddSeries x) (hy : oddSeries y) :
    oddSeries (x + y) := by
  intro n hn
  simp [hx n hn, hy n hn]

lemma evenSeries_neg {x : L} (hx : evenSeries x) : evenSeries (-x) := by
  intro n hn
  simp [hx n hn]

lemma oddSeries_neg {x : L} (hx : oddSeries x) : oddSeries (-x) := by
  intro n hn
  simp [hx n hn]

lemma oddSeries_parameter_mul {x : L} (hx : evenSeries x) : oddSeries (parameter * x) := by
  intro n hn
  rw [coeff_parameter_mul]
  exact hx (n - 1) (by omega)

lemma oddSeries_parameter_inv_mul {x : L} (hx : evenSeries x) : oddSeries (parameter⁻¹ * x) := by
  intro n hn
  rw [coeff_parameter_inv_mul]
  exact hx (n + 1) (by omega)

lemma evenSeries_parameter_mul {x : L} (hx : oddSeries x) : evenSeries (parameter * x) := by
  intro n hn
  rw [coeff_parameter_mul]
  exact hx (n - 1) (by omega)

lemma evenSeries_parameter_inv_mul {x : L} (hx : oddSeries x) : evenSeries (parameter⁻¹ * x) := by
  intro n hn
  rw [coeff_parameter_inv_mul]
  exact hx (n + 1) (by omega)

lemma exists_embed_of_evenSeries {x : L} (hx : evenSeries x) : ∃ y : L, embed y = x := by
  let y : L :=
    { coeff := fun n => x.coeff (2 * n)
      isPWO_support' := by
        rw [Set.isPWO_iff_exists_monotone_subseq]
        intro f hf
        have hf2 : ∀ k, 2 * f k ∈ x.support := fun k => hf k
        obtain ⟨φ, hmono⟩ := Set.isPWO_iff_exists_monotone_subseq.mp x.isPWO_support
          (fun k => 2 * f k) hf2
        refine ⟨φ, fun i j hij => ?_⟩
        have hle := hmono hij
        dsimp only [Function.comp_apply] at hle ⊢
        omega }
  refine ⟨y, ?_⟩
  ext n
  by_cases hpar : n % 2 = 0
  · have hn : n = 2 * (n / 2) := by omega
    rw [hn, embed_coeff_even]
  · have hpar1 : n % 2 = 1 := by omega
    rw [embed_coeff_odd y n hpar1, hx n hpar1]

lemma exists_mul_embed_of_oddSeries {x : L} (hx : oddSeries x) :
    ∃ y : L, parameter * embed y = x := by
  obtain ⟨y, hy⟩ := exists_embed_of_evenSeries (evenSeries_parameter_inv_mul hx)
  refine ⟨y, ?_⟩
  rw [hy, ← mul_assoc, parameter_mul_inv, one_mul]

lemma exists_inv_mul_embed_of_oddSeries {x : L} (hx : oddSeries x) :
    ∃ y : L, parameter⁻¹ * embed y = x := by
  obtain ⟨y, hy⟩ := exists_embed_of_evenSeries (evenSeries_parameter_mul hx)
  refine ⟨y, ?_⟩
  rw [hy, ← mul_assoc, parameter_inv_mul, one_mul]

lemma evenSeries_mul_even {x y : L} (hx : evenSeries x) (hy : evenSeries y) :
    evenSeries (x * y) := by
  obtain ⟨a, rfl⟩ := exists_embed_of_evenSeries hx
  obtain ⟨b, rfl⟩ := exists_embed_of_evenSeries hy
  rw [← map_mul]
  exact evenSeries_embed (a * b)

lemma evenSeries_mul_odd {x y : L} (hx : evenSeries x) (hy : oddSeries y) :
    oddSeries (x * y) := by
  obtain ⟨a, rfl⟩ := exists_embed_of_evenSeries hx
  obtain ⟨b, rfl⟩ := exists_mul_embed_of_oddSeries hy
  rw [show embed a * (parameter * embed b) = parameter * embed (a * b) by rw [map_mul]; ring]
  exact oddSeries_parameter_mul (evenSeries_embed (a * b))

lemma oddSeries_mul_even {x y : L} (hx : oddSeries x) (hy : evenSeries y) :
    oddSeries (x * y) := by
  rw [mul_comm]
  exact evenSeries_mul_odd hy hx

lemma oddSeries_mul_odd {x y : L} (hx : oddSeries x) (hy : oddSeries y) :
    evenSeries (x * y) := by
  obtain ⟨a, rfl⟩ := exists_mul_embed_of_oddSeries hx
  obtain ⟨b, rfl⟩ := exists_inv_mul_embed_of_oddSeries hy
  have h : parameter * embed a * (parameter⁻¹ * embed b) = embed (a * b) := by
    rw [map_mul]
    calc
      parameter * embed a * (parameter⁻¹ * embed b)
          = (parameter * parameter⁻¹) * (embed a * embed b) := by ring
      _ = embed a * embed b := by rw [parameter_mul_inv, one_mul]
  rw [h]
  exact evenSeries_embed (a * b)

lemma embed_parameter : embed parameter = parameter ^ 2 := by
  ext n
  have hsq : (parameter ^ 2 : L) = HahnSeries.single (2 : ℤ) (1 : ℂ) := by
    rw [sq]
    change HahnSeries.single (1 : ℤ) (1 : ℂ) * HahnSeries.single (1 : ℤ) (1 : ℂ) = _
    rw [HahnSeries.single_mul_single]
    simp
  rw [hsq]
  by_cases hn : n = 2
  · subst hn
    have := embed_coeff_even parameter 1
    simpa [parameter] using this
  · rw [HahnSeries.coeff_single_of_ne hn]
    by_cases hpar : n % 2 = 1
    · exact embed_coeff_odd parameter n hpar
    · have h2 : n = 2 * (n / 2) := by omega
      have hne : n / 2 ≠ 1 := by omega
      rw [h2, embed_coeff_even]
      exact HahnSeries.coeff_single_of_ne hne

/-! ### Lifting `SL₂(L)` and `sl₂(L)` into twisted matrices -/

noncomputable def liftMat (M : Mat) : Mat :=
  !![embed (M 0 0), parameter * embed (M 0 1);
     parameter⁻¹ * embed (M 1 0), embed (M 1 1)]

lemma twisted_liftMat (M : Mat) : twisted (liftMat M) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [liftMat] using evenSeries_embed (M 0 0)
  · simpa [liftMat] using oddSeries_parameter_mul (evenSeries_embed (M 0 1))
  · simpa [liftMat] using oddSeries_parameter_inv_mul (evenSeries_embed (M 1 0))
  · simpa [liftMat] using evenSeries_embed (M 1 1)

lemma liftMat_mul (M N : Mat) : liftMat (M * N) = liftMat M * liftMat N := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [liftMat, Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul]
  · field_simp [parameter_ne_zero]
  · ring
  · ring
  · field_simp [parameter_ne_zero]

lemma det_liftMat (M : Mat) : (liftMat M).det = embed M.det := by
  simp only [liftMat, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_sub, map_mul]
  calc
    embed (M 0 0) * embed (M 1 1) - parameter * embed (M 0 1) * (parameter⁻¹ * embed (M 1 0))
        = embed (M 0 0) * embed (M 1 1) -
            (parameter * parameter⁻¹) * (embed (M 0 1) * embed (M 1 0)) := by ring
    _ = embed (M 0 0) * embed (M 1 1) - embed (M 0 1) * embed (M 1 0) := by
          rw [parameter_mul_inv, one_mul]

lemma trace_liftMat (M : Mat) : (liftMat M).trace = embed M.trace := by
  simp [liftMat, Matrix.trace, Matrix.diag, Fin.sum_univ_two, map_add]

lemma exists_liftMat {A : Mat} (hA : twisted A) : ∃ M : Mat, liftMat M = A := by
  obtain ⟨h00, h01, h10, h11⟩ := hA
  obtain ⟨m00, hm00⟩ := exists_embed_of_evenSeries h00
  obtain ⟨m01, hm01⟩ := exists_mul_embed_of_oddSeries h01
  obtain ⟨m10, hm10⟩ := exists_inv_mul_embed_of_oddSeries h10
  obtain ⟨m11, hm11⟩ := exists_embed_of_evenSeries h11
  refine ⟨!![m00, m01; m10, m11], ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [liftMat, hm00, hm01, hm10, hm11]

noncomputable def repBase : OrbitLabel → Mat
  | .zero => 0
  | .nilpotent false => !![0, 0; 1, 0]
  | .nilpotent true => !![0, 0; parameter, 0]
  | .regular q _ => !![0, -q; 1, 0]

lemma liftMat_repBase (label : OrbitLabel) : liftMat (repBase label) = representative label := by
  cases label with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [liftMat, repBase, representative]
  | nilpotent odd =>
    cases odd <;>
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [liftMat, repBase, representative, embed_parameter, sq, ← mul_assoc,
          parameter_inv_mul]
  | regular q hq =>
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [liftMat, repBase, representative, map_neg]
    ring

lemma twistedOrbit_of_sl2 {M N P : Mat} (hP : P.det = 1) (hPM : P * M = N * P) :
    twistedOrbit (liftMat M) (liftMat N) := by
  refine ⟨liftMat P, twisted_liftMat P, ?_, ?_⟩
  · rw [det_liftMat, hP, map_one]
  · rw [← liftMat_mul, hPM, liftMat_mul]

/-! ### Square roots in `LaurentSeries ℂ` -/

lemma choose_one_eq_zero_of_two_le (n : ℕ) (hn : 2 ≤ n) : Ring.choose (1 : ℂ) n = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show (1 : ℂ) = 0 + 1 by norm_num, show 2 + k = (k + 1) + 1 by omega]
  rw [Ring.choose_succ_succ, Ring.choose_zero_succ, Ring.choose_zero_succ, add_zero]

lemma pow_one_orderTopSubOnePos (u : HahnSeries.orderTopSubOnePos ℤ ℂ) : u ^ (1 : ℂ) = u := by
  apply SetLike.coe_eq_coe.mp
  apply Units.val_inj.mp
  rw [HahnSeries.binomial_power]
  change (HahnSeries.SummableFamily.binomialFamily u.val.val (1 : ℂ)).hsum = u.val.val
  ext g
  rw [HahnSeries.SummableFamily.coeff_hsum]
  have hsupp : Function.support
      (fun n : ℕ => (HahnSeries.SummableFamily.binomialFamily u.val.val (1 : ℂ) n).coeff g) ⊆
      ({0, 1} : Finset ℕ) := by
    intro n hn
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    by_contra h
    push_neg at h
    have h2 : 2 ≤ n := by omega
    apply hn
    dsimp only
    rw [HahnSeries.SummableFamily.binomialFamily_apply u.property,
      choose_one_eq_zero_of_two_le n h2, zero_smul]
    rfl
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  rw [Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1)]
  rw [HahnSeries.SummableFamily.binomialFamily_apply u.property,
    HahnSeries.SummableFamily.binomialFamily_apply u.property]
  simp [Ring.choose_zero_right, Ring.choose_one_right]

lemma exists_sq_of_orderTop_sub_one_pos {x : L} (hx : 0 < (x - 1).orderTop) :
    ∃ y : L, y ^ 2 = x := by
  let u : HahnSeries.orderTopSubOnePos ℤ ℂ := HahnSeries.toOrderTopSubOnePos hx
  refine ⟨(u ^ ((1 / 2 : ℂ))).val.val, ?_⟩
  have hmul : (u ^ (1 / 2 : ℂ)) * (u ^ (1 / 2 : ℂ)) = u := by
    rw [← HahnSeries.pow_add]
    have hhalf : (1 / 2 : ℂ) + (1 / 2 : ℂ) = 1 := by norm_num
    rw [hhalf, pow_one_orderTopSubOnePos]
  have hval := congrArg (fun z : HahnSeries.orderTopSubOnePos ℤ ℂ => z.val.val) hmul
  simpa [sq, u] using hval

lemma order_mul_ne_zero {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    (x * y).order = x.order + y.order := by
  apply HahnSeries.order_mul_of_ne_zero
  exact mul_ne_zero (HahnSeries.leadingCoeff_ne_zero.mpr hx) (HahnSeries.leadingCoeff_ne_zero.mpr hy)

lemma order_inv_ne_zero {x : L} (hx : x ≠ 0) : x⁻¹.order = -x.order := by
  have hinv : x⁻¹ ≠ 0 := inv_ne_zero hx
  have h := order_mul_ne_zero hx hinv
  rw [mul_inv_cancel₀ hx, HahnSeries.order_one] at h
  omega

lemma order_neg_eq (x : L) : (-x).order = x.order := by
  by_cases hx : x = 0
  · simp [hx]
  · have h1 : (-1 : L) ≠ 0 := by norm_num
    have h := order_mul_ne_zero h1 hx
    have ho : (-1 : L).order = 0 := by
      have h1' : (-1 : L) = HahnSeries.single (0 : ℤ) (-1 : ℂ) := by
        ext n
        by_cases hn : n = 0 <;> simp [hn]
      rw [h1', HahnSeries.order_single (by norm_num : (-1 : ℂ) ≠ 0)]
    simpa [ho] using h

lemma exists_sq_of_even_order {x : L} (hx : x ≠ 0) (heven : x.order % 2 = 0) :
    ∃ y : L, y ^ 2 = x := by
  set k : ℤ := x.order / 2
  have hk : 2 * k = x.order := by omega
  set c : ℂ := x.leadingCoeff
  have hc : c ≠ 0 := HahnSeries.leadingCoeff_ne_zero.mpr hx
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq c (by norm_num : 0 < 2)
  set u : L := HahnSeries.single (-x.order) c⁻¹ * x
  have hu_ne : u ≠ 0 := by
    apply mul_ne_zero _ hx
    intro h0
    have hcoeff := congrArg (fun z : L => z.coeff (-x.order)) h0
    simp [inv_ne_zero hc] at hcoeff
  have hu_order : u.order = 0 := by
    rw [order_mul_ne_zero (by
      intro h0
      have hcoeff := congrArg (fun z : L => z.coeff (-x.order)) h0
      simp [inv_ne_zero hc] at hcoeff) hx,
      HahnSeries.order_single (inv_ne_zero hc), neg_add_cancel]
  have hu_orderTop : u.orderTop = 0 := by
    rw [HahnSeries.orderTop_of_ne_zero hu_ne, ← HahnSeries.order_of_ne hu_ne, hu_order]
    rfl
  have hu_lc : u.leadingCoeff = 1 := by
    rw [HahnSeries.leadingCoeff_mul, HahnSeries.leadingCoeff_of_single, inv_mul_cancel₀ hc]
  have hu_pos : 0 < (u - 1).orderTop :=
    (HahnSeries.orderTop_self_sub_one_pos_iff u).mpr ⟨hu_orderTop, hu_lc⟩
  obtain ⟨w, hw⟩ := exists_sq_of_orderTop_sub_one_pos hu_pos
  refine ⟨HahnSeries.single k s * w, ?_⟩
  rw [mul_pow, hw, sq, HahnSeries.single_mul_single, ← sq, hs, ← two_mul, hk]
  dsimp [u]
  rw [← mul_assoc, HahnSeries.single_mul_single, add_neg_cancel, mul_inv_cancel₀ hc]
  change (1 : L) * x = x
  rw [one_mul]

/-! ### Existence of an `SL₂(L)` orbit representative -/

lemma two_ne_zero : (2 : L) ≠ 0 := by
  intro h
  have h0 : (2 : L).coeff 0 = (0 : L).coeff 0 := congrArg (fun x : L => x.coeff 0) h
  have h2 : (2 : L).coeff 0 = (2 : ℂ) := by
    rw [show (2 : L) = 1 + 1 by norm_num]
    simp
    norm_num
  rw [h2] at h0
  simp at h0

lemma exists_quad_rep {a b c : L} (hq : -a ^ 2 - b * c ≠ 0) :
    ∃ p r : L, c * p ^ 2 - 2 * a * p * r - b * r ^ 2 = 1 := by
  set q : L := -a ^ 2 - b * c
  by_cases hc : c = 0
  · subst hc
    have ha : a ≠ 0 := by
      intro ha0
      apply hq
      simp [q, ha0]
    refine ⟨(-1 - b) / (2 * a), 1, ?_⟩
    have h2a : (2 : L) * a ≠ 0 := mul_ne_zero two_ne_zero ha
    have hmul : 2 * a * ((-1 - b) / (2 * a)) = -1 - b := mul_div_cancel₀ _ h2a
    calc
      0 * ((-1 - b) / (2 * a)) ^ 2 - 2 * a * ((-1 - b) / (2 * a)) * 1 - b * 1 ^ 2
          = -(2 * a * ((-1 - b) / (2 * a))) - b := by ring
      _ = -(-1 - b) - b := by rw [hmul]
      _ = 1 := by ring
  · by_cases hceven : c.order % 2 = 0
    · have hcinv_even : c⁻¹.order % 2 = 0 := by
        rw [order_inv_ne_zero hc]
        omega
      obtain ⟨x, hx⟩ := exists_sq_of_even_order (inv_ne_zero hc) hcinv_even
      refine ⟨x, 0, ?_⟩
      simp [hx, mul_inv_cancel₀ hc]
    · by_cases hqceven : (q / c).order % 2 = 0
      · have hcq_ne : c / q ≠ 0 := div_ne_zero hc hq
        have hcq_even : (c / q).order % 2 = 0 := by
          have h1 : (q / c)⁻¹ = c / q := inv_div q c
          rw [← h1, order_inv_ne_zero (div_ne_zero hq hc)]
          omega
        obtain ⟨y, hy⟩ := exists_sq_of_even_order hcq_ne hcq_even
        refine ⟨a / c * y, y, ?_⟩
        have hcalc : c * (a / c * y) ^ 2 - 2 * a * (a / c * y) * y - b * y ^ 2 =
            q / c * y ^ 2 := by
          dsimp [q]
          field_simp [hc]
          ring
        rw [hcalc, hy]
        field_simp [hc, hq]
      · have hq_even : q.order % 2 = 0 := by
          have hqc : (q / c).order = q.order - c.order := by
            rw [div_eq_mul_inv, order_mul_ne_zero hq (inv_ne_zero hc), order_inv_ne_zero hc]
            ring
          omega
        have hneg_ne : -(q / c ^ 2) ≠ 0 := neg_ne_zero.mpr (div_ne_zero hq (pow_ne_zero 2 hc))
        have hneg_even : (-(q / c ^ 2)).order % 2 = 0 := by
          rw [order_neg_eq, div_eq_mul_inv, order_mul_ne_zero hq (inv_ne_zero (pow_ne_zero 2 hc)),
            order_inv_ne_zero (pow_ne_zero 2 hc), sq, order_mul_ne_zero hc hc]
          omega
        obtain ⟨w, hw⟩ := exists_sq_of_even_order hneg_ne hneg_even
        have hw_ne : w ≠ 0 := by
          intro hw0
          apply hneg_ne
          rw [← hw, hw0, zero_pow (by norm_num)]
        set x : L := (1 + c⁻¹) / 2
        set y : L := (c⁻¹ - 1) / (2 * w)
        refine ⟨x + a / c * y, y, ?_⟩
        have h2 : (2 : L) ≠ 0 := two_ne_zero
        have hcalc : c * (x + a / c * y) ^ 2 - 2 * a * (x + a / c * y) * y - b * y ^ 2 =
            c * (x ^ 2 + q / c ^ 2 * y ^ 2) := by
          dsimp [q]
          field_simp [hc]
          ring
        have hq_eq : q / c ^ 2 = -w ^ 2 := by
          have := congrArg Neg.neg hw
          simpa using this.symm
        rw [hcalc, hq_eq]
        dsimp [x, y]
        field_simp [hc, hw_ne, h2]
        ring

lemma exists_sl2_orbit (M : Mat) (htr : M.trace = 0) :
    ∃ label : OrbitLabel, ∃ P : Mat, P.det = 1 ∧ P * repBase label = M * P := by
  set a : L := M 0 0
  set b : L := M 0 1
  set c : L := M 1 0
  have hd : M 1 1 = -a := by
    have h : M 0 0 + M 1 1 = 0 := by
      simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using htr
    exact eq_neg_of_add_eq_zero_right h
  have hM : M = !![a, b; c, -a] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a, b, c, hd]
  set q : L := -a ^ 2 - b * c
  by_cases hq : q = 0
  · by_cases hM0 : M = 0
    · refine ⟨.zero, 1, Matrix.det_one, ?_⟩
      simp [repBase, hM0]
    · by_cases hc : c = 0
      · have ha : a = 0 := by
          have h1 : a ^ 2 = 0 := by
            have : -a ^ 2 - b * c = 0 := hq
            rw [hc, mul_zero, sub_zero, neg_eq_zero] at this
            exact this
          exact sq_eq_zero_iff.mp h1
        have hb : b ≠ 0 := by
          intro hb0
          apply hM0
          rw [hM, ha, hb0, hc]
          apply Matrix.ext
          intro i j
          fin_cases i <;> fin_cases j <;> simp
        by_cases hbeven : (-b).order % 2 = 0
        · obtain ⟨u, hu⟩ := exists_sq_of_even_order (neg_ne_zero.mpr hb) hbeven
          have hu_ne : u ≠ 0 := by
            intro hu0
            apply neg_ne_zero.mpr hb
            rw [← hu, hu0, zero_pow (by norm_num)]
          refine ⟨.nilpotent false, !![0, u; -u⁻¹, 0], ?_, ?_⟩
          · simp [Matrix.det_fin_two]
            field_simp [hu_ne]
          · rw [hM, ha, hc]
            apply Matrix.ext
            intro i j
            fin_cases i <;> fin_cases j <;>
              simp [repBase, Matrix.mul_apply, Fin.sum_univ_two]
            have h1 : -b = u * u := by simpa [sq] using hu.symm
            field_simp [hu_ne]
            linear_combination -h1
        · have htb_ne : -(parameter⁻¹ * b) ≠ 0 :=
            neg_ne_zero.mpr (mul_ne_zero (inv_ne_zero parameter_ne_zero) hb)
          have htb_even : (-(parameter⁻¹ * b)).order % 2 = 0 := by
            rw [order_neg_eq, order_mul_ne_zero (inv_ne_zero parameter_ne_zero) hb,
              order_inv_ne_zero parameter_ne_zero]
            have hp_ord : parameter.order = 1 :=
              HahnSeries.order_single (by norm_num : (1 : ℂ) ≠ 0)
            have hb_ord : (-b).order = b.order := order_neg_eq b
            omega
          obtain ⟨u, hu⟩ := exists_sq_of_even_order htb_ne htb_even
          have hu_ne : u ≠ 0 := by
            intro hu0
            apply htb_ne
            rw [← hu, hu0, zero_pow (by norm_num)]
          refine ⟨.nilpotent true, !![0, u; -u⁻¹, 0], ?_, ?_⟩
          · simp [Matrix.det_fin_two]
            field_simp [hu_ne]
          · rw [hM, ha, hc]
            apply Matrix.ext
            intro i j
            fin_cases i <;> fin_cases j <;>
              simp [repBase, Matrix.mul_apply, Fin.sum_univ_two]
            have h1 : parameter * u ^ 2 = -b := by
              rw [hu]
              calc
                parameter * -(parameter⁻¹ * b) = -(parameter * parameter⁻¹ * b) := by ring
                _ = -b := by rw [parameter_mul_inv, one_mul]
            field_simp [hu_ne]
            linear_combination h1
      · have habc : a ^ 2 + b * c = 0 := by
          have : -a ^ 2 - b * c = 0 := hq
          linear_combination -this
        by_cases hceven : c.order % 2 = 0
        · obtain ⟨s, hs⟩ := exists_sq_of_even_order hc hceven
          have hs_ne : s ≠ 0 := by
            intro hs0
            apply hc
            rw [← hs, hs0, zero_pow (by norm_num)]
          refine ⟨.nilpotent false, !![s⁻¹, a / s; 0, s], ?_, ?_⟩
          · simp [Matrix.det_fin_two, inv_mul_cancel₀ hs_ne]
          · rw [hM]
            apply Matrix.ext
            intro i j
            fin_cases i <;> fin_cases j <;>
              simp [repBase, Matrix.mul_apply, Fin.sum_univ_two]
            · field_simp [hs_ne]
            · field_simp [hs_ne]
              linear_combination -habc - b * hs
            · field_simp [hs_ne]
              exact hs
            · field_simp [hs_ne]
              linear_combination a * hs
        · have htc_ne : parameter⁻¹ * c ≠ 0 :=
            mul_ne_zero (inv_ne_zero parameter_ne_zero) hc
          have htc_even : (parameter⁻¹ * c).order % 2 = 0 := by
            rw [order_mul_ne_zero (inv_ne_zero parameter_ne_zero) hc,
              order_inv_ne_zero parameter_ne_zero]
            have hp_ord : parameter.order = 1 :=
              HahnSeries.order_single (by norm_num : (1 : ℂ) ≠ 0)
            omega
          obtain ⟨s, hs⟩ := exists_sq_of_even_order htc_ne htc_even
          have hs_ne : s ≠ 0 := by
            intro hs0
            apply htc_ne
            rw [← hs, hs0, zero_pow (by norm_num)]
          have hps : parameter * s ^ 2 = c := by
            rw [hs, ← mul_assoc, parameter_mul_inv, one_mul]
          refine ⟨.nilpotent true, !![s⁻¹, a / (parameter * s); 0, s], ?_, ?_⟩
          · simp [Matrix.det_fin_two, inv_mul_cancel₀ hs_ne]
          · rw [hM]
            apply Matrix.ext
            intro i j
            fin_cases i <;> fin_cases j <;>
              simp [repBase, Matrix.mul_apply, Fin.sum_univ_two]
            · field_simp [parameter_ne_zero, hs_ne]
            · field_simp [parameter_ne_zero, hs_ne]
              linear_combination -habc - b * hps
            · field_simp [parameter_ne_zero, hs_ne]
              linear_combination hps
            · field_simp [parameter_ne_zero, hs_ne]
              linear_combination a * hps
  · obtain ⟨p, r, hpr⟩ := exists_quad_rep hq
    refine ⟨.regular q hq, !![p, a * p + b * r; r, c * p - a * r], ?_, ?_⟩
    · simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linear_combination hpr
    · rw [hM]
      apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [repBase, Matrix.mul_apply, Fin.sum_univ_two, q] <;> ring

/-! ### Uniqueness of the orbit label -/

noncomputable def adj2 (P : Mat) : Mat :=
  !![P 1 1, -P 0 1; -P 1 0, P 0 0]

lemma twisted_adj2 {P : Mat} (hP : twisted P) : twisted (adj2 P) := by
  obtain ⟨h00, h01, h10, h11⟩ := hP
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [adj2] using h11
  · simpa [adj2] using oddSeries_neg h01
  · simpa [adj2] using oddSeries_neg h10
  · simpa [adj2] using h00

lemma det_adj2 (P : Mat) : (adj2 P).det = P.det := by
  simp [adj2, Matrix.det_fin_two]
  ring

lemma adj2_mul_self {P : Mat} (hP : P.det = 1) : adj2 P * P = 1 := by
  have hd : P 0 0 * P 1 1 - P 0 1 * P 1 0 = 1 := by
    simpa [Matrix.det_fin_two] using hP
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [adj2, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination hd
  · ring
  · ring
  · linear_combination hd

lemma self_mul_adj2 {P : Mat} (hP : P.det = 1) : P * adj2 P = 1 := by
  have hd : P 0 0 * P 1 1 - P 0 1 * P 1 0 = 1 := by
    simpa [Matrix.det_fin_two] using hP
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [adj2, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination hd
  · ring
  · ring
  · linear_combination hd

lemma twisted_mul {P Q : Mat} (hP : twisted P) (hQ : twisted Q) : twisted (P * Q) := by
  obtain ⟨p00, p01, p10, p11⟩ := hP
  obtain ⟨q00, q01, q10, q11⟩ := hQ
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [Matrix.mul_apply, Fin.sum_univ_two] using
      evenSeries_add (evenSeries_mul_even p00 q00) (oddSeries_mul_odd p01 q10)
  · simpa [Matrix.mul_apply, Fin.sum_univ_two] using
      oddSeries_add (evenSeries_mul_odd p00 q01) (oddSeries_mul_even p01 q11)
  · simpa [Matrix.mul_apply, Fin.sum_univ_two] using
      oddSeries_add (oddSeries_mul_even p10 q00) (evenSeries_mul_odd p11 q10)
  · simpa [Matrix.mul_apply, Fin.sum_univ_two] using
      evenSeries_add (oddSeries_mul_odd p10 q01) (evenSeries_mul_even p11 q11)

lemma twistedOrbit_symm {A B : Mat} (h : twistedOrbit A B) : twistedOrbit B A := by
  obtain ⟨P, hPt, hPd, hPA⟩ := h
  refine ⟨adj2 P, twisted_adj2 hPt, by rw [det_adj2, hPd], ?_⟩
  calc
    adj2 P * B = adj2 P * B * (P * adj2 P) := by rw [self_mul_adj2 hPd, mul_one]
    _ = adj2 P * (B * P) * adj2 P := by simp [Matrix.mul_assoc]
    _ = adj2 P * (P * A) * adj2 P := by rw [hPA]
    _ = (adj2 P * P) * A * adj2 P := by simp [Matrix.mul_assoc]
    _ = A * adj2 P := by rw [adj2_mul_self hPd, one_mul]

lemma twistedOrbit_trans {A B C : Mat} (h1 : twistedOrbit A B) (h2 : twistedOrbit B C) :
    twistedOrbit A C := by
  obtain ⟨P, hPt, hPd, hPA⟩ := h1
  obtain ⟨Q, hQt, hQd, hQB⟩ := h2
  refine ⟨Q * P, twisted_mul hQt hPt, by rw [Matrix.det_mul, hQd, hPd, mul_one], ?_⟩
  calc
    Q * P * A = Q * (P * A) := by rw [Matrix.mul_assoc]
    _ = Q * (B * P) := by rw [hPA]
    _ = (Q * B) * P := by rw [Matrix.mul_assoc]
    _ = (C * Q) * P := by rw [hQB]
    _ = C * (Q * P) := by rw [Matrix.mul_assoc]

lemma det_eq_of_twistedOrbit {A B : Mat} (h : twistedOrbit A B) : A.det = B.det := by
  obtain ⟨P, -, hPd, hPA⟩ := h
  have h1 := congrArg Matrix.det hPA
  rw [Matrix.det_mul, Matrix.det_mul, hPd, one_mul, mul_one] at h1
  exact h1

lemma eq_zero_of_twistedOrbit_zero {B : Mat} (h : twistedOrbit 0 B) : B = 0 := by
  obtain ⟨P, -, hPd, hPA⟩ := h
  have h0 : B * P = 0 := by simpa using hPA.symm
  calc
    B = B * (P * adj2 P) := by rw [self_mul_adj2 hPd, mul_one]
    _ = (B * P) * adj2 P := by rw [Matrix.mul_assoc]
    _ = 0 := by rw [h0, zero_mul]

lemma det_representative (label : OrbitLabel) :
    (representative label).det =
      match label with
      | .zero => 0
      | .nilpotent _ => 0
      | .regular q _ => embed q := by
  rw [← liftMat_repBase, det_liftMat]
  cases label with
  | zero => simp [repBase]
  | nilpotent odd => cases odd <;> simp [repBase, Matrix.det_fin_two]
  | regular q hq => simp [repBase, Matrix.det_fin_two]

lemma not_twistedOrbit_nilpotent :
    ¬ twistedOrbit (representative (.nilpotent false)) (representative (.nilpotent true)) := by
  rintro ⟨P, hPt, hPd, hPA⟩
  have h00 : P 0 1 * parameter⁻¹ = 0 := by
    have := congrArg (fun M : Mat => M 0 0) hPA
    simpa [representative, Matrix.mul_apply, Fin.sum_univ_two] using this
  have hP01 : P 0 1 = 0 :=
    (mul_eq_zero.mp h00).resolve_right (inv_ne_zero parameter_ne_zero)
  have h10 : P 1 1 * parameter⁻¹ = parameter * P 0 0 := by
    have := congrArg (fun M : Mat => M 1 0) hPA
    simpa [representative, Matrix.mul_apply, Fin.sum_univ_two] using this
  have hP11 : P 1 1 = parameter ^ 2 * P 0 0 := by
    calc
      P 1 1 = (P 1 1 * parameter⁻¹) * parameter := by
        rw [mul_assoc, parameter_inv_mul, mul_one]
      _ = (parameter * P 0 0) * parameter := by rw [h10]
      _ = parameter ^ 2 * P 0 0 := by ring
  have hdet : P 0 0 * P 1 1 = 1 := by
    have : P 0 0 * P 1 1 - P 0 1 * P 1 0 = 1 := by
      simpa [Matrix.det_fin_two] using hPd
    simpa [hP01] using this
  have hsq : parameter ^ 2 * (P 0 0) ^ 2 = 1 := by
    rw [hP11] at hdet
    linear_combination hdet
  have hP00_ne : P 0 0 ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num), mul_zero] at hsq
    exact zero_ne_one hsq
  have hP00_even : (P 0 0).order % 2 = 0 := by
    have hlc : (P 0 0).coeff (P 0 0).order ≠ 0 := by
      rw [← HahnSeries.leadingCoeff_eq]
      exact HahnSeries.leadingCoeff_ne_zero.mpr hP00_ne
    by_contra hodd
    have h1 : (P 0 0).order % 2 = 1 := by omega
    exact hlc (hPt.1 (P 0 0).order h1)
  have hp_ord : parameter.order = 1 :=
    HahnSeries.order_single (by norm_num : (1 : ℂ) ≠ 0)
  have hord := congrArg HahnSeries.order hsq
  rw [order_mul_ne_zero (pow_ne_zero 2 parameter_ne_zero) (pow_ne_zero 2 hP00_ne),
    sq, order_mul_ne_zero parameter_ne_zero parameter_ne_zero,
    sq, order_mul_ne_zero hP00_ne hP00_ne, hp_ord, HahnSeries.order_one] at hord
  omega

lemma eq_of_twistedOrbit_representative {l₁ l₂ : OrbitLabel}
    (h : twistedOrbit (representative l₁) (representative l₂)) : l₁ = l₂ := by
  cases l₁ with
  | zero =>
    have h0 := eq_zero_of_twistedOrbit_zero h
    cases l₂ with
    | zero => rfl
    | nilpotent odd =>
      cases odd
      · have h1 := congrArg (fun M : Mat => M 1 0) h0
        simp [representative] at h1
        exact (parameter_ne_zero h1).elim
      · have h1 := congrArg (fun M : Mat => M 1 0) h0
        simp [representative] at h1
        exact (parameter_ne_zero h1).elim
    | regular q hq =>
      have h1 := congrArg (fun M : Mat => M 1 0) h0
      simp [representative] at h1
      exact (parameter_ne_zero h1).elim
  | nilpotent odd₁ =>
    cases l₂ with
    | zero =>
      have h0 := eq_zero_of_twistedOrbit_zero (twistedOrbit_symm h)
      cases odd₁
      · have h1 := congrArg (fun M : Mat => M 1 0) h0
        simp [representative] at h1
        exact (parameter_ne_zero h1).elim
      · have h1 := congrArg (fun M : Mat => M 1 0) h0
        simp [representative] at h1
        exact (parameter_ne_zero h1).elim
    | nilpotent odd₂ =>
      cases odd₁ <;> cases odd₂
      · rfl
      · exact (not_twistedOrbit_nilpotent h).elim
      · exact (not_twistedOrbit_nilpotent (twistedOrbit_symm h)).elim
      · rfl
    | regular q hq =>
      have hd := det_eq_of_twistedOrbit h
      rw [det_representative, det_representative] at hd
      have hq0 : q = 0 := embed_injective (by simpa using hd.symm)
      exact (hq hq0).elim
  | regular q₁ hq₁ =>
    cases l₂ with
    | zero =>
      have hd := det_eq_of_twistedOrbit h
      rw [det_representative, det_representative] at hd
      have hq0 : q₁ = 0 := embed_injective (by simpa using hd)
      exact (hq₁ hq0).elim
    | nilpotent odd₂ =>
      have hd := det_eq_of_twistedOrbit h
      rw [det_representative, det_representative] at hd
      have hq0 : q₁ = 0 := embed_injective (by simpa using hd)
      exact (hq₁ hq0).elim
    | regular q₂ hq₂ =>
      have hd := det_eq_of_twistedOrbit h
      rw [det_representative, det_representative] at hd
      have hqq : q₁ = q₂ := embed_injective hd
      subst hqq
      rfl

end OMA.P_mo_159371

theorem OMA.solution : type_of% @OMA.S_mo_159371.main := by
  constructor
  · intro label
    rw [← OMA.P_mo_159371.liftMat_repBase]
    refine ⟨OMA.P_mo_159371.twisted_liftMat _, ?_⟩
    rw [OMA.P_mo_159371.trace_liftMat]
    cases label with
    | zero => simp [OMA.P_mo_159371.repBase]
    | nilpotent odd =>
      cases odd <;> simp [OMA.P_mo_159371.repBase, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    | regular q hq =>
      simp [OMA.P_mo_159371.repBase, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  · intro A hA htr
    obtain ⟨M, rfl⟩ := OMA.P_mo_159371.exists_liftMat hA
    have hMtr : M.trace = 0 := by
      rw [OMA.P_mo_159371.trace_liftMat] at htr
      exact OMA.P_mo_159371.embed_injective (by simpa using htr)
    obtain ⟨label, P, hPd, hPM⟩ := OMA.P_mo_159371.exists_sl2_orbit M hMtr
    refine ⟨label, ?_, ?_⟩
    · dsimp only
      rw [← OMA.P_mo_159371.liftMat_repBase]
      exact OMA.P_mo_159371.twistedOrbit_of_sl2 hPd hPM
    · intro label' h'
      have hrep : twistedOrbit (representative label') (representative label) :=
        OMA.P_mo_159371.twistedOrbit_trans h'
          (OMA.P_mo_159371.twistedOrbit_symm (by
            rw [← OMA.P_mo_159371.liftMat_repBase]
            exact OMA.P_mo_159371.twistedOrbit_of_sl2 hPd hPM))
      exact OMA.P_mo_159371.eq_of_twistedOrbit_representative hrep
