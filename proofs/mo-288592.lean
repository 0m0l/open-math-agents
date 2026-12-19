import OMAStatements.S_mo_288592
import Mathlib

namespace OMA.W3002.D

open OMA.S_mo_288592 Matrix

theorem map_val {n : ℕ} {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (g : GL (Fin n) R) :
    ((Matrix.GeneralLinearGroup.map f g : GL (Fin n) S) : Matrix (Fin n) (Fin n) S) =
      f.mapMatrix (g : Matrix (Fin n) (Fin n) R) := rfl

theorem abs_det_rat {n : ℕ} (Γ : Subgroup (G n ℚ)) (hΓ : Γ.Commensurable (integral n))
    (γ : G n ℚ) (hγ : γ ∈ Γ) : |(γ : Matrix (Fin n) (Fin n) ℚ).det| = 1 := by
  obtain ⟨m, hm, -, hmem⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero hΓ.2 hγ
  obtain ⟨ζ, hζ⟩ := (Subgroup.mem_inf.1 hmem).1
  have hdet : ((γ ^ m : G n ℚ) : Matrix (Fin n) (Fin n) ℚ).det =
      (γ : Matrix (Fin n) (Fin n) ℚ).det ^ m := by
    rw [Units.val_pow_eq_pow_val, det_pow]
  have hz : ((γ ^ m : G n ℚ) : Matrix (Fin n) (Fin n) ℚ).det =
      (((ζ : Matrix (Fin n) (Fin n) ℤ).det : ℤ) : ℚ) := by
    rw [← hζ, map_val, ← RingHom.map_det]
    rfl
  have hu : IsUnit (ζ : Matrix (Fin n) (Fin n) ℤ).det := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply]
    exact Units.isUnit _
  have hpow : |(γ : Matrix (Fin n) (Fin n) ℚ).det| ^ m = 1 := by
    rw [← abs_pow, ← hdet, hz]
    rcases Int.isUnit_iff.1 hu with h | h <;> rw [h] <;> norm_num
  exact (pow_eq_one_iff_of_nonneg (abs_nonneg _) hm.ne').1 hpow

theorem abs_det_real {n : ℕ} (Γ : Subgroup (G n ℚ)) (hΓ : Γ.Commensurable (integral n))
    (a : G n ℝ) (ha : a ∈ realImage Γ) : |(a : Matrix (Fin n) (Fin n) ℝ).det| = 1 := by
  obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.1 ha
  rw [map_val, ← RingHom.map_det]
  have := abs_det_rat Γ hΓ γ hγ
  rw [Rat.coe_castHom]
  exact_mod_cast this

theorem abs_det_orth {n : ℕ} (o : Matrix.orthogonalGroup (Fin n) ℝ) :
    |(o : Matrix (Fin n) (Fin n) ℝ).det| = 1 := by
  have h := (Unitary.mem_iff.1 (Matrix.det_of_mem_unitary o.2)).1
  have h2 : (o : Matrix (Fin n) (Fin n) ℝ).det * (o : Matrix (Fin n) (Fin n) ℝ).det = 1 := by
    simpa using h
  have h3 : |(o : Matrix (Fin n) (Fin n) ℝ).det| ^ 2 = 1 := by
    rw [sq_abs, sq, h2]
  exact (pow_eq_one_iff_of_nonneg (abs_nonneg _) two_ne_zero).1 h3

theorem entry_le_one {n : ℕ} (o : Matrix.orthogonalGroup (Fin n) ℝ) (i j : Fin n) :
    |(o : Matrix (Fin n) (Fin n) ℝ) i j| ≤ 1 := by
  set A := (o : Matrix (Fin n) (Fin n) ℝ) with hA
  have h := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 o.2) i) i
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  simp only [Matrix.transpose_apply] at h
  have h2 : A i j * A i j ≤ 1 := by
    rw [← h]
    exact Finset.single_le_sum (f := fun l => A i l * A i l) (fun l _ => mul_self_nonneg _)
      (Finset.mem_univ j)
  exact abs_le.2 ⟨by nlinarith, by nlinarith⟩

noncomputable def diagUnit {n : ℕ} (d : Fin n → ℝ) (hd : ∀ i, d i ≠ 0) : G n ℝ :=
  ⟨diagonal d, diagonal (fun i => (d i)⁻¹),
    by rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; exact mul_inv_cancel₀ (hd i),
    by rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; exact inv_mul_cancel₀ (hd i)⟩

theorem diagUnit_val {n : ℕ} (d : Fin n → ℝ) (hd : ∀ i, d i ≠ 0) :
    ((diagUnit d hd : G n ℝ) : Matrix (Fin n) (Fin n) ℝ) = diagonal d := rfl

noncomputable def Phi {n : ℕ} (g : G n ℝ) : ℝ :=
  (∑ i, ∑ j, |((g⁻¹ : G n ℝ) : Matrix (Fin n) (Fin n) ℝ) i j|) +
    |(g : Matrix (Fin n) (Fin n) ℝ).det|

theorem continuous_Phi {n : ℕ} : Continuous (Phi (n := n)) := by
  unfold Phi
  apply Continuous.add
  · apply continuous_finsetSum
    intro i _
    apply continuous_finsetSum
    intro j _
    exact continuous_abs.comp ((Units.continuous_coe_inv).matrix_elem i j)
  · exact continuous_abs.comp (Units.continuous_val.matrix_det)

theorem bounded_reps {n : ℕ} (H K : Subgroup (G n ℝ)) [CompactSpace (Component H K)] :
    ∃ T : ℝ, ∀ g : G n ℝ, ∃ c a b : G n ℝ, a ∈ H ∧ b ∈ K ∧ g = a * c * b ∧ Phi c < T := by
  let π : G n ℝ → Component H K := Quotient.mk _
  let V : ℕ → Set (Component H K) := fun t => π '' {c | Phi c < t}
  have hV : ∀ t, IsOpen (V t) := by
    intro t
    have hpre : π ⁻¹' (V t) = ⋃ a ∈ H, ⋃ b ∈ K, {g | Phi (a * g * b) < t} := by
      ext g
      simp only [Set.mem_preimage, Set.mem_iUnion]
      constructor
      · rintro ⟨c, hc, hcg⟩
        have hrel : DoubleCoset.setoid (H : Set (G n ℝ)) K c g := Quotient.exact hcg
        obtain ⟨a, ha, b, hb, rfl⟩ := DoubleCoset.rel_iff.1 hrel
        refine ⟨a⁻¹, H.inv_mem ha, b⁻¹, K.inv_mem hb, ?_⟩
        simpa [mul_assoc] using hc
      · rintro ⟨a, ha, b, hb, hg⟩
        refine ⟨a * g * b, hg, ?_⟩
        apply Quotient.sound
        exact DoubleCoset.rel_iff.2 ⟨a⁻¹, H.inv_mem ha, b⁻¹, K.inv_mem hb, by group⟩
    have : IsOpen (π ⁻¹' (V t)) := by
      rw [hpre]
      refine isOpen_biUnion fun a _ => isOpen_biUnion fun b _ => ?_
      exact isOpen_lt (continuous_Phi.comp ((continuous_const.mul continuous_id).mul
        continuous_const)) continuous_const
    exact this
  have hcover : (Set.univ : Set (Component H K)) ⊆ ⋃ t, V t := by
    intro x _
    obtain ⟨g, rfl⟩ := Quotient.exists_rep x
    obtain ⟨t, ht⟩ := exists_nat_gt (Phi g)
    exact Set.mem_iUnion.2 ⟨t, g, ht, rfl⟩
  have hdir : Directed (· ⊆ ·) V := by
    apply Monotone.directed_le
    intro s t hst
    exact Set.image_mono (fun c (hc : Phi c < s) => lt_of_lt_of_le hc (by exact_mod_cast hst))
  obtain ⟨t, ht⟩ := isCompact_univ.elim_directed_cover V hV hcover hdir
  refine ⟨t, fun g => ?_⟩
  obtain ⟨c, hc, hcg⟩ := ht (Set.mem_univ (π g))
  have hrel : DoubleCoset.setoid (H : Set (G n ℝ)) K c g := Quotient.exact hcg
  obtain ⟨a, ha, b, hb, hg⟩ := DoubleCoset.rel_iff.1 hrel
  exact ⟨c, a, b, ha, hb, hg, hc⟩

theorem bdd_denom {n : ℕ} (Γ : Subgroup (G n ℚ)) (hΓ : Γ.Commensurable (integral n)) :
    ∃ ε : ℚ, 0 < ε ∧ ∀ η ∈ Γ, ∀ i, ∃ j, ε ≤ |(η : Matrix (Fin n) (Fin n) ℚ) i j| := by
  have hidx : ((integral n).subgroupOf Γ).index ≠ 0 := hΓ.2
  have : Finite (Γ ⧸ (integral n).subgroupOf Γ) := (Subgroup.fintypeOfIndexNeZero hidx).finite
  let rep : (Γ ⧸ (integral n).subgroupOf Γ) → Matrix (Fin n) (Fin n) ℚ :=
    fun q => (((Quotient.out q : Γ) : G n ℚ) : Matrix (Fin n) (Fin n) ℚ)
  obtain ⟨B, hB⟩ := (Set.finite_range (fun x : (Γ ⧸ (integral n).subgroupOf Γ) × Fin n × Fin n =>
    |rep x.1 x.2.1 x.2.2|)).bddAbove
  have hB' : ∀ q i j, |rep q i j| ≤ |B| := fun q i j =>
    le_trans (hB ⟨(q, i, j), rfl⟩) (le_abs_self B)
  refine ⟨1 / (n * |B| + 1), by positivity, ?_⟩
  intro η hη i
  by_contra hcon
  push Not at hcon
  let γ : Γ := (⟨η, hη⟩ : Γ)⁻¹
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul ((integral n).subgroupOf Γ) γ
  have hhI : ((h : Γ) : G n ℚ) ∈ integral n := Subgroup.mem_subgroupOf.1 h.2
  obtain ⟨ζ, hζ⟩ := hhI
  set q : Γ ⧸ (integral n).subgroupOf Γ := (γ : Γ ⧸ (integral n).subgroupOf Γ) with hq
  have e2 : η * ((Quotient.out q : Γ) : G n ℚ) = ((h : Γ) : G n ℚ) := by
    have : ((Quotient.out q : Γ) : G n ℚ) = η⁻¹ * ((h : Γ) : G n ℚ) := by
      rw [hq, hh]
      simp [γ]
    rw [this]
    group
  have hprod : (η : Matrix (Fin n) (Fin n) ℚ) * rep q =
      (Int.castRingHom ℚ).mapMatrix (ζ : Matrix (Fin n) (Fin n) ℤ) := by
    have e3 := congrArg Units.val e2
    rw [Units.val_mul] at e3
    rw [← hζ, map_val] at e3
    exact e3
  have hrow : ∃ j, (ζ : Matrix (Fin n) (Fin n) ℤ) i j ≠ 0 := by
    by_contra hz
    push Not at hz
    have hdet : (ζ : Matrix (Fin n) (Fin n) ℤ).det = 0 := Matrix.det_eq_zero_of_row_eq_zero i hz
    have hu : IsUnit (ζ : Matrix (Fin n) (Fin n) ℤ).det := by
      rw [← Matrix.GeneralLinearGroup.val_det_apply]
      exact Units.isUnit _
    rw [hdet] at hu
    exact not_isUnit_zero hu
  obtain ⟨j, hj⟩ := hrow
  have h1 : (1 : ℚ) ≤ |(((ζ : Matrix (Fin n) (Fin n) ℤ) i j : ℤ) : ℚ)| := by
    have := Int.one_le_abs hj
    exact_mod_cast this
  have h2 : (((ζ : Matrix (Fin n) (Fin n) ℤ) i j : ℤ) : ℚ) =
      ∑ l, (η : Matrix (Fin n) (Fin n) ℚ) i l * rep q l j := by
    have := congrFun (congrFun hprod i) j
    rw [Matrix.mul_apply] at this
    rw [this]
    rfl
  have h3 : |∑ l, (η : Matrix (Fin n) (Fin n) ℚ) i l * rep q l j| ≤
      ∑ _l : Fin n, (1 / (n * |B| + 1)) * |B| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    rw [abs_mul]
    exact mul_le_mul (hcon l).le (hB' q l j) (abs_nonneg _) (by positivity)
  have h4 : ∑ _l : Fin n, (1 / (n * |B| + 1) : ℚ) * |B| < 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hpos : (0 : ℚ) < n * |B| + 1 := by positivity
    rw [show (n : ℚ) * (1 / (n * |B| + 1) * |B|) = (n * |B|) / (n * |B| + 1) by ring]
    rw [div_lt_one hpos]
    linarith
  rw [h2] at h1
  linarith

theorem not_compact_thick (n : ℕ) (hn : 2 ≤ n) (Γ : Subgroup (G n ℚ))
    (hΓ : Γ.Commensurable (integral n)) :
    ¬ CompactSpace (Component (realImage Γ) (thick n)) := by
  intro hc
  obtain ⟨T, hT⟩ := bounded_reps (realImage Γ) (thick n)
  obtain ⟨ε, hε, hεΓ⟩ := bdd_denom Γ hΓ
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  set U : ℝ := max 1 T with hU
  set k : ℕ := ⌈U * T / (ε : ℝ)⌉₊ + 1 with hkdef
  have hk1 : (1 : ℝ) ≤ k := by simp [hkdef]
  have hk0 : (0 : ℝ) < k := by linarith
  have hkgt : U * T / (ε : ℝ) < k := by
    have := Nat.le_ceil (U * T / (ε : ℝ))
    simp only [hkdef, Nat.cast_add, Nat.cast_one]
    linarith
  let d : Fin n → ℝ := fun i => (if i = i0 then (k : ℝ)⁻¹ else 1) * (if i = i1 then (k : ℝ) else 1)
  have hd : ∀ i, d i ≠ 0 := by
    intro i
    simp only [d]
    apply mul_ne_zero <;> split_ifs <;> simp [hk0.ne']
  have hdi0 : d i0 = (k : ℝ)⁻¹ := by simp [d, h01]
  have hdprod : ∏ i, d i = 1 := by
    simp only [d]
    rw [Finset.prod_mul_distrib]
    simp [hk0.ne']
  obtain ⟨c, a, b, ha, hb, hg, hcT⟩ := hT (diagUnit d hd)
  obtain ⟨η, hη, rfl⟩ := Subgroup.mem_map.1 ha
  have hb' : b⁻¹ ∈ thick n := (thick n).inv_mem hb
  unfold thick at hb'
  rw [MonoidHom.mem_range] at hb'
  obtain ⟨⟨u, o⟩, hy⟩ := hb'
  have hu : (0 : ℝ) < ((u : ℝˣ) : ℝ) := u.2
  set uu : ℝ := ((u : ℝˣ) : ℝ) with huu
  have hbmat : ((b⁻¹ : G n ℝ) : Matrix (Fin n) (Fin n) ℝ) =
      diagonal (fun _ => uu) * (o : Matrix (Fin n) (Fin n) ℝ) := by
    rw [← hy]
    simp [MonoidHom.noncommCoprod_apply, positiveScalarMap, orthogonalMap, Matrix.scalar_apply, uu]
  set A := ((Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) η : G n ℝ) : Matrix (Fin n) (Fin n) ℝ)
    with hA
  set C := (c : Matrix (Fin n) (Fin n) ℝ) with hC
  set Ci := ((c⁻¹ : G n ℝ) : Matrix (Fin n) (Fin n) ℝ) with hCi
  have hAC : A * C = diagonal d * (diagonal (fun _ => uu) * (o : Matrix (Fin n) (Fin n) ℝ)) := by
    have : Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) η * c = diagUnit d hd * b⁻¹ := by
      rw [hg]; group
    have := congrArg Units.val this
    rw [Units.val_mul, Units.val_mul, diagUnit_val, hbmat] at this
    exact this
  have hA_eq : A = (A * C) * Ci := by
    have : Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) η =
        (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) η * c) * c⁻¹ := by group
    have := congrArg Units.val this
    rw [Units.val_mul, Units.val_mul] at this
    exact this
  -- determinant
  have hdetC : |C.det| = uu ^ n := by
    have h1 := congrArg Matrix.det hAC
    rw [det_mul, det_mul, det_mul, det_diagonal, det_diagonal, hdprod, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, one_mul] at h1
    have h2 := congrArg abs h1
    rw [abs_mul, abs_mul, abs_det_real Γ hΓ _ ha, abs_det_orth o, one_mul, mul_one,
      abs_pow, abs_of_pos hu] at h2
    exact h2
  have hPhi : uu ^ n ≤ Phi c ∧ ∀ l, ∑ j, |Ci j l| ≤ Phi c := by
    constructor
    · rw [← hdetC]
      unfold Phi
      have : 0 ≤ ∑ i, ∑ j, |((c⁻¹ : G n ℝ) : Matrix (Fin n) (Fin n) ℝ) i j| := by positivity
      linarith
    · intro l
      unfold Phi
      have h1 : ∑ j, |Ci j l| ≤ ∑ j, ∑ m, |Ci j m| :=
        Finset.sum_le_sum fun j _ =>
          Finset.single_le_sum (f := fun m => |Ci j m|) (fun _ _ => abs_nonneg _)
            (Finset.mem_univ l)
      have h2 : 0 ≤ |(c : Matrix (Fin n) (Fin n) ℝ).det| := abs_nonneg _
      linarith
  have huU : uu ≤ U := by
    by_contra hcon
    push Not at hcon
    have h1u : 1 ≤ uu := le_trans (le_max_left 1 T) hcon.le
    have := le_self_pow₀ h1u (by omega : n ≠ 0)
    have := hPhi.1
    have : T ≤ U := le_max_right 1 T
    linarith
  obtain ⟨l, hl⟩ := hεΓ η hη i0
  have hAl : A i0 l = (((η : Matrix (Fin n) (Fin n) ℚ) i0 l : ℚ) : ℝ) := rfl
  have hrow : A i0 l = ∑ j, (k : ℝ)⁻¹ * (uu * (o : Matrix (Fin n) (Fin n) ℝ) i0 j) * Ci j l := by
    conv_lhs => rw [hA_eq]
    rw [Matrix.mul_apply, hAC]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.diagonal_mul, Matrix.diagonal_mul, hdi0]
  have hbound : |A i0 l| ≤ (k : ℝ)⁻¹ * U * T := by
    rw [hrow]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hT0 : 0 ≤ T := by
      have : 0 ≤ Phi c := by unfold Phi; positivity
      linarith
    calc ∑ j, |(k : ℝ)⁻¹ * (uu * (o : Matrix (Fin n) (Fin n) ℝ) i0 j) * Ci j l|
        ≤ ∑ j, (k : ℝ)⁻¹ * uu * |Ci j l| := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.2 hk0), abs_of_pos hu]
          have := entry_le_one o i0 j
          have h0 : 0 ≤ |Ci j l| := abs_nonneg _
          have : (k : ℝ)⁻¹ * (uu * |(o : Matrix (Fin n) (Fin n) ℝ) i0 j|) ≤ (k : ℝ)⁻¹ * uu := by
            have : uu * |(o : Matrix (Fin n) (Fin n) ℝ) i0 j| ≤ uu := by nlinarith
            exact mul_le_mul_of_nonneg_left this (inv_pos.2 hk0).le
          exact mul_le_mul_of_nonneg_right this h0
      _ = (k : ℝ)⁻¹ * uu * ∑ j, |Ci j l| := by rw [Finset.mul_sum]
      _ ≤ (k : ℝ)⁻¹ * U * T := by
          have h1 := hPhi.2 l
          have h2 : ∑ j, |Ci j l| ≤ T := by linarith
          have h3 : 0 ≤ ∑ j, |Ci j l| := by positivity
          have h4 : (k : ℝ)⁻¹ * uu ≤ (k : ℝ)⁻¹ * U :=
            mul_le_mul_of_nonneg_left huU (inv_pos.2 hk0).le
          calc (k : ℝ)⁻¹ * uu * ∑ j, |Ci j l| ≤ (k : ℝ)⁻¹ * U * ∑ j, |Ci j l| :=
                mul_le_mul_of_nonneg_right h4 h3
            _ ≤ (k : ℝ)⁻¹ * U * T := by
                apply mul_le_mul_of_nonneg_left h2
                have : (0 : ℝ) ≤ U := le_trans zero_le_one (le_max_left 1 T)
                positivity
  have hεle : (ε : ℝ) ≤ |A i0 l| := by
    rw [hAl]
    exact_mod_cast hl
  have hfin : (k : ℝ)⁻¹ * U * T < ε := by
    have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
    rw [div_lt_iff₀ hε'] at hkgt
    rw [inv_mul_eq_div, div_mul_eq_mul_div, div_lt_iff₀ hk0]
    linarith
  linarith

theorem not_compact_orth (n : ℕ) (hn : 0 < n) (Γ : Subgroup (G n ℚ))
    (hΓ : Γ.Commensurable (integral n)) :
    ¬ CompactSpace (Component (realImage Γ) (orthogonal n)) := by
  intro hc
  let f : G n ℝ → ℝ := fun g => |(g : Matrix (Fin n) (Fin n) ℝ).det|
  have hf : Continuous f := continuous_abs.comp Units.continuous_val.matrix_det
  have hinv : ∀ x y, (DoubleCoset.setoid (realImage Γ : Set (G n ℝ)) (orthogonal n : Set (G n ℝ)))
      x y → f x = f y := by
    intro x y hxy
    obtain ⟨a, ha, b, hb, rfl⟩ := DoubleCoset.rel_iff.1 hxy
    obtain ⟨o, rfl⟩ := hb
    simp only [f, Units.val_mul, det_mul, abs_mul, abs_det_real Γ hΓ a ha]
    have : |((orthogonalMap n o : G n ℝ) : Matrix (Fin n) (Fin n) ℝ).det| = 1 := abs_det_orth o
    rw [this]
    ring
  let F : Component (realImage Γ) (orthogonal n) → ℝ := Quotient.lift f hinv
  have hF : Continuous F := hf.quotient_lift hinv
  obtain ⟨B, hB⟩ := (isCompact_range hF).bddAbove
  let i0 : Fin n := ⟨0, hn⟩
  let t : ℝ := |B| + 1
  have ht : 0 < t := by positivity
  let d : Fin n → ℝ := fun i => if i = i0 then t else 1
  have hd : ∀ i, d i ≠ 0 := by
    intro i
    simp only [d]
    split_ifs <;> simp [ht.ne']
  have hval : F (Quotient.mk _ (diagUnit d hd)) = t := by
    show |(diagonal d).det| = t
    rw [det_diagonal]
    simp [d, abs_of_pos ht]
  have := hB ⟨_, hval⟩
  have := le_abs_self B
  linarith

theorem thick_one_top (x : G 1 ℝ) : x ∈ thick 1 := by
  set a := (x : Matrix (Fin 1) (Fin 1) ℝ) 0 0 with ha_def
  have ha : a ≠ 0 := by
    intro h0
    have hdet : (x : Matrix (Fin 1) (Fin 1) ℝ).det = a := Matrix.det_unique _
    have hu : IsUnit (x : Matrix (Fin 1) (Fin 1) ℝ).det := by
      rw [← Matrix.GeneralLinearGroup.val_det_apply]
      exact Units.isUnit _
    rw [hdet, h0] at hu
    exact not_isUnit_zero hu
  have hapos : 0 < |a| := abs_pos.2 ha
  let u : positiveUnits := ⟨Units.mk0 |a| hapos.ne', hapos⟩
  set s : ℝ := a / |a| with hs_def
  have hs : s * s = 1 := by
    rw [hs_def, div_mul_div_comm, ← sq, ← sq, sq_abs, div_self (pow_ne_zero 2 ha)]
  have ho : diagonal (fun _ : Fin 1 => s) ∈ Matrix.orthogonalGroup (Fin 1) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff, diagonal_transpose, diagonal_mul_diagonal, hs,
      diagonal_one]
  let o : Matrix.orthogonalGroup (Fin 1) ℝ := ⟨diagonal (fun _ : Fin 1 => s), ho⟩
  unfold thick
  rw [MonoidHom.mem_range]
  refine ⟨(u, o), ?_⟩
  apply Units.ext
  ext i j
  fin_cases i
  fin_cases j
  simp [MonoidHom.noncommCoprod_apply, positiveScalarMap, orthogonalMap, Matrix.scalar_apply, u, o]
  rw [hs_def, mul_div_cancel₀ _ hapos.ne']

theorem compact_one (Γ : Subgroup (G 1 ℚ)) : CompactSpace (Component (realImage Γ) (thick 1)) := by
  have key : ∀ g : G 1 ℝ, (Quotient.mk _ g : Component (realImage Γ) (thick 1)) =
      Quotient.mk _ 1 := by
    intro g
    apply Quotient.sound
    exact DoubleCoset.rel_iff.2 ⟨1, (realImage Γ).one_mem, g⁻¹, (thick 1).inv_mem (thick_one_top g),
      by group⟩
  have : Subsingleton (Component (realImage Γ) (thick 1)) :=
    ⟨fun x y => Quotient.inductionOn₂ x y fun a b => (key a).trans (key b).symm⟩
  infer_instance

theorem aux : ∀ (n : ℕ), 0 < n → ∀ (Γ : Subgroup (G n ℚ)),
    Γ.Commensurable (integral n) →
    (¬ CompactSpace (Component (realImage Γ) (orthogonal n))) ∧
      (CompactSpace (Component (realImage Γ) (thick n)) ↔ n = 1) := by
  intro n hn Γ hΓ
  refine ⟨not_compact_orth n hn Γ hΓ, ⟨fun hc => ?_, fun h1 => ?_⟩⟩
  · by_contra hne
    exact not_compact_thick n (by omega) Γ hΓ hc
  · subst h1
    exact compact_one Γ

end OMA.W3002.D

theorem OMA.solution : type_of% @OMA.S_mo_288592.main := OMA.W3002.D.aux
