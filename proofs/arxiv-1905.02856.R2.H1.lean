import OMAReductions.R_arxiv_1905_02856_R2

-- Credit: @longvvy

open Finset

namespace OMA.P_arxiv_1905_02856_R2_H1

private def sgn (b : Bool) : ℝ := if b then 1 else -1

private lemma sgn_not (b : Bool) : sgn (!b) = -sgn b := by
  cases b <;> norm_num [sgn]

private lemma sgn_abs (b : Bool) : |sgn b| = 1 := by
  cases b <;> norm_num [sgn]

private lemma sgn_sq (b : Bool) : sgn b * sgn b = 1 := by
  cases b <;> norm_num [sgn]

private def clip (x : ℝ) : ℝ := max (-1) (min 1 x)

private lemma clip_abs_le (x : ℝ) : |clip x| ≤ 1 := by
  rw [abs_le]
  unfold clip
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_left _ _)

private lemma clip_neg (x : ℝ) : clip (-x) = -clip x := by
  unfold clip
  rw [max_def, min_def, max_def, min_def]
  split_ifs <;> linarith

private lemma clip_mono {x y : ℝ} (h : x ≤ y) : clip x ≤ clip y :=
  max_le_max_left _ (min_le_min_left _ h)

private lemma clip_lipschitz (x y : ℝ) : |clip x - clip y| ≤ |x - y| := by
  unfold clip
  rw [max_def, min_def, max_def, min_def]
  split_ifs <;> rw [abs_le] <;> constructor <;>
    linarith [le_abs_self (x - y), neg_le_abs (x - y)]

private lemma clip_eq_self {x : ℝ} (hx : |x| ≤ 1) : clip x = x := by
  unfold clip
  rw [abs_le] at hx
  rw [min_eq_right hx.2, max_eq_right hx.1]

private def flipAt {V : Type} [DecidableEq V] (v : V) : Equiv.Perm (V → Bool) where
  toFun s := Function.update s v (!s v)
  invFun s := Function.update s v (!s v)
  left_inv s := by
    funext u
    by_cases h : u = v
    · subst h; simp
    · simp [Function.update_of_ne h]
  right_inv s := by
    funext u
    by_cases h : u = v
    · subst h; simp
    · simp [Function.update_of_ne h]

private lemma sum_flipAt {V : Type} [Fintype V] [DecidableEq V] (v : V)
    (f : (V → Bool) → ℝ) :
    2 * ∑ s : V → Bool, f s = ∑ s : V → Bool, (f s + f (flipAt v s)) := by
  rw [Finset.sum_add_distrib, Equiv.sum_comp (flipAt v) f, two_mul]

private lemma sum_sgn_mul_sgn_eq_zero {V : Type} [Fintype V] [DecidableEq V]
    {i j : V} (hij : i ≠ j) :
    ∑ s : V → Bool, sgn (s i) * sgn (s j) = 0 := by
  have h2 := sum_flipAt i (fun s => sgn (s i) * sgn (s j))
  have hzero : ∀ s : V → Bool,
      sgn (s i) * sgn (s j) + sgn (flipAt i s i) * sgn (flipAt i s j) = 0 := by
    intro s
    simp only [flipAt, Equiv.coe_fn_mk, Function.update_self,
      Function.update_of_ne hij.symm, sgn_not]
    ring
  simp only [hzero, Finset.sum_const_zero] at h2
  linarith

private lemma sum_lin_sq {V : Type} [Fintype V] [DecidableEq V] (S : Finset V) :
    ∑ s : V → Bool, (∑ u ∈ S, sgn (s u)) ^ 2 = (Fintype.card (V → Bool) : ℝ) * S.card := by
  have hexp : ∀ s : V → Bool,
      (∑ u ∈ S, sgn (s u)) ^ 2 = ∑ u ∈ S, ∑ v ∈ S, sgn (s u) * sgn (s v) := by
    intro s
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hinner : ∀ u ∈ S,
      ∑ s : V → Bool, ∑ v ∈ S, sgn (s u) * sgn (s v) = (Fintype.card (V → Bool) : ℝ) := by
    intro u hu
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single u]
    · simp [sgn_sq]
    · intro v _ hvu
      exact sum_sgn_mul_sgn_eq_zero hvu.symm
    · intro hnu
      exact (hnu hu).elim
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, mul_comm]

private lemma sum_sgn_mul_clip_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (U : Finset V) (i : V) (t : ℝ) (ht : 0 < t) :
    0 ≤ ∑ s : V → Bool, sgn (s i) * clip (t * ∑ u ∈ U, sgn (s u)) := by
  by_cases hi : i ∈ U
  · have h2 := sum_flipAt i (fun s => sgn (s i) * clip (t * ∑ u ∈ U, sgn (s u)))
    have hpt : ∀ s : V → Bool,
        0 ≤ sgn (s i) * clip (t * ∑ u ∈ U, sgn (s u)) +
            sgn (flipAt i s i) * clip (t * ∑ u ∈ U, sgn (flipAt i s u)) := by
      intro s
      set W : ℝ := t * ∑ u ∈ U.erase i, sgn (s u)
      have hsum1 : t * ∑ u ∈ U, sgn (s u) = W + t * sgn (s i) := by
        rw [← Finset.add_sum_erase U (fun u => sgn (s u)) hi, mul_add, add_comm]
      have hsum2 : t * ∑ u ∈ U, sgn (flipAt i s u) = W - t * sgn (s i) := by
        rw [← Finset.add_sum_erase U (fun u => sgn (flipAt i s u)) hi]
        have herase : ∑ u ∈ U.erase i, sgn (flipAt i s u) = ∑ u ∈ U.erase i, sgn (s u) := by
          refine Finset.sum_congr rfl fun u hu => ?_
          have hne : u ≠ i := (Finset.mem_erase.mp hu).1
          simp [flipAt, Function.update_of_ne hne]
        rw [herase, mul_add]
        simp only [flipAt, Equiv.coe_fn_mk, Function.update_self, sgn_not]
        dsimp only [W]
        ring
      have hfi : sgn (flipAt i s i) = -sgn (s i) := by
        simp [flipAt, sgn_not]
      rw [hsum1, hsum2, hfi]
      cases hsi : s i
      · simp only [sgn, Bool.false_eq_true, ↓reduceIte, mul_neg, mul_one, neg_neg, sub_neg_eq_add]
        have hle : clip (W + -t) ≤ clip (W + t) := clip_mono (by linarith)
        linarith
      · simp only [sgn, ↓reduceIte, mul_one, one_mul]
        have hle : clip (W - t) ≤ clip (W + t) := clip_mono (by linarith)
        linarith
    have hsum_nonneg : 0 ≤ ∑ s : V → Bool,
        (sgn (s i) * clip (t * ∑ u ∈ U, sgn (s u)) +
          sgn (flipAt i s i) * clip (t * ∑ u ∈ U, sgn (flipAt i s u))) :=
      Finset.sum_nonneg fun s _ => hpt s
    linarith
  · have h2 := sum_flipAt i (fun s => sgn (s i) * clip (t * ∑ u ∈ U, sgn (s u)))
    have hzero : ∀ s : V → Bool,
        sgn (s i) * clip (t * ∑ u ∈ U, sgn (s u)) +
          sgn (flipAt i s i) * clip (t * ∑ u ∈ U, sgn (flipAt i s u)) = 0 := by
      intro s
      have heq : ∑ u ∈ U, sgn (flipAt i s u) = ∑ u ∈ U, sgn (s u) := by
        refine Finset.sum_congr rfl fun u hu => ?_
        have hne : u ≠ i := fun h => hi (h ▸ hu)
        simp [flipAt, Function.update_of_ne hne]
      rw [heq]
      simp only [flipAt, Equiv.coe_fn_mk, Function.update_self, sgn_not]
      ring
    simp only [hzero, Finset.sum_const_zero] at h2
    linarith

private lemma sum_sgn_mul_clip_ge {V : Type} [Fintype V] [DecidableEq V]
    (U : Finset V) (i : V) (hi : i ∈ U) (t : ℝ)
    (ht0 : 0 < t) (ht1 : t ≤ 1 / 4) (hcard : 16 * t ^ 2 * U.card ≤ 1) :
    (Fintype.card (V → Bool) : ℝ) * (t / 2) ≤
      ∑ s : V → Bool, sgn (s i) * clip (t * ∑ u ∈ U, sgn (s u)) := by
  let W : (V → Bool) → ℝ := fun s => t * ∑ u ∈ U.erase i, sgn (s u)
  have h2 := sum_flipAt i (fun s => sgn (s i) * clip (t * ∑ u ∈ U, sgn (s u)))
  have hpt : ∀ s : V → Bool,
      2 * t * (1 - 4 * (W s) ^ 2) ≤
        sgn (s i) * clip (t * ∑ u ∈ U, sgn (s u)) +
          sgn (flipAt i s i) * clip (t * ∑ u ∈ U, sgn (flipAt i s u)) := by
    intro s
    have hsum1 : t * ∑ u ∈ U, sgn (s u) = W s + t * sgn (s i) := by
      rw [← Finset.add_sum_erase U (fun u => sgn (s u)) hi, mul_add, add_comm]
    have hsum2 : t * ∑ u ∈ U, sgn (flipAt i s u) = W s - t * sgn (s i) := by
      rw [← Finset.add_sum_erase U (fun u => sgn (flipAt i s u)) hi]
      have herase : ∑ u ∈ U.erase i, sgn (flipAt i s u) = ∑ u ∈ U.erase i, sgn (s u) := by
        refine Finset.sum_congr rfl fun u hu => ?_
        have hne : u ≠ i := (Finset.mem_erase.mp hu).1
        simp [flipAt, Function.update_of_ne hne]
      rw [herase, mul_add]
      simp only [flipAt, Equiv.coe_fn_mk, Function.update_self, sgn_not]
      dsimp only [W]
      ring
    have hfi : sgn (flipAt i s i) = -sgn (s i) := by
      simp [flipAt, sgn_not]
    have hdiff : sgn (s i) * clip (t * ∑ u ∈ U, sgn (s u)) +
        sgn (flipAt i s i) * clip (t * ∑ u ∈ U, sgn (flipAt i s u)) =
        clip (W s + t) - clip (W s - t) := by
      rw [hsum1, hsum2, hfi]
      cases hsi : s i <;> simp [sgn] <;> ring
    rw [hdiff]
    by_cases hW : |W s| ≤ 1 / 2
    · have hW' := abs_le.mp hW
      have hp : |W s + t| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      have hm : |W s - t| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      rw [clip_eq_self hp, clip_eq_self hm]
      nlinarith [sq_nonneg (W s)]
    · have hWgt : 1 / 2 < |W s| := lt_of_not_ge hW
      have hsq : 1 / 4 < (W s) ^ 2 := by
        have h1 : (1 / 2 : ℝ) ^ 2 < |W s| ^ 2 := by nlinarith
        rw [sq_abs] at h1
        linarith
      have hcl : 0 ≤ clip (W s + t) - clip (W s - t) := by
        have := clip_mono (show W s - t ≤ W s + t by linarith)
        linarith
      nlinarith
  have hsum_ge : ∑ s : V → Bool, 2 * t * (1 - 4 * (W s) ^ 2) ≤
      2 * ∑ s : V → Bool, sgn (s i) * clip (t * ∑ u ∈ U, sgn (s u)) := by
    rw [h2]
    exact Finset.sum_le_sum fun s _ => hpt s
  have hW_sq : ∑ s : V → Bool, (W s) ^ 2 =
      (Fintype.card (V → Bool) : ℝ) * (t ^ 2 * (U.erase i).card) := by
    have hsq : ∀ s : V → Bool, (W s) ^ 2 = t ^ 2 * (∑ u ∈ U.erase i, sgn (s u)) ^ 2 := by
      intro s; dsimp only [W]; ring
    simp_rw [hsq]
    rw [← Finset.mul_sum, sum_lin_sq]
    ring
  have hcard_erase : ((U.erase i).card : ℝ) ≤ (U.card : ℝ) := by
    exact_mod_cast Finset.card_erase_le
  have hW_eval : ∑ s : V → Bool, 2 * t * (1 - 4 * (W s) ^ 2) =
      2 * t * (Fintype.card (V → Bool) : ℝ) * (1 - 4 * t ^ 2 * (U.erase i).card) := by
    have hexp : ∀ s : V → Bool, 2 * t * (1 - 4 * (W s) ^ 2) = 2 * t - 8 * t * (W s) ^ 2 := by
      intro s; ring
    simp_rw [hexp]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum, hW_sq]
    ring
  rw [hW_eval] at hsum_ge
  have h4t : 4 * t ^ 2 * ((U.erase i).card : ℝ) ≤ 1 / 4 := by
    have h1 : 4 * t ^ 2 * ((U.erase i).card : ℝ) ≤ 4 * t ^ 2 * (U.card : ℝ) := by
      nlinarith [sq_nonneg t]
    linarith
  have hcard_nonneg : (0 : ℝ) ≤ Fintype.card (V → Bool) := Nat.cast_nonneg _
  have htc_nonneg : 0 ≤ 2 * t * (Fintype.card (V → Bool) : ℝ) := by positivity
  have hmid : (3 / 2 : ℝ) * t * (Fintype.card (V → Bool) : ℝ) ≤
      2 * t * (Fintype.card (V → Bool) : ℝ) * (1 - 4 * t ^ 2 * ((U.erase i).card : ℝ)) := by
    nlinarith
  nlinarith

private def split3Equiv {V : Type} [DecidableEq V] (A D : Finset V) (hdisj : Disjoint A D) :
    (V → Bool) ≃ ((A → Bool) × (D → Bool)) × ({v : V // v ∉ A ∧ v ∉ D} → Bool) where
  toFun s := ((fun a => s a.1, fun d => s d.1), fun r => s r.1)
  invFun p v :=
    if hA : v ∈ A then p.1.1 ⟨v, hA⟩
    else if hD : v ∈ D then p.1.2 ⟨v, hD⟩
    else p.2 ⟨v, ⟨hA, hD⟩⟩
  left_inv s := by
    funext v
    by_cases hA : v ∈ A
    · simp [hA]
    · by_cases hD : v ∈ D
      · simp [hA, hD]
      · simp [hA, hD]
  right_inv p := by
    rcases p with ⟨⟨a, d⟩, r⟩
    apply Prod.ext
    · apply Prod.ext
      · funext ⟨v, hv⟩
        simp [hv]
      · funext ⟨v, hv⟩
        have hnotA : v ∉ A := Finset.disjoint_right.mp hdisj hv
        simp [hnotA, hv]
    · funext ⟨v, ⟨hnotA, hnotD⟩⟩
      simp [hnotA, hnotD]

private lemma abs_sum_clip_shift_le {A : Type} [Fintype A] [DecidableEq A] (t c : ℝ) :
    |∑ a : A → Bool, clip (t * (∑ u : A, sgn (a u)) + c)| ≤
      (Fintype.card (A → Bool) : ℝ) * |c| := by
  let flipAll : Equiv.Perm (A → Bool) :=
    { toFun := fun a u => !(a u)
      invFun := fun a u => !(a u)
      left_inv := fun a => by funext u; simp
      right_inv := fun a => by funext u; simp }
  have h2 : 2 * ∑ a : A → Bool, clip (t * (∑ u : A, sgn (a u)) + c) =
      ∑ a : A → Bool, (clip (t * (∑ u : A, sgn (a u)) + c) -
        clip (t * (∑ u : A, sgn (a u)) - c)) := by
    rw [two_mul]
    conv_lhs =>
      arg 2
      rw [← Equiv.sum_comp flipAll (fun a => clip (t * (∑ u : A, sgn (a u)) + c))]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hneg : t * (∑ u : A, sgn (flipAll a u)) + c = -(t * (∑ u : A, sgn (a u)) - c) := by
      simp only [flipAll, Equiv.coe_fn_mk, sgn_not, Finset.sum_neg_distrib]
      ring
    rw [hneg, clip_neg]
    ring
  have habs2 : 2 * |∑ a : A → Bool, clip (t * (∑ u : A, sgn (a u)) + c)| ≤
      2 * ((Fintype.card (A → Bool) : ℝ) * |c|) := by
    calc
      2 * |∑ a : A → Bool, clip (t * (∑ u : A, sgn (a u)) + c)|
          = |2 * ∑ a : A → Bool, clip (t * (∑ u : A, sgn (a u)) + c)| := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ = |∑ a : A → Bool, (clip (t * (∑ u : A, sgn (a u)) + c) -
            clip (t * (∑ u : A, sgn (a u)) - c))| := by rw [h2]
      _ ≤ ∑ a : A → Bool, |clip (t * (∑ u : A, sgn (a u)) + c) -
            clip (t * (∑ u : A, sgn (a u)) - c)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a : A → Bool, (2 * |c|) := by
            refine Finset.sum_le_sum fun a _ => ?_
            have hlip := clip_lipschitz (t * (∑ u : A, sgn (a u)) + c)
              (t * (∑ u : A, sgn (a u)) - c)
            have hsub : (t * (∑ u : A, sgn (a u)) + c) - (t * (∑ u : A, sgn (a u)) - c) = 2 * c := by
              ring
            rw [hsub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hlip
            exact hlip
      _ = 2 * ((Fintype.card (A → Bool) : ℝ) * |c|) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            ring
  linarith

private lemma sum_clip_mul_clip_le {V : Type} [Fintype V] [DecidableEq V]
    (U₁ U₂ : Finset V) (t : ℝ) :
    ∑ s : V → Bool, clip (t * ∑ u ∈ U₁, sgn (s u)) * clip (t * ∑ u ∈ U₂, sgn (s u)) ≤
      (Fintype.card (V → Bool) : ℝ) * (t ^ 2 * (U₁ ∩ U₂).card) := by
  let C : Finset V := U₁ ∩ U₂
  let A : Finset V := U₁ \ C
  let D : Finset V := U₂ \ C
  have hdisjAD : Disjoint A D := by
    rw [Finset.disjoint_left]
    intro v hvA hvD
    have h1 : v ∈ U₁ := (Finset.mem_sdiff.mp hvA).1
    have h2 : v ∈ U₂ := (Finset.mem_sdiff.mp hvD).1
    exact (Finset.mem_sdiff.mp hvA).2 (Finset.mem_inter.mpr ⟨h1, h2⟩)
  have hU1_eq : U₁ = A ∪ C := by
    ext v; simp only [A, C, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
  have hU2_eq : U₂ = D ∪ C := by
    ext v; simp only [D, C, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
  have hdisjAC : Disjoint A C := disjoint_sdiff_self_left
  have hdisjDC : Disjoint D C := disjoint_sdiff_self_left
  have hC_notAD : ∀ v ∈ C, v ∉ A ∧ v ∉ D := fun v hv =>
    ⟨Finset.disjoint_right.mp hdisjAC hv, Finset.disjoint_right.mp hdisjDC hv⟩
  let e := split3Equiv A D hdisjAD
  let sumA : (A → Bool) → ℝ := fun a => t * ∑ u : A, sgn (a u)
  let sumD : (D → Bool) → ℝ := fun d => t * ∑ u : D, sgn (d u)
  let sumC : ({v : V // v ∉ A ∧ v ∉ D} → Bool) → ℝ :=
    fun r => t * ∑ u ∈ C.attach, sgn (r ⟨u.1, hC_notAD u.1 u.2⟩)
  have hterm1 : ∀ (a : A → Bool) (d : D → Bool) (r : {v : V // v ∉ A ∧ v ∉ D} → Bool),
      t * ∑ u ∈ U₁, sgn (e.symm ((a, d), r) u) = sumA a + sumC r := by
    intro a d r
    rw [hU1_eq, Finset.sum_union hdisjAC, mul_add]
    congr 1
    · dsimp only [sumA]
      congr 1
      rw [← Finset.sum_attach A (fun u => sgn (e.symm ((a, d), r) u))]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp [e, split3Equiv, u.2]
    · dsimp only [sumC]
      congr 1
      rw [← Finset.sum_attach C (fun u => sgn (e.symm ((a, d), r) u))]
      refine Finset.sum_congr rfl fun u _ => ?_
      obtain ⟨h1, h2⟩ := hC_notAD u.1 u.2
      simp [e, split3Equiv, h1, h2]
  have hterm2 : ∀ (a : A → Bool) (d : D → Bool) (r : {v : V // v ∉ A ∧ v ∉ D} → Bool),
      t * ∑ u ∈ U₂, sgn (e.symm ((a, d), r) u) = sumD d + sumC r := by
    intro a d r
    rw [hU2_eq, Finset.sum_union hdisjDC, mul_add]
    congr 1
    · dsimp only [sumD]
      congr 1
      rw [← Finset.sum_attach D (fun u => sgn (e.symm ((a, d), r) u))]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hnotA : u.1 ∉ A := Finset.disjoint_right.mp hdisjAD u.2
      simp [e, split3Equiv, hnotA, u.2]
    · dsimp only [sumC]
      congr 1
      rw [← Finset.sum_attach C (fun u => sgn (e.symm ((a, d), r) u))]
      refine Finset.sum_congr rfl fun u _ => ?_
      obtain ⟨h1, h2⟩ := hC_notAD u.1 u.2
      simp [e, split3Equiv, h1, h2]
  have hC_eq : ∀ (a : A → Bool) (d : D → Bool) (r : {v : V // v ∉ A ∧ v ∉ D} → Bool),
      t * ∑ u ∈ C, sgn (e.symm ((a, d), r) u) = sumC r := by
    intro a d r
    dsimp only [sumC]
    congr 1
    rw [← Finset.sum_attach C (fun u => sgn (e.symm ((a, d), r) u))]
    refine Finset.sum_congr rfl fun u _ => ?_
    obtain ⟨h1, h2⟩ := hC_notAD u.1 u.2
    simp [e, split3Equiv, h1, h2]
  have hstep : ∑ s : V → Bool, clip (t * ∑ u ∈ U₁, sgn (s u)) * clip (t * ∑ u ∈ U₂, sgn (s u)) ≤
      ∑ s : V → Bool, (t * ∑ u ∈ C, sgn (s u)) ^ 2 := by
    rw [← Equiv.sum_comp e.symm, ← Equiv.sum_comp e.symm]
    rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
    refine Finset.sum_le_sum fun r _ => ?_
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hlhs : ∑ a : A → Bool, ∑ d : D → Bool,
        clip (t * ∑ u ∈ U₁, sgn (e.symm ((a, d), r) u)) *
          clip (t * ∑ u ∈ U₂, sgn (e.symm ((a, d), r) u)) =
        (∑ a : A → Bool, clip (sumA a + sumC r)) *
          (∑ d : D → Bool, clip (sumD d + sumC r)) := by
      simp_rw [hterm1, hterm2]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
    have hrhs : ∑ a : A → Bool, ∑ d : D → Bool,
        (t * ∑ u ∈ C, sgn (e.symm ((a, d), r) u)) ^ 2 =
        (Fintype.card (A → Bool) : ℝ) * (Fintype.card (D → Bool) : ℝ) * (sumC r) ^ 2 := by
      simp_rw [hC_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    rw [hlhs, hrhs]
    have hA_bd := abs_sum_clip_shift_le (A := A) t (sumC r)
    have hD_bd := abs_sum_clip_shift_le (A := D) t (sumC r)
    calc
      (∑ a : A → Bool, clip (sumA a + sumC r)) * (∑ d : D → Bool, clip (sumD d + sumC r))
          ≤ |(∑ a : A → Bool, clip (sumA a + sumC r)) *
              (∑ d : D → Bool, clip (sumD d + sumC r))| := le_abs_self _
      _ = |∑ a : A → Bool, clip (sumA a + sumC r)| *
            |∑ d : D → Bool, clip (sumD d + sumC r)| := abs_mul _ _
      _ ≤ ((Fintype.card (A → Bool) : ℝ) * |sumC r|) *
            ((Fintype.card (D → Bool) : ℝ) * |sumC r|) :=
            mul_le_mul hA_bd hD_bd (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))
      _ = (Fintype.card (A → Bool) : ℝ) * (Fintype.card (D → Bool) : ℝ) * |sumC r| ^ 2 := by ring
      _ = (Fintype.card (A → Bool) : ℝ) * (Fintype.card (D → Bool) : ℝ) * (sumC r) ^ 2 := by
            rw [sq_abs]
  have hC_sq : ∑ s : V → Bool, (t * ∑ u ∈ C, sgn (s u)) ^ 2 =
      (Fintype.card (V → Bool) : ℝ) * (t ^ 2 * C.card) := by
    have h1 : ∀ s : V → Bool, (t * ∑ u ∈ C, sgn (s u)) ^ 2 = t ^ 2 * (∑ u ∈ C, sgn (s u)) ^ 2 := by
      intro s; ring
    simp_rw [h1]
    rw [← Finset.mul_sum, sum_lin_sq]
    ring
  exact hstep.trans_eq hC_sq

end OMA.P_arxiv_1905_02856_R2_H1

theorem OMA.solution : OMA.R_arxiv_1905_02856_R2.H1 := by
  open OMA.P_arxiv_1905_02856_R2_H1 in
  intro V _ _ B t ht0 ht1 hcard
  let z : (V → Bool) → V → ℝ := fun s i => sgn (s i) - clip (t * ∑ u ∈ B i, sgn (s u))
  refine ⟨z, ?_, ?_⟩
  · intro s i
    have h1 : |sgn (s i)| = 1 := sgn_abs (s i)
    have h2 : |clip (t * ∑ u ∈ B i, sgn (s u))| ≤ 1 := clip_abs_le _
    dsimp only [z]
    calc
      |sgn (s i) - clip (t * ∑ u ∈ B i, sgn (s u))|
          ≤ |sgn (s i)| + |clip (t * ∑ u ∈ B i, sgn (s u))| := abs_sub _ _
      _ ≤ 1 + 1 := by linarith
      _ = 2 := by norm_num
  · intro i j hij hmem
    have hexp : ∀ s : V → Bool,
        z s i * z s j = sgn (s i) * sgn (s j) -
          sgn (s i) * clip (t * ∑ u ∈ B j, sgn (s u)) -
          sgn (s j) * clip (t * ∑ u ∈ B i, sgn (s u)) +
          clip (t * ∑ u ∈ B i, sgn (s u)) * clip (t * ∑ u ∈ B j, sgn (s u)) := by
      intro s; dsimp only [z]; ring
    simp_rw [hexp]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    have h0 : ∑ s : V → Bool, sgn (s i) * sgn (s j) = 0 := sum_sgn_mul_sgn_eq_zero hij
    have hcov := sum_clip_mul_clip_le (B i) (B j) t
    have hnn1 := sum_sgn_mul_clip_nonneg (B j) i t ht0
    have hnn2 := sum_sgn_mul_clip_nonneg (B i) j t ht0
    rcases hmem with hiBj | hjBi
    · have hge1 := sum_sgn_mul_clip_ge (B j) i hiBj t ht0 ht1 (hcard j)
      linarith
    · have hge2 := sum_sgn_mul_clip_ge (B i) j hjBi t ht0 ht1 (hcard i)
      linarith
