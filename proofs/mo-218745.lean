import OMAStatements.S_mo_218745

namespace OMA.S_mo_218745

open Finset

private theorem discr_eq (ab : ℤ × ℤ) :
    (shortModel ab).Δ = -64 * ab.1 ^ 3 - 432 * ab.2 ^ 2 := by
  simp [shortModel, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

private theorem cube_injective (p : ℕ) [Fact p.Prime] (hm : p % 3 = 2) :
    Function.Injective (fun x : ZMod p => x ^ 3) := by
  intro x y he
  have hp := (Fact.out : p.Prime).two_le
  have hexp : 3 * (2 * (p / 3) + 1) = 2 * (p - 1) + 1 := by omega
  have cancel (z : ZMod p) : (z ^ 3) ^ (2 * (p / 3) + 1) = z := by
    rw [← pow_mul, hexp]
    by_cases hz : z = 0
    · simp [hz]
    · rw [pow_succ, mul_comm 2, pow_mul, ZMod.pow_card_sub_one_eq_one hz]
      simp
  simpa only [cancel] using congrArg (fun z : ZMod p => z ^ (2 * (p / 3) + 1)) he

private def smallRoot (p : ℕ) [NeZero p] (r : ZMod p) : Fin (p / 2 + 1) :=
  ⟨min r.val (-r).val, by
    by_cases hr : r = 0
    · simp [hr]
    · let : NeZero r := ⟨hr⟩
      rw [ZMod.val_neg_of_ne_zero]
      have hv := ZMod.val_lt r
      omega⟩

private theorem smallRoot_sq (p : ℕ) [NeZero p] (r : ZMod p) :
    (((smallRoot p r).val : ℕ) : ZMod p) ^ 2 = r ^ 2 := by
  unfold smallRoot
  dsimp only
  rcases le_total r.val (-r).val with h | h
  · rw [min_eq_left h, ZMod.natCast_zmod_val]
  · rw [min_eq_right h, ZMod.natCast_zmod_val, neg_sq]

private theorem primes_of_card (k : ℕ) :
    ∃ s : Finset ℕ, s.card = k ∧ ∀ p ∈ s, p.Prime ∧ 4 < p ∧ p % 3 = 2 := by
  classical
  induction k with
  | zero => exact ⟨∅, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨s, hs, hprime⟩ := ih
    obtain ⟨p, hp, hpp, hmod⟩ :=
      Nat.forall_exists_prime_gt_and_modEq (max 4 (s.sup id))
        (q := 3) (a := 2) (by decide) (by decide)
    have hnot : p ∉ s := by
      intro h
      have hle : p ≤ s.sup id := le_sup (f := id) h
      omega
    refine ⟨insert p s, by simp [hnot, hs], ?_⟩
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · exact ⟨hpp, by omega, by simpa [Nat.ModEq] using hmod⟩
    · exact hprime q hq


private def positiveInterval (X : ℕ) : Finset ℕ := Icc 1 X

private theorem card_positiveInterval (X : ℕ) : (positiveInterval X).card = X := by
  simp [positiveInterval, Nat.card_Icc]

private theorem card_multiples (X d : ℕ) :
    ((positiveInterval X).filter (fun a => d ∣ a)).card ≤ X / d := by
  rw [← card_positiveInterval (X / d)]
  refine card_le_card_of_injOn (fun a => a / d) ?_ ?_
  · intro a ha
    have ⟨ha, hd⟩ := mem_filter.mp ha
    have ⟨ha₁, ha₂⟩ := mem_Icc.mp ha
    have hm := Nat.div_mul_cancel hd
    apply mem_Icc.mpr
    constructor
    · by_contra! h
      have hz : a / d = 0 := Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp h)
      simp [hz] at hm
      omega
    · exact Nat.div_le_div_right ha₂
  · intro a ha b hb h
    exact (Nat.div_mul_cancel (mem_filter.mp ha).2).symm.trans <|
      (congrArg (· * d) h).trans (Nat.div_mul_cancel (mem_filter.mp hb).2)

private theorem reciprocal_fourth_bound (k : ℕ) :
    (2 : ℝ) / ((k : ℝ) + 2) ^ 4 ≤ 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) := by
  have h : (0 : ℝ) ≤ k := by positivity
  calc
    (2 : ℝ) / ((k : ℝ) + 2) ^ 4 ≤ 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      have h₁ : 2 * ((k : ℝ) + 1) ≤ ((k : ℝ) + 2) ^ 3 := by
        nlinarith [sq_nonneg (k : ℝ), mul_nonneg h (sq_nonneg (k : ℝ))]
      calc
        2 * (((k : ℝ) + 1) * ((k : ℝ) + 2)) =
            (2 * ((k : ℝ) + 1)) * ((k : ℝ) + 2) := by ring
        _ ≤ ((k : ℝ) + 2) ^ 3 * ((k : ℝ) + 2) :=
          mul_le_mul_of_nonneg_right h₁ (by positivity)
        _ = 1 * ((k : ℝ) + 2) ^ 4 := by ring
    _ = _ := by
      field_simp
      ring

private theorem sum_fourth_bound (X : ℕ) :
    (∑ k ∈ range X, (2 : ℝ) / ((k : ℝ) + 2) ^ 4) ≤ 1 := by
  calc
    _ ≤ ∑ k ∈ range X, (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) :=
      sum_le_sum fun k _ => reciprocal_fourth_bound k
    _ = 1 - 1 / ((X : ℝ) + 1) := by
      have h := Finset.sum_range_sub' (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) X
      convert h using 1 <;> simp [Nat.cast_add, add_assoc, one_add_one_eq_two]
    _ ≤ 1 := sub_le_self _ (by positivity)

private theorem count_primitive_lower (H : ℕ) :
    ((coefficientBound 3 H : ℕ) : ℝ) * (coefficientBound 2 H : ℝ) ≤
      2 * ((curves H).card : ℝ) := by
  classical
  let X := coefficientBound 3 H
  let Y := coefficientBound 2 H
  let good := (positiveInterval X).filter (fun a => ∀ d : ℕ, 1 < d → ¬ d ^ 4 ∣ a)
  let bad := (positiveInterval X).filter (fun a => ¬ ∀ d : ℕ, 1 < d → ¬ d ^ 4 ∣ a)
  have hsplit : good.card + bad.card = X := by
    rw [← card_positiveInterval X]
    exact card_filter_add_card_filter_not _
  have hbad : bad.card ≤ ∑ k ∈ range X, X / (k + 2) ^ 4 := by
    calc
      _ ≤ ((range X).biUnion fun k =>
          (positiveInterval X).filter (fun a => (k + 2) ^ 4 ∣ a)).card := by
        apply card_le_card
        intro a ha
        obtain ⟨ha, hb⟩ := mem_filter.mp ha
        push Not at hb
        obtain ⟨d, hd, hda⟩ := hb
        have ⟨ha₁, ha₂⟩ := mem_Icc.mp ha
        have hdp : d ≤ d ^ 4 := by
          simpa using Nat.pow_le_pow_right (by omega : 0 < d) (by decide : 1 ≤ 4)
        have hdX := hdp.trans ((Nat.le_of_dvd (by omega) hda).trans ha₂)
        exact mem_biUnion.mpr ⟨d - 2, mem_range.mpr (by omega), mem_filter.mpr
          ⟨ha, by simpa [Nat.sub_add_cancel (by omega : 2 ≤ d)] using hda⟩⟩
      _ ≤ ∑ k ∈ range X, ((positiveInterval X).filter
          (fun a => (k + 2) ^ 4 ∣ a)).card := card_biUnion_le
      _ ≤ _ := sum_le_sum fun k _ => card_multiples X ((k + 2) ^ 4)
  have hbadR : 2 * (bad.card : ℝ) ≤ (X : ℝ) := by
    calc
      _ ≤ 2 * ((∑ k ∈ range X, X / (k + 2) ^ 4 : ℕ) : ℝ) := by
        gcongr
      _ = ∑ k ∈ range X, 2 * ((X / (k + 2) ^ 4 : ℕ) : ℝ) := by
        rw [Nat.cast_sum, mul_sum]
      _ ≤ ∑ k ∈ range X, (X : ℝ) * (2 / ((k : ℝ) + 2) ^ 4) := by
        apply sum_le_sum
        intro k _
        have h := Nat.div_mul_le_self X ((k + 2) ^ 4)
        have hr : ((X / (k + 2) ^ 4 : ℕ) : ℝ) * ((k : ℝ) + 2) ^ 4 ≤ (X : ℝ) := by
          exact_mod_cast h
        have hd := (le_div_iff₀ (show 0 < ((k : ℝ) + 2) ^ 4 by positivity)).2 hr
        calc
          _ ≤ 2 * ((X : ℝ) / ((k : ℝ) + 2) ^ 4) :=
            mul_le_mul_of_nonneg_left hd (by norm_num)
          _ = _ := by ring
      _ ≤ X := by
        simpa only [← mul_sum, mul_one] using
          mul_le_mul_of_nonneg_left (sum_fourth_bound X) (Nat.cast_nonneg X)
  have hgoodR : (X : ℝ) ≤ 2 * (good.card : ℝ) := by
    have h : (good.card : ℝ) + (bad.card : ℝ) = (X : ℝ) := by exact_mod_cast hsplit
    linarith
  have hinj : good.card * Y ≤ (curves H).card := by
    rw [← card_positiveInterval Y, ← card_product]
    refine card_le_card_of_injOn (fun ab : ℕ × ℕ => ((ab.1 : ℤ), (ab.2 : ℤ))) ?_ ?_
    · intro ab hab
      obtain ⟨ha, hb⟩ := mem_product.mp hab
      obtain ⟨ha, hgood⟩ := mem_filter.mp ha
      have ⟨ha₁, ha₂⟩ := mem_Icc.mp ha
      have ⟨hb₁, hb₂⟩ := mem_Icc.mp hb
      have ha_pos : (0 : ℤ) < ab.1 := by exact_mod_cast (show 0 < ab.1 by omega)
      have hb_pos : (0 : ℤ) < ab.2 := by exact_mod_cast (show 0 < ab.2 by omega)
      change ((ab.1 : ℤ), (ab.2 : ℤ)) ∈ curves H
      apply mem_filter.mpr
      refine ⟨?_, ?_, ?_⟩
      · change ((ab.1 : ℤ), (ab.2 : ℤ)) ∈ coefficientBox X Y
        exact mem_product.mpr ⟨mem_Icc.mpr ⟨by dsimp; omega, by dsimp; exact_mod_cast ha₂⟩,
          mem_Icc.mpr ⟨by dsimp; omega, by dsimp; exact_mod_cast hb₂⟩⟩
      · rw [discr_eq]
        dsimp
        have h₁ : 0 < (ab.1 : ℤ) ^ 3 := pow_pos ha_pos _
        have h₂ : 0 < (ab.2 : ℤ) ^ 2 := pow_pos hb_pos _
        omega
      · intro d hd hdab
        have hdiv : (d : ℤ) ^ 4 ∣ (ab.1 : ℤ) := hdab.1
        exact hgood d hd (by exact_mod_cast hdiv)
    · intro a _ b _ hab
      apply Prod.ext
      · have h : (a.1 : ℤ) = (b.1 : ℤ) := congrArg Prod.fst hab
        exact_mod_cast h
      · have h : (a.2 : ℤ) = (b.2 : ℤ) := congrArg Prod.snd hab
        exact_mod_cast h
  change (X : ℝ) * (Y : ℝ) ≤ _
  have hi : (good.card : ℝ) * (Y : ℝ) ≤ ((curves H).card : ℝ) := by exact_mod_cast hinj
  calc
    _ ≤ (2 * (good.card : ℝ)) * (Y : ℝ) :=
      mul_le_mul_of_nonneg_right hgoodR (by positivity)
    _ = 2 * ((good.card : ℝ) * (Y : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hi (by norm_num)

private def intervalIndex (X : ℕ) (a : ℤ) : ℕ := (a + X).toNat

private theorem intervalIndex_cast {X : ℕ} {a : ℤ} (h : -(X : ℤ) ≤ a) :
    (intervalIndex X a : ℤ) = a + X :=
  Int.toNat_of_nonneg (by omega)

private theorem intervalIndex_le {X : ℕ} {a : ℤ} (h : a ∈ Icc (-(X : ℤ)) X) :
    intervalIndex X a ≤ 2 * X := by
  have ⟨h₁, h₂⟩ := mem_Icc.mp h
  have he := intervalIndex_cast h₁
  omega

private theorem card_squares_bound (X Y : ℕ) (s : Finset ℕ)
    (hprime : ∀ p ∈ s, p.Prime ∧ 4 < p ∧ p % 3 = 2) :
    ((coefficientBox X Y).filter (fun ab => IsSquare (shortModel ab).Δ)).card ≤
      ((2 * X) / (∏ p ∈ s, p) + 1) * (∏ p ∈ s, (p / 2 + 1)) * (2 * Y + 1) := by
  classical
  let M := ∏ p ∈ s, p
  let S := (coefficientBox X Y).filter (fun ab => IsSquare (shortModel ab).Δ)
  let root (ab : S) : ℤ := (mem_filter.mp ab.property).2.choose
  have root_sq (ab : S) : root ab ^ 2 = (shortModel ab.val).Δ := by
    simpa [root, pow_two] using (mem_filter.mp ab.property).2.choose_spec.symm
  have a_mem (ab : S) : ab.val.1 ∈ Icc (-(X : ℤ)) X :=
    (mem_product.mp (mem_filter.mp ab.property).1).1
  have b_mem (ab : S) : ab.val.2 ∈ Icc (-(Y : ℤ)) Y :=
    (mem_product.mp (mem_filter.mp ab.property).1).2
  let (p : s) : Fact (p.val.Prime) := ⟨(hprime p.val p.property).1⟩
  let encode (ab : S) :
      Fin ((2 * X) / M + 1) × ((p : s) → Fin (p.val / 2 + 1)) × Fin (2 * Y + 1) :=
    ⟨⟨intervalIndex X ab.val.1 / M,
        Nat.lt_succ_of_le (Nat.div_le_div_right (intervalIndex_le (a_mem ab)))⟩,
      fun p => smallRoot p.val (root ab : ZMod p.val),
      ⟨intervalIndex Y ab.val.2, Nat.lt_succ_of_le (intervalIndex_le (b_mem ab))⟩⟩
  have hinj : Function.Injective encode := by
    intro a b h
    have haq : intervalIndex X a.val.1 / M = intervalIndex X b.val.1 / M :=
      congrArg (fun w => w.1.val) h
    have hbindex : intervalIndex Y a.val.2 = intervalIndex Y b.val.2 :=
      congrArg (fun w => w.2.2.val) h
    have hb : a.val.2 = b.val.2 := by
      have ha' := intervalIndex_cast (mem_Icc.mp (b_mem a)).1
      have hb' := intervalIndex_cast (mem_Icc.mp (b_mem b)).1
      omega
    have hdvd_each (p : s) : (p.val : ℤ) ∣ b.val.1 - a.val.1 := by
      have hroot : smallRoot p.val (root a : ZMod p.val) =
          smallRoot p.val (root b : ZMod p.val) :=
        congrArg (fun w => w.2.1 p) h
      have hsq : ((root a : ℤ) : ZMod p.val) ^ 2 =
          ((root b : ℤ) : ZMod p.val) ^ 2 := by
        rw [← smallRoot_sq p.val (root a : ZMod p.val),
          ← smallRoot_sq p.val (root b : ZMod p.val), hroot]
      have hd : ((shortModel a.val).Δ : ZMod p.val) =
          ((shortModel b.val).Δ : ZMod p.val) := by
        rw [← root_sq a, ← root_sq b, Int.cast_pow, Int.cast_pow]
        exact hsq
      have hp₂ : (2 : ZMod p.val) ≠ 0 := by
        change ((2 : ℕ) : ZMod p.val) ≠ 0
        intro hz
        have hdiv := (ZMod.natCast_eq_zero_iff 2 p.val).mp hz
        have := Nat.le_of_dvd (by decide : 0 < 2) hdiv
        have := (hprime p.val p.property).2.1
        omega
      have hp₆₄ : (-64 : ZMod p.val) ≠ 0 := by
        rw [show (-64 : ZMod p.val) = -((2 : ZMod p.val) ^ 6) by norm_num]
        exact neg_ne_zero.mpr (pow_ne_zero _ hp₂)
      apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p.val).mp
      apply cube_injective p.val (hprime p.val p.property).2.2
      apply mul_left_cancel₀ hp₆₄
      simp only [discr_eq, Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_ofNat,
        Int.cast_pow, hb] at hd
      exact sub_left_injective hd
    have hcoprime : (s : Set ℕ).Pairwise (Function.onFun IsCoprime (fun p : ℕ => (p : ℤ))) := by
      intro p hp q hq hpq
      apply Nat.Coprime.isCoprime
      have hpp := (hprime p hp).1
      have hqq := (hprime q hq).1
      exact hpp.coprime_iff_not_dvd.mpr ((hqq.dvd_iff_eq hpp.ne_one).not.mpr hpq.symm)
    have hdiv : (M : ℤ) ∣ b.val.1 - a.val.1 := by
      dsimp [M]
      rw [Nat.cast_prod]
      exact Finset.prod_dvd_of_coprime hcoprime fun p hp => hdvd_each ⟨p, hp⟩
    have hmodeq : a.val.1 ≡ b.val.1 [ZMOD (M : ℤ)] := Int.modEq_iff_dvd.mpr hdiv
    have hindexes : (intervalIndex X a.val.1 : ℤ) ≡ (intervalIndex X b.val.1 : ℤ)
        [ZMOD (M : ℤ)] := by
      rw [intervalIndex_cast (mem_Icc.mp (a_mem a)).1,
        intervalIndex_cast (mem_Icc.mp (a_mem b)).1]
      exact hmodeq.add (Int.ModEq.refl _)
    have harem : intervalIndex X a.val.1 % M = intervalIndex X b.val.1 % M :=
      Int.natCast_modEq_iff.mp hindexes
    have haindex : intervalIndex X a.val.1 = intervalIndex X b.val.1 := by
      calc
        _ = intervalIndex X a.val.1 % M + M * (intervalIndex X a.val.1 / M) :=
          (Nat.mod_add_div _ _).symm
        _ = intervalIndex X b.val.1 % M + M * (intervalIndex X b.val.1 / M) := by rw [harem, haq]
        _ = _ := Nat.mod_add_div _ _
    apply Subtype.ext
    apply Prod.ext _ hb
    have ha' := intervalIndex_cast (mem_Icc.mp (a_mem a)).1
    have hb' := intervalIndex_cast (mem_Icc.mp (a_mem b)).1
    omega
  have hcard := Fintype.card_le_of_injective encode hinj
  simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin, Fintype.card_pi] at hcard
  rw [Finset.prod_coe_sort s (fun p => p / 2 + 1)] at hcard
  simpa only [mul_assoc] using hcard

private theorem prod_half_bound (s : Finset ℕ) (h : ∀ p ∈ s, 4 < p) :
    ((∏ p ∈ s, (p / 2 + 1) : ℕ) : ℝ) ≤
      (3 / 4 : ℝ) ^ s.card * ((∏ p ∈ s, p : ℕ) : ℝ) := by
  rw [Nat.cast_prod, Nat.cast_prod, ← prod_const (s := s), ← prod_mul_distrib]
  apply prod_le_prod (by intros; positivity)
  intro p hp
  have h₁ : 2 * (p / 2) ≤ p := by omega
  have h₂ : (4 : ℝ) ≤ p := by exact_mod_cast (h p hp).le
  have h₃ : 2 * ((p / 2 : ℕ) : ℝ) ≤ p := by exact_mod_cast h₁
  push_cast
  linarith

private theorem le_coefficientBound_iff {n k H : ℕ} (hk : 0 < k) :
    n ≤ coefficientBound k H ↔ n ^ k ≤ H := by
  constructor
  · intro h
    have hbound : (coefficientBound k H) ^ k ≤ H :=
      Nat.findGreatest_spec (P := fun m => m ^ k ≤ H) (Nat.zero_le H)
        (by simp [ne_of_gt hk])
    exact (Nat.pow_le_pow_left h k).trans hbound
  · intro h
    have hnH : n ≤ H := by
      by_cases hn : n = 0
      · simp [hn]
      · have hpow : n ≤ n ^ k := by
          simpa using Nat.pow_le_pow_right (Nat.pos_of_ne_zero hn) (show 1 ≤ k by omega)
        exact hpow.trans h
    exact Nat.le_findGreatest (P := fun m => m ^ k ≤ H) hnH h

private theorem count_square_upper (H : ℕ) (s : Finset ℕ)
    (hprime : ∀ p ∈ s, p.Prime ∧ 4 < p ∧ p % 3 = 2)
    (hM : (∏ p ∈ s, p) ≤ coefficientBound 3 H)
    (hY : 1 ≤ coefficientBound 2 H) :
    (((curves H).filter (fun ab => IsSquare (shortModel ab).Δ)).card : ℝ) ≤
      18 * (3 / 4 : ℝ) ^ s.card * ((curves H).card : ℝ) := by
  classical
  let X := coefficientBound 3 H
  let Y := coefficientBound 2 H
  let M := ∏ p ∈ s, p
  let Q := 2 * X / M + 1
  let K := ∏ p ∈ s, (p / 2 + 1)
  let L := 2 * Y + 1
  let r : ℝ := (3 / 4) ^ s.card
  have hcount :
      ((curves H).filter (fun ab => IsSquare (shortModel ab).Δ)).card ≤ Q * K * L := by
    apply (card_le_card ?_).trans (card_squares_bound X Y s hprime)
    intro ab ha
    rw [mem_filter] at ha ⊢
    exact ⟨(mem_filter.mp ha.1).1, ha.2⟩
  have hK : (K : ℝ) ≤ r * M := prod_half_bound s fun p hp => (hprime p hp).2.1
  have hQ : (Q : ℝ) * M ≤ 3 * X := by
    have h₁ : (M : ℝ) ≤ X := by exact_mod_cast hM
    have h₂ : ((2 * X / M : ℕ) : ℝ) * (M : ℝ) ≤ 2 * X := by
      exact_mod_cast Nat.div_mul_le_self (2 * X) M
    simp only [Q, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    linarith
  have hL : (L : ℝ) ≤ 3 * Y := by
    have h₁ : (1 : ℝ) ≤ Y := by exact_mod_cast hY
    simp only [L, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
    linarith
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hlower : (X : ℝ) * Y ≤ 2 * ((curves H).card : ℝ) := count_primitive_lower H
  calc
    _ ≤ (Q : ℝ) * K * L := by exact_mod_cast hcount
    _ ≤ (Q : ℝ) * (r * M) * L :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg Q))
        (Nat.cast_nonneg L)
    _ = ((Q : ℝ) * M) * L * r := by ring
    _ ≤ (3 * (X : ℝ)) * (3 * (Y : ℝ)) * r := by gcongr
    _ = (9 * r) * ((X : ℝ) * Y) := by ring
    _ ≤ (9 * r) * (2 * ((curves H).card : ℝ)) :=
      mul_le_mul_of_nonneg_left hlower (by positivity)
    _ = _ := by ring

end OMA.S_mo_218745

open OMA.S_mo_218745 Filter

theorem OMA.solution : type_of% @OMA.S_mo_218745.main := by
  classical
  rw [tendsto_order]
  constructor
  · intro a ha
    have hlim : Tendsto (fun k : ℕ => (18 : ℝ) * (3 / 4 : ℝ) ^ k) atTop (nhds 0) := by
      simpa using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (3 / 4 : ℝ))
          (by norm_num : (3 / 4 : ℝ) < 1)).const_mul (18 : ℝ)
    have hsmall : ∀ᶠ k : ℕ in atTop, 18 * (3 / 4 : ℝ) ^ k < 1 - a :=
      (tendsto_order.mp hlim).2 (1 - a) (sub_pos.mpr ha)
    obtain ⟨k, hk⟩ := eventually_atTop.mp hsmall
    obtain ⟨s, hcard, hprime⟩ := primes_of_card k
    let M := ∏ p ∈ s, p
    have hMpos : 0 < M := Finset.prod_pos fun p hp => (hprime p hp).1.pos
    filter_upwards [eventually_ge_atTop (max (M ^ 3) 1)] with H hH
    have hX : M ≤ coefficientBound 3 H :=
      (le_coefficientBound_iff (by decide)).2 ((le_max_left _ _).trans hH)
    have hY : 1 ≤ coefficientBound 2 H :=
      (le_coefficientBound_iff (by decide)).2 (by simpa using (le_max_right _ _).trans hH)
    have hden : 0 < ((curves H).card : ℝ) := by
      have hx : (0 : ℝ) < coefficientBound 3 H := by
        exact_mod_cast hMpos.trans_le hX
      have hy : (0 : ℝ) < coefficientBound 2 H := by
        exact_mod_cast (show 0 < coefficientBound 2 H from hY)
      have hp := mul_pos hx hy
      have hl := count_primitive_lower H
      linarith
    have hpart :
        ((nonsquareCurves H).card : ℝ) +
          (((curves H).filter (fun ab => IsSquare (shortModel ab).Δ)).card : ℝ) =
          ((curves H).card : ℝ) := by
      have h := Finset.card_filter_add_card_filter_not
        (s := curves H) (fun ab => IsSquare (shortModel ab).Δ)
      rw [add_comm]
      exact_mod_cast h
    have hub := count_square_upper H s hprime hX hY
    rw [hcard] at hub
    change a < ((nonsquareCurves H).card : ℝ) / (curves H).card
    refine (show a < 1 - 18 * (3 / 4 : ℝ) ^ k by linarith [hk k le_rfl]).trans_le ?_
    apply (le_div_iff₀ hden).2
    calc
      _ = ((curves H).card : ℝ) - (18 * (3 / 4 : ℝ) ^ k * ((curves H).card : ℝ)) := by ring
      _ ≤ _ := by linarith
  · intro a ha
    filter_upwards with H
    have hcount : (nonsquareCurves H).card ≤ (curves H).card :=
      Finset.card_filter_le _ _
    change ((nonsquareCurves H).card : ℝ) / (curves H).card < a
    apply lt_of_le_of_lt _ ha
    exact div_le_one_of_le₀ (by exact_mod_cast hcount) (Nat.cast_nonneg _)
