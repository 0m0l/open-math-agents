import OMAReductions.R_Erdos142_erdos_142_variants_lower_R10_H1_R2_H1_R2_H1_R1

-- Credit: @NathanNT
open Finset Real

-- Count bad tuples using the exponential majorant for a missed point.
private lemma below_all_tuples {n q a r : ℕ} (hn : 0 < n) (hq : 0 < q) (ha : a ≤ q)
    (h : log n * (q : ℝ) < r * (a : ℝ)) :
    n * (q - a) ^ r < q ^ r := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hp : (0 : ℝ) < q := by positivity
  have hu : ((q : ℝ) - a) / q ≤ exp (-(a : ℝ) / q) := by
    rw [sub_div, div_self hp.ne', sub_eq_add_neg, add_comm, ← neg_div]
    exact Real.add_one_le_exp _
  have hn : 0 ≤ ((q : ℝ) - a) / q :=
    div_nonneg (sub_nonneg.mpr (by exact_mod_cast ha)) hp.le
  have ht : (n : ℝ) * (((q : ℝ) - a) / q) ^ r < 1 := by
    calc
      _ ≤ (n : ℝ) * exp (-(a : ℝ) / q) ^ r :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn hu r) hn0.le
      _ = exp (log n + (r : ℝ) * (-(a : ℝ) / q)) := by
        rw [Real.exp_add, Real.exp_log hn0, Real.exp_nat_mul]
      _ < 1 := by
        apply Real.exp_lt_one_iff.mpr
        have := (lt_div_iff₀ hp).mpr h
        rw [neg_div, mul_neg, ← mul_div_assoc]
        linarith
  rw [div_pow, ← mul_div_assoc, div_lt_one (by positivity)] at ht
  have hcast : ((n * (q - a) ^ r : ℕ) : ℝ) < (↑(q ^ r : ℕ) : ℝ) := by
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub ha] using ht
  exact_mod_cast hcast

-- A set anywhere in [0,2N) suffices. Using the full interval also
-- allows the value zero, whose natural binary logarithm is zero.
private lemma cover_double {N m : ℕ} (hN : 0 < N) (hlog : log N ≤ m)
    (S : Finset ℕ) (hs : S ⊆ range (2 * N)) (hn : S.Nonempty) :
    ∃ (r : ℕ) (c : ℕ → Fin r) (t : Fin r → ℤ),
      (r : ℝ) * S.card ≤ 6 * ((m : ℝ) + 1) * N ∧
      ∀ x : ℕ, x < N → ∃ y ∈ S, (y : ℤ) = x + t (c x) := by
  let R : ℝ := 4 * (m + 1 : ℝ) * N / S.card
  let r := ⌈R⌉₊
  let D := range (3 * N)
  let hit := fun x => S.image fun y => y + N - x
  let bad := fun x => Fintype.piFinset fun _ : Fin r => D \ hit x
  let allT := Fintype.piFinset fun _ : Fin r => D
  have ha : 0 < (S.card : ℝ) := by exact_mod_cast card_pos.mpr hn
  have hR : 0 < R := by unfold R; positivity
  have hr : R ≤ (r : ℝ) := Nat.le_ceil _
  have hr0 : 0 < r := Nat.cast_pos (α := ℝ) |>.mp (hR.trans_le hr)
  have hc : S.card ≤ 2 * N := by simpa using card_le_card hs
  have hbudget : (r : ℝ) * S.card ≤ 6 * (m + 1 : ℝ) * N := by
    have hu : (r : ℝ) < R + 1 := Nat.ceil_lt_add_one hR.le
    have hu' := mul_lt_mul_of_pos_right hu ha
    unfold R at hu'
    rw [add_mul, div_mul_cancel₀ _ ha.ne'] at hu'
    have hc' : (S.card : ℝ) ≤ 2 * N := by exact_mod_cast hc
    linarith [show 0 ≤ (m : ℝ) * N by positivity]
  have bound : N * (3 * N - S.card) ^ r < (3 * N) ^ r := by
    refine below_all_tuples hN (by positivity) (by omega) ?_
    have hl := (div_le_iff₀ ha).mp hr
    calc
      _ ≤ (m : ℝ) * (↑(3 * N : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right hlog (by positivity)
      _ < 4 * (m + 1 : ℝ) * N := by
        push_cast
        linarith [show 0 ≤ (m : ℝ) * N by positivity, show 0 < (N : ℝ) by positivity]
      _ ≤ _ := hl
  have cost (x) (hx : x ∈ range N) : (bad x).card = (3 * N - S.card) ^ r := by
    have hu := mem_range.mp hx
    have sub : hit x ⊆ D := by
      intro z hz
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
      have hy' := mem_range.mp (hs hy)
      exact mem_range.mpr (by omega)
    have inj : Set.InjOn (fun y : ℕ => y + N - x) (↑S : Set ℕ) := by
      intro y _ z _ he
      dsimp at he
      omega
    have hcard : (hit x).card = S.card := card_image_of_injOn inj
    simp only [bad,Fintype.card_piFinset,card_sdiff_of_subset sub,hcard,prod_const,
      card_univ,Fintype.card_fin,show D.card = 3 * N from card_range _]
  have lt : ((range N).biUnion bad).card < allT.card := by
    calc
      _ ≤ ∑ x ∈ range N, (bad x).card := card_biUnion_le
      _ = N * (3 * N - S.card) ^ r := by rw [sum_congr rfl cost]; simp
      _ < (3 * N) ^ r := bound
      _ = _ := by simp [allT,D]
  obtain ⟨t,htt,hgood⟩ := exists_mem_notMem_of_card_lt_card lt
  have select (x : ℕ) : ∃ i : Fin r, x < N → ∃ y ∈ S, (y : ℤ) = x + ((t i : ℤ) - N) := by
    by_cases hx : x < N
    · by_contra no
      apply hgood
      refine mem_biUnion.mpr ⟨x,mem_range.mpr hx,Fintype.mem_piFinset.mpr ?_⟩
      intro i
      refine mem_sdiff.mpr ⟨Fintype.mem_piFinset.mp htt i,?_⟩
      intro hi
      obtain ⟨y,hy,he⟩ := mem_image.mp hi
      exact no ⟨i,fun _ => ⟨y,hy,by omega⟩⟩
    · exact ⟨⟨0,hr0⟩,fun h => (hx h).elim⟩
  choose c hcov using select
  exact ⟨r,c,fun i => (t i : ℤ) - N,hbudget,hcov⟩

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R10_H1_R2_H1_R2_H1_R1.H1 := by
  intro m S hs hn
  have sub : S ⊆ range (2 * 2 ^ m) := by
    intro x hx
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) x
    rw [← Nat.log2_eq_log_two, hs x hx, pow_succ, mul_comm] at h
    exact mem_range.mpr h
  have hl : log (↑(2 ^ m : ℕ) : ℝ) ≤ m := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    exact mul_le_of_le_one_right (by positivity)
      ((Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)).trans (by norm_num))
  obtain ⟨r,c,t,hb,hc⟩ := cover_double (by positivity) hl S sub hn
  refine ⟨r,c,t,hb.trans ?_,hc⟩
  push_cast
  linarith [show 0 ≤ ((m : ℝ)+1) * 2 ^ m by positivity]
