import OMAStatements.S_mo_228232

open OMA.S_mo_228232
open Filter

namespace OMA.P_mo_228232

lemma density_bounds (A : Set ℕ) : 0 ≤ upperDensity A ∧ upperDensity A ≤ 1 := by
  have h₀ : ∀ n : ℕ, 0 ≤ ((A ∩ Set.Icc 1 n).ncard : ℝ) / n := fun n => by positivity
  have h₁ : ∀ n : ℕ, ((A ∩ Set.Icc 1 n).ncard : ℝ) / n ≤ 1 := by
    intro n
    have hc : (A ∩ Set.Icc 1 n).ncard ≤ n := by
      calc
        _ ≤ (Set.Icc (1 : ℕ) n).ncard := Set.ncard_le_ncard Set.inter_subset_right
        _ = n := by simp
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · apply (div_le_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n)).2
      simpa using (Nat.cast_le.mpr hc : ((A ∩ Set.Icc 1 n).ncard : ℝ) ≤ n)
  unfold upperDensity
  exact ⟨le_limsup_of_frequently_le (Frequently.of_forall h₀) ⟨1, eventually_map.mpr (Eventually.of_forall h₁)⟩,
    limsup_le_of_le (u := fun n : ℕ => ((A ∩ Set.Icc 1 n).ncard : ℝ) / n) (isCoboundedUnder_le_of_le atTop h₀) (Eventually.of_forall h₁)⟩

lemma cover (X : Set ℕ) (hX : ∀ x ∈ X, 1 ≤ x) :
    IsAPUnion (AP 1 1) ∧ X ⊆ AP 1 1 := by
  constructor
  · refine ⟨{(1, 1)}, ?_, by simp⟩
    simp
  · intro x hx
    exact ⟨x - 1, by simpa using (Nat.add_sub_of_le (hX x hx)).symm⟩

def stage (A : ℕ → Set ℕ) (X : Set ℕ) (n : ℕ) (q : ℝ) (k : ℕ) : Prop :=
  k ≤ n ∧ ∀ i ≤ k, upperDensity (A i) < q → ¬ (X ∩ Set.Icc 1 n ⊆ A i)

def signals (A : ℕ → Set ℕ) (X : Set ℕ) (n : ℕ) : Set ℝ :=
  insert 0 {q | 0 ≤ q ∧ q ≤ 1 ∧ ∃ k, stage A X (n+1) q k ∧ ¬ stage A X n q k}

lemma signals_bound (A : ℕ → Set ℕ) (X : Set ℕ) (n : ℕ) : BddAbove (signals A X n) := by
  refine ⟨1, ?_⟩
  intro q hq
  rcases hq with rfl | hq
  · norm_num
  · exact hq.2.1

lemma truncate_stage (A : ℕ → Set ℕ) (X : Set ℕ) (n m : ℕ) (h : m ≤ n) (q : ℝ) (k : ℕ) :
    stage A (X ∩ Set.Icc 1 n) m q k ↔ stage A X m q k := by
  have he : (X ∩ Set.Icc 1 n) ∩ Set.Icc 1 m = X ∩ Set.Icc 1 m := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Icc]
    constructor
    · rintro ⟨⟨hx, _⟩, hm⟩
      exact ⟨hx, hm⟩
    · rintro ⟨hx, hm⟩
      exact ⟨⟨hx, hm.1, hm.2.trans h⟩, hm⟩
  simp only [stage, he]

lemma stable (A : ℕ → Set ℕ) (X : Set ℕ) (hX : ∀ x ∈ X, 1 ≤ x) (k : ℕ) :
    ∀ᶠ n in atTop, ∀ i ≤ k, (X ∩ Set.Icc 1 n ⊆ A i ↔ X ⊆ A i) := by
  classical
  have h : ∀ i : ℕ, ∀ᶠ n in atTop, X ∩ Set.Icc 1 n ⊆ A i ↔ X ⊆ A i := by
    intro i
    by_cases hi : X ⊆ A i
    · exact Eventually.of_forall fun n => ⟨fun _ => hi, fun _ => Set.inter_subset_left.trans hi⟩
    · obtain ⟨x, hx, hxi⟩ := Set.not_subset.mp hi
      refine eventually_atTop.2 ⟨x, fun n hn => ⟨fun hs => ?_, fun h => (hi h).elim⟩⟩
      exact (hxi (hs ⟨hx, hX x hx, hn⟩)).elim
  simpa only [Finset.mem_range, Nat.lt_succ_iff] using
    (eventually_all_finset (Finset.range (k+1))).2 (fun i _ => h i)

lemma frequent_signal (A : ℕ → Set ℕ) (X : Set ℕ) (hX : ∀ x ∈ X, 1 ≤ x)
    (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (h : ∀ i, upperDensity (A i) < q → ¬ X ⊆ A i) :
    ∃ᶠ n in atTop, q ∈ signals A X n := by
  classical
  refine frequently_atTop.2 fun N => ?_
  let k := N+1
  obtain ⟨M, hM⟩ := eventually_atTop.1 (stable A X hX k)
  have hex : ∃ n, stage A X n q k := by
    refine ⟨max M k, le_max_right _ _, fun i hi hd hs => ?_⟩
    exact h i hd ((hM _ (le_max_left _ _) i hi).mp hs)
  have hs := Nat.find_spec hex
  have hle : k ≤ Nat.find hex := hs.1
  have hpos : 0 < Nat.find hex := by dsimp [k] at hle; omega
  refine ⟨Nat.find hex - 1, by dsimp [k] at hle; omega, Or.inr ⟨hq, hq', k, ?_, ?_⟩⟩
  · rwa [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find hex)]
  · exact Nat.find_min hex (by omega)

lemma upper_signal (A : ℕ → Set ℕ) (X : Set ℕ) (hX : ∀ x ∈ X, 1 ≤ x)
    (j : ℕ) (hj : X ⊆ A j) :
    ∀ᶠ n in atTop, sSup (signals A X n) ≤ upperDensity (A j) := by
  filter_upwards [stable A X hX j, eventually_atTop.2 ⟨j, fun n hn => hn⟩] with n hn hjn
  refine csSup_le (s := signals A X n) ⟨0, Or.inl rfl⟩ ?_
  intro q hq
  rcases hq with rfl | ⟨_, _, k, hs, hns⟩
  · exact (density_bounds _).1
  · by_contra! hd
    have hk : k < j := by
      by_contra! hkj
      exact hs.2 j hkj hd (Set.inter_subset_left.trans hj)
    apply hns
    refine ⟨by omega, fun i hi hdi hsub => hs.2 i hi hdi ?_⟩
    exact Set.inter_subset_left.trans ((hn i (by omega)).mp hsub)

end OMA.P_mo_228232

open OMA.P_mo_228232

theorem OMA.solution : type_of% @OMA.S_mo_228232.main := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat (Finset (ℕ × ℕ))
  let A : ℕ → Set ℕ := fun i => if ∀ p ∈ e i, 1 ≤ p.1 ∧ 1 ≤ p.2 then ⋃ p ∈ e i, AP p.1 p.2 else AP 1 1
  have ha : ∀ i, IsAPUnion (A i) := by
    intro i
    dsimp [A]
    split_ifs with h
    · exact ⟨e i, h, rfl⟩
    · exact (cover ∅ (by simp)).1
  have hall : ∀ B, IsAPUnion B → ∃ i, A i = B := by
    rintro B ⟨I, hI, rfl⟩
    obtain ⟨i, hi⟩ := he I
    exact ⟨i, by dsimp [A]; rw [hi, if_pos hI]⟩
  refine ⟨fun n S => sSup (signals A S (n-1)), fun X hX => ?_⟩
  have heq : ∀ n, signals A (X ∩ Set.Icc 1 (n+1)) n = signals A X n := by
    intro n
    simp only [signals, truncate_stage A X (n+1) n (by omega), truncate_stage A X (n+1) (n+1) le_rfl]
  rw [← limsup_nat_add _ 1]
  simp only [Nat.add_sub_cancel, heq]
  let D := {δ : ℝ | ∃ B, IsAPUnion B ∧ X ⊆ B ∧ δ = upperDensity B}
  have hD : D.Nonempty := ⟨upperDensity (AP 1 1), AP 1 1, (cover X hX).1, (cover X hX).2, rfl⟩
  have hDb : BddBelow D := ⟨0, fun d ⟨B, _, _, hd⟩ => hd ▸ (density_bounds B).1⟩
  have hB : 0 ≤ upperBuck X := le_csInf hD fun d ⟨B, _, _, hd⟩ => hd ▸ (density_bounds B).1
  have hB' : upperBuck X ≤ 1 := (csInf_le hDb hD.choose_spec).trans (by
    obtain ⟨B, _, _, hd⟩ := hD.choose_spec
    rw [hd]; exact (density_bounds B).2)
  apply le_antisymm
  · by_contra! h
    obtain ⟨q, hq, hq'⟩ := EReal.exists_between_coe_real h
    have hz : ((0 : ℝ) : EReal) ≤ limsup (fun n : ℕ => ((sSup (signals A X n) : ℝ) : EReal)) atTop :=
      le_limsup_of_frequently_le (Frequently.of_forall fun n => EReal.coe_le_coe (le_csSup (signals_bound A X n) (Or.inl rfl)))
    have : 0 ≤ q := EReal.coe_le_coe_iff.mp (hz.trans hq.le)
    have hqB : q < upperBuck X := EReal.coe_lt_coe_iff.mp hq'
    have hq1 : q ≤ 1 := hqB.le.trans hB'
    have hfreq := frequent_signal A X hX q this hq1 (fun i hi hsub =>
      (not_lt_of_ge (csInf_le hDb ⟨A i, ha i, hsub, rfl⟩)) (hi.trans hqB))
    have hlim := le_limsup_of_frequently_le (hfreq.mono fun n hn =>
      EReal.coe_le_coe (le_csSup (signals_bound A X n) hn))
    exact (not_lt_of_ge hlim) hq
  · by_contra! h
    obtain ⟨q, hq, hq'⟩ := EReal.exists_between_coe_real h
    obtain ⟨d, hd, hdq⟩ := exists_lt_of_csInf_lt hD (EReal.coe_lt_coe_iff.mp hq)
    obtain ⟨B, hBap, hBX, rfl⟩ := hd
    obtain ⟨j, hj⟩ := hall B hBap
    have hu := limsup_le_of_le (u := fun n => ((sSup (signals A X n) : ℝ) : EReal))
      (h := (upper_signal A X hX j (hj.symm ▸ hBX)).mono fun _ hn => EReal.coe_le_coe hn)
    rw [hj] at hu
    exact (not_lt_of_ge hu) ((EReal.coe_lt_coe hdq).trans hq')
