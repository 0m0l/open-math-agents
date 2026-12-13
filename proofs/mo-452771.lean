import OMAStatements.S_mo_452771

-- Adapted from the Apache-2.0 open batch PR #187754 by xor2k.

open OMA.S_mo_452771

namespace OMA452771Proof

open Filter

abbrev HasTail (p : ℕ → Bool) (b : Bool) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, p n = b

lemma finset_bound (s : Finset ℕ) : ∃ N : ℕ, ∀ n ≥ N, n ∉ s := by
  refine ⟨s.sup id + 1, ?_⟩
  intro n hn hs
  have h : id n ≤ s.sup id := Finset.le_sup hs
  change n ≤ s.sup id at h
  omega

lemma perm_bound (σ : Equiv.Perm ℕ) (B : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, B ≤ σ n := by
  obtain ⟨N, hN⟩ := finset_bound ((Finset.range B).image (fun n => σ.symm n))
  refine ⟨N, fun n hn => ?_⟩
  by_contra h
  exact hN n hn (Finset.mem_image.mpr
    ⟨σ n, Finset.mem_range.mpr (by omega), σ.symm_apply_apply n⟩)

lemma tail_comp (σ : Equiv.Perm ℕ) {p : ℕ → Bool} {b : Bool}
    (h : HasTail p b) : HasTail (p ∘ σ) b := by
  obtain ⟨B, hB⟩ := h
  obtain ⟨N, hN⟩ := perm_bound σ B
  exact ⟨N, fun n hn => hB (σ n) (hN n hn)⟩

def jumps (p : ℕ → Bool) (N : ℕ) : Finset ℕ :=
  (Finset.range N).filter (fun n => p n ≠ p (n + 1))

lemma jumps_mono (p : ℕ → Bool) {M N : ℕ} (h : M ≤ N) :
    jumps p M ⊆ jumps p N := by
  intro n hn
  obtain ⟨hn, hj⟩ := Finset.mem_filter.mp hn
  exact Finset.mem_filter.mpr ⟨Finset.range_mono h hn, hj⟩

lemma jumps_agree {p q : ℕ → Bool} {N : ℕ} (h : ∀ n ≤ N, p n = q n) :
    jumps p N = jumps q N := by
  ext n
  simp only [jumps, Finset.mem_filter]
  constructor <;> rintro ⟨hn, hj⟩ <;> refine ⟨hn, ?_⟩
  all_goals
    have hn' := Finset.mem_range.mp hn
    have h₀ := h n (by omega)
    have h₁ := h (n + 1) (by omega)
    simpa only [h₀, h₁] using hj

lemma jumps_change {p q : ℕ → Bool} {B : ℕ}
    (h : ∀ n ≥ B, q n = p n) (M : ℕ) :
    (jumps q M).card ≤ (jumps p M).card + B := by
  have hs : jumps q M ⊆ jumps p M ∪ Finset.range B := by
    intro n hn
    obtain ⟨hn, hj⟩ := Finset.mem_filter.mp hn
    apply Finset.mem_union.mpr
    by_cases hlt : n < B
    · exact Or.inr (Finset.mem_range.mpr hlt)
    · exact Or.inl (Finset.mem_filter.mpr ⟨hn, by
        simpa only [h n (by omega), h (n + 1) (by omega)] using hj⟩)
  exact (Finset.card_le_card hs).trans (by
    simpa only [Finset.card_range] using
      Finset.card_union_le (jumps p M) (Finset.range B))

lemma constant_tail_of_jumps {p : ℕ → Bool} {D : ℕ}
    (h : ∀ N, (jumps p N).card ≤ D) :
    ∃ B : ℕ, ∀ n ≥ B, p n = p B := by
  classical
  let T := (Finset.range (D + 1)).filter (fun k => ∃ N, (jumps p N).card = k)
  have hT (N : ℕ) : (jumps p N).card ∈ T := by
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (h N)), ⟨N, rfl⟩⟩
  obtain ⟨d, hd, hdmax⟩ := Finset.exists_max_image T id ⟨_, hT 0⟩
  obtain ⟨B, hB⟩ := (Finset.mem_filter.mp hd).2
  have hs (n : ℕ) (hn : B ≤ n) : p n = p (n + 1) := by
    by_contra hne
    have hsub : jumps p B ⊆ jumps p (n + 1) := jumps_mono p (by omega)
    have hstrict : jumps p B ⊂ jumps p (n + 1) := by
      apply (Finset.ssubset_iff_of_subset hsub).mpr
      refine ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hne⟩, ?_⟩
      intro hm
      have hh := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
      omega
    have hlt := Finset.card_lt_card hstrict
    have hle : (jumps p (n + 1)).card ≤ d := hdmax _ (hT (n + 1))
    omega
  have he (k : ℕ) : p (B + k) = p B := by
    induction k with
    | zero => rfl
    | succ k ih => exact (hs (B + k) (by omega)).symm.trans ih
  refine ⟨B, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  exact he k

lemma run_end {p : ℕ → Bool} (h : HasTail p false) {x : ℕ} (hx : p x = true) :
    ∃ r : ℕ, x ≤ r ∧ p (r + 1) = false ∧
      ∀ y, x ≤ y → y ≤ r → p y = true := by
  obtain ⟨B, hB⟩ := h
  have hex : ∃ r : ℕ, x ≤ r ∧ p (r + 1) = false := by
    refine ⟨max x B, le_max_left _ _, hB _ ?_⟩
    exact (le_max_right x B).trans (Nat.le_succ _)
  let r := Nat.find hex
  have hr : x ≤ r ∧ p (r + 1) = false := Nat.find_spec hex
  refine ⟨r, hr.1, hr.2, fun y hxy hyr => ?_⟩
  by_cases hy : y = x
  · simpa only [hy] using hx
  · cases e : p y with
    | true => rfl
    | false =>
      have he : y - 1 + 1 = y := by omega
      have hpred : x ≤ y - 1 ∧ p (y - 1 + 1) = false :=
        ⟨by omega, by simpa only [he] using e⟩
      have hle : r ≤ y - 1 := Nat.find_min' hex hpred
      omega

lemma intervals_of_jumps {p : ℕ → Bool} {K : ℕ} (h : HasTail p false)
    (hj : ∀ N, (jumps p N).card ≤ K) :
    IsUnionOfIntervals K {n | p n = true} := by
  classical
  obtain ⟨B, hB⟩ := h
  let C := (Finset.range B).filter (fun n => p n = true ∧ p (n + 1) = false)
  have hc : C ⊆ jumps p B := by
    intro n hn
    obtain ⟨hn, ht, hf⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨hn, by simp [ht, hf]⟩
  have startExists (r : ↥C) :
      ∃ l : ℕ, ∀ y, l ≤ y → y ≤ r.val → p y = true := by
    refine ⟨r.val, fun y h₁ h₂ => ?_⟩
    have he : y = r.val := le_antisymm h₂ h₁
    exact he.symm ▸ (Finset.mem_filter.mp r.property).2.1
  let l (r : ↥C) := Nat.find (startExists r)
  let e : Fin C.card ≃ ↥C := C.equivFin.symm
  refine ⟨C.card, (Finset.card_le_card hc).trans (hj B),
    fun j => l (e j), fun j => (e j).val, ?_⟩
  ext x
  change (p x = true) ↔ x ∈ ⋃ j : Fin C.card, Set.Icc (l (e j)) (e j).val
  rw [Set.mem_iUnion]
  constructor
  · intro hx
    obtain ⟨r, hxr, hrf, hrun⟩ := run_end (show HasTail p false from ⟨B, hB⟩) hx
    have hrt := hrun r hxr le_rfl
    have hrB : r < B := by
      by_contra hn
      have hf := hB r (by omega)
      rw [hrt] at hf
      contradiction
    let r' : ↥C := ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hrB, hrt, hrf⟩⟩
    refine ⟨e.symm r', ?_⟩
    rw [e.apply_symm_apply]
    exact ⟨Nat.find_min' (startExists r') hrun, hxr⟩
  · rintro ⟨j, hx⟩
    exact Nat.find_spec (startExists (e j)) x hx.1 hx.2

lemma filtration_of_prefixes (σ : Equiv.Perm ℕ) (K : ℕ)
    (h : ∀ B : ℕ, ∃ p : ℕ → Bool, HasTail p false ∧
      (∀ n < B, p n = true) ∧ (∀ M, (jumps p M).card ≤ K) ∧
      (∀ M, (jumps (p ∘ σ) M).card ≤ K)) : IntervalCondition σ := by
  classical
  choose p hp hprefix hj hjσ using h
  let bound (B : ℕ) := Classical.choose (hp B)
  have hbound (B : ℕ) : ∀ n ≥ bound B, p B n = false := Classical.choose_spec (hp B)
  let levels : ℕ → ℕ := Nat.rec 0 (fun i r => max (i + 1) (bound r))
  let S (i : ℕ) : Set ℕ := {n | p (levels i) (σ n) = true}
  refine ⟨K, S, monotone_nat_of_le_succ ?_, ?_, ?_⟩
  · intro i n hn
    change p (levels i) (σ n) = true at hn
    have hlt : σ n < bound (levels i) := by
      by_contra hh
      have hf := hbound (levels i) (σ n) (by omega)
      rw [hn] at hf
      contradiction
    change p (levels (i + 1)) (σ n) = true
    apply hprefix
    change σ n < max (i + 1) (bound (levels i))
    exact hlt.trans_le (le_max_right _ _)
  · ext n
    simp only [Set.mem_univ, iff_true, Set.mem_iUnion]
    refine ⟨σ n + 1, ?_⟩
    change p (levels (σ n + 1)) (σ n) = true
    apply hprefix
    change σ n < max (σ n + 1) (bound (levels (σ n)))
    exact (Nat.lt_succ_self _).trans_le (le_max_left _ _)
  · intro i
    refine ⟨intervals_of_jumps (tail_comp σ (hp (levels i))) (hjσ (levels i)), ?_⟩
    have himage : σ '' S i = {n | p (levels i) n = true} := by
      ext n
      constructor
      · rintro ⟨j, hj', rfl⟩
        exact hj'
      · intro hn
        refine ⟨σ.symm n, ?_, σ.apply_symm_apply n⟩
        change p (levels i) (σ (σ.symm n)) = true
        rw [σ.apply_symm_apply]
        exact hn
    rw [himage]
    exact intervals_of_jumps (hp (levels i)) (hj (levels i))

noncomputable def jump (p : ℕ → Bool) (n : ℕ) : ℝ :=
  if p n ≠ p (n + 1) then 1 else 0

lemma jump_nonneg (p : ℕ → Bool) (n : ℕ) : 0 ≤ jump p n := by
  unfold jump
  split <;> norm_num

lemma sum_jump (p : ℕ → Bool) (M : ℕ) :
    ((jumps p M).card : ℝ) = ∑ n ∈ Finset.range M, jump p n := by
  simp only [jump, jumps, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

noncomputable def cutCost (σ : Equiv.Perm ℕ) (w : ℕ → ℝ) (p : ℕ → Bool) (M : ℕ) : ℝ :=
  ∑ n ∈ Finset.range M, w n * (jump p n + jump (p ∘ σ) n)

def Valid (σ : Equiv.Perm ℕ) (w : ℕ → ℝ) : Prop :=
  ∀ p : ℕ → Bool, HasTail p false → p 0 = true → ∃ M, 1 ≤ cutCost σ w p M

lemma cost_agree (σ : Equiv.Perm ℕ) {w v : ℕ → ℝ} {p q : ℕ → Bool} {M : ℕ}
    (hw : ∀ n < M, w n = v n) (h₁ : ∀ n ≤ M, p n = q n)
    (h₂ : ∀ n ≤ M, p (σ n) = q (σ n)) :
    cutCost σ w p M = cutCost σ v q M := by
  unfold cutCost
  apply Finset.sum_congr rfl
  intro n hn
  have hn' := Finset.mem_range.mp hn
  simp only [jump, Function.comp_apply, hw n hn', h₁ n (by omega),
    h₁ (n + 1) (by omega), h₂ n (by omega), h₂ (n + 1) (by omega)]

lemma valid_at (σ : Equiv.Perm ℕ) {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n) (hv : Valid σ w)
    {p : ℕ → Bool} {N : ℕ} (h₀ : p 0 = true)
    (hN : ∀ n ≥ N, p n = false ∧ p (σ n) = false) :
    1 ≤ cutCost σ w p N := by
  obtain ⟨M, hM⟩ := hv p ⟨N, fun n hn => (hN n hn).1⟩ h₀
  by_cases h : M ≤ N
  · refine hM.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) ?_)
    intro n _ _
    exact mul_nonneg (hw n) (add_nonneg (jump_nonneg _ _) (jump_nonneg _ _))
  · have he : cutCost σ w p N = cutCost σ w p M := by
      unfold cutCost
      apply Finset.sum_subset (Finset.range_mono (show N ≤ M by omega))
      intro n _ hn
      have hge : N ≤ n := by
        by_contra hh
        exact hn (Finset.mem_range.mpr (by omega))
      obtain ⟨h₁, h₂⟩ := hN n hge
      obtain ⟨h₃, h₄⟩ := hN (n + 1) (by omega)
      simp [jump, h₁, h₂, h₃, h₄]
    exact he.symm ▸ hM

lemma valid_one (σ : Equiv.Perm ℕ) : Valid σ (fun _ => 1) := by
  intro p hp h₀
  obtain ⟨r, hr, hrf, hrun⟩ := run_end hp h₀
  have hj : jump p r = 1 := by simp [jump, hrun r hr le_rfl, hrf]
  refine ⟨r + 1, ?_⟩
  calc
    (1 : ℝ) ≤ 1 * (jump p r + jump (p ∘ σ) r) := by
      rw [hj, one_mul]
      linarith only [jump_nonneg (p ∘ σ) r]
    _ ≤ cutCost σ (fun _ => 1) p (r + 1) := by
      unfold cutCost
      exact Finset.single_le_sum
        (fun n _ => mul_nonneg zero_le_one (add_nonneg (jump_nonneg p n) (jump_nonneg (p ∘ σ) n)))
        (Finset.mem_range.mpr (Nat.lt_succ_self r))

lemma counts_of_cost (σ : Equiv.Perm ℕ) {w : ℕ → ℝ} {D : ℕ} (hD : 0 < D)
    (hw : ∀ n, 1 / (D : ℝ) ≤ w n) {p : ℕ → Bool} {M : ℕ}
    (hc : cutCost σ w p M < 1) :
    (jumps p M).card ≤ D ∧ (jumps (p ∘ σ) M).card ≤ D := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hw₀ (n : ℕ) : 0 ≤ w n := (div_nonneg zero_le_one hD'.le).trans (hw n)
  have aux (q : ℕ → Bool) (hq : ∀ n, jump q n ≤ jump p n + jump (p ∘ σ) n) :
      (jumps q M).card ≤ D := by
    have hs : (1 / (D : ℝ)) * ((jumps q M).card : ℝ) ≤ cutCost σ w p M := by
      rw [sum_jump, Finset.mul_sum]
      exact Finset.sum_le_sum (fun n _ =>
        mul_le_mul (hw n) (hq n) (jump_nonneg _ _) (hw₀ n))
    have ht : ((jumps q M).card : ℝ) / (D : ℝ) < 1 := by
      calc
        _ = (1 / (D : ℝ)) * ((jumps q M).card : ℝ) := by ring
        _ < 1 := hs.trans_lt hc
    have ht' : ((jumps q M).card : ℝ) < (D : ℝ) := by
      simpa only [one_mul] using (div_lt_iff₀ hD').mp ht
    exact le_of_lt (by exact_mod_cast ht')
  exact ⟨aux p (fun n => le_add_of_nonneg_right (jump_nonneg _ _)),
    aux (p ∘ σ) (fun n => le_add_of_nonneg_left (jump_nonneg _ _))⟩

lemma eventually_agree {u : ℕ → ℕ → Bool} {p : ℕ → Bool}
    (h : ∀ n, ∀ᶠ j in atTop, u j n = p n) (N : ℕ) :
    ∀ᶠ j in atTop, ∀ n ≤ N, u j n = p n := by
  induction N with
  | zero =>
    exact (h 0).mono (fun j hj n hn => by
      have e : n = 0 := by omega
      simpa only [e] using hj)
  | succ N ih =>
    refine (ih.and (h (N + 1))).mono (fun j hj n hn => ?_)
    by_cases hh : n ≤ N
    · exact hj.1 n hh
    · have e : n = N + 1 := by omega
      simpa only [e] using hj.2

def replaceTail (w : ℕ → ℝ) (c : ℝ) (N : ℕ) (n : ℕ) : ℝ :=
  if n < N then w n else c

set_option maxHeartbeats 1500000 in
lemma valid_replace (σ : Equiv.Perm ℕ) (hno : ¬ IntervalCondition σ)
    {w : ℕ → ℝ} (hv : Valid σ w) {D : ℕ} (hD : 0 < D)
    (hw : ∀ n, 1 / (D : ℝ) ≤ w n) (B : ℕ) :
    ∃ N, B ≤ N ∧ Valid σ (replaceTail w (1 / (D : ℝ)) N) := by
  classical
  by_contra h
  have bad (j : ℕ) : ∃ p : ℕ → Bool, HasTail p false ∧ p 0 = true ∧
      ∀ M, cutCost σ (replaceTail w (1 / (D : ℝ)) (B + j)) p M < 1 := by
    have hn : ¬ Valid σ (replaceTail w (1 / (D : ℝ)) (B + j)) :=
      fun hh => h ⟨B + j, by omega, hh⟩
    unfold Valid at hn
    push Not at hn
    exact hn
  choose q hq hroot hc using bad
  have hcounts (j M : ℕ) :
      (jumps (q j) M).card ≤ D ∧ (jumps (q j ∘ σ) M).card ≤ D := by
    apply counts_of_cost σ hD _ (hc j M)
    intro n
    unfold replaceTail
    split
    · exact hw n
    · exact le_rfl
  obtain ⟨p, φ, hφ, hlim⟩ := CompactSpace.tendsto_subseq q
  have hφge (j : ℕ) : j ≤ φ j := by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      have hh : φ j < φ (j + 1) := hφ (Nat.lt_succ_self j)
      omega
  have hpoint (n : ℕ) : ∀ᶠ j in atTop, q (φ j) n = p n := by
    have ht : Tendsto (fun j => q (φ j) n) atTop (nhds (p n)) :=
      (tendsto_pi_nhds.mp hlim) n
    have hs : ∀ᶠ b in nhds (p n), b = p n := by
      change ({p n} : Set Bool) ∈ nhds (p n)
      exact mem_nhds_discrete.mpr (by simp)
    exact ht.eventually hs
  have hag (M : ℕ) : ∀ᶠ j in atTop,
      (∀ n ≤ M, q (φ j) n = p n) ∧
      (∀ n ≤ M, q (φ j) (σ n) = p (σ n)) :=
    (eventually_agree hpoint M).and
      (eventually_agree (u := fun j n => q (φ j) (σ n)) (p := p ∘ σ)
        (fun n => hpoint (σ n)) M)
  have hp0 : p 0 = true := by
    obtain ⟨j, hj⟩ := (hpoint 0).exists
    exact hj.symm.trans (hroot (φ j))
  have hpcount (M : ℕ) : (jumps p M).card ≤ D := by
    obtain ⟨j, hj⟩ := (hag M).exists
    rw [← jumps_agree hj.1]
    exact (hcounts (φ j) M).1
  obtain ⟨A, hA⟩ := constant_tail_of_jumps hpcount
  cases hb : p A with
  | false =>
    have htail : HasTail p false := ⟨A, fun n hn => (hA n hn).trans hb⟩
    obtain ⟨M, hM⟩ := hv p htail hp0
    have hlarge : ∀ᶠ j : ℕ in atTop, M ≤ j :=
      eventually_atTop.mpr ⟨M, fun _ hj => hj⟩
    obtain ⟨j, hj, hjM⟩ := ((hag M).and hlarge).exists
    have he : cutCost σ (replaceTail w (1 / (D : ℝ)) (B + φ j)) (q (φ j)) M =
        cutCost σ w p M := by
      refine cost_agree σ ?_ hj.1 hj.2
      intro n hn
      have hpj := hφge j
      exact if_pos (by omega)
    exact (not_lt_of_ge hM) (he ▸ hc (φ j) M)
  | true =>
    obtain ⟨C, hC⟩ := perm_bound σ A
    apply hno
    apply filtration_of_prefixes σ (D + max A C)
    intro L
    obtain ⟨j, hj⟩ := (hag L).exists
    let r (n : ℕ) : Bool := if n < A then true else q (φ j) n
    have hr (n : ℕ) (hn : A ≤ n) : r n = q (φ j) n := if_neg (by omega)
    refine ⟨r, ?_, ?_, ?_, ?_⟩
    · obtain ⟨T, hT⟩ := hq (φ j)
      exact ⟨max A T, fun n hn =>
        (hr n ((le_max_left _ _).trans hn)).trans (hT n ((le_max_right _ _).trans hn))⟩
    · intro n hn
      by_cases hlt : n < A
      · exact if_pos hlt
      · exact (hr n (by omega)).trans ((hj.1 n (by omega)).trans ((hA n (by omega)).trans hb))
    · intro M
      exact (jumps_change (B := max A C)
        (fun n hn => hr n ((le_max_left _ _).trans hn)) M).trans
          (Nat.add_le_add_right (hcounts (φ j) M).1 _)
    · intro M
      exact (jumps_change (p := q (φ j) ∘ σ) (q := r ∘ σ) (B := max A C)
        (fun n hn => hr (σ n) (hC n ((le_max_right _ _).trans hn))) M).trans
          (Nat.add_le_add_right (hcounts (φ j) M).2 _)

set_option maxHeartbeats 1500000 in
lemma weights_exist (σ : Equiv.Perm ℕ) (hno : ¬ IntervalCondition σ) :
    ∃ w : ℕ → ℝ, (∀ n, 0 ≤ w n) ∧ Valid σ w ∧
      ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, w n < ε := by
  classical
  let level (k : ℕ) : ℝ := 1 / ((k + 1 : ℕ) : ℝ)
  have hpos (k : ℕ) : 0 < level k := by
    exact div_pos zero_lt_one (by exact_mod_cast (Nat.succ_pos k))
  have hanti : Antitone level := by
    intro i j hij
    change 1 / ((j + 1 : ℕ) : ℝ) ≤ 1 / ((i + 1 : ℕ) : ℝ)
    apply one_div_le_one_div_of_le
    · exact_mod_cast (Nat.succ_pos i)
    · exact_mod_cast (show i + 1 ≤ j + 1 by omega)
  let State (k : ℕ) := {w : ℕ → ℝ // (∀ n, level k ≤ w n) ∧ Valid σ w}
  have step (k : ℕ) (v : State k) :
      ∃ N, k + 1 ≤ N ∧ Valid σ (replaceTail v.val (level (k + 1)) N) := by
    exact valid_replace σ hno v.property.2 (D := k + 2) (by omega)
      (fun n => (hanti (show k ≤ k + 1 by omega)).trans (v.property.1 n)) (k + 1)
  let cutoff (k : ℕ) (v : State k) := Classical.choose (step k v)
  have hcut (k : ℕ) (v : State k) :
      k + 1 ≤ cutoff k v ∧ Valid σ (replaceTail v.val (level (k + 1)) (cutoff k v)) :=
    Classical.choose_spec (step k v)
  let initial : State 0 := ⟨fun _ => 1, fun n => by norm_num [level], valid_one σ⟩
  let next (k : ℕ) (v : State k) : State (k + 1) :=
    ⟨replaceTail v.val (level (k + 1)) (cutoff k v), by
      intro n
      unfold replaceTail
      split
      · exact (hanti (show k ≤ k + 1 by omega)).trans (v.property.1 n)
      · exact le_rfl, (hcut k v).2⟩
  let W : (k : ℕ) → State k := Nat.rec (motive := State) initial next
  let w (n : ℕ) := (W n).val n
  have hrec (k n : ℕ) :
      (W (k + 1)).val n = if n < cutoff k (W k) then (W k).val n else level (k + 1) :=
    rfl
  have hstable (n k : ℕ) (h : n ≤ k) : (W k).val n = w n := by
    induction k with
    | zero =>
      have he : n = 0 := by omega
      subst n
      rfl
    | succ k ih =>
      by_cases hk : n ≤ k
      · have hh := (hcut k (W k)).1
        rw [hrec k n, if_pos (show n < cutoff k (W k) by omega)]
        exact ih hk
      · have he : n = k + 1 := by omega
        subst n
        rfl
  have hwpos (n : ℕ) : 0 ≤ w n := (hpos n).le.trans ((W n).property.1 n)
  refine ⟨w, hwpos, ?_, ?_⟩
  · intro p hp hroot
    obtain ⟨A, hA⟩ := hp
    obtain ⟨B, hB⟩ := tail_comp σ (show HasTail p false from ⟨A, hA⟩)
    let M := max A B
    have hM : ∀ n ≥ M, p n = false ∧ p (σ n) = false := by
      intro n hn
      exact ⟨hA n ((le_max_left _ _).trans hn), hB n ((le_max_right _ _).trans hn)⟩
    have hc := valid_at σ
      (fun n => (hpos M).le.trans ((W M).property.1 n)) (W M).property.2 hroot hM
    refine ⟨M, ?_⟩
    have he : cutCost σ (W M).val p M = cutCost σ w p M :=
      cost_agree σ (fun n hn => hstable n M (by omega)) (fun _ _ => rfl) (fun _ _ => rfl)
    exact he ▸ hc
  · intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
    have hk' : 1 < (k : ℝ) * ε := (div_lt_iff₀ hε).mp hk
    have hsmall : level (k + 1) < ε := by
      change 1 / ((k + 1 + 1 : ℕ) : ℝ) < ε
      apply (div_lt_iff₀ (show (0 : ℝ) < ((k + 1 + 1 : ℕ) : ℝ) by positivity)).mpr
      rw [mul_comm ε]
      exact hk'.trans_le (mul_le_mul_of_nonneg_right
        (by exact_mod_cast (show k ≤ k + 1 + 1 by omega)) hε.le)
    have hdecrease (n : ℕ) : Antitone (fun j => (W j).val n) := by
      apply antitone_nat_of_succ_le
      intro j
      rw [hrec j n]
      split
      · exact le_rfl
      · exact (hanti (show j ≤ j + 1 by omega)).trans ((W j).property.1 n)
    refine ⟨cutoff k (W k), fun n hn => ?_⟩
    have hkn : k + 1 ≤ n := (hcut k (W k)).1.trans hn
    have hle : w n ≤ (W (k + 1)).val n := hdecrease n hkn
    rw [hrec k n, if_neg (not_lt_of_ge hn)] at hle
    exact hle.trans_lt hsmall

def flag (S : Finset ℕ) (n : ℕ) : Bool :=
  if n ∈ S then true else false

noncomputable def variation (σ : Equiv.Perm ℕ) (w : ℕ → ℝ) (f : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range N, w n * (|f n - f (n + 1)| + |f (σ n) - f (σ (n + 1))|)

lemma layer_abs (S : Finset ℕ) (f : ℕ → ℝ) (m : ℝ) (hm : 0 ≤ m)
    (hout : ∀ n ∉ S, f n = 0) (hmin : ∀ n ∈ S, m ≤ f n) (x y : ℕ) :
    |f x - f y| =
      m * (if flag S x ≠ flag S y then (1 : ℝ) else 0) +
      |(f x - (if x ∈ S then m else 0)) - (f y - (if y ∈ S then m else 0))| := by
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
  · have he : f x - m - (f y - m) = f x - f y := by ring
    simp [flag, hx, hy, he]
  · have ha : 0 ≤ f x := hm.trans (hmin x hx)
    have hb : 0 ≤ f x - m := sub_nonneg.mpr (hmin x hx)
    simp [flag, hx, hy, hout y hy, abs_of_nonneg ha, abs_of_nonneg hb] <;> ring
  · have ha : 0 ≤ f y := hm.trans (hmin y hy)
    have hb : m - f y ≤ 0 := sub_nonpos.mpr (hmin y hy)
    simp [flag, hx, hy, hout x hx, abs_of_nonneg ha, abs_of_nonpos hb] <;> ring
  · simp [flag, hx, hy]

set_option maxHeartbeats 1000000 in
lemma variation_bound_nonneg (σ : Equiv.Perm ℕ) {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n)
    (hv : Valid σ w) (N : ℕ) (S : Finset ℕ) :
    (∀ n ≥ N, n ∉ S ∧ σ n ∉ S) →
    ∀ f : ℕ → ℝ, (∀ n, 0 ≤ f n) → (∀ n ∉ S, f n = 0) → f 0 ≤ variation σ w f N := by
  refine Finset.strongInductionOn S ?_
  intro S ih hN f hf hout
  by_cases h₀ : 0 ∈ S
  · obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image S f ⟨0, h₀⟩
    let m := f x
    let g (n : ℕ) := f n - (if n ∈ S then m else 0)
    have hg₀ (n : ℕ) : 0 ≤ g n := by
      by_cases hn : n ∈ S
      · simpa only [g, if_pos hn] using (sub_nonneg.mpr (hmin n hn) : 0 ≤ f n - m)
      · simpa only [g, if_neg hn, sub_zero] using hf n
    have hgout (n : ℕ) (hn : n ∉ S.erase x) : g n = 0 := by
      by_cases hs : n ∈ S
      · have he : n = x := by
          by_contra hne
          exact hn (Finset.mem_erase.mpr ⟨hne, hs⟩)
        subst n
        simp [g, hx, m]
      · simp [g, hs, hout n hs]
    have hg := ih (S.erase x) (Finset.erase_ssubset hx)
      (fun n hn => ⟨fun h => (hN n hn).1 (Finset.mem_erase.mp h).2,
        fun h => (hN n hn).2 (Finset.mem_erase.mp h).2⟩) g hg₀ hgout
    have hc : 1 ≤ cutCost σ w (flag S) N :=
      valid_at σ hw hv (by simp [flag, h₀]) (fun n hn => by
        obtain ⟨h₁, h₂⟩ := hN n hn
        simp [flag, h₁, h₂])
    have he : variation σ w f N = m * cutCost σ w (flag S) N + variation σ w g N := by
      simp only [variation, cutCost, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro n _
      have h₁ : |f n - f (n + 1)| = m * jump (flag S) n + |g n - g (n + 1)| :=
        layer_abs S f m (hf x) hout hmin n (n + 1)
      have h₂ : |f (σ n) - f (σ (n + 1))| =
          m * jump (flag S ∘ σ) n + |g (σ n) - g (σ (n + 1))| :=
        layer_abs S f m (hf x) hout hmin (σ n) (σ (n + 1))
      rw [h₁, h₂]
      ring
    have hfg : f 0 = m + g 0 := by
      simp only [g, if_pos h₀]
      ring
    have hm := mul_le_mul_of_nonneg_left hc (hf x)
    change m * 1 ≤ m * cutCost σ w (flag S) N at hm
    rw [hfg, he]
    linarith only [hg, hm]
  · rw [hout 0 h₀]
    exact Finset.sum_nonneg (fun n _ =>
      mul_nonneg (hw n) (add_nonneg (abs_nonneg _) (abs_nonneg _)))

lemma variation_bound (σ : Equiv.Perm ℕ) {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n)
    (hv : Valid σ w) (N : ℕ) (S : Finset ℕ) (hN : ∀ n ≥ N, n ∉ S ∧ σ n ∉ S)
    (f : ℕ → ℝ) (hout : ∀ n ∉ S, f n = 0) :
    |f 0| ≤ variation σ w f N := by
  refine (variation_bound_nonneg σ hw hv N S hN (fun n => |f n|)
    (fun n => abs_nonneg _) (fun n hn => by simp [hout n hn])).trans ?_
  unfold variation
  exact Finset.sum_le_sum (fun n _ =>
    mul_le_mul_of_nonneg_left
      (add_le_add (abs_abs_sub_abs_le_abs_sub _ _) (abs_abs_sub_abs_le_abs_sub _ _)) (hw n))

abbrev Edge := ℕ × Bool

def path (σ : Equiv.Perm ℕ) (n : ℕ) : Bool → ℕ
  | false => n
  | true => σ n

def rectangle (N : ℕ) : Finset Edge :=
  Finset.range N ×ˢ Finset.univ

lemma outside_support {ι : Type*} (f : ι →₀ ℝ) {i : ι} (h : i ∉ f.support) :
    f i = 0 := by
  by_contra hn
  exact h (Finsupp.mem_support_iff.mpr hn)

lemma support_bound (σ : Equiv.Perm ℕ) (S : Finset ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, n ∉ S ∧ σ n ∉ S := by
  obtain ⟨B, hB⟩ := finset_bound S
  obtain ⟨C, hC⟩ := perm_bound σ B
  exact ⟨max B C, fun n hn => ⟨hB n ((le_max_left _ _).trans hn),
    hB (σ n) (hC n ((le_max_right _ _).trans hn))⟩⟩

lemma path_difference_zero (σ : Equiv.Perm ℕ) (f : ℕ →₀ ℝ) {N : ℕ}
    (hN : ∀ n ≥ N, n ∉ f.support ∧ σ n ∉ f.support)
    {n : ℕ} (hn : N ≤ n) (b : Bool) :
    f (path σ n b) - f (path σ (n + 1) b) = 0 := by
  obtain ⟨h₁, h₂⟩ := hN n hn
  obtain ⟨h₃, h₄⟩ := hN (n + 1) (by omega)
  cases b <;> simp [path, outside_support f h₁, outside_support f h₂,
    outside_support f h₃, outside_support f h₄]

noncomputable def gradientFun (σ : Equiv.Perm ℕ) (f : ℕ →₀ ℝ) : Edge →₀ ℝ :=
  Finsupp.onFinset (rectangle (Classical.choose (support_bound σ f.support)))
    (fun e => f (path σ e.1 e.2) - f (path σ (e.1 + 1) e.2)) (by
      rintro ⟨n, b⟩ hn
      have hN := Classical.choose_spec (support_bound σ f.support)
      have hlt : n < Classical.choose (support_bound σ f.support) := by
        by_contra hh
        exact hn (path_difference_zero σ f hN (Nat.le_of_not_gt hh) b)
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hlt, Finset.mem_univ _⟩)

noncomputable def gradient (σ : Equiv.Perm ℕ) : (ℕ →₀ ℝ) →ₗ[ℝ] (Edge →₀ ℝ) where
  toFun := gradientFun σ
  map_add' := by
    intro f g
    apply Finsupp.ext
    intro e
    simp [gradientFun] <;> ring
  map_smul' := by
    intro r f
    apply Finsupp.ext
    intro e
    simp [gradientFun, smul_eq_mul, mul_sub]

lemma gradient_apply (σ : Equiv.Perm ℕ) (f : ℕ →₀ ℝ) (n : ℕ) (b : Bool) :
    gradient σ f (n, b) = f (path σ n b) - f (path σ (n + 1) b) := by
  change gradientFun σ f (n, b) = _
  simp [gradientFun]

lemma gradient_support (σ : Equiv.Perm ℕ) (f : ℕ →₀ ℝ) {N : ℕ}
    (hN : ∀ n ≥ N, n ∉ f.support ∧ σ n ∉ f.support) :
    (gradient σ f).support ⊆ rectangle N := by
  rintro ⟨n, b⟩ h
  have hn : n < N := by
    by_contra hh
    exact (Finsupp.mem_support_iff.mp h)
      ((gradient_apply σ f n b).trans (path_difference_zero σ f hN (by omega) b))
  exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hn, Finset.mem_univ _⟩

lemma gradient_injective (σ : Equiv.Perm ℕ) : Function.Injective (gradient σ) := by
  intro f g h
  let d := f - g
  have hd : gradient σ d = 0 := by
    change gradient σ (f - g) = 0
    rw [map_sub, h, sub_self]
  have hc (n : ℕ) : d n = d 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have he := congrArg (fun z : Edge →₀ ℝ => z (n, false)) hd
      have he' : d n - d (n + 1) = 0 := by simpa [gradient_apply, path] using he
      exact (sub_eq_zero.mp he').symm.trans ih
  obtain ⟨N, hN⟩ := finset_bound d.support
  have hz : d N = 0 := outside_support d (hN N le_rfl)
  have hdz : d = 0 := by
    apply Finsupp.ext
    intro n
    exact (hc n).trans ((hc N).symm.trans hz)
  exact sub_eq_zero.mp hdz

noncomputable def weightedSum (w : ℕ → ℝ) (z : Edge →₀ ℝ) : ℝ :=
  z.sum (fun e a => w e.1 * |a|)

lemma weighted_on (w : ℕ → ℝ) (z : Edge →₀ ℝ) {S : Finset Edge}
    (h : z.support ⊆ S) :
    weightedSum w z = ∑ e ∈ S, w e.1 * |z e| :=
  z.sum_of_support_subset h _ (fun _ _ => by simp)

noncomputable def weightedSeminorm (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) :
    Seminorm ℝ (Edge →₀ ℝ) :=
  Seminorm.of (weightedSum w) (by
    intro f g
    let S := f.support ∪ g.support
    have hf : f.support ⊆ S := fun _ h => Finset.mem_union.mpr (Or.inl h)
    have hg : g.support ⊆ S := fun _ h => Finset.mem_union.mpr (Or.inr h)
    have hfg : (f + g).support ⊆ S := by
      intro e he
      by_contra hn
      have hf₀ := outside_support f (fun h => hn (hf h))
      have hg₀ := outside_support g (fun h => hn (hg h))
      apply Finsupp.mem_support_iff.mp he
      change f e + g e = 0
      rw [hf₀, hg₀, add_zero]
    rw [weighted_on w (f + g) hfg, weighted_on w f hf, weighted_on w g hg,
      ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro e _
    change w e.1 * |f e + g e| ≤ w e.1 * |f e| + w e.1 * |g e|
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (hw _)) (by
    intro r f
    have hs : (r • f).support ⊆ f.support := by
      intro e he
      by_contra hn
      apply Finsupp.mem_support_iff.mp he
      change r * f e = 0
      rw [outside_support f hn, mul_zero]
    rw [weighted_on w (r • f) hs, weighted_on w f (show f.support ⊆ f.support from fun _ h => h),
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    change w e.1 * |r * f e| = ‖r‖ * (w e.1 * |f e|)
    rw [Real.norm_eq_abs, abs_mul]
    ring)

lemma weighted_gradient (σ : Equiv.Perm ℕ) (w : ℕ → ℝ) (f : ℕ →₀ ℝ) {N : ℕ}
    (hN : ∀ n ≥ N, n ∉ f.support ∧ σ n ∉ f.support) :
    weightedSum w (gradient σ f) = variation σ w f N := by
  rw [weighted_on w (gradient σ f) (gradient_support σ f hN), rectangle, Finset.sum_product]
  unfold variation
  apply Finset.sum_congr rfl
  intro n _
  have hb : (Finset.univ : Finset Bool) = {false, true} := by
    ext b
    cases b <;> simp
  rw [hb]
  simp [gradient_apply, path, mul_add]

lemma evaluation_bound (σ : Equiv.Perm ℕ) {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n)
    (hv : Valid σ w) (f : ℕ →₀ ℝ) :
    |f 0| ≤ weightedSum w (gradient σ f) := by
  obtain ⟨N, hN⟩ := support_bound σ f.support
  rw [weighted_gradient σ w f hN]
  exact variation_bound σ hw hv N f.support hN f (fun _ h => outside_support f h)

lemma functional_exists (σ : Equiv.Perm ℕ) {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n)
    (hv : Valid σ w) :
    ∃ g : Module.Dual ℝ (Edge →₀ ℝ), (∀ f, g (gradient σ f) = f 0) ∧
      ∀ z, |g z| ≤ weightedSum w z := by
  let E := LinearEquiv.ofInjective (gradient σ) (gradient_injective σ)
  let F : Module.Dual ℝ (gradient σ).range := (Finsupp.lapply 0).comp E.symm.toLinearMap
  let P := weightedSeminorm w hw
  have he (f : ℕ →₀ ℝ) : ((E f : (gradient σ).range) : Edge →₀ ℝ) = gradient σ f :=
    LinearEquiv.ofInjective_apply (gradient σ) f
  have hf (f : ℕ →₀ ℝ) : F (E f) = f 0 := by
    change E.symm (E f) 0 = f 0
    rw [E.symm_apply_apply]
  have hF (x : (gradient σ).range) : F x ≤ P (x : Edge →₀ ℝ) := by
    obtain ⟨f, rfl⟩ := E.surjective x
    rw [hf, he]
    change f 0 ≤ weightedSum w (gradient σ f)
    exact (le_abs_self _).trans (evaluation_bound σ hw hv f)
  obtain ⟨g, hg, hb⟩ :=
    Module.Dual.exists_extension_of_le_seminorm_real (gradient σ).range F (p := P) hF
  refine ⟨g, ?_, hb⟩
  intro f
  rw [← he f, hg (E f)]
  exact hf f

noncomputable def unitEdge (n : ℕ) (b : Bool) : Edge →₀ ℝ :=
  Finsupp.single (n, b) 1

noncomputable def previousEdge : ℕ → Bool → (Edge →₀ ℝ)
  | 0, _ => 0
  | n + 1, b => unitEdge n b

lemma previous_apply (i n : ℕ) (b c : Bool) :
    previousEdge i b (n, c) = if i = n + 1 ∧ b = c then (1 : ℝ) else 0 := by
  cases i with
  | zero => simp [previousEdge]
  | succ i =>
    change unitEdge i b (n, c) = if i.succ = n.succ ∧ b = c then (1 : ℝ) else 0
    simp [unitEdge, Finsupp.single_apply, Prod.mk.injEq]

lemma gradient_single (σ : Equiv.Perm ℕ) (i : ℕ) :
    gradient σ (Finsupp.single i 1) =
      (unitEdge i false - previousEdge i false) +
      (unitEdge (σ.symm i) true - previousEdge (σ.symm i) true) := by
  apply Finsupp.ext
  rintro ⟨n, b⟩
  cases b with
  | false =>
    simp [gradient_apply, path, unitEdge, previous_apply, Finsupp.single_apply, Prod.mk.injEq]
  | true =>
    have he (m : ℕ) : i = σ m ↔ σ.symm i = m := by
      constructor
      · intro h
        rw [h, σ.symm_apply_apply]
      · intro h
        rw [← h, σ.apply_symm_apply]
    simp [gradient_apply, path, unitEdge, previous_apply, Finsupp.single_apply, Prod.mk.injEq, he]

lemma weighted_unit (w : ℕ → ℝ) (n : ℕ) (b : Bool) :
    weightedSum w (unitEdge n b) = w n := by
  simp [weightedSum, unitEdge]

lemma sum_differences (u : ℕ → ℝ) (N : ℕ) :
    (∑ i ∈ Finset.range N, (u (i + 1) - u i)) = u N - u 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    ring

set_option maxHeartbeats 1000000 in
lemma series_exist (σ : Equiv.Perm ℕ) (hno : ¬ IntervalCondition σ) :
    ∃ (a : ℕ → ℝ) (s t : ℝ), SeriesTendsTo a s ∧
      SeriesTendsTo (fun n => a (σ n)) t ∧ s ≠ t := by
  obtain ⟨w, hw, hvalid, hdecay⟩ := weights_exist σ hno
  obtain ⟨g, hgrad, hg⟩ := functional_exists σ hw hvalid
  let X (b : Bool) (n : ℕ) := g (unitEdge n b)
  let Y (b : Bool) (n : ℕ) := g (previousEdge n b)
  have hX (b : Bool) (n : ℕ) : |X b n| ≤ w n := by
    simpa only [X, weighted_unit] using hg (unitEdge n b)
  have hY₀ (b : Bool) : Y b 0 = 0 := by simp [Y, previousEdge]
  have hYs (b : Bool) (n : ℕ) : Y b (n + 1) = X b n := rfl
  have hY (b : Bool) : Tendsto (Y b) atTop (nhds 0) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := hdecay ε hε
    refine ⟨N + 1, fun n hn => ?_⟩
    cases n with
    | zero => omega
    | succ n =>
      rw [Real.dist_eq, sub_zero, hYs b n]
      exact (hX b n).trans_lt (hN n (by omega))
  have hd (i : ℕ) :
      X false i - Y false i + (X true (σ.symm i) - Y true (σ.symm i)) =
        if i = 0 then 1 else 0 := by
    simpa only [gradient_single, map_add, map_sub, Finsupp.single_apply] using
      hgrad (Finsupp.single i 1)
  let u (n : ℕ) : ℝ := if n = 0 then 0 else Y false n - 1
  let v (n : ℕ) : ℝ := -Y true n
  let a (n : ℕ) := u (n + 1) - u n
  have hu₀ : u 0 = 0 := by simp [u]
  have hv₀ : v 0 = 0 := by simp [v, hY₀]
  have ha (n : ℕ) :
      a n = X false n - Y false n - (if n = 0 then 1 else 0) := by
    dsimp only [a, u]
    rw [if_neg (show n + 1 ≠ 0 by omega), hYs false n]
    by_cases hn : n = 0
    · simp [hn, hY₀]
    · simp only [if_neg hn, sub_zero]
      ring
  have hσ (n : ℕ) : a (σ n) = v (n + 1) - v n := by
    have hh := hd (σ n)
    rw [σ.symm_apply_apply] at hh
    rw [ha]
    change _ = -(Y true (n + 1)) - -(Y true n)
    rw [hYs true n]
    linarith only [hh]
  have hsu (N : ℕ) : (∑ i ∈ Finset.range N, a i) = u N := by
    change (∑ i ∈ Finset.range N, (u (i + 1) - u i)) = u N
    rw [sum_differences, hu₀, sub_zero]
  have hsv (N : ℕ) : (∑ i ∈ Finset.range N, a (σ i)) = v N := by
    calc
      _ = ∑ i ∈ Finset.range N, (v (i + 1) - v i) :=
        Finset.sum_congr rfl (fun i _ => hσ i)
      _ = v N := by rw [sum_differences, hv₀, sub_zero]
  have hu : Tendsto u atTop (nhds (-1 : ℝ)) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hY false) ε hε
    refine ⟨max N 1, fun n hn => ?_⟩
    have hn₀ : n ≠ 0 := by
      have hh := (le_max_right N 1).trans hn
      omega
    have he : u n - (-1) = Y false n := by
      simp only [u, if_neg hn₀]
      ring
    simpa only [Real.dist_eq, he, sub_zero] using hN n ((le_max_left _ _).trans hn)
  have hv : Tendsto v atTop (nhds 0) := by simpa [v] using (hY true).neg
  exact ⟨a, -1, 0, by simpa only [SeriesTendsTo, hsu] using hu,
    by simpa only [SeriesTendsTo, hsv] using hv, by norm_num⟩

end OMA452771Proof

theorem OMA.solution : type_of% @OMA.S_mo_452771.main := by
  exact OMA452771Proof.series_exist
