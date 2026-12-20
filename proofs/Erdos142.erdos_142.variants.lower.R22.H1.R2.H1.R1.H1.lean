import OMAReductions.R_Erdos142_erdos_142_variants_lower_R22_H1_R2_H1_R1

/-!
Helpers for Erdős 142 glue steps. `card_le_maxCard`, `maxCard_monotone`,
`isAPOfLength_translate`, `maxCard_add_le`, `maxCard_zero`, `maxCard_mul_le` and
`density_almost_decreasing` are the lemmas of the merged files
`proofs/Erdos142.erdos_142.variants.lower.R22.H1.R3.H2.lean` and
`proofs/Erdos142.erdos_142.variants.lower.R1.H2.R14.H1.lean`; `free_of_noAP` is the lemma of
the merged reduction `Erdos142.erdos_142.variants.lower.R2.H1.R1`. They are reproduced here
because this file only sees its own parent reduction.
-/

namespace OMA.GK4E142

open Set.IsAPOfLengthFree

theorem card_le_maxCard {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hfree : (S : Set ℕ).IsAPOfLengthFree k) :
    S.card ≤ maxCard k N := by
  unfold maxCard
  apply le_csSup
  · refine ⟨N, ?_⟩
    rintro _ ⟨U, hU, _, rfl⟩
    exact (Finset.card_mono hU).trans_eq (Nat.card_Icc 1 N)
  · exact ⟨S, hS, hfree, rfl⟩

theorem maxCard_monotone (k : ℕ) : Monotone (maxCard k) := by
  intro M N hMN
  apply csSup_le'
  rintro _ ⟨S, hS, hfree, rfl⟩
  exact card_le_maxCard (hS.trans (Finset.Icc_subset_Icc_right hMN)) hfree

theorem isAPOfLength_translate {t : Set ℕ} {k : ℕ} (ht : t.IsAPOfLength k) (M : ℕ) :
    ((fun x : ℕ ↦ M + x) '' t).IsAPOfLength k := by
  obtain ⟨a, d, hc, ht⟩ := ht
  refine ⟨M + a, d, ?_, ?_⟩
  · have hi : Function.Injective (fun x : ℕ ↦ M + x) := fun _ _ h ↦ Nat.add_left_cancel h
    simpa only [ENat.card_coe_set_eq, hi.encard_image] using hc
  · rw [ht]
    ext x
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      exact ⟨i, hi, by simp [Nat.add_assoc]⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨a + i • d, ⟨i, hi, rfl⟩, by simp [Nat.add_assoc]⟩

theorem maxCard_add_le (k M N : ℕ) :
    maxCard k (M + N) ≤ maxCard k M + maxCard k N := by
  classical
  apply csSup_le'
  rintro _ ⟨S, hS, hfree, rfl⟩
  let L := S.filter fun x ↦ x ≤ M
  let R := S.filter fun x ↦ ¬ x ≤ M
  let T := R.image fun x ↦ x - M
  have hL : L.card ≤ maxCard k M := by
    apply card_le_maxCard
    · intro x hx
      obtain ⟨hxS, hxM⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hS hxS)).1, hxM⟩
    · intro t ht h
      apply hfree t _ h
      exact ht.trans (fun _ hx ↦ (Finset.mem_filter.mp hx).1)
  have hT : T.card ≤ maxCard k N := by
    apply card_le_maxCard
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hyS, hyM⟩ := Finset.mem_filter.mp hy
      have hyMN := (Finset.mem_Icc.mp (hS hyS)).2
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro t ht h
      apply hfree ((fun x : ℕ ↦ M + x) '' t) _ (isAPOfLength_translate h M)
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (ht hx)
      obtain ⟨hyS, hyM⟩ := Finset.mem_filter.mp hy
      change M + (y - M) ∈ S
      rwa [Nat.add_sub_of_le (by omega : M ≤ y)]
  have hRT : T.card = R.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy h
    have hxM := (Finset.mem_filter.mp hx).2
    have hyM := (Finset.mem_filter.mp hy).2
    change x - M = y - M at h
    omega
  have hLR : L.card + R.card = S.card := Finset.card_filter_add_card_filter_not _
  omega

theorem maxCard_zero (k : ℕ) : maxCard k 0 = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply csSup_le'
  rintro _ ⟨S, hS, _, rfl⟩
  have : S = ∅ := Finset.subset_empty.mp (by simpa using hS)
  simp [this]

theorem maxCard_mul_le (k N q : ℕ) : maxCard k (q * N) ≤ q * maxCard k N := by
  induction q with
  | zero => simp [maxCard_zero]
  | succ q ih =>
    rw [Nat.succ_mul, Nat.succ_mul]
    exact (maxCard_add_le k (q * N) N).trans (Nat.add_le_add_right ih _)

theorem density_almost_decreasing (k : ℕ) {M N : ℕ} (hMN : M ≤ N) :
    maxCard k N * M ≤ 2 * (maxCard k M * N) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  have hNq : N ≤ (N / M + 1) * M := by
    have := Nat.lt_div_mul_add (a := N) hM
    rw [add_mul, one_mul]
    omega
  have hqM : (N / M + 1) * M ≤ 2 * N := by
    have := Nat.div_mul_le_self N M
    rw [add_mul, one_mul]
    omega
  have h1 := (maxCard_monotone k hNq).trans (maxCard_mul_le k M (N / M + 1))
  calc maxCard k N * M
      ≤ ((N / M + 1) * maxCard k M) * M := Nat.mul_le_mul_right _ h1
    _ = maxCard k M * ((N / M + 1) * M) := by ring
    _ ≤ maxCard k M * (2 * N) := Nat.mul_le_mul_left _ hqM
    _ = 2 * (maxCard k M * N) := by ring

theorem free_of_noAP {V : Finset ℕ} {k : ℕ} (hk : 1 < k)
    (hno : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ V) :
    (V : Set ℕ).IsAPOfLengthFree k := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  intro T hsub hT
  obtain ⟨a, d, hcard, hterms⟩ := hT
  have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
    rw [hterms]
    exact ⟨i, by exact_mod_cast hi, by simp⟩
  have hd : 0 < d := by
    by_contra! h
    have he : d = 0 := Nat.eq_zero_of_le_zero h
    have hs : T = {a} := by
      apply Set.Subset.antisymm
      · rw [hterms, he]
        rintro _ ⟨i, -, rfl⟩
        simp
      · apply Set.singleton_subset_iff.mpr
        simpa using hmem 0 (by omega)
    rw [hs] at hcard
    exact hk'.ne (by simpa using hcard)
  exact (hno ⟨a, d, hd, fun i hi => hsub (hmem i hi)⟩).elim

/-- A subset of `[0, N)` with no explicit `k`-progression has at most `r_k(N)` elements. -/
theorem range_card_le {k N : ℕ} (hk : 1 < k) {S : Finset ℕ} (hS : S ⊆ Finset.range N)
    (hno : ¬ ∃ b s : ℕ, 0 < s ∧ ∀ i < k, b + i * s ∈ S) :
    S.card ≤ maxCard k N := by
  classical
  have hcard : (S.image (· + 1)).card = S.card :=
    Finset.card_image_of_injective _ (fun x y h => by simpa using h)
  rw [← hcard]
  apply card_le_maxCard
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    have := Finset.mem_range.mp (hS hx)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · apply free_of_noAP hk
    rintro ⟨a, d, hd, hall⟩
    apply hno
    obtain ⟨x0, -, h0⟩ := Finset.mem_image.mp (hall 0 (by omega))
    refine ⟨a - 1, d, hd, fun i hi => ?_⟩
    obtain ⟨x, hx, h⟩ := Finset.mem_image.mp (hall i hi)
    have e : a - 1 + i * d = x := by simp only [zero_mul, add_zero] at h0; omega
    rw [e]
    exact hx

/-- Windows of a progression-free subset of `ZMod n`: the elements `x` with
`(x - t).val < M`, shifted to `[1, M]`, form a progression-free set when `M ≤ n`. -/
theorem zmod_window_card_le {n k M : ℕ} [NeZero n] (hk : 2 ≤ k) (hMn : M ≤ n)
    (E : Finset (ZMod n))
    (hE : ¬ ∃ a d : ZMod n, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod n) * d ∈ E) (t : ZMod n) :
    (E.filter (fun x => (x - t).val < M)).card ≤ maxCard k M := by
  classical
  set F := E.filter (fun x => (x - t).val < M) with hF
  have hinj : Set.InjOn (fun x : ZMod n => (x - t).val + 1) F := by
    intro x _ y _ h
    have h' : (x - t).val = (y - t).val := by simp only at h; omega
    exact sub_left_injective (ZMod.val_injective n h')
  have hcard : (F.image (fun x : ZMod n => (x - t).val + 1)).card = F.card :=
    Finset.card_image_of_injOn hinj
  rw [← hcard]
  apply card_le_maxCard
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    have := (Finset.mem_filter.mp hx).2
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · apply free_of_noAP (by omega)
    rintro ⟨a, d, hd, hall⟩
    apply hE
    have hmem : ∀ i < k, ∃ x ∈ F, (x - t).val + 1 = a + i * d := by
      intro i hi
      obtain ⟨x, hx, h⟩ := Finset.mem_image.mp (hall i hi)
      exact ⟨x, hx, h⟩
    obtain ⟨x0, -, h0⟩ := hmem 0 (by omega)
    obtain ⟨x1, hx1F, h1⟩ := hmem 1 (by omega)
    have hx1 := (Finset.mem_filter.mp hx1F).2
    simp only [zero_mul, add_zero, one_mul] at h0 h1
    have hdn : d < n := by omega
    refine ⟨t + ((a - 1 : ℕ) : ZMod n), (d : ZMod n), ?_, ?_⟩
    · intro hz
      have hv := congrArg ZMod.val hz
      rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt hdn] at hv
      omega
    · intro i hi
      obtain ⟨x, hx, h⟩ := hmem i hi
      have e : a - 1 + i * d = (x - t).val := by omega
      have hx' : t + ((a - 1 : ℕ) : ZMod n) + (i : ZMod n) * (d : ZMod n) = x := by
        have : ((a - 1 + i * d : ℕ) : ZMod n) = x - t := by
          rw [e, ZMod.natCast_zmod_val]
        push_cast at this
        rw [add_assoc, this]
        ring
      rw [hx']
      exact (Finset.mem_filter.mp hx).1

/-- A progression-free subset of `ZMod n` has at most `r_k(n)` elements. -/
theorem zmod_card_le {n k : ℕ} [NeZero n] (hk : 2 ≤ k) (E : Finset (ZMod n))
    (hE : ¬ ∃ a d : ZMod n, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod n) * d ∈ E) :
    E.card ≤ maxCard k n := by
  classical
  have h := zmod_window_card_le hk le_rfl E hE 0
  have hf : E.filter (fun x => (x - 0).val < n) = E :=
    Finset.filter_true_of_mem (fun x _ => by simpa using ZMod.val_lt x)
  rwa [hf] at h

/-- For `M ≤ n`, exactly `M` translates `t` put a given point into the window `[t, t + M)`. -/
theorem window_count {n M : ℕ} [NeZero n] (hMn : M ≤ n) (x : ZMod n) :
    (Finset.univ.filter (fun t : ZMod n => (x - t).val < M)).card = M := by
  classical
  have hset : Finset.univ.filter (fun t : ZMod n => (x - t).val < M) =
      (Finset.range M).image (fun j : ℕ => x - (j : ZMod n)) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_range]
    constructor
    · intro h
      exact ⟨(x - t).val, h, by rw [ZMod.natCast_zmod_val]; ring⟩
    · rintro ⟨j, hj, rfl⟩
      have : x - (x - (j : ZMod n)) = (j : ZMod n) := by ring
      rw [this, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      exact hj
  rw [hset, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj h
  have hi' := Finset.mem_range.mp hi
  have hj' := Finset.mem_range.mp hj
  have h' : (i : ZMod n) = (j : ZMod n) := by
    have := congrArg (fun y => x - y) h
    simpa using this
  have hv := congrArg ZMod.val h'
  rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at hv

/-- Cyclic window averaging: `M * |E| ≤ n * r_k(M)` for a progression-free `E ⊆ ZMod n`. -/
theorem zmod_average {n k M : ℕ} [NeZero n] (hk : 2 ≤ k) (hMn : M ≤ n) (E : Finset (ZMod n))
    (hE : ¬ ∃ a d : ZMod n, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod n) * d ∈ E) :
    M * E.card ≤ n * maxCard k M := by
  classical
  have hsum : ∑ t : ZMod n, (E.filter (fun x => (x - t).val < M)).card = M * E.card := by
    have h1 : ∀ x ∈ E, ∑ t : ZMod n, (if (x - t).val < M then 1 else 0) = M := by
      intro x _
      rw [← Finset.card_filter]
      exact window_count hMn x
    calc ∑ t : ZMod n, (E.filter (fun x => (x - t).val < M)).card
        = ∑ t : ZMod n, ∑ x ∈ E, (if (x - t).val < M then 1 else 0) := by
          simp only [Finset.card_filter]
      _ = ∑ x ∈ E, ∑ t : ZMod n, (if (x - t).val < M then 1 else 0) := Finset.sum_comm
      _ = ∑ x ∈ E, M := Finset.sum_congr rfl h1
      _ = M * E.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hle : ∑ t : ZMod n, (E.filter (fun x => (x - t).val < M)).card ≤
      ∑ _t : ZMod n, maxCard k M :=
    Finset.sum_le_sum (fun t _ => zmod_window_card_le hk hMn E hE t)
  rw [hsum] at hle
  simpa [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul] using hle

end OMA.GK4E142

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R22_H1_R2_H1_R1.H1 := by
  intro k hk b hb hr ε hε
  classical
  obtain ⟨s, hs⟩ := hb.vanishing (Iio_mem_nhds hε)
  refine ⟨2 ^ (s.sup id + 1), fun T hT hno => ?_⟩
  have hblock : ∀ j, ∑ m ∈ T.filter (fun m => Nat.log 2 m = j), (m : ℝ)⁻¹ ≤ b j := by
    intro j
    have hmem : ∀ m ∈ T.filter (fun m => Nat.log 2 m = j), 2 ^ j ≤ m ∧ m < 2 ^ (j + 1) := by
      intro m hm
      obtain ⟨hmT, hlog⟩ := Finset.mem_filter.mp hm
      have hm0 : m ≠ 0 := by
        have := hT m hmT
        have : 0 < 2 ^ (s.sup id + 1) := pow_pos (by norm_num) _
        omega
      refine ⟨?_, ?_⟩
      · rw [← hlog]
        exact Nat.pow_log_le_self 2 hm0
      · rw [← hlog]
        exact Nat.lt_pow_succ_log_self (by norm_num) m
    have hcard : (T.filter (fun m => Nat.log 2 m = j)).card ≤
        Set.IsAPOfLengthFree.maxCard k (2 ^ j) := by
      have hinj : Set.InjOn (fun m => m - 2 ^ j)
          ((T.filter (fun m => Nat.log 2 m = j) : Finset ℕ) : Set ℕ) := by
        intro x hx y hy h
        have h1 := (hmem x hx).1
        have h2 := (hmem y hy).1
        have h' : x - 2 ^ j = y - 2 ^ j := h
        omega
      rw [← Finset.card_image_of_injOn hinj]
      apply OMA.GK4E142.range_card_le (by omega)
      · intro y hy
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hy
        have h := hmem m hm
        rw [pow_succ] at h
        rw [Finset.mem_range]
        omega
      · rintro ⟨a, d, hd, hall⟩
        apply hno
        refine ⟨a + 2 ^ j, d, hd, fun i hi => ?_⟩
        obtain ⟨m, hm, he⟩ := Finset.mem_image.mp (hall i hi)
        have h1 := (hmem m hm).1
        have he' : m - 2 ^ j = a + i * d := he
        have e : a + 2 ^ j + i * d = m := by omega
        rw [e]
        exact (Finset.mem_filter.mp hm).1
    have hcard' : ((T.filter (fun m => Nat.log 2 m = j)).card : ℝ) ≤ 2 ^ j * b j := by
      have h1 := OMA.GK4E142.maxCard_monotone k
        (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ j) : 2 ^ j ≤ 2 ^ (j + 1))
      have h2 : ((T.filter (fun m => Nat.log 2 m = j)).card : ℝ) ≤
          (Set.IsAPOfLengthFree.maxCard k (2 ^ (j + 1)) : ℝ) := by
        exact_mod_cast hcard.trans h1
      exact h2.trans (hr j)
    have hpos : (0 : ℝ) < 2 ^ j := by positivity
    calc ∑ m ∈ T.filter (fun m => Nat.log 2 m = j), (m : ℝ)⁻¹
        ≤ ∑ _m ∈ T.filter (fun m => Nat.log 2 m = j), ((2 : ℝ) ^ j)⁻¹ := by
          apply Finset.sum_le_sum
          intro m hm
          have h := (hmem m hm).1
          apply inv_anti₀ hpos
          exact_mod_cast h
      _ = ((T.filter (fun m => Nat.log 2 m = j)).card : ℝ) * ((2 : ℝ) ^ j)⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 ^ j * b j) * ((2 : ℝ) ^ j)⁻¹ := by gcongr
      _ = b j := by rw [mul_comm, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
  have hmaps : ∀ m ∈ T, Nat.log 2 m ∈ T.image (Nat.log 2) :=
    fun m hm => Finset.mem_image_of_mem _ hm
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hdisj : Disjoint (T.image (Nat.log 2)) s := by
    rw [Finset.disjoint_left]
    intro j hj hjs
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hj
    have h1 : s.sup id + 1 ≤ Nat.log 2 m := Nat.le_log_of_pow_le (by norm_num) (hT m hm).le
    have h2 : Nat.log 2 m ≤ s.sup id := Finset.le_sup (f := id) hjs
    omega
  have hsmall := hs _ hdisj
  calc ∑ j ∈ T.image (Nat.log 2), ∑ m ∈ T with Nat.log 2 m = j, (m : ℝ)⁻¹
      ≤ ∑ j ∈ T.image (Nat.log 2), b j := Finset.sum_le_sum (fun j _ => hblock j)
    _ ≤ ε := (Set.mem_Iio.mp hsmall).le
