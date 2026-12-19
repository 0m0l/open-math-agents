import OMAStatements.S_mo_413145

namespace MarkovTailProof

open OMA.S_mo_413145
open scoped BigOperators

private noncomputable def stepWeight (δ : ℝ) (b : Bool) : ℝ :=
  if b then δ else 1 - δ

private noncomputable def patternWeight (δ : ℝ) {m : ℕ} (f : Fin m → Bool) : ℝ :=
  ∏ i, stepWeight δ (f i)

private noncomputable def tailTerm (δ ε : ℝ) {m : ℕ} (b : Bool) (f : Fin m → Bool) : ℝ :=
  if |(pathSum m b f : ℝ) / ((m : ℝ) + 1)| ≤ 1 - ε then
    (1 / 2) * patternWeight δ f
  else 0

private noncomputable def markedWeight (δ : ℝ) {m : ℕ} (i : Fin m) (f : Fin m → Bool) : ℝ :=
  if f i then patternWeight δ f else 0

private theorem patternWeight_nonneg {δ : ℝ} {m : ℕ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (f : Fin m → Bool) : 0 ≤ patternWeight δ f := by
  unfold patternWeight
  apply Finset.prod_nonneg
  intro i _
  cases h : f i with
  | false => simpa [stepWeight, h] using (sub_nonneg.mpr hδ₁.le : 0 ≤ 1 - δ)
  | true => simpa [stepWeight, h] using hδ₀.le

private theorem markedWeight_nonneg {δ : ℝ} {m : ℕ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (i : Fin m) (f : Fin m → Bool) : 0 ≤ markedWeight δ i f := by
  unfold markedWeight
  split_ifs
  · exact patternWeight_nonneg hδ₀ hδ₁ f
  · exact le_rfl

private theorem tailTerm_nonneg {δ ε : ℝ} {m : ℕ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (b : Bool) (f : Fin m → Bool) : 0 ≤ tailTerm δ ε b f := by
  unfold tailTerm
  split_ifs
  · exact mul_nonneg (by norm_num) (patternWeight_nonneg hδ₀ hδ₁ f)
  · exact le_rfl

private def prefixProduct {m : ℕ} (f : Fin m → Bool) (j : Fin (m + 1)) : ℤ :=
  ∏ i ∈ Finset.univ.filter (fun i : Fin m => i.val < j.val),
    (if f i then (-1 : ℤ) else 1)

private theorem abs_pathSum {m : ℕ} (b : Bool) (f : Fin m → Bool) {x : ℤ}
    (hx : (∑ j, prefixProduct f j) = x) : |(pathSum m b f : ℝ)| = |(x : ℝ)| := by
  have hpath : pathSum m b f = (if b then (1 : ℤ) else -1) * x := by
    change (∑ j : Fin (m + 1), (if b then (1 : ℤ) else -1) * prefixProduct f j) = _
    rw [← Finset.mul_sum, hx]
  rw [hpath]
  cases b <;> simp

private theorem hasFlip {ε : ℝ} {m : ℕ} (hε : 0 < ε) (b : Bool) (f : Fin m → Bool)
    (h : |(pathSum m b f : ℝ) / ((m : ℝ) + 1)| ≤ 1 - ε) : ∃ i, f i = true := by
  classical
  by_contra hn
  have hf (i : Fin m) : f i = false := by
    cases hi : f i with
    | false => simp [hi]
    | true => exact (hn ⟨i, hi⟩).elim
  have hx : (∑ j, prefixProduct f j) = (m : ℤ) + 1 := by
    simp [prefixProduct, hf, Finset.card_fin, nsmul_eq_mul, Nat.cast_add]
  have hpos : 0 < (m : ℝ) + 1 := by positivity
  have heq : |(pathSum m b f : ℝ) / ((m : ℝ) + 1)| = 1 := by
    rw [abs_div, abs_pathSum b f hx]
    simp only [Int.cast_add, Int.cast_natCast, Int.cast_one, abs_of_pos hpos, div_self hpos.ne']
  rw [heq] at h
  linarith only [h, hε]

private theorem sum_markedWeight (δ : ℝ) {m : ℕ} (i : Fin m) :
    (∑ f : Fin m → Bool, markedWeight δ i f) = δ := by
  let w : Fin m → Bool → ℝ :=
    fun k b => if k = i then (if b then δ else 0) else stepWeight δ b
  have hw (f : Fin m → Bool) : (∏ k, w k (f k)) = markedWeight δ i f := by
    cases h : f i with
    | false =>
      have hp : (∏ k, w k (f k)) = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        simp [w, h]
      simpa [markedWeight, h] using hp
    | true =>
      have hp : (∏ k, w k (f k)) = patternWeight δ f := by
        unfold patternWeight
        apply Finset.prod_congr rfl
        intro k _
        by_cases hk : k = i
        · subst k
          simp [w, h, stepWeight]
        · simp [w, hk]
      simpa [markedWeight, h] using hp
  calc
    (∑ f : Fin m → Bool, markedWeight δ i f) = ∑ f : Fin m → Bool, ∏ k, w k (f k) :=
      Finset.sum_congr rfl (fun f _ => (hw f).symm)
    _ = ∏ k, ∑ b, w k b := (Fintype.prod_sum w).symm
    _ = δ := by
      rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ i)]
      · simp [Fintype.sum_bool, w]
      · intro k _ hk
        simp [Fintype.sum_bool, w, hk, stepWeight] <;> ring

private theorem tail_upper {δ ε : ℝ} {m : ℕ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hε₀ : 0 < ε) : tailProb δ ε m ≤ (m : ℝ) * δ := by
  have hterm (b : Bool) (f : Fin m → Bool) :
      tailTerm δ ε b f ≤ (1 / 2) * ∑ i, markedWeight δ i f := by
    by_cases h : |(pathSum m b f : ℝ) / ((m : ℝ) + 1)| ≤ 1 - ε
    · obtain ⟨i, hi⟩ := hasFlip hε₀ b f h
      rw [tailTerm, if_pos h]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      calc
        patternWeight δ f = markedWeight δ i f := by simp [markedWeight, hi]
        _ ≤ ∑ j, markedWeight δ j f :=
          Finset.single_le_sum (fun j _ => markedWeight_nonneg hδ₀ hδ₁ j f) (Finset.mem_univ i)
    · rw [tailTerm, if_neg h]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg (fun i _ =>
        markedWeight_nonneg hδ₀ hδ₁ i f))
  have hsum (b : Bool) : (∑ f : Fin m → Bool, tailTerm δ ε b f) ≤ (1 / 2) * ((m : ℝ) * δ) := by
    calc
      (∑ f : Fin m → Bool, tailTerm δ ε b f) ≤
          ∑ f : Fin m → Bool, (1 / 2) * ∑ i, markedWeight δ i f :=
        Finset.sum_le_sum (fun f _ => hterm b f)
      _ = (1 / 2) * ∑ f : Fin m → Bool, ∑ i, markedWeight δ i f :=
        (Finset.mul_sum _ _ _).symm
      _ = (1 / 2) * ∑ i, ∑ f : Fin m → Bool, markedWeight δ i f := by
        exact congrArg (fun x : ℝ => (1 / 2) * x)
          (Finset.sum_comm (f := fun (f : Fin m → Bool) (i : Fin m) => markedWeight δ i f))
      _ = (1 / 2) * ((m : ℝ) * δ) := by
        simp only [sum_markedWeight, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  change (∑ b : Bool, ∑ f : Fin m → Bool, tailTerm δ ε b f) ≤ (m : ℝ) * δ
  calc
    _ ≤ ∑ _b : Bool, (1 / 2 : ℝ) * ((m : ℝ) * δ) := Finset.sum_le_sum (fun b _ => hsum b)
    _ = _ := by rw [Fintype.sum_bool]; ring

private def flipAfter (m k : ℕ) (i : Fin m) : Bool :=
  decide (i.val + 1 = k)

private theorem flipAfter_self {m : ℕ} (i : Fin m) : flipAfter m (i.val + 1) i = true := by
  simp [flipAfter]

private theorem flipAfter_ne {m : ℕ} (i k : Fin m) (h : k ≠ i) :
    flipAfter m (i.val + 1) k = false := by
  have hval : k.val + 1 ≠ i.val + 1 := by
    intro he
    apply h
    apply Fin.val_injective
    omega
  simp [flipAfter, hval]
  exact fun he => h (Fin.ext he)

private theorem prefixProduct_oneFlip {m : ℕ} (i : Fin m) (j : Fin (m + 1)) :
    prefixProduct (flipAfter m (i.val + 1)) j = if j.val < i.val + 1 then 1 else -1 := by
  unfold prefixProduct
  by_cases h : j.val < i.val + 1
  · rw [if_pos h]
    apply Finset.prod_eq_one
    intro k hk
    have hki : k ≠ i := by
      intro he
      subst k
      have hlt := (Finset.mem_filter.mp hk).2
      omega
    simp [flipAfter_ne i k hki]
  · rw [if_neg h]
    have hi : i ∈ Finset.univ.filter (fun k : Fin m => k.val < j.val) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    rw [Finset.prod_eq_single_of_mem i hi]
    · simp [flipAfter_self]
    · intro k _ hki
      simp [flipAfter_ne i k hki]

private theorem sum_prefixSigns (n k : ℕ) (hk : k ≤ n) :
    (∑ j : Fin n, if j.val < k then (1 : ℤ) else -1) = 2 * (k : ℤ) - (n : ℤ) := by
  have hn : k + (n - k) = n := by omega
  have hfirst : (∑ j ∈ Finset.range k, if j < k then (1 : ℤ) else -1) =
      ∑ _j ∈ Finset.range k, (1 : ℤ) :=
    Finset.sum_congr rfl (fun j hj => if_pos (Finset.mem_range.mp hj))
  have hlast : (∑ j ∈ Finset.range (n - k), if k + j < k then (1 : ℤ) else -1) =
      ∑ _j ∈ Finset.range (n - k), (-1 : ℤ) :=
    Finset.sum_congr rfl (fun j _ => if_neg (by omega))
  calc
    (∑ j : Fin n, if j.val < k then (1 : ℤ) else -1) =
        ∑ j ∈ Finset.range (k + (n - k)), if j < k then (1 : ℤ) else -1 := by
      rw [hn, Fin.sum_univ_eq_sum_range (fun j => if j < k then (1 : ℤ) else -1) n]
    _ = (∑ _j ∈ Finset.range k, (1 : ℤ)) + ∑ _j ∈ Finset.range (n - k), (-1 : ℤ) := by
      rw [Finset.sum_range_add, hfirst, hlast]
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_sub hk]
      ring

private theorem abs_oneFlip {m : ℕ} (b : Bool) (i : Fin m) :
    |(pathSum m b (flipAfter m (i.val + 1)) : ℝ)| =
      |2 * ((i.val : ℝ) + 1) - ((m : ℝ) + 1)| := by
  have hx : (∑ j, prefixProduct (flipAfter m (i.val + 1)) j) =
      2 * ((i.val + 1 : ℕ) : ℤ) - ((m + 1 : ℕ) : ℤ) := by
    simp only [prefixProduct_oneFlip]
    exact sum_prefixSigns (m + 1) (i.val + 1) (by have hi := i.isLt; omega)
  rw [abs_pathSum b _ hx]
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Nat.cast_add, Nat.cast_one]
  push_cast <;> ring_nf

private theorem weight_oneFlip (δ : ℝ) {m : ℕ} (i : Fin m) :
    patternWeight δ (flipAfter m (i.val + 1)) = δ * (1 - δ) ^ (m - 1) := by
  let w : Fin m → ℝ := fun k => stepWeight δ (flipAfter m (i.val + 1) k)
  have hw : w i = δ := by simp [w, stepWeight, flipAfter_self]
  have hrest : (∏ k ∈ (Finset.univ : Finset (Fin m)).erase i, w k) =
      ∏ _k ∈ (Finset.univ : Finset (Fin m)).erase i, (1 - δ) := by
    apply Finset.prod_congr rfl
    intro k hk
    simp [w, stepWeight, flipAfter_ne i k (Finset.mem_erase.mp hk).1]
  change (∏ k, w k) = _
  calc
    (∏ k, w k) = w i * ∏ k ∈ (Finset.univ : Finset (Fin m)).erase i, w k :=
      (Finset.mul_prod_erase Finset.univ w (Finset.mem_univ i)).symm
    _ = _ := by
      rw [hw, hrest, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]

private theorem interval_card_bound (a b : ℝ) (ha : 0 ≤ a) :
    b - a - 1 ≤ ((Finset.Icc ⌈a⌉₊ ⌊b⌋₊).card : ℝ) := by
  have hc := Nat.ceil_lt_add_one ha
  have hf := Nat.sub_one_lt_floor b
  by_cases h : ⌈a⌉₊ ≤ ⌊b⌋₊ + 1
  · rw [Nat.card_Icc, Nat.cast_sub h, Nat.cast_add, Nat.cast_one]
    linarith only [hc, hf]
  · have hlt : ⌊b⌋₊ + 1 < ⌈a⌉₊ := lt_of_not_ge h
    have hcast : (⌊b⌋₊ : ℝ) + 1 < (⌈a⌉₊ : ℝ) := by exact_mod_cast hlt
    have hnonneg : (0 : ℝ) ≤ ((Finset.Icc ⌈a⌉₊ ⌊b⌋₊).card : ℝ) := Nat.cast_nonneg _
    linarith only [hc, hf, hcast, hnonneg]

private theorem tail_lower {δ ε : ℝ} {m : ℕ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ((1 - ε) * ((m : ℝ) + 1) - 1) * δ * (1 - δ) ^ (m - 1) ≤ tailProb δ ε m := by
  classical
  let n : ℝ := (m : ℝ) + 1
  let radius : ℝ := (1 - ε) * n
  let lower : ℝ := (n - radius) / 2
  let upper : ℝ := (n + radius) / 2
  let s : Finset ℕ := Finset.Icc ⌈lower⌉₊ ⌊upper⌋₊
  have hn : 0 < n := by dsimp only [n]; positivity
  have hr : 0 < radius := mul_pos (sub_pos.mpr hε₁) hn
  have hrn : radius < n := by
    calc
      radius < 1 * n := mul_lt_mul_of_pos_right (by linarith only [hε₀]) hn
      _ = n := one_mul n
  have hlo : 0 < lower := by dsimp only [lower]; linarith only [hrn]
  have hup : upper < n := by dsimp only [upper]; linarith only [hrn]
  have hup₀ : 0 ≤ upper := by dsimp only [upper]; linarith only [hn, hr]
  have hcard : radius - 1 ≤ (s.card : ℝ) := by
    have hc : upper - lower - 1 ≤ (s.card : ℝ) := interval_card_bound lower upper hlo.le
    dsimp only [upper, lower] at hc
    linarith only [hc]
  have hbounds (k : ℕ) (hk : k ∈ s) : lower ≤ (k : ℝ) ∧ (k : ℝ) ≤ upper := by
    have hmem : ⌈lower⌉₊ ≤ k ∧ k ≤ ⌊upper⌋₊ := Finset.mem_Icc.mp hk
    have hl : (⌈lower⌉₊ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hmem.1
    have hu : (k : ℝ) ≤ (⌊upper⌋₊ : ℝ) := by exact_mod_cast hmem.2
    exact ⟨(Nat.le_ceil lower).trans hl, hu.trans (Nat.floor_le hup₀)⟩
  have hindex (k : ℕ) (hk : k ∈ s) : ∃ i : Fin m, i.val + 1 = k := by
    obtain ⟨hl, hu⟩ := hbounds k hk
    have hk₀ : (0 : ℝ) < (k : ℝ) := hlo.trans_le hl
    have hkn : (k : ℝ) < (m : ℝ) + 1 := hu.trans_lt hup
    have hk₀' : 0 < k := by exact_mod_cast hk₀
    have hkn' : k < m + 1 := by exact_mod_cast hkn
    refine ⟨⟨k - 1, by omega⟩, ?_⟩
    change k - 1 + 1 = k
    omega
  have hinj : Set.InjOn (flipAfter m) (↑s : Set ℕ) := by
    intro k hk l _ heq
    obtain ⟨i, hi⟩ := hindex k hk
    have htrue : flipAfter m l i = true := by
      rw [← congrFun heq i]
      simp [flipAfter, hi]
    have hil : i.val + 1 = l := of_decide_eq_true htrue
    exact hi.symm.trans hil
  let mass : ℝ := δ * (1 - δ) ^ (m - 1)
  have hmass : 0 ≤ mass := mul_nonneg hδ₀.le (pow_nonneg (sub_nonneg.mpr hδ₁.le) _)
  have hsum (b : Bool) : (s.card : ℝ) * ((1 / 2) * mass) ≤
      ∑ f : Fin m → Bool, tailTerm δ ε b f := by
    calc
      _ = ∑ _k ∈ s, (1 / 2 : ℝ) * mass := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ k ∈ s, tailTerm δ ε b (flipAfter m k) := by
        apply Finset.sum_congr rfl
        intro k hk
        obtain ⟨i, hi⟩ := hindex k hk
        have hevent : |(pathSum m b (flipAfter m k) : ℝ) / n| ≤ 1 - ε := by
          rw [abs_div, abs_of_pos hn, div_le_iff₀ hn, ← hi, abs_oneFlip]
          change |2 * ((i.val : ℝ) + 1) - n| ≤ radius
          have hcast : (i.val : ℝ) + 1 = (k : ℝ) := by exact_mod_cast hi
          rw [hcast]
          obtain ⟨hl, hu⟩ := hbounds k hk
          dsimp only [lower] at hl
          dsimp only [upper] at hu
          exact abs_le.mpr ⟨by linarith only [hl], by linarith only [hu]⟩
        have hw : patternWeight δ (flipAfter m k) = mass := by
          rw [← hi]
          exact weight_oneFlip δ i
        rw [tailTerm, if_pos hevent, hw]
      _ = ∑ f ∈ s.image (flipAfter m), tailTerm δ ε b f := (Finset.sum_image hinj).symm
      _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg (fun f => tailTerm_nonneg hδ₀ hδ₁ b f)
  change _ ≤ ∑ b : Bool, ∑ f : Fin m → Bool, tailTerm δ ε b f
  calc
    _ = (radius - 1) * mass := by dsimp only [radius, n, mass]; ring
    _ ≤ (s.card : ℝ) * mass := mul_le_mul_of_nonneg_right hcard hmass
    _ = (s.card : ℝ) * ((1 / 2) * mass) + (s.card : ℝ) * ((1 / 2) * mass) := by ring
    _ ≤ _ := by
      rw [Fintype.sum_bool]
      exact add_le_add (hsum true) (hsum false)

theorem main_proof : ∀ (δ ε : ℝ) (m : ℕ), 0 < δ → δ < 1 → 0 < ε → ε < 1 → 1 ≤ m →
    tailProb δ ε m ≤ (m : ℝ) * δ ∧
    ((1 - ε) * ((m : ℝ) + 1) - 1) * δ * (1 - δ) ^ (m - 1) ≤ tailProb δ ε m := by
  intro δ ε m hδ₀ hδ₁ hε₀ hε₁ _
  exact ⟨tail_upper hδ₀ hδ₁ hε₀, tail_lower hδ₀ hδ₁ hε₀ hε₁⟩

end MarkovTailProof

theorem OMA.solution : type_of% @OMA.S_mo_413145.main := MarkovTailProof.main_proof
