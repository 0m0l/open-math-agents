import OMAStatements.S_mo_313863

open OMA.S_mo_313863

namespace OMA.P_mo_313863

open scoped Classical

/-- Weight is nonnegative for `0 ≤ p ≤ 1`. -/
lemma weight_nonneg {n N : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ω : Edge n N → Bool) :
    0 ≤ weight p ω := by
  unfold weight
  apply Finset.prod_nonneg
  intro e _
  split_ifs
  · exact hp0
  · linarith

/-- Probability that all edges in `A` are present equals `p ^ A.card`. -/
lemma sum_weight_of_forall_mem {n N : ℕ} (p : ℝ) (A : Finset (Edge n N)) :
    (∑ ω : Edge n N → Bool, if ∀ e ∈ A, ω e = true then weight p ω else 0) = p ^ A.card := by
  let g : Edge n N → Bool → ℝ := fun e b =>
    if e ∈ A then (if b = true then p else 0) else (if b = true then p else 1 - p)
  have hterm : ∀ ω : Edge n N → Bool,
      (if ∀ e ∈ A, ω e = true then weight p ω else 0) = ∏ e : Edge n N, g e (ω e) := by
    intro ω
    by_cases h : ∀ e ∈ A, ω e = true
    · rw [if_pos h]
      unfold weight
      apply Finset.prod_congr rfl
      intro e _
      dsimp only [g]
      by_cases he : e ∈ A
      · rw [if_pos he, if_pos (h e he), if_pos (h e he)]
      · rw [if_neg he]
    · rw [if_neg h]
      push_neg at h
      rcases h with ⟨e, heA, hωe⟩
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ e)
      dsimp only [g]
      rw [if_pos heA, if_neg hωe]
  simp_rw [hterm]
  rw [← Fintype.prod_sum g]
  have hsum : ∀ e : Edge n N, (∑ b : Bool, g e b) = if e ∈ A then p else 1 := by
    intro e
    simp only [Fintype.sum_bool, g]
    by_cases he : e ∈ A <;> simp [he]
  simp_rw [hsum]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  have hcard : (Finset.univ.filter (fun e : Edge n N => e ∈ A)).card = A.card := by simp
  rw [hcard]

/-- The set of edges of a path `f : Fin (n + 1) → Fin N`. -/
def pathEdges {n N : ℕ} (f : Fin (n + 1) → Fin N) : Finset (Edge n N) :=
  Finset.univ.image (fun j : Fin n => (j, f j.castSucc, f j.succ))

lemma forall_mem_pathEdges_iff {n N : ℕ} (f : Fin (n + 1) → Fin N) (ω : Edge n N → Bool) :
    (∀ e ∈ pathEdges f, ω e = true) ↔ ∀ j : Fin n, ω (j, f j.castSucc, f j.succ) = true := by
  simp [pathEdges]

lemma card_pathEdges {n N : ℕ} (f : Fin (n + 1) → Fin N) : (pathEdges f).card = n := by
  unfold pathEdges
  rw [Finset.card_image_of_injective]
  · simp
  · intro j₁ j₂ h
    exact (Prod.mk.inj h).1

/-- The set of all paths from `x` to `y`. -/
def Paths (n N : ℕ) (x y : Fin N) : Finset (Fin (n + 1) → Fin N) :=
  Finset.univ.filter (fun f => f 0 = x ∧ f (Fin.last n) = y)

/-- Intermediate layer indices `1, ..., n - 1`. -/
abbrev Mid (n : ℕ) := {i : Fin (n + 1) // i ≠ 0 ∧ i ≠ Fin.last n}

lemma card_mid {n : ℕ} (hn : 1 ≤ n) : Fintype.card (Mid n) = n - 1 := by
  have hne : (0 : Fin (n + 1)) ≠ Fin.last n := by
    intro h
    have hv := congr_arg Fin.val h
    simp only [Fin.val_zero, Fin.val_last] at hv
    omega
  rw [Fintype.card_subtype]
  have hfilt : (Finset.univ.filter (fun i : Fin (n + 1) => i ≠ 0 ∧ i ≠ Fin.last n)) =
      (Finset.univ : Finset (Fin (n + 1))) \ {0, Fin.last n} := by
    ext i
    simp [and_comm]
  rw [hfilt, Finset.card_sdiff, Finset.inter_univ]
  rw [Finset.card_pair hne, Finset.card_univ, Fintype.card_fin]
  omega

/-- Bijection between `Mid n → Fin N` and `{f : Fin (n + 1) → Fin N // f 0 = x ∧ f (Fin.last n) = y}`. -/
def pathEquiv {n N : ℕ} (hn : 1 ≤ n) (x y : Fin N) :
    (Mid n → Fin N) ≃ {f : Fin (n + 1) → Fin N // f 0 = x ∧ f (Fin.last n) = y} where
  toFun v :=
    ⟨fun i => if h0 : i = 0 then x else if hl : i = Fin.last n then y else v ⟨i, h0, hl⟩,
     by
       constructor
       · simp
       · have hne : Fin.last n ≠ (0 : Fin (n + 1)) := by
           intro h
           have hv := congr_arg Fin.val h
           simp only [Fin.val_last, Fin.val_zero] at hv
           omega
         simp [hne]⟩
  invFun f i := f.1 i.1
  left_inv v := by
    ext ⟨i, h0, hl⟩
    simp [h0, hl]
  right_inv f := by
    ext i
    by_cases h0 : i = 0
    · subst h0; simp [f.2.1]
    · by_cases hl : i = Fin.last n
      · subst hl; simp [h0, f.2.2]
      · simp [h0, hl]

lemma card_paths {n N : ℕ} (hn : 1 ≤ n) (x y : Fin N) :
    (Paths n N x y).card = N ^ (n - 1) := by
  have h1 : (Paths n N x y).card = Fintype.card {f : Fin (n + 1) → Fin N // f 0 = x ∧ f (Fin.last n) = y} := by
    rw [Fintype.card_subtype]
    rfl
  rw [h1, ← Fintype.card_congr (pathEquiv hn x y), Fintype.card_fun, Fintype.card_fin, card_mid hn]

/-- Layers where two paths share the same edge. -/
def sharedLayers {n N : ℕ} (f g : Fin (n + 1) → Fin N) : Finset (Fin n) :=
  Finset.univ.filter (fun j : Fin n => f j.castSucc = g j.castSucc ∧ f j.succ = g j.succ)

lemma card_pathEdges_inter {n N : ℕ} (f g : Fin (n + 1) → Fin N) :
    (pathEdges f ∩ pathEdges g).card = (sharedLayers f g).card := by
  have heq : pathEdges f ∩ pathEdges g =
      (sharedLayers f g).image (fun j : Fin n => (j, f j.castSucc, f j.succ)) := by
    ext ⟨j, u, v⟩
    simp only [Finset.mem_inter, pathEdges, Finset.mem_image, Finset.mem_univ, true_and,
      sharedLayers, Finset.mem_filter, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨j₁, rfl, rfl, rfl⟩, ⟨j₂, hj, hu, hv⟩⟩
      subst hj
      exact ⟨j₂, ⟨hu.symm, hv.symm⟩, rfl, rfl, rfl⟩
    · rintro ⟨j₁, ⟨hu, hv⟩, rfl, rfl, rfl⟩
      exact ⟨⟨j₁, rfl, rfl, rfl⟩, ⟨j₁, rfl, hu.symm, hv.symm⟩⟩
  rw [heq, Finset.card_image_of_injective]
  intro j₁ j₂ h
  exact (Prod.mk.inj h).1

lemma card_pathEdges_union {n N : ℕ} (f g : Fin (n + 1) → Fin N) :
    (pathEdges f ∪ pathEdges g).card = 2 * n - (sharedLayers f g).card := by
  have h := Finset.card_union_add_card_inter (pathEdges f) (pathEdges g)
  rw [card_pathEdges, card_pathEdges, card_pathEdges_inter] at h
  omega

/-- Intermediate vertices incident to at least one layer in `S`. -/
def incMid {n : ℕ} (S : Finset (Fin n)) : Finset (Mid n) :=
  Finset.univ.filter (fun i : Mid n => ∃ j ∈ S, j.castSucc = i.1 ∨ j.succ = i.1)

lemma incMid_univ {n : ℕ} : incMid (Finset.univ : Finset (Fin n)) = Finset.univ := by
  ext ⟨i, h0, hl⟩
  simp only [incMid, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  have hi0 : 0 < i.val := by
    by_contra h
    apply h0
    ext
    simp only [Fin.val_zero]
    omega
  refine ⟨⟨i.val - 1, by omega⟩, Or.inr ?_⟩
  ext
  simp only [Fin.val_succ]
  omega

lemma card_incMid_univ {n : ℕ} (hn : 1 ≤ n) :
    (incMid (Finset.univ : Finset (Fin n))).card = n - 1 := by
  rw [incMid_univ, Finset.card_univ, card_mid hn]

lemma card_le_card_incMid_of_ne_univ {n : ℕ} {S : Finset (Fin n)} (hS : S ≠ Finset.univ) :
    S.card ≤ (incMid S).card := by
  have hex : ∃ m : Fin n, m ∉ S := by
    by_contra h
    push_neg at h
    apply hS
    ext j
    simp [h j]
  rcases hex with ⟨m, hm⟩
  let φ : Fin n → Fin (n + 1) := fun j => if j < m then j.succ else j.castSucc
  have hmem : ∀ j ∈ S, ∃ h : φ j ≠ 0 ∧ φ j ≠ Fin.last n, (⟨φ j, h⟩ : Mid n) ∈ incMid S := by
    intro j hj
    have hjm : j ≠ m := fun heq => hm (heq ▸ hj)
    by_cases hlt : j < m
    · have h1 : j.succ ≠ (0 : Fin (n + 1)) := Fin.succ_ne_zero j
      have h2 : j.succ ≠ Fin.last n := by
        intro heq
        have hv := congr_arg Fin.val heq
        simp only [Fin.val_succ, Fin.val_last] at hv
        have : j.val < m.val := hlt
        omega
      refine ⟨⟨by simp [φ, hlt, h1], by simp [φ, hlt, h2]⟩, ?_⟩
      simp only [incMid, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨j, hj, Or.inr (by simp [φ, hlt])⟩
    · have hgt : m < j := lt_of_le_of_ne (not_lt.mp hlt) hjm.symm
      have h1 : j.castSucc ≠ (0 : Fin (n + 1)) := by
        intro heq
        have hv := congr_arg Fin.val heq
        simp only [Fin.val_castSucc, Fin.val_zero] at hv
        have : m.val < j.val := hgt
        omega
      have h2 : j.castSucc ≠ Fin.last n := ne_of_lt (Fin.castSucc_lt_last j)
      refine ⟨⟨by simp [φ, hlt, h1], by simp [φ, hlt, h2]⟩, ?_⟩
      simp only [incMid, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨j, hj, Or.inl (by simp [φ, hlt])⟩
  have hinj : ∀ j₁ ∈ S, ∀ j₂ ∈ S, φ j₁ = φ j₂ → j₁ = j₂ := by
    intro j₁ hj₁ j₂ hj₂ heq
    have hjm₁ : j₁ ≠ m := fun h => hm (h ▸ hj₁)
    have hjm₂ : j₂ ≠ m := fun h => hm (h ▸ hj₂)
    by_cases h1 : j₁ < m <;> by_cases h2 : j₂ < m
    · simp only [φ, if_pos h1, if_pos h2] at heq
      exact Fin.succ_injective _ heq
    · simp only [φ, if_pos h1, if_neg h2] at heq
      have hv := congr_arg Fin.val heq
      simp only [Fin.val_succ, Fin.val_castSucc] at hv
      have hlt1 : j₁.val < m.val := h1
      have hgt2 : m < j₂ := lt_of_le_of_ne (not_lt.mp h2) hjm₂.symm
      have hgt2' : m.val < j₂.val := hgt2
      omega
    · simp only [φ, if_neg h1, if_pos h2] at heq
      have hv := congr_arg Fin.val heq
      simp only [Fin.val_succ, Fin.val_castSucc] at hv
      have hgt1 : m < j₁ := lt_of_le_of_ne (not_lt.mp h1) hjm₁.symm
      have hgt1' : m.val < j₁.val := hgt1
      have hlt2 : j₂.val < m.val := h2
      omega
    · simp only [φ, if_neg h1, if_neg h2] at heq
      exact Fin.castSucc_injective _ heq
  have hsub : S.image φ ⊆ (incMid S).image Subtype.val := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
    rcases hmem j hj with ⟨h, hinc⟩
    exact Finset.mem_image.mpr ⟨⟨φ j, h⟩, hinc, rfl⟩
  calc S.card = (S.image φ).card := (Finset.card_image_of_injOn (fun a ha b hb hab => hinj a ha b hb hab)).symm
    _ ≤ ((incMid S).image Subtype.val).card := Finset.card_le_card hsub
    _ ≤ (incMid S).card := Finset.card_image_le

lemma mul_card_le_mul_card_incMid {n : ℕ} (hn : 1 ≤ n) (S : Finset (Fin n)) :
    (n - 1) * S.card ≤ n * (incMid S).card := by
  by_cases hS : S = Finset.univ
  · subst hS
    rw [card_incMid_univ hn, Finset.card_univ, Fintype.card_fin, mul_comm]
  · have hle := card_le_card_incMid_of_ne_univ hS
    calc (n - 1) * S.card ≤ n * S.card := Nat.mul_le_mul_right _ (Nat.sub_le n 1)
      _ ≤ n * (incMid S).card := Nat.mul_le_mul_left _ hle

/-- Counting pairs of paths agreeing on `V = incMid S`. -/
lemma card_pairs_agree_on {n N : ℕ} (hn : 1 ≤ n) (x y : Fin N) (V : Finset (Mid n)) :
    ((Paths n N x y ×ˢ Paths n N x y).filter (fun fg => ∀ i ∈ V, fg.1 i.1 = fg.2 i.1)).card =
      N ^ (n - 1) * N ^ ((n - 1) - V.card) := by
  let P := Paths n N x y
  have hsum : ((P ×ˢ P).filter (fun fg => ∀ i ∈ V, fg.1 i.1 = fg.2 i.1)).card =
      ∑ f ∈ P, (P.filter (fun g => ∀ i ∈ V, f i.1 = g i.1)).card := by
    rw [Finset.card_filter, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro f _
    rw [Finset.card_filter]
  rw [hsum]
  have hinner : ∀ f ∈ P, (P.filter (fun g => ∀ i ∈ V, f i.1 = g i.1)).card = N ^ ((n - 1) - V.card) := by
    intro f _
    let e1 := pathEquiv hn x y
    let S2 : Finset (Mid n → Fin N) := Finset.univ.filter (fun v => ∀ i ∈ V, f i.1 = v i)
    have hcard1 : (P.filter (fun g => ∀ i ∈ V, f i.1 = g i.1)).card = S2.card := by
      apply Finset.card_bij (fun g hg => fun i : Mid n => g i.1)
      · intro g hg
        simp only [Finset.mem_filter] at hg
        simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hg.2
      · intro g₁ hg₁ g₂ hg₂ heq
        simp only [Finset.mem_filter, P, Paths, Finset.mem_univ, true_and] at hg₁ hg₂
        funext i
        by_cases h0 : i = 0
        · subst h0; rw [hg₁.1.1, hg₂.1.1]
        · by_cases hl : i = Fin.last n
          · subst hl; rw [hg₁.1.2, hg₂.1.2]
          · exact congr_fun heq ⟨i, h0, hl⟩
      · intro v hv
        simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        refine ⟨(e1 v).1, ?_, ?_⟩
        · simp only [Finset.mem_filter, P, Paths, Finset.mem_univ, true_and]
          refine ⟨(e1 v).2, fun i hi => ?_⟩
          have hvi : (e1 v).1 i.1 = v i := by
            have := e1.left_inv v
            exact congr_fun this i
          rw [hvi]
          exact hv i hi
        · funext i
          have := e1.left_inv v
          exact congr_fun this i
    rw [hcard1]
    have hcard2 : S2.card = Fintype.card ({i : Mid n // i ∉ V} → Fin N) := by
      rw [← Fintype.card_coe]
      apply Fintype.card_congr
      refine
        { toFun := fun v i => v.1 i.1
          invFun := fun w =>
            ⟨fun i => if hi : i ∈ V then f i.1 else w ⟨i, hi⟩, by
              simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and]
              intro i hi
              simp [hi]⟩
          left_inv := fun v => by
            apply Subtype.ext
            funext i
            by_cases hi : i ∈ V
            · simp only [dif_pos hi]
              exact (Finset.mem_filter.mp v.2).2 i hi
            · simp [hi]
          right_inv := fun w => by
            funext ⟨i, hi⟩
            simp [hi] }
    rw [hcard2, Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype]
    have hcompl : (Finset.univ.filter (fun i : Mid n => i ∉ V)).card = (n - 1) - V.card := by
      have : Finset.univ.filter (fun i : Mid n => i ∉ V) = Finset.univ \ V := by
        ext i; simp
      rw [this, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, card_mid hn]
    rw [hcompl]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, card_paths hn]

/-- Relation between `p0 n N` and `N ^ (n - 1)`. -/
lemma p0_pow_n {n N : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N) :
    (p0 n N) ^ n = ((N : ℝ) ^ (n - 1))⁻¹ := by
  unfold p0
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
  have hexp : -(((n : ℝ) - 1) / (n : ℝ)) * (n : ℝ) = -(((n - 1 : ℕ) : ℝ)) := by
    rw [Nat.cast_sub hn, Nat.cast_one]
    field_simp [hn0]
  rw [hexp, Real.rpow_neg hNpos.le, Real.rpow_natCast]

/-- Key exponent inequality: `1 ≤ N ^ (incMid S).card * (p0 n N) ^ S.card`. -/
lemma one_le_mul_p0_pow {n N : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N) (S : Finset (Fin n)) :
    1 ≤ (N : ℝ) ^ (incMid S).card * (p0 n N) ^ S.card := by
  unfold p0
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := by linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [← Real.rpow_natCast (N : ℝ) (incMid S).card,
      ← Real.rpow_natCast ((N : ℝ) ^ (-(((n : ℝ) - 1) / (n : ℝ)))) S.card,
      ← Real.rpow_mul hN0,
      ← Real.rpow_add hNpos]
  apply Real.one_le_rpow hN1
  have hnat : ((n - 1 : ℕ) : ℝ) * (S.card : ℝ) ≤ (n : ℝ) * ((incMid S).card : ℝ) := by
    exact_mod_cast mul_card_le_mul_card_incMid hn S
  rw [Nat.cast_sub hn, Nat.cast_one] at hnat
  have hdiv : (((n : ℝ) - 1) / (n : ℝ)) * (S.card : ℝ) ≤ ((incMid S).card : ℝ) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hn_pos]
    linarith
  linarith

/-- Sum of `x ^ S.card` over all `S : Finset (Fin n)` equals `(1 + x) ^ n`. -/
lemma sum_pow_card_finset (n : ℕ) (x : ℝ) :
    (∑ S : Finset (Fin n), x ^ S.card) = (1 + x) ^ n := by
  have h1 : (∑ S : Finset (Fin n), x ^ S.card) =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset, ∏ _j ∈ S, x := by
    rw [Finset.powerset_univ]
    apply Finset.sum_congr rfl
    intro S _
    rw [Finset.prod_const]
  rw [h1, ← Finset.prod_one_add]
  simp

/-- Elementary bound `(1 + x) ^ n ≤ 1 + (2 ^ n - 1) * x` for `0 ≤ x ≤ 1`. -/
lemma one_add_pow_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ n : ℕ, (1 + x) ^ n ≤ 1 + ((2 : ℝ) ^ n - 1) * x
  | 0 => by simp
  | n + 1 => by
    have ih := one_add_pow_le hx0 hx1 n
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    have h1x : 0 ≤ 1 + x := by linarith
    have hx2 : x ^ 2 ≤ x := by nlinarith
    calc (1 + x) ^ (n + 1) = (1 + x) ^ n * (1 + x) := by ring
      _ ≤ (1 + ((2 : ℝ) ^ n - 1) * x) * (1 + x) := mul_le_mul_of_nonneg_right ih h1x
      _ = 1 + (2 : ℝ) ^ n * x + ((2 : ℝ) ^ n - 1) * x ^ 2 := by ring
      _ ≤ 1 + (2 : ℝ) ^ n * x + ((2 : ℝ) ^ n - 1) * x := by
          have : ((2 : ℝ) ^ n - 1) * x ^ 2 ≤ ((2 : ℝ) ^ n - 1) * x :=
            mul_le_mul_of_nonneg_left hx2 (by linarith)
          linarith
      _ = 1 + ((2 : ℝ) ^ (n + 1) - 1) * x := by ring

/-- Part 1: upper bound by first moment (union bound). -/
lemma upper_bound (n N : ℕ) (p : ℝ) (hn : 1 ≤ n) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x y : Fin N) :
    connProb n N p x y ≤ (p / p0 n N) ^ n := by
  have hN : 1 ≤ N := Nat.pos_of_ne_zero (fun h => by subst h; exact Fin.elim0 x)
  unfold connProb
  have hle : ∀ ω : Edge n N → Bool,
      (if Connected n N x y ω then weight p ω else 0) ≤
        ∑ f ∈ Paths n N x y, if ∀ e ∈ pathEdges f, ω e = true then weight p ω else 0 := by
    intro ω
    have hw : 0 ≤ weight p ω := weight_nonneg hp0 hp1 ω
    by_cases hc : Connected n N x y ω
    · rw [if_pos hc]
      rcases hc with ⟨f, hf0, hfl, hfe⟩
      have hfP : f ∈ Paths n N x y := by
        simp [Paths, hf0, hfl]
      have hfe' : ∀ e ∈ pathEdges f, ω e = true := (forall_mem_pathEdges_iff f ω).mpr hfe
      calc weight p ω = if ∀ e ∈ pathEdges f, ω e = true then weight p ω else 0 := by rw [if_pos hfe']
        _ ≤ ∑ g ∈ Paths n N x y, if ∀ e ∈ pathEdges g, ω e = true then weight p ω else 0 := by
            apply Finset.single_le_sum (fun g _ => by split_ifs <;> linarith) hfP
    · rw [if_neg hc]
      apply Finset.sum_nonneg
      intro g _
      split_ifs <;> linarith
  calc (∑ ω : Edge n N → Bool, if Connected n N x y ω then weight p ω else 0)
      ≤ ∑ ω : Edge n N → Bool, ∑ f ∈ Paths n N x y,
          if ∀ e ∈ pathEdges f, ω e = true then weight p ω else 0 :=
        Finset.sum_le_sum (fun ω _ => hle ω)
    _ = ∑ f ∈ Paths n N x y, ∑ ω : Edge n N → Bool,
          if ∀ e ∈ pathEdges f, ω e = true then weight p ω else 0 :=
        Finset.sum_comm
    _ = ∑ f ∈ Paths n N x y, p ^ n := by
        apply Finset.sum_congr rfl
        intro f _
        rw [sum_weight_of_forall_mem, card_pathEdges]
    _ = ((Paths n N x y).card : ℝ) * p ^ n := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = (N : ℝ) ^ (n - 1) * p ^ n := by
        rw [card_paths hn, Nat.cast_pow]
    _ = (p / p0 n N) ^ n := by
        rw [div_pow, p0_pow_n hn hN, div_inv_eq_mul, mul_comm]

/-- Part 2: lower bound by second moment (Cauchy-Schwarz). -/
lemma lower_bound (n : ℕ) (hn2 : 2 ≤ n) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, ∀ (N : ℕ) (p : ℝ), p ≤ 1 → K * p0 n N ≤ p →
      ∀ x y : Fin N, 1 - ε ≤ connProb n N p x y := by
  have hn1 : 1 ≤ n := by omega
  refine ⟨max 1 ((2 : ℝ) ^ n / ε), ?_⟩
  intro N p hp1 hKp x y
  have hN : 1 ≤ N := Nat.pos_of_ne_zero (fun h => by subst h; exact Fin.elim0 x)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  set K : ℝ := max 1 ((2 : ℝ) ^ n / ε) with hK_def
  have hK1 : 1 ≤ K := le_max_left _ _
  have hKpos : 0 < K := by linarith
  have hKε : (2 : ℝ) ^ n / ε ≤ K := le_max_right _ _
  have hp0_pos : 0 < p0 n N := Real.rpow_pos_of_pos hNpos _
  have hp_pos : 0 < p := lt_of_lt_of_le (mul_pos hKpos hp0_pos) hKp
  have hp0 : 0 ≤ p := hp_pos.le
  -- Define path count Z(ω)
  let Z : (Edge n N → Bool) → ℝ := fun ω =>
    ∑ f ∈ Paths n N x y, if ∀ e ∈ pathEdges f, ω e = true then (1 : ℝ) else 0
  -- First moment E[Z]
  have hEZ : (∑ ω : Edge n N → Bool, weight p ω * Z ω) = (N : ℝ) ^ (n - 1) * p ^ n := by
    have h1 : ∀ ω, weight p ω * Z ω =
        ∑ f ∈ Paths n N x y, if ∀ e ∈ pathEdges f, ω e = true then weight p ω else 0 := by
      intro ω
      dsimp only [Z]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro f _
      split_ifs <;> ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ f ∈ Paths n N x y,
        (∑ ω : Edge n N → Bool, if ∀ e ∈ pathEdges f, ω e = true then weight p ω else 0) = p ^ n := by
      intro f _
      rw [sum_weight_of_forall_mem, card_pathEdges]
    rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul, card_paths hn1, Nat.cast_pow]
  -- Second moment E[Z^2]
  have hEZ2_eq : (∑ ω : Edge n N → Bool, weight p ω * (Z ω) ^ 2) =
      ∑ fg ∈ Paths n N x y ×ˢ Paths n N x y, p ^ (2 * n - (sharedLayers fg.1 fg.2).card) := by
    have h1 : ∀ ω, weight p ω * (Z ω) ^ 2 =
        ∑ fg ∈ Paths n N x y ×ˢ Paths n N x y,
          if ∀ e ∈ pathEdges fg.1 ∪ pathEdges fg.2, ω e = true then weight p ω else 0 := by
      intro ω
      dsimp only [Z]
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_product']
      apply Finset.sum_congr rfl
      intro fg _
      simp only [Finset.mem_union]
      by_cases h1 : ∀ e ∈ pathEdges fg.1, ω e = true
      · by_cases h2 : ∀ e ∈ pathEdges fg.2, ω e = true
        · have hall : ∀ e, e ∈ pathEdges fg.1 ∨ e ∈ pathEdges fg.2 → ω e = true := by
            rintro e (he | he)
            · exact h1 e he
            · exact h2 e he
          rw [if_pos h1, if_pos h2, if_pos hall]; ring
        · have hnot : ¬ ∀ e, e ∈ pathEdges fg.1 ∨ e ∈ pathEdges fg.2 → ω e = true :=
            fun h => h2 (fun e he => h e (Or.inr he))
          rw [if_pos h1, if_neg h2, if_neg hnot]; ring
      · have hnot : ¬ ∀ e, e ∈ pathEdges fg.1 ∨ e ∈ pathEdges fg.2 → ω e = true :=
          fun h => h1 (fun e he => h e (Or.inl he))
        rw [if_neg h1, if_neg hnot]; ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro fg _
    rw [sum_weight_of_forall_mem, card_pathEdges_union]
  -- Bound E[Z^2] by E[Z]^2 * (1 + K⁻¹) ^ n
  have hEZ2_le : (∑ ω : Edge n N → Bool, weight p ω * (Z ω) ^ 2) ≤
      ((N : ℝ) ^ (n - 1) * p ^ n) ^ 2 * (1 + K⁻¹) ^ n := by
    rw [hEZ2_eq]
    have hpart : (∑ fg ∈ Paths n N x y ×ˢ Paths n N x y, p ^ (2 * n - (sharedLayers fg.1 fg.2).card)) =
        ∑ S : Finset (Fin n),
          ∑ fg ∈ (Paths n N x y ×ˢ Paths n N x y).filter (fun fg => sharedLayers fg.1 fg.2 = S),
            p ^ (2 * n - S.card) := by
      rw [← Finset.sum_fiberwise (Paths n N x y ×ˢ Paths n N x y) (fun fg => sharedLayers fg.1 fg.2)]
      apply Finset.sum_congr rfl
      intro S _
      apply Finset.sum_congr rfl
      intro fg hfg
      rw [(Finset.mem_filter.mp hfg).2]
    rw [hpart]
    rw [← sum_pow_card_finset n K⁻¹, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro S _
    rw [Finset.sum_const, nsmul_eq_mul]
    have hsub : (Paths n N x y ×ˢ Paths n N x y).filter (fun fg => sharedLayers fg.1 fg.2 = S) ⊆
        (Paths n N x y ×ˢ Paths n N x y).filter (fun fg => ∀ i ∈ incMid S, fg.1 i.1 = fg.2 i.1) := by
      intro fg hfg
      simp only [Finset.mem_filter] at hfg ⊢
      refine ⟨hfg.1, ?_⟩
      intro i hi
      simp only [incMid, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rcases hi with ⟨j, hjS, hjeq | hjeq⟩
      · have hj : j ∈ sharedLayers fg.1 fg.2 := hfg.2.symm ▸ hjS
        have hpair := (Finset.mem_filter.mp hj).2
        rw [← hjeq]; exact hpair.1
      · have hj : j ∈ sharedLayers fg.1 fg.2 := hfg.2.symm ▸ hjS
        have hpair := (Finset.mem_filter.mp hj).2
        rw [← hjeq]; exact hpair.2
    have hcard_le : (((Paths n N x y ×ˢ Paths n N x y).filter
        (fun fg => sharedLayers fg.1 fg.2 = S)).card : ℝ) ≤
        (N : ℝ) ^ (n - 1) * (N : ℝ) ^ ((n - 1) - (incMid S).card) := by
      have hc := Finset.card_le_card hsub
      rw [card_pairs_agree_on hn1 x y (incMid S)] at hc
      exact_mod_cast hc
    have hScard : S.card ≤ n := by
      calc S.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ S
        _ = n := by simp
    have hVcard : (incMid S).card ≤ n - 1 := by
      calc (incMid S).card ≤ (Finset.univ : Finset (Mid n)).card := Finset.card_le_univ _
        _ = n - 1 := by rw [Finset.card_univ, card_mid hn1]
    have hpow_N : (N : ℝ) ^ (n - 1) * (N : ℝ) ^ ((n - 1) - (incMid S).card) * (N : ℝ) ^ (incMid S).card =
        ((N : ℝ) ^ (n - 1)) ^ 2 := by
      rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hVcard, sq]
    have hpow_p : p ^ (2 * n - S.card) * p ^ S.card = (p ^ n) ^ 2 := by
      rw [← pow_add, Nat.sub_add_cancel (by omega), sq, ← pow_add, two_mul]
    have hNVp : K ^ S.card ≤ (N : ℝ) ^ (incMid S).card * p ^ S.card := by
      have h1 : K ^ S.card * (p0 n N) ^ S.card ≤ p ^ S.card := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (mul_nonneg hKpos.le hp0_pos.le) hKp S.card
      have h2 := one_le_mul_p0_pow hn1 hN S
      calc K ^ S.card = K ^ S.card * 1 := (mul_one _).symm
        _ ≤ K ^ S.card * ((N : ℝ) ^ (incMid S).card * (p0 n N) ^ S.card) :=
            mul_le_mul_of_nonneg_left h2 (pow_nonneg hKpos.le _)
        _ = (N : ℝ) ^ (incMid S).card * (K ^ S.card * (p0 n N) ^ S.card) := by ring
        _ ≤ (N : ℝ) ^ (incMid S).card * p ^ S.card :=
            mul_le_mul_of_nonneg_left h1 (pow_nonneg hNpos.le _)
    have hterm_le : (N : ℝ) ^ (n - 1) * (N : ℝ) ^ ((n - 1) - (incMid S).card) * p ^ (2 * n - S.card) ≤
        ((N : ℝ) ^ (n - 1) * p ^ n) ^ 2 * (K⁻¹) ^ S.card := by
      rw [inv_pow]
      have hdenom_pos : 0 < (N : ℝ) ^ (incMid S).card * p ^ S.card :=
        mul_pos (pow_pos hNpos _) (pow_pos hp_pos _)
      have hKpow_pos : 0 < K ^ S.card := pow_pos hKpos _
      rw [← div_eq_mul_inv, le_div_iff₀ hKpow_pos]
      have hlhs : ((N : ℝ) ^ (n - 1) * (N : ℝ) ^ ((n - 1) - (incMid S).card) * p ^ (2 * n - S.card)) *
          ((N : ℝ) ^ (incMid S).card * p ^ S.card) = ((N : ℝ) ^ (n - 1) * p ^ n) ^ 2 := by
        calc ((N : ℝ) ^ (n - 1) * (N : ℝ) ^ ((n - 1) - (incMid S).card) * p ^ (2 * n - S.card)) *
              ((N : ℝ) ^ (incMid S).card * p ^ S.card)
            = ((N : ℝ) ^ (n - 1) * (N : ℝ) ^ ((n - 1) - (incMid S).card) * (N : ℝ) ^ (incMid S).card) *
              (p ^ (2 * n - S.card) * p ^ S.card) := by ring
          _ = ((N : ℝ) ^ (n - 1)) ^ 2 * (p ^ n) ^ 2 := by rw [hpow_N, hpow_p]
          _ = ((N : ℝ) ^ (n - 1) * p ^ n) ^ 2 := by ring
      calc ((N : ℝ) ^ (n - 1) * (N : ℝ) ^ ((n - 1) - (incMid S).card) * p ^ (2 * n - S.card)) * K ^ S.card
          ≤ ((N : ℝ) ^ (n - 1) * (N : ℝ) ^ ((n - 1) - (incMid S).card) * p ^ (2 * n - S.card)) *
            ((N : ℝ) ^ (incMid S).card * p ^ S.card) := by
            apply mul_le_mul_of_nonneg_left hNVp
            positivity
        _ = ((N : ℝ) ^ (n - 1) * p ^ n) ^ 2 := hlhs
    exact le_trans (mul_le_mul_of_nonneg_right hcard_le (pow_nonneg hp0 _)) hterm_le
  -- Cauchy-Schwarz: E[Z]^2 ≤ connProb * E[Z^2]
  have hCS : (∑ ω : Edge n N → Bool, weight p ω * Z ω) ^ 2 ≤
      connProb n N p x y * (∑ ω : Edge n N → Bool, weight p ω * (Z ω) ^ 2) := by
    let a : (Edge n N → Bool) → ℝ := fun ω =>
      if Connected n N x y ω then Real.sqrt (weight p ω) else 0
    let b : (Edge n N → Bool) → ℝ := fun ω => Real.sqrt (weight p ω) * Z ω
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Edge n N → Bool)) a b
    have hab : ∀ ω, a ω * b ω = weight p ω * Z ω := by
      intro ω
      dsimp only [a, b]
      by_cases hc : Connected n N x y ω
      · rw [if_pos hc, ← mul_assoc, Real.mul_self_sqrt (weight_nonneg hp0 hp1 ω)]
      · rw [if_neg hc, zero_mul]
        have hZ0 : Z ω = 0 := by
          dsimp only [Z]
          apply Finset.sum_eq_zero
          intro f hf
          have hnot : ¬ ∀ e ∈ pathEdges f, ω e = true := by
            intro hall
            apply hc
            simp only [Paths, Finset.mem_filter, Finset.mem_univ, true_and] at hf
            exact ⟨f, hf.1, hf.2, (forall_mem_pathEdges_iff f ω).mp hall⟩
          rw [if_neg hnot]
        rw [hZ0, mul_zero]
    have ha2 : ∀ ω, a ω ^ 2 = if Connected n N x y ω then weight p ω else 0 := by
      intro ω
      dsimp only [a]
      split_ifs
      · exact Real.sq_sqrt (weight_nonneg hp0 hp1 ω)
      · ring
    have hb2 : ∀ ω, b ω ^ 2 = weight p ω * (Z ω) ^ 2 := by
      intro ω
      dsimp only [b]
      rw [mul_pow, Real.sq_sqrt (weight_nonneg hp0 hp1 ω)]
    simp_rw [hab, ha2, hb2] at hcs
    exact hcs
  -- Conclude ((1 + K⁻¹) ^ n)⁻¹ ≤ connProb
  have hEZ_pos : 0 < (N : ℝ) ^ (n - 1) * p ^ n :=
    mul_pos (pow_pos hNpos _) (pow_pos hp_pos _)
  have hconn_nonneg : 0 ≤ connProb n N p x y := by
    unfold connProb
    apply Finset.sum_nonneg
    intro ω _
    split_ifs
    · exact weight_nonneg hp0 hp1 ω
    · linarith
  have h1K_pos : 0 < (1 + K⁻¹) ^ n := pow_pos (by positivity) n
  have hmul : 1 ≤ connProb n N p x y * (1 + K⁻¹) ^ n := by
    have hchain : (∑ ω : Edge n N → Bool, weight p ω * Z ω) ^ 2 ≤
        connProb n N p x y * (((N : ℝ) ^ (n - 1) * p ^ n) ^ 2 * (1 + K⁻¹) ^ n) :=
      le_trans hCS (mul_le_mul_of_nonneg_left hEZ2_le hconn_nonneg)
    rw [hEZ] at hchain
    have hsq_pos : 0 < ((N : ℝ) ^ (n - 1) * p ^ n) ^ 2 := sq_pos_of_pos hEZ_pos
    nlinarith
  have hpow_le : (1 + K⁻¹) ^ n ≤ 1 + ε := by
    have hKi0 : 0 ≤ K⁻¹ := inv_nonneg.mpr hKpos.le
    have hKi1 : K⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hK1
    have hstep := one_add_pow_le hKi0 hKi1 n
    have h2K : (2 : ℝ) ^ n * K⁻¹ ≤ ε := by
      rw [← div_eq_mul_inv, div_le_iff₀ hKpos]
      have := (div_le_iff₀ hε).mp hKε
      linarith
    linarith
  by_cases hε1 : ε ≤ 1
  · have hprod : (1 - ε) * (1 + K⁻¹) ^ n ≤ 1 := by
      calc (1 - ε) * (1 + K⁻¹) ^ n ≤ (1 - ε) * (1 + ε) :=
            mul_le_mul_of_nonneg_left hpow_le (by linarith)
        _ = 1 - ε ^ 2 := by ring
        _ ≤ 1 := by nlinarith
    have : (1 - ε) * (1 + K⁻¹) ^ n ≤ connProb n N p x y * (1 + K⁻¹) ^ n := le_trans hprod hmul
    exact le_of_mul_le_mul_right this h1K_pos
  · linarith

end OMA.P_mo_313863

theorem OMA.solution : type_of% @OMA.S_mo_313863.main := by
  exact ⟨OMA.P_mo_313863.upper_bound, OMA.P_mo_313863.lower_bound⟩
