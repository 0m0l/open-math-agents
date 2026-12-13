import OMAReductions.R_mo_81423_R1

/-!
证明 mo-81423.R1.H2（秘书问题扩展四项结论）：
1. 选最好或最差（奇数 n = 2m + 1）：任意适应策略成功概率不超过 (m + 1) / (2m + 1)。
2. 选最好或最差（偶数 n = 2m + 2）：任意适应策略成功概率不超过 (m + 1) / (2m + 1)。
3. 选中位数（n = 2m + 1）：最优成功概率随 m → ∞ 趋于 0。
4. 两次选择同时选出最好和最差：最优成功概率随 n → ∞ 趋于 e⁻²。

核心技术路线：
- 建立到达顺序 Arrival n = Equiv.Perm (Fin n) 与相对排名序列
  Hist n := ∀ i : Fin n, Fin (i.val + 1) 的显式双射 toHistEquiv。
- 在 Hist n 上，适应策略 s 的第 k 步决策仅依赖于前缀 (q 0, ..., q k)，
  且绝对极值条件完全分解为各坐标独立条件，从而用简洁的倒向归纳证明结论 1、2 与结论 4 的上界，
  并用双阈值策略两极值乘积计数给出结论 4 的匹配下界。
- 对结论 3，借助前缀子集与后缀双射精确计算条件中位数概率
  C(m, p) * C(m, k - p) / C(2m + 1, k + 1)，结合初等中心二项系数界给出 O(m⁻¹/⁴) 上界。
-/

namespace OMA.Proof_mo_81423_R1_H2

open OMA.S_mo_81423 Filter Topology Finset
open scoped BigOperators

/-! ### 1. 相对排名编码与 Hist 双射 -/

/-- 相对排名历史空间：第 i 位到达者在前 i+1 位中比它更好的个数属于 Fin (i+1)。 -/
abbrev Hist (n : ℕ) : Type := ∀ i : Fin n, Fin (i.val + 1)

/-- 第 i 位到达者的相对排名：前面比其更优（数值更小）的个数。 -/
private def relRank {n : ℕ} (σ : Arrival n) (i : Fin n) : ℕ :=
  (Finset.univ.filter fun j : Fin n => j < i ∧ σ j < σ i).card

private lemma relRank_lt {n : ℕ} (σ : Arrival n) (i : Fin n) : relRank σ i < i.val + 1 := by
  unfold relRank
  have hsub : (Finset.univ.filter fun j : Fin n => j < i ∧ σ j < σ i) ⊆
      Finset.univ.filter (fun j : Fin n => j < i) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hj.1
  have hcard : (Finset.univ.filter fun j : Fin n => j < i).card = i.val := by
    have hbij : (Finset.univ.filter fun j : Fin n => j < i).card = (Finset.range i.val).card := by
      refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact Finset.mem_range.mpr hj
      · intro a _ b _ hab
        exact Fin.ext hab
      · intro m hm
        have hm' : m < i.val := Finset.mem_range.mp hm
        exact ⟨⟨m, lt_trans hm' i.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'⟩, rfl⟩
    simpa using hbij
  have hle := Finset.card_le_card hsub
  rw [hcard] at hle
  omega

/-- 将到达顺序映射为相对排名序列。 -/
private def toHist {n : ℕ} (σ : Arrival n) : Hist n :=
  fun i => ⟨relRank σ i, relRank_lt σ i⟩

private lemma sameUpTo_iff_toHist {n : ℕ} (σ τ : Arrival n) (k : Fin n) :
    SameUpTo σ τ k ↔ ∀ i : Fin n, i ≤ k → toHist σ i = toHist τ i := by
  constructor
  · intro h i hik
    apply Fin.ext
    change relRank σ i = relRank τ i
    unfold relRank
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hji, hlt⟩
      exact ⟨hji, (h j i (le_trans (le_of_lt hji) hik) hik).mp hlt⟩
    · rintro ⟨hji, hlt⟩
      exact ⟨hji, (h j i (le_trans (le_of_lt hji) hik) hik).mpr hlt⟩
  · intro h
    suffices hmain : ∀ m : ℕ, (hm : m < n) →
        (∀ i : Fin n, i.val ≤ m → toHist σ i = toHist τ i) →
        SameUpTo σ τ ⟨m, hm⟩ by
      exact hmain k.val k.isLt (fun i hi => h i hi)
    intro m
    induction m with
    | zero =>
      intro hm _ i j hi hj
      have hi0 : i = ⟨0, hm⟩ := Fin.ext (by change i.val = 0; have : i.val ≤ 0 := hi; omega)
      have hj0 : j = ⟨0, hm⟩ := Fin.ext (by change j.val = 0; have : j.val ≤ 0 := hj; omega)
      subst hi0; subst hj0; simp
    | succ m ih =>
      intro hm hEq
      have hm' : m < n := Nat.lt_of_succ_lt hm
      have hprev : SameUpTo σ τ ⟨m, hm'⟩ :=
        ih hm' (fun i hi => hEq i (Nat.le_succ_of_le hi))
      let km : Fin n := ⟨m + 1, hm⟩
      -- 证明对所有 j < km，σ j < σ km ↔ τ j < τ km
      have hstep : ∀ j : Fin n, j < km → (σ j < σ km ↔ τ j < τ km) := by
        let S : Finset (Fin n) := Finset.univ.filter fun u : Fin n => u < km
        let A : Finset (Fin n) := Finset.univ.filter fun u : Fin n => u < km ∧ σ u < σ km
        let B : Finset (Fin n) := Finset.univ.filter fun u : Fin n => u < km ∧ τ u < τ km
        have hAB_card : A.card = B.card := by
          have := congrArg Fin.val (hEq km le_rfl)
          simpa [toHist, relRank, A, B] using this
        have hord : ∀ u ∈ S, ∀ v ∈ S, (σ u < σ v ↔ τ u < τ v) := by
          intro u hu v hv
          have hu' : u ≤ ⟨m, hm'⟩ := by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hu
            exact Nat.le_of_lt_succ hu
          have hv' : v ≤ ⟨m, hm'⟩ := by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hv
            exact Nat.le_of_lt_succ hv
          exact hprev u v hu' hv'
        -- A 与 B 在全序 S 上均为下闭集且基数相等，故 A = B
        have hA_down : ∀ u ∈ S, ∀ v ∈ A, σ u < σ v → u ∈ A := by
          intro u hu v hv huv
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hu
          exact ⟨hu, lt_trans huv hv.2⟩
        have hB_down : ∀ u ∈ S, ∀ v ∈ B, σ u < σ v → u ∈ B := by
          intro u hu v hv huv
          simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hu
          have huS : u ∈ S := by simp [S, hu]
          have hvS : v ∈ S := by simp [S, hv.1]
          exact ⟨hu, lt_trans ((hord u huS v hvS).mp huv) hv.2⟩
        have hAB_eq : A = B := by
          by_contra hne
          have hsub_or : A ⊆ B ∨ B ⊆ A := by
            by_contra hnot
            rw [not_or, Finset.not_subset, Finset.not_subset] at hnot
            obtain ⟨⟨a, haA, haB⟩, ⟨b, hbB, hbA⟩⟩ := hnot
            have haS : a ∈ S := by simp only [A, S, Finset.mem_filter, Finset.mem_univ, true_and] at haA ⊢; exact haA.1
            have hbS : b ∈ S := by simp only [B, S, Finset.mem_filter, Finset.mem_univ, true_and] at hbB ⊢; exact hbB.1
            have hab : a ≠ b := fun h => haB (h ▸ hbB)
            rcases lt_or_gt_of_ne (σ.injective.ne hab) with hlt | hgt
            · exact haB (hB_down a haS b hbB hlt)
            · exact hbA (hA_down b hbS a haA hgt)
          rcases hsub_or with hAB | hBA
          · exact hne (Finset.eq_of_subset_of_card_le hAB (le_of_eq hAB_card.symm))
          · exact hne (Finset.eq_of_subset_of_card_le hBA (le_of_eq hAB_card)).symm
        intro j hj
        have hmem : j ∈ A ↔ j ∈ B := by rw [hAB_eq]
        simpa [A, B, hj] using hmem
      intro i j hi hj
      rcases eq_or_lt_of_le hi with rfl | hi'
      · rcases eq_or_lt_of_le hj with rfl | hj'
        · simp
        · constructor
          · intro hlt
            by_contra hnot
            have hle : τ j ≤ τ km := le_of_not_gt hnot
            have hlt' : τ j < τ km := lt_of_le_of_ne hle (τ.injective.ne (ne_of_lt hj'))
            have hlt'' := (hstep j hj').mpr hlt'
            exact lt_asymm hlt hlt''
          · intro hlt
            by_contra hnot
            have hle : σ j ≤ σ km := le_of_not_gt hnot
            have hlt' : σ j < σ km := lt_of_le_of_ne hle (σ.injective.ne (ne_of_lt hj'))
            have hlt'' := (hstep j hj').mp hlt'
            exact lt_asymm hlt hlt''
      · rcases eq_or_lt_of_le hj with rfl | hj'
        · exact hstep i hi'
        · exact hprev i j (Nat.le_of_lt_succ hi') (Nat.le_of_lt_succ hj')

private lemma order_iso_perm_eq {n : ℕ} (σ τ : Arrival n)
    (h : ∀ i j : Fin n, σ i < σ j ↔ τ i < τ j) : σ = τ := by
  ext i
  have hcnt : ∀ x : Fin n, (Finset.univ.filter fun y : Fin n => y < x).card = x.val := by
    intro x
    have hbij : (Finset.univ.filter fun y : Fin n => y < x).card = (Finset.range x.val).card := by
      refine Finset.card_bij (fun y _ => y.val) ?_ ?_ ?_
      · intro y hy; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy; exact Finset.mem_range.mpr hy
      · intro a _ b _ hab; exact Fin.ext hab
      · intro m hm; have hm' := Finset.mem_range.mp hm; exact ⟨⟨m, lt_trans hm' x.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'⟩, rfl⟩
    simpa using hbij
  have h1 : (Finset.univ.filter fun j : Fin n => σ j < σ i).card = (σ i).val := by
    rw [← hcnt (σ i)]
    refine Finset.card_bij (fun j _ => σ j) ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj
    · intro a _ b _ hab; exact σ.injective hab
    · intro y hy; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      exact ⟨σ.symm y, by simp [hy], by simp⟩
  have h2 : (Finset.univ.filter fun j : Fin n => τ j < τ i).card = (τ i).val := by
    rw [← hcnt (τ i)]
    refine Finset.card_bij (fun j _ => τ j) ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj
    · intro a _ b _ hab; exact τ.injective hab
    · intro y hy; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      exact ⟨τ.symm y, by simp [hy], by simp⟩
  have hset : (Finset.univ.filter fun j : Fin n => σ j < σ i) =
      Finset.univ.filter fun j : Fin n => τ j < τ i := by
    ext j; simp [h j i]
  rw [← h1, ← h2, hset]

private lemma toHist_injective (n : ℕ) : Function.Injective (@toHist n) := by
  intro σ τ h
  cases n with
  | zero => exact Subsingleton.elim σ τ
  | succ m =>
    have hsame : SameUpTo σ τ (Fin.last m) :=
      (sameUpTo_iff_toHist σ τ (Fin.last m)).mpr (fun i _ => congrFun h i)
    exact order_iso_perm_eq σ τ (fun i j => hsame i j (Fin.le_last i) (Fin.le_last j))

private lemma card_hist (n : ℕ) : Fintype.card (Hist n) = n.factorial := by
  simp only [Hist, Fintype.card_pi, Fintype.card_fin]
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, Nat.factorial_succ, mul_comm]

private lemma toHist_bijective (n : ℕ) : Function.Bijective (@toHist n) :=
  (Fintype.bijective_iff_injective_and_card (@toHist n)).mpr
    ⟨toHist_injective n, by rw [Fintype.card_perm, Fintype.card_fin, card_hist]⟩

/-- 到达顺序与相对排名历史空间的双射。 -/
private noncomputable def toHistEquiv (n : ℕ) : Arrival n ≃ Hist n :=
  Equiv.ofBijective (@toHist n) (toHist_bijective n)

/-- 在相对排名空间中，某位置为全局最小（绝对排名 0）的等价刻画。 -/
private lemma perm_eq_zero_iff_toHist {n : ℕ} (σ : Arrival n) (k : Fin n) :
    (σ k).val = 0 ↔
      (toHist σ k).val = 0 ∧ ∀ j : Fin n, k < j → (toHist σ j).val ≠ 0 := by
  have hzero_iff : ∀ u : Fin n, (σ u).val = 0 ↔ ∀ j : Fin n, j ≠ u → σ u < σ j := by
    intro u
    constructor
    · intro hu j hju
      have hne : σ j ≠ σ u := σ.injective.ne hju
      change (σ u).val < (σ j).val
      have : (σ j).val ≠ 0 := fun h0 => hne (Fin.ext (by omega))
      omega
    · intro hall
      by_contra hne0
      have hn_pos : 0 < n := Nat.pos_of_ne_zero (by have := k.isLt; omega)
      have hu0_val : (σ (σ.symm ⟨0, hn_pos⟩)).val = 0 := by simp
      have hne : σ.symm ⟨0, hn_pos⟩ ≠ u := by
        intro heq; rw [heq] at hu0_val; exact hne0 hu0_val
      have hlt := hall (σ.symm ⟨0, hn_pos⟩) hne
      change (σ u).val < _ at hlt
      omega
  have hrel0 : ∀ u : Fin n, (toHist σ u).val = 0 ↔ ∀ j : Fin n, j < u → σ u < σ j := by
    intro u
    change (Finset.univ.filter fun j : Fin n => j < u ∧ σ j < σ u).card = 0 ↔ _
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    constructor
    · intro h j hju
      have hnot := h (Finset.mem_univ j)
      have hle : σ u ≤ σ j := le_of_not_gt fun hlt => hnot ⟨hju, hlt⟩
      exact lt_of_le_of_ne hle (σ.injective.ne (ne_of_lt hju).symm)
    · intro h j _ ⟨hju, hlt⟩
      exact lt_asymm (h j hju) hlt
  rw [hzero_iff k]
  constructor
  · intro hall
    refine ⟨(hrel0 k).mpr (fun j hjk => hall j (ne_of_lt hjk)), ?_⟩
    intro j hkj h0
    have hlt := (hrel0 j).mp h0 k hkj
    exact lt_asymm hlt (hall j (ne_of_gt hkj))
  · rintro ⟨hk0, hgt⟩ j hjk
    rcases lt_or_gt_of_ne hjk with hlt | hgt'
    · exact (hrel0 k).mp hk0 j hlt
    · -- 对 j > k 用强归纳说明 σ k < σ j
      suffices hrec : ∀ m : ℕ, (hm : m < n) → k.val < m → σ k < σ ⟨m, hm⟩ from hrec j.val j.isLt hgt'
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ihm =>
        intro hm hkm
        have hne0 := hgt ⟨m, hm⟩ hkm
        have hpos : 0 < (Finset.univ.filter fun u : Fin n => u < ⟨m, hm⟩ ∧ σ u < σ ⟨m, hm⟩).card :=
          Nat.pos_of_ne_zero hne0
        obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        rcases lt_trichotomy u k with huk | rfl | hku
        · exact lt_trans ((hrel0 k).mp hk0 u huk) hu.2
        · exact hu.2
        · exact lt_trans (ihm u.val hu.1 u.isLt hku) hu.2

/-- 在相对排名空间中，某位置为全局最大（绝对排名 n-1）的等价刻画。 -/
private lemma perm_eq_last_iff_toHist {n : ℕ} (σ : Arrival n) (k : Fin n) :
    (σ k).val + 1 = n ↔
      (toHist σ k).val = k.val ∧ ∀ j : Fin n, k < j → (toHist σ j).val ≠ j.val := by
  -- 利用值反转 σ' i = ⟨n - 1 - (σ i).val, _⟩ 归约到 perm_eq_zero_iff_toHist
  let rev : Fin n ≃ Fin n := Fin.revPerm
  let σ' : Arrival n := σ.trans rev
  have hrev_val : ∀ x : Fin n, (rev x).val = n - 1 - x.val := fun x => by
    change x.rev.val = n - 1 - x.val
    rw [Fin.val_rev]; omega
  have hrev_lt : ∀ x y : Fin n, rev x < rev y ↔ y < x := by
    intro x y
    change (rev x).val < (rev y).val ↔ y.val < x.val
    rw [hrev_val, hrev_val]
    have hx := x.isLt; have hy := y.isLt
    omega
  have hhist_rev : ∀ u : Fin n, (toHist σ' u).val = u.val - (toHist σ u).val := by
    intro u
    change (Finset.univ.filter fun j : Fin n => j < u ∧ σ' j < σ' u).card =
      u.val - (Finset.univ.filter fun j : Fin n => j < u ∧ σ j < σ u).card
    have hS : (Finset.univ.filter fun j : Fin n => j < u).card = u.val := by
      have hbij : (Finset.univ.filter fun j : Fin n => j < u).card = (Finset.range u.val).card := by
        refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; exact Finset.mem_range.mpr hj
        · intro a _ b _ hab; exact Fin.ext hab
        · intro m hm; have hm' := Finset.mem_range.mp hm; exact ⟨⟨m, lt_trans hm' u.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'⟩, rfl⟩
      simpa using hbij
    have hdisj : Disjoint (Finset.univ.filter fun j : Fin n => j < u ∧ σ' j < σ' u)
        (Finset.univ.filter fun j : Fin n => j < u ∧ σ j < σ u) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
      have h1 : σ u < σ j := (hrev_lt (σ j) (σ u)).mp hj1.2
      exact lt_asymm h1 hj2.2
    have hunion : (Finset.univ.filter fun j : Fin n => j < u ∧ σ' j < σ' u) ∪
        (Finset.univ.filter fun j : Fin n => j < u ∧ σ j < σ u) =
        Finset.univ.filter fun j : Fin n => j < u := by
      ext j
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨hju, _⟩ | ⟨hju, _⟩) <;> exact hju
      · intro hju
        rcases lt_or_gt_of_ne (σ.injective.ne (ne_of_lt hju)) with hlt | hgt
        · exact Or.inr ⟨hju, hlt⟩
        · exact Or.inl ⟨hju, (hrev_lt (σ j) (σ u)).mpr hgt⟩
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hunion, hS] at hsum
    omega
  have hmain := perm_eq_zero_iff_toHist σ' k
  have hlhs : (σ' k).val = 0 ↔ (σ k).val + 1 = n := by
    change (rev (σ k)).val = 0 ↔ _
    rw [hrev_val]
    have hk := (σ k).isLt
    omega
  rw [hlhs] at hmain
  rw [hmain]
  constructor
  · rintro ⟨hk0, hgt⟩
    rw [hhist_rev k] at hk0
    have hle := Nat.le_of_lt_succ (toHist σ k).isLt
    refine ⟨by omega, fun j hkj heq => ?_⟩
    have := hgt j hkj
    rw [hhist_rev j, heq, Nat.sub_self] at this
    exact this rfl
  · rintro ⟨hkk, hgt⟩
    refine ⟨by rw [hhist_rev k, hkk, Nat.sub_self], fun j hkj h0 => ?_⟩
    rw [hhist_rev j] at h0
    have hle := Nat.le_of_lt_succ (toHist σ j).isLt
    exact hgt j hkj (by omega)

/-! ### 2. 适应策略在 Hist 上的表示与前缀空间 -/

/-- 将适应策略转移到 Hist n 上。 -/
private noncomputable def ruleOnHist {n : ℕ} (s : Rule n) (h : Hist n) (k : Fin n) : Bool :=
  s ((toHistEquiv n).symm h) k

private lemma ruleOnHist_eq_of_prefix {n : ℕ} {s : Rule n} (hs : Adapted s)
    {h₁ h₂ : Hist n} {k : Fin n} (hpre : ∀ i : Fin n, i ≤ k → h₁ i = h₂ i) :
    ruleOnHist s h₁ k = ruleOnHist s h₂ k := by
  unfold ruleOnHist
  apply hs
  rw [sameUpTo_iff_toHist]
  intro i hik
  change toHistEquiv n ((toHistEquiv n).symm h₁) i = toHistEquiv n ((toHistEquiv n).symm h₂) i
  simp [hpre i hik]

/-- 长度为 k 的前缀历史类型。 -/
abbrev Pref (k : ℕ) : Type := ∀ i : Fin k, Fin (i.val + 1)

/-- 从完整历史截取前 k 步前缀。 -/
private def takePref {n : ℕ} (k : ℕ) (hk : k ≤ n) (h : Hist n) : Pref k :=
  fun i => h ⟨i.val, lt_of_lt_of_le i.isLt hk⟩

/-- 向长度为 k 的前缀追加第 k 步相对排名 q : Fin (k + 1)。 -/
private def snocPref {k : ℕ} (p : Pref k) (q : Fin (k + 1)) : Pref (k + 1) :=
  fun i => if hi : i.val < k then p ⟨i.val, hi⟩ else Fin.cast (by omega) q

private lemma snocPref_castSucc {k : ℕ} (p : Pref k) (q : Fin (k + 1)) (i : Fin k) :
    snocPref p q i.castSucc = p i := by
  simp [snocPref, i.isLt]

private lemma snocPref_last {k : ℕ} (p : Pref k) (q : Fin (k + 1)) :
    snocPref p q (Fin.last k) = q := by
  apply Fin.ext
  simp [snocPref]

private lemma takePref_succ_eq_snoc {n k : ℕ} (hk : k < n) (h : Hist n) :
    takePref (k + 1) hk h = snocPref (takePref k (le_of_lt hk) h) (h ⟨k, hk⟩) := by
  funext i
  unfold takePref snocPref
  by_cases hi : i.val < k
  · simp [hi]
  · have hik : i.val = k := by have := i.isLt; omega
    have hi_eq : i = Fin.last k := Fin.ext hik
    subst hi_eq
    simp

/-- 纤维：所有前缀等于 p 的完整历史构成的有限集。 -/
private def fiber {n k : ℕ} (hk : k ≤ n) (p : Pref k) : Finset (Hist n) :=
  Finset.univ.filter fun h : Hist n => takePref k hk h = p

private lemma fiber_zero (n : ℕ) (p : Pref 0) :
    fiber (Nat.zero_le n) p = Finset.univ := by
  ext h
  simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  funext i; exact Fin.elim0 i

private lemma fiber_partition {n k : ℕ} (hk : k < n) (p : Pref k) :
    fiber (le_of_lt hk) p =
      Finset.biUnion Finset.univ (fun q : Fin (k + 1) => fiber hk (snocPref p q)) := by
  ext h
  simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
  constructor
  · intro hp
    refine ⟨h ⟨k, hk⟩, ?_⟩
    rw [takePref_succ_eq_snoc hk h, hp]
  · rintro ⟨q, hq⟩
    funext i
    have := congrFun hq i.castSucc
    simpa [takePref, snocPref_castSucc] using this

private lemma fiber_disjoint {n k : ℕ} (hk : k < n) (p : Pref k) :
    Set.PairwiseDisjoint (Set.univ : Set (Fin (k + 1)))
      (fun q : Fin (k + 1) => fiber hk (snocPref p q)) := by
  intro q₁ _ q₂ _ hne
  dsimp [Function.onFun]
  rw [Finset.disjoint_left]
  intro h h1 h2
  simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  have heq : snocPref p q₁ = snocPref p q₂ := h1.symm.trans h2
  have := congrFun heq (Fin.last k)
  simp only [snocPref_last] at this
  exact hne this

private lemma card_fiber {n k : ℕ} (hk : k ≤ n) (p : Pref k) :
    (fiber hk p).card * k.factorial = n.factorial := by
  induction k with
  | zero =>
    rw [fiber_zero, Finset.card_univ, card_hist, Nat.factorial_zero, mul_one]
  | succ k ih =>
    have hkl : k < n := hk
    have hpart := fiber_partition hkl (fun i : Fin k => p i.castSucc)
    have hdisj := fiber_disjoint hkl (fun i : Fin k => p i.castSucc)
    -- 所有 q 的纤维等势，因为可以自由替换第 k 坐标
    have hsame_card : ∀ q₁ q₂ : Fin (k + 1),
        (fiber hk (snocPref (fun i : Fin k => p i.castSucc) q₁)).card =
        (fiber hk (snocPref (fun i : Fin k => p i.castSucc) q₂)).card := by
      intro q₁ q₂
      refine Finset.card_bij
        (fun h _ => fun j : Fin n => if hj : j.val = k then Fin.cast (by omega) q₂ else h j)
        ?_ ?_ ?_
      · intro h hh
        simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
        funext i
        unfold takePref snocPref
        by_cases hi : i.val < k
        · have hne : i.val ≠ k := ne_of_lt hi
          have := congrFun hh i
          simp only [takePref, snocPref, hi, ↓reduceDIte] at this
          simpa [hne, hi] using this
        · have hik : i.val = k := by have := i.isLt; omega
          simp only [hik, ↓reduceDIte]
          apply Fin.ext; simp
      · intro h₁ h1 h₂ h2 heq
        simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        funext j
        by_cases hj : j.val = k
        · have hj1 := congrFun h1 (Fin.last k)
          have hj2 := congrFun h2 (Fin.last k)
          simp only [takePref, snocPref_last] at hj1 hj2
          have hj_eq : j = ⟨k, hk⟩ := Fin.ext hj
          subst hj_eq
          exact hj1.trans hj2.symm
        · have := congrFun heq j
          simpa [hj] using this
      · intro h hh
        simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hh
        refine ⟨fun j : Fin n => if hj : j.val = k then Fin.cast (by omega) q₁ else h j, ?_, ?_⟩
        · simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and]
          funext i
          unfold takePref snocPref
          by_cases hi : i.val < k
          · have hne : i.val ≠ k := ne_of_lt hi
            have := congrFun hh i
            simp only [takePref, snocPref, hi, ↓reduceDIte] at this
            simpa [hne, hi] using this
          · have hik : i.val = k := by have := i.isLt; omega
            simp only [hik, ↓reduceDIte]
            apply Fin.ext; simp
        · funext j
          by_cases hj : j.val = k
          · have hj2 := congrFun hh (Fin.last k)
            simp only [takePref, snocPref_last] at hj2
            have hj_eq : j = ⟨k, hk⟩ := Fin.ext hj
            subst hj_eq
            rw [← hj2]; apply Fin.ext; simp
          · simp [hj]
    have hp_eq : p = snocPref (fun i : Fin k => p i.castSucc) (p (Fin.last k)) := by
      funext i
      unfold snocPref
      by_cases hi : i.val < k
      · simp [hi]
      · have hik : i = Fin.last k := Fin.ext (by have := i.isLt; simp; omega)
        subst hik; simp
    have hsum : (fiber (le_of_lt hkl) (fun i : Fin k => p i.castSucc)).card =
        (k + 1) * (fiber hk p).card := by
      rw [hpart, Finset.card_biUnion (fun a _ b _ hab => hdisj (Set.mem_univ a) (Set.mem_univ b) hab)]
      have hcongr : ∀ q ∈ (Finset.univ : Finset (Fin (k + 1))),
          (fiber hk (snocPref (fun i : Fin k => p i.castSucc) q)).card = (fiber hk p).card := by
        intro q _
        conv_rhs => rw [hp_eq]
        exact hsame_card q (p (Fin.last k))
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hih := ih (le_of_lt hkl) (fun i : Fin k => p i.castSucc)
    rw [hsum] at hih
    rw [Nat.factorial_succ]
    linarith

/-- 在固定前缀 p 上，计算后缀满足 ∀ j ≥ k, P j (h j) 的历史个数。 -/
private lemma card_fiber_suffix_filter {n k : ℕ} (hk : k ≤ n) (p : Pref k)
    (P : ∀ j : Fin n, Fin (j.val + 1) → Prop) [∀ j, DecidablePred (P j)] :
    ((fiber hk p).filter fun h => ∀ j : Fin n, k ≤ j.val → P j (h j)).card =
      ∏ j ∈ Finset.univ.filter (fun j : Fin n => k ≤ j.val),
        (Finset.univ.filter (P j)).card := by
  -- 构造与依赖乘积 ∀ j : {j : Fin n // k ≤ j.val}, {q : Fin (j.1.val + 1) // P j.1 q} 的双射
  let S := Finset.univ.filter (fun j : Fin n => k ≤ j.val)
  have hcard_prod : (∏ j ∈ S, (Finset.univ.filter (P j)).card) =
      Fintype.card (∀ j : {j : Fin n // k ≤ j.val}, {q : Fin (j.1.val + 1) // P j.1 q}) := by
    rw [Fintype.card_pi]
    have h1 : (∏ j : {j : Fin n // k ≤ j.val}, Fintype.card {q : Fin (j.1.val + 1) // P j.1 q}) =
        ∏ j : {j : Fin n // k ≤ j.val}, (Finset.univ.filter (P j.1)).card := by
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [Fintype.card_subtype]
    rw [h1]
    refine Finset.prod_bij (fun j hj => ⟨j, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a _ b _ hab; exact congrArg Subtype.val hab
    · intro j _; exact ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩
    · intro _ _; rfl
  rw [hcard_prod]
  symm
  rw [← Finset.card_univ]
  refine Finset.card_bij
    (fun (f : ∀ j : {j : Fin n // k ≤ j.val}, {q : Fin (j.1.val + 1) // P j.1 q}) _ =>
      fun j : Fin n => if hj : j.val < k then p ⟨j.val, hj⟩ else (f ⟨j, Nat.le_of_not_lt hj⟩).1)
    ?_ ?_ ?_
  · intro f _
    simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · funext i
      simp [takePref, i.isLt]
    · intro j hkj
      have hnot : ¬ j.val < k := Nat.not_lt.mpr hkj
      simp only [hnot, ↓reduceDIte]
      exact (f ⟨j, hkj⟩).2
  · intro f₁ _ f₂ _ heq
    funext ⟨j, hkj⟩
    have hnot : ¬ j.val < k := Nat.not_lt.mpr hkj
    have := congrFun heq j
    simp only [hnot, ↓reduceDIte] at this
    exact Subtype.ext this
  · intro h hh
    simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hh
    refine ⟨fun j => ⟨h j.1, hh.2 j.1 j.2⟩, Finset.mem_univ _, ?_⟩
    funext j
    by_cases hj : j.val < k
    · simp only [hj, ↓reduceDIte]
      have := congrFun hh.1 ⟨j.val, hj⟩
      simpa [takePref] using this.symm
    · simp [hj]

/-- 单极值后缀计数：q_j ≠ 0（对所有 j ≥ k）的比例为 k / n。 -/
private lemma card_suffix_ne_zero {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (p : Pref k) :
    (((fiber hkn p).filter fun h => ∀ j : Fin n, k ≤ j.val → (h j).val ≠ 0).card : ℚ) /
      (fiber hkn p).card = (k : ℚ) / n := by
  have hcnt := card_fiber_suffix_filter hkn p (fun j q => q.val ≠ 0)
  have hterm : ∀ j : Fin n, k ≤ j.val →
      (Finset.univ.filter (fun q : Fin (j.val + 1) => q.val ≠ 0)).card = j.val := by
    intro j _
    have h1 : (Finset.univ.filter (fun q : Fin (j.val + 1) => q.val ≠ 0)) =
        Finset.univ.erase ⟨0, Nat.succ_pos _⟩ := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true, ne_eq,
        Fin.ext_iff]
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  have hprod : (∏ j ∈ Finset.univ.filter (fun j : Fin n => k ≤ j.val),
      (Finset.univ.filter (fun q : Fin (j.val + 1) => q.val ≠ 0)).card) * n =
      (fiber hkn p).card * k := by
    have hprod_eq : (∏ j ∈ Finset.univ.filter (fun j : Fin n => k ≤ j.val),
        (Finset.univ.filter (fun q : Fin (j.val + 1) => q.val ≠ 0)).card) =
        ∏ m ∈ Finset.Ico k n, m := by
      refine Finset.prod_bij (fun j _ => j.val) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact Finset.mem_Ico.mpr ⟨hj, j.isLt⟩
      · intro a _ b _ hab; exact Fin.ext hab
      · intro m hm; obtain ⟨hkm, hmn⟩ := Finset.mem_Ico.mp hm
        exact ⟨⟨m, hmn⟩, by simp [hkm], rfl⟩
      · intro j hj; exact hterm j (Finset.mem_filter.mp hj).2
    rw [hprod_eq]
    have hfib := card_fiber hkn p
    have htel : (∏ m ∈ Finset.Ico k n, m) * n * (k - 1).factorial = n.factorial := by
      clear hcnt hterm hprod_eq hfib
      induction n, hkn using Nat.le_induction with
      | base =>
        simp only [Finset.Ico_self, Finset.prod_empty, one_mul]
        cases k with
        | zero => omega
        | succ k' => simp [Nat.factorial_succ]
      | succ m hkm ih =>
        rw [Finset.prod_Ico_succ_top hkm, Nat.factorial_succ]
        have : (∏ x ∈ Finset.Ico k m, x) * m * (m + 1) * (k - 1).factorial =
            (m + 1) * ((∏ x ∈ Finset.Ico k m, x) * m * (k - 1).factorial) := by ring
        rw [this, ih]
    have hfac : k * (k - 1).factorial = k.factorial := by
      cases k with
      | zero => omega
      | succ k' => simp [Nat.factorial_succ]
    have hmul : ((∏ m ∈ Finset.Ico k n, m) * n) * (k - 1).factorial =
        ((fiber hkn p).card * k) * (k - 1).factorial := by
      rw [htel, mul_assoc, hfac, hfib]
    exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos _) hmul
  rw [hcnt]
  have hn_pos : (0 : ℚ) < n := by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < k) hkn)
  have hfib_pos : (0 : ℚ) < (fiber hkn p).card := by
    have h := card_fiber hkn p
    have hne : (fiber hkn p).card ≠ 0 := fun h0 => by
      rw [h0, zero_mul] at h; exact (Nat.factorial_pos n).ne h
    exact_mod_cast Nat.pos_of_ne_zero hne
  rw [div_eq_div_iff (ne_of_gt hfib_pos) (ne_of_gt hn_pos), mul_comm (k : ℚ)]
  exact_mod_cast hprod

/-- 单极值后缀计数：q_j ≠ j（对所有 j ≥ k）的比例为 k / n。 -/
private lemma card_suffix_ne_last {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (p : Pref k) :
    (((fiber hkn p).filter fun h => ∀ j : Fin n, k ≤ j.val → (h j).val ≠ j.val).card : ℚ) /
      (fiber hkn p).card = (k : ℚ) / n := by
  have hcnt1 := card_fiber_suffix_filter hkn p (fun j q => q.val ≠ j.val)
  have hcnt2 := card_fiber_suffix_filter hkn p (fun j q => q.val ≠ 0)
  have heq : (∏ j ∈ Finset.univ.filter (fun j : Fin n => k ≤ j.val),
      (Finset.univ.filter (fun q : Fin (j.val + 1) => q.val ≠ j.val)).card) =
      ∏ j ∈ Finset.univ.filter (fun j : Fin n => k ≤ j.val),
      (Finset.univ.filter (fun q : Fin (j.val + 1) => q.val ≠ 0)).card := by
    refine Finset.prod_congr rfl fun j _ => ?_
    have h1 : (Finset.univ.filter (fun q : Fin (j.val + 1) => q.val ≠ j.val)) =
        Finset.univ.erase ⟨j.val, Nat.lt_succ_self _⟩ := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true, ne_eq,
        Fin.ext_iff]
    have h2 : (Finset.univ.filter (fun q : Fin (j.val + 1) => q.val ≠ 0)) =
        Finset.univ.erase ⟨0, Nat.succ_pos _⟩ := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true, ne_eq,
        Fin.ext_iff]
    rw [h1, h2, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_erase_of_mem (Finset.mem_univ _)]
  rw [hcnt1, heq, ← hcnt2]
  exact card_suffix_ne_zero hk1 hkn p

/-- 双极值后缀计数：q_j ≠ 0 且 q_j ≠ j（对所有 j ≥ k）的比例为 k(k-1) / (n(n-1))。 -/
private lemma card_suffix_both_ne {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) (p : Pref k) :
    (((fiber hkn p).filter fun h =>
        ∀ j : Fin n, k ≤ j.val → (h j).val ≠ 0 ∧ (h j).val ≠ j.val).card : ℚ) /
      (fiber hkn p).card = ((k : ℚ) * (k - 1)) / ((n : ℚ) * (n - 1)) := by
  have hcnt := card_fiber_suffix_filter hkn p (fun j q => q.val ≠ 0 ∧ q.val ≠ j.val)
  have hterm : ∀ j : Fin n, k ≤ j.val →
      (Finset.univ.filter (fun q : Fin (j.val + 1) => q.val ≠ 0 ∧ q.val ≠ j.val)).card = j.val - 1 := by
    intro j hkj
    have hj_pos : 0 < j.val := by omega
    have hne : (⟨0, Nat.succ_pos _⟩ : Fin (j.val + 1)) ≠ ⟨j.val, Nat.lt_succ_self _⟩ := by
      intro heq; have := congrArg Fin.val heq; dsimp at this; omega
    have h1 : (Finset.univ.filter (fun q : Fin (j.val + 1) => q.val ≠ 0 ∧ q.val ≠ j.val)) =
        (Finset.univ.erase ⟨0, Nat.succ_pos _⟩).erase ⟨j.val, Nat.lt_succ_self _⟩ := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
        Fin.ext_iff, and_comm]
    rw [h1, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  have hprod : (∏ j ∈ Finset.univ.filter (fun j : Fin n => k ≤ j.val),
      (Finset.univ.filter (fun q : Fin (j.val + 1) => q.val ≠ 0 ∧ q.val ≠ j.val)).card) * (n * (n - 1)) =
      (fiber hkn p).card * (k * (k - 1)) := by
    have hprod_eq : (∏ j ∈ Finset.univ.filter (fun j : Fin n => k ≤ j.val),
        (Finset.univ.filter (fun q : Fin (j.val + 1) => q.val ≠ 0 ∧ q.val ≠ j.val)).card) =
        ∏ m ∈ Finset.Ico k n, (m - 1) := by
      refine Finset.prod_bij (fun j _ => j.val) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact Finset.mem_Ico.mpr ⟨hj, j.isLt⟩
      · intro a _ b _ hab; exact Fin.ext hab
      · intro m hm; obtain ⟨hkm, hmn⟩ := Finset.mem_Ico.mp hm
        exact ⟨⟨m, hmn⟩, by simp [hkm], rfl⟩
      · intro j hj; exact hterm j (Finset.mem_filter.mp hj).2
    rw [hprod_eq]
    have hfib := card_fiber hkn p
    have htel : (∏ m ∈ Finset.Ico k n, (m - 1)) * (n * (n - 1)) * (k - 2).factorial = n.factorial := by
      clear hcnt hterm hprod_eq hfib
      induction n, hkn using Nat.le_induction with
      | base =>
        simp only [Finset.Ico_self, Finset.prod_empty, one_mul]
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
        have h1 : k' + 2 - 1 = k' + 1 := by omega
        rw [h1]
        simp only [Nat.add_sub_cancel, Nat.factorial_succ]
        ring
      | succ m hkm ih =>
        rw [Finset.prod_Ico_succ_top hkm]
        have hm2 : 2 ≤ m := le_trans hk2 hkm
        have heq1 : (∏ x ∈ Finset.Ico k m, (x - 1)) * (m - 1) * ((m + 1) * (m + 1 - 1)) * (k - 2).factorial =
            (m + 1) * ((∏ x ∈ Finset.Ico k m, (x - 1)) * (m * (m - 1)) * (k - 2).factorial) := by
          have : m + 1 - 1 = m := by omega
          rw [this]; ring
        rw [heq1, ih, Nat.factorial_succ]
    have hfac : k * (k - 1) * (k - 2).factorial = k.factorial := by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
      have h1 : k' + 2 - 1 = k' + 1 := by omega
      rw [h1]
      simp only [Nat.add_sub_cancel, Nat.factorial_succ]
      ring
    have hmul : ((∏ m ∈ Finset.Ico k n, (m - 1)) * (n * (n - 1))) * (k - 2).factorial =
        ((fiber hkn p).card * (k * (k - 1))) * (k - 2).factorial := by
      rw [htel, mul_assoc, hfac, hfib]
    exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos _) hmul
  rw [hcnt]
  have hn2 : 2 ≤ n := le_trans hk2 hkn
  have hn_pos : (0 : ℚ) < (n : ℚ) * ((n : ℚ) - 1) := by
    have h1 : (2 : ℚ) ≤ n := by exact_mod_cast hn2
    nlinarith
  have hfib_pos : (0 : ℚ) < (fiber hkn p).card := by
    have h := card_fiber hkn p
    have hne : (fiber hkn p).card ≠ 0 := fun h0 => by
      rw [h0, zero_mul] at h; exact (Nat.factorial_pos n).ne h
    exact_mod_cast Nat.pos_of_ne_zero hne
  rw [div_eq_div_iff (ne_of_gt hfib_pos) (ne_of_gt hn_pos), mul_comm ((k : ℚ) * ((k : ℚ) - 1))]
  have hcast : ((n * (n - 1) : ℕ) : ℚ) = (n : ℚ) * ((n : ℚ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hcastk : ((k * (k - 1) : ℕ) : ℚ) = (k : ℚ) * ((k : ℚ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  rw [← hcast, ← hcastk]
  exact_mod_cast hprod

/-! ### 3. 结论 1 & 2：BestOrWorst 的最优上界（倒向归纳） -/

/-- `chosenRanks 1 s σ = {r}` 的等价展开：存在首个被接受位置 k，其绝对排名为 r。 -/
private lemma chosenRanks_one_eq_singleton_iff {n : ℕ} (s : Rule n) (σ : Arrival n) (r : Fin n) :
    chosenRanks 1 s σ = {r} ↔
      ∃ k : Fin n, s σ k = true ∧ (∀ j : Fin n, j < k → s σ j = false) ∧ σ k = r := by
  unfold chosenRanks
  constructor
  · intro h
    cases hfilt : (List.finRange n).filter (fun k => s σ k) with
    | nil =>
      rw [hfilt] at h; simp at h
    | cons k rest =>
      rw [hfilt] at h
      simp only [List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil, List.toFinset_cons,
        List.toFinset_nil, insert_empty_eq, Finset.singleton_inj] at h
      have hk_mem : k ∈ (List.finRange n).filter (fun k => s σ k) := by rw [hfilt]; simp
      have hsk : s σ k = true := by simpa using (List.mem_filter.mp hk_mem).2
      refine ⟨k, hsk, ?_, h⟩
      intro j hjk
      by_contra hnot
      have hsj : s σ j = true := by cases h' : s σ j <;> simp_all
      have hj_mem : j ∈ (List.finRange n).filter (fun k => s σ k) :=
        List.mem_filter.mpr ⟨List.mem_finRange j, hsj⟩
      -- 由于 finRange 严格递增，filter 结果亦严格递增，故 k ≤ j
      have hpw : ((List.finRange n).filter (fun k => s σ k)).Pairwise (· < ·) := by
        refine List.Pairwise.filter _ ?_
        rw [List.pairwise_iff_getElem]
        intro a b ha hb hab
        simp [Fin.lt_def, hab]
      rw [hfilt] at hpw hj_mem
      rcases List.mem_cons.mp hj_mem with rfl | hj_rest
      · exact lt_irrefl _ hjk
      · exact lt_asymm hjk ((List.pairwise_cons.mp hpw).1 j hj_rest)
  · rintro ⟨k, hsk, hprev, hσk⟩
    have hfilt_head : ∃ rest, (List.finRange n).filter (fun j => s σ j) = k :: rest := by
      have hne : (List.finRange n).filter (fun j => s σ j) ≠ [] := by
        intro hnil
        have hm : k ∈ (List.finRange n).filter (fun j => s σ j) :=
          List.mem_filter.mpr ⟨List.mem_finRange k, hsk⟩
        rw [hnil] at hm; simp at hm
      cases hfl : (List.finRange n).filter (fun j => s σ j) with
      | nil => exact False.elim (hne hfl)
      | cons k' rest =>
        have hk'_true : s σ k' = true := by
          have hm : k' ∈ (List.finRange n).filter (fun j => s σ j) := by rw [hfl]; simp
          simpa using (List.mem_filter.mp hm).2
        have hpw : ((List.finRange n).filter (fun j => s σ j)).Pairwise (· < ·) := by
          refine List.Pairwise.filter _ ?_
          rw [List.pairwise_iff_getElem]
          intro a b ha hb hab; simp [Fin.lt_def, hab]
        have hk_mem : k ∈ k' :: rest := by
          rw [← hfl]; exact List.mem_filter.mpr ⟨List.mem_finRange k, hsk⟩
        have hk'_le_k : k' ≤ k := by
          rcases List.mem_cons.mp hk_mem with rfl | hk_rest
          · exact le_rfl
          · rw [hfl] at hpw; exact le_of_lt ((List.pairwise_cons.mp hpw).1 k hk_rest)
        rcases eq_or_lt_of_le hk'_le_k with rfl | hlt
        · exact ⟨rest, rfl⟩
        · have := hprev k' hlt; rw [hk'_true] at this; cases this
    obtain ⟨rest, hfl⟩ := hfilt_head
    rw [hfl]
    simp [hσk]

/-- 显式二次型上界函数，同时覆盖 n = 2m + 1 与 n = 2m + 2。 -/
private def bwQ (n k : ℕ) : ℚ :=
  (2 * k * (n - k) : ℚ) / ((n : ℚ) * (n - 1))

private def bwBound (n k : ℕ) : ℚ :=
  if k ≤ n / 2 then bwQ n (n / 2) else bwQ n k

private lemma bwBound_recurrence {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k) (_hkn : k < n) :
    (2 / ((k : ℚ) + 1)) * max (((k : ℚ) + 1) / n) (bwBound n (k + 1)) +
      (((k : ℚ) - 1) / ((k : ℚ) + 1)) * bwBound n (k + 1) ≤ bwBound n k := by
  have hkpos : (0 : ℚ) < (k : ℚ) + 1 := by positivity
  have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℚ) < (n : ℚ) - 1 := by
    have : (2 : ℚ) ≤ n := by exact_mod_cast hn
    linarith
  have hnn1 : (0 : ℚ) < (n : ℚ) * ((n : ℚ) - 1) := mul_pos hn_pos hn1_pos
  by_cases hkr : k < n / 2
  · -- k < n / 2 时 k + 1 ≤ n / 2，两侧均为常数 bwQ n (n / 2)
    have hle1 : k ≤ n / 2 := le_of_lt hkr
    have hle2 : k + 1 ≤ n / 2 := hkr
    simp only [bwBound, hle1, hle2, ↓reduceIte]
    have hmax : ((k : ℚ) + 1) / n ≤ bwQ n (n / 2) := by
      unfold bwQ
      rw [div_le_div_iff₀ hn_pos hnn1]
      have hr_lo : (k : ℚ) + 1 ≤ ((n / 2 : ℕ) : ℚ) := by exact_mod_cast hle2
      have h2r : (n : ℚ) - 1 ≤ 2 * ((n : ℚ) - ((n / 2 : ℕ) : ℚ)) := by
        have hnat : n - 1 + 2 * (n / 2) ≤ 2 * n := by omega
        have hq : ((n - 1 : ℕ) : ℚ) + 2 * ((n / 2 : ℕ) : ℚ) ≤ 2 * (n : ℚ) := by exact_mod_cast hnat
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hq
        linarith
      have hstep1 : ((k : ℚ) + 1) * ((n : ℚ) - 1) ≤ ((n / 2 : ℕ) : ℚ) * (2 * ((n : ℚ) - ((n / 2 : ℕ) : ℚ))) :=
        mul_le_mul hr_lo h2r (le_of_lt hn1_pos) (by positivity)
      nlinarith
    rw [max_eq_right hmax]
    have hsum : (2 / ((k : ℚ) + 1)) + (((k : ℚ) - 1) / ((k : ℚ) + 1)) = 1 := by
      field_simp; ring
    exact le_of_eq (by
      calc (2 / ((k : ℚ) + 1)) * bwQ n (n / 2) + (((k : ℚ) - 1) / ((k : ℚ) + 1)) * bwQ n (n / 2)
          = ((2 / ((k : ℚ) + 1)) + (((k : ℚ) - 1) / ((k : ℚ) + 1))) * bwQ n (n / 2) := by ring
        _ = bwQ n (n / 2) := by rw [hsum, one_mul])
  · -- k ≥ n / 2 时 k + 1 > n / 2，bwBound n k = bwQ n k 且 bwBound n (k + 1) = bwQ n (k + 1)
    have hge : n / 2 ≤ k := Nat.le_of_not_lt hkr
    have hnot : ¬ k + 1 ≤ n / 2 := by omega
    have hbk : bwBound n k = bwQ n k := by
      unfold bwBound
      split_ifs with hle
      · have heq : k = n / 2 := le_antisymm hle hge
        rw [heq]
      · rfl
    have hbk1 : bwBound n (k + 1) = bwQ n (k + 1) := by simp [bwBound, hnot]
    rw [hbk, hbk1]
    have hmax : bwQ n (k + 1) ≤ ((k : ℚ) + 1) / n := by
      unfold bwQ
      rw [div_le_div_iff₀ hnn1 hn_pos]
      have h2k : 2 * ((n : ℚ) - ((k : ℚ) + 1)) ≤ (n : ℚ) - 1 := by
        have hnat : 2 * n ≤ n - 1 + 2 * (k + 1) := by omega
        have hq : 2 * (n : ℚ) ≤ ((n - 1 : ℕ) : ℚ) + 2 * ((k : ℚ) + 1) := by exact_mod_cast hnat
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hq
        linarith
      push_cast
      have hpos : (0 : ℚ) < ((k : ℚ) + 1) * (n : ℚ) := mul_pos hkpos hn_pos
      nlinarith
    rw [max_eq_left hmax]
    unfold bwQ
    push_cast
    have hne1 : (k : ℚ) + 1 ≠ 0 := ne_of_gt hkpos
    have hne2 : (n : ℚ) ≠ 0 := ne_of_gt hn_pos
    have hne3 : (n : ℚ) - 1 ≠ 0 := ne_of_gt hn1_pos
    field_simp
    ring_nf
    exact le_rfl

/-- 在任意前缀 p 上，若策略尚未接受前面任何位置，则未来成功赢得 BestOrWorst 的条件概率 ≤ bwBound n k。 -/
private lemma bw_fiber_le {n : ℕ} (hn : 2 ≤ n) (s : Rule n) (hs : Adapted s) :
    ∀ k : ℕ, (hk : k ≤ n) → ∀ p : Pref k,
      (((fiber hk p).filter fun h =>
        ∃ idx : Fin n, k ≤ idx.val ∧
          ruleOnHist s h idx = true ∧
          (∀ j : Fin n, k ≤ j.val → j < idx → ruleOnHist s h j = false) ∧
          (((toHistEquiv n).symm h idx).val = 0 ∨ ((toHistEquiv n).symm h idx).val + 1 = n)).card : ℚ) /
        (fiber hk p).card ≤ if k = 0 then max (2 / (n : ℚ)) (bwBound n 1) else bwBound n k := by
  intro k
  suffices hmain : ∀ d : ℕ, ∀ k : ℕ, k + d = n → (hk : k ≤ n) → ∀ p : Pref k,
      (((fiber hk p).filter fun h =>
        ∃ idx : Fin n, k ≤ idx.val ∧
          ruleOnHist s h idx = true ∧
          (∀ j : Fin n, k ≤ j.val → j < idx → ruleOnHist s h j = false) ∧
          (((toHistEquiv n).symm h idx).val = 0 ∨ ((toHistEquiv n).symm h idx).val + 1 = n)).card : ℚ) /
        (fiber hk p).card ≤ if k = 0 then max (2 / (n : ℚ)) (bwBound n 1) else bwBound n k by
    intro hk p
    exact hmain (n - k) k (Nat.add_sub_of_le hk) hk p
  intro d
  induction d with
  | zero =>
    intro k hkd hk p
    have hkn : k = n := by omega
    subst k
    have hempty : ((fiber hk p).filter fun h =>
        ∃ idx : Fin n, n ≤ idx.val ∧
          ruleOnHist s h idx = true ∧
          (∀ j : Fin n, n ≤ j.val → j < idx → ruleOnHist s h j = false) ∧
          (((toHistEquiv n).symm h idx).val = 0 ∨ ((toHistEquiv n).symm h idx).val + 1 = n)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      rintro h _ ⟨idx, hle, _⟩
      exact absurd hle (not_le_of_gt idx.isLt)
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
    have hne0 : n ≠ 0 := by omega
    rw [if_neg hne0]
    have hnot : ¬ n ≤ n / 2 := by omega
    simp [bwBound, hnot, bwQ]
  | succ d ih =>
    intro k hkd hk p
    have hkl : k < n := by omega
    let kf : Fin n := ⟨k, hkl⟩
    have hpart := fiber_partition hkl p
    have hdisj := fiber_disjoint hkl p
    have hfib_pos : (0 : ℚ) < (fiber hk p).card := by
      have h := card_fiber hk p
      exact_mod_cast Nat.pos_of_ne_zero (fun h0 => by rw [h0, zero_mul] at h; exact (Nat.factorial_pos n).ne h)
    have hcard_q : ∀ q : Fin (k + 1),
        ((fiber hkl (snocPref p q)).card : ℚ) = ((fiber hk p).card : ℚ) / (k + 1) := by
      intro q
      have h1 := card_fiber hk p
      have h2 := card_fiber hkl (snocPref p q)
      have hmul : (fiber hkl (snocPref p q)).card * (k + 1) = (fiber hk p).card := by
        have hfac : (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
        rw [hfac, ← mul_assoc] at h2
        exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos k) (h2.trans h1.symm)
      have hkpos : (0 : ℚ) < (k : ℚ) + 1 := by positivity
      rw [eq_div_iff (ne_of_gt hkpos)]
      exact_mod_cast hmul
    -- 将事件在 k 处按 q : Fin (k + 1) 分解
    let E (k' : ℕ) (h : Hist n) : Prop :=
      ∃ idx : Fin n, k' ≤ idx.val ∧
        ruleOnHist s h idx = true ∧
        (∀ j : Fin n, k' ≤ j.val → j < idx → ruleOnHist s h j = false) ∧
        (((toHistEquiv n).symm h idx).val = 0 ∨ ((toHistEquiv n).symm h idx).val + 1 = n)
    classical
    have hsplit : ((fiber hk p).filter (E k)).card =
        ∑ q : Fin (k + 1), ((fiber hkl (snocPref p q)).filter (E k)).card := by
      rw [hpart, Finset.filter_biUnion, Finset.card_biUnion]
      intro q₁ _ q₂ _ hne
      exact Finset.disjoint_filter_filter (hdisj (Set.mem_univ q₁) (Set.mem_univ q₂) hne)
    -- 对每个 q，s 在 kf 上的决策为常数 dec q
    have hdec_const : ∀ q : Fin (k + 1), ∃ b : Bool,
        ∀ h ∈ fiber hkl (snocPref p q), ruleOnHist s h kf = b := by
      intro q
      have hne_fib : (fiber hkl (snocPref p q)).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro he
        have h := card_fiber hkl (snocPref p q)
        rw [he, Finset.card_empty, zero_mul] at h
        exact (Nat.factorial_pos n).ne h
      obtain ⟨h₀, hh₀⟩ := hne_fib
      refine ⟨ruleOnHist s h₀ kf, fun h hh => ?_⟩
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hh₀ hh
      apply ruleOnHist_eq_of_prefix hs
      intro i hik
      have hi_lt : i.val < k + 1 := Nat.lt_succ_of_le hik
      have h1 := congrFun hh ⟨i.val, hi_lt⟩
      have h2 := congrFun hh₀ ⟨i.val, hi_lt⟩
      simpa [takePref] using h1.trans h2.symm
    -- 按 q 估计每块条件概率
    have hbound_q : ∀ q : Fin (k + 1),
        (((fiber hkl (snocPref p q)).filter (E k)).card : ℚ) / (fiber hkl (snocPref p q)).card ≤
          if k = 0 then max (2 / (n : ℚ)) (bwBound n 1)
          else if q.val = 0 ∨ q.val = k then max (((k : ℚ) + 1) / n) (bwBound n (k + 1))
          else bwBound n (k + 1) := by
      intro q
      obtain ⟨b, hb⟩ := hdec_const q
      cases b with
      | false =>
        -- 未接受 kf：事件 E k 退化为 E (k + 1)，直接应用归纳假设
        have hsub : (fiber hkl (snocPref p q)).filter (E k) ⊆
            (fiber hkl (snocPref p q)).filter (E (k + 1)) := by
          intro h hh
          simp only [Finset.mem_filter] at hh ⊢
          refine ⟨hh.1, ?_⟩
          obtain ⟨idx, hidx_ge, htrue, hprev, hwin⟩ := hh.2
          have hne_kf : idx ≠ kf := fun heq => by
            rw [heq, hb h hh.1] at htrue; cases htrue
          have hgt : k + 1 ≤ idx.val := by
            have : idx.val ≠ k := fun hval => hne_kf (Fin.ext hval)
            omega
          exact ⟨idx, hgt, htrue, fun j hj hji => hprev j (by omega) hji, hwin⟩
        have hih := ih (k + 1) (by omega) hkl (snocPref p q)
        have hne0 : k + 1 ≠ 0 := Nat.succ_ne_zero k
        rw [if_neg hne0] at hih
        have hle1 : (((fiber hkl (snocPref p q)).filter (E k)).card : ℚ) / (fiber hkl (snocPref p q)).card ≤
            bwBound n (k + 1) :=
          le_trans (div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (by positivity)) hih
        split_ifs with hk0 hqext
        · subst hk0; exact le_trans hle1 (le_max_right _ _)
        · exact le_trans hle1 (le_max_right _ _)
        · exact hle1
      | true =>
        -- 接受 kf：唯一候选位置必为 kf，分析其为全局 0 或全局 n-1 的概率
        have hwin_eq : (fiber hkl (snocPref p q)).filter (E k) ⊆
            ((fiber hkl (snocPref p q)).filter fun h => ((toHistEquiv n).symm h kf).val = 0) ∪
            ((fiber hkl (snocPref p q)).filter fun h => ((toHistEquiv n).symm h kf).val + 1 = n) := by
          intro h hh
          simp only [Finset.mem_filter, Finset.mem_union] at hh ⊢
          obtain ⟨idx, hidx_ge, _, hprev, hwin⟩ := hh.2
          have hidx_eq : idx = kf := by
            by_contra hne
            have hlt : kf < idx := by
              change k < idx.val
              have : idx.val ≠ k := fun hv => hne (Fin.ext hv)
              omega
            have := hprev kf le_rfl hlt
            rw [hb h hh.1] at this; cases this
          subst hidx_eq
          rcases hwin with h0 | hn1
          · exact Or.inl ⟨hh.1, h0⟩
          · exact Or.inr ⟨hh.1, hn1⟩
        have hcard_le : (((fiber hkl (snocPref p q)).filter (E k)).card : ℚ) ≤
            (((fiber hkl (snocPref p q)).filter fun h => ((toHistEquiv n).symm h kf).val = 0).card : ℚ) +
            (((fiber hkl (snocPref p q)).filter fun h => ((toHistEquiv n).symm h kf).val + 1 = n).card : ℚ) := by
          exact_mod_cast (le_trans (Finset.card_le_card hwin_eq) (Finset.card_union_le _ _))
        have hfib_q_pos : (0 : ℚ) < (fiber hkl (snocPref p q)).card := by
          rw [hcard_q q]; positivity
        have hzero_le : (((fiber hkl (snocPref p q)).filter fun h =>
            ((toHistEquiv n).symm h kf).val = 0).card : ℚ) / (fiber hkl (snocPref p q)).card =
            if q.val = 0 then ((k : ℚ) + 1) / n else 0 := by
          have hfilt_eq : ((fiber hkl (snocPref p q)).filter fun h =>
              ((toHistEquiv n).symm h kf).val = 0) =
              if q.val = 0 then
                (fiber hkl (snocPref p q)).filter fun h => ∀ j : Fin n, k + 1 ≤ j.val → (h j).val ≠ 0
              else ∅ := by
            by_cases hq0 : q.val = 0
            · rw [if_pos hq0]
              ext h
              simp only [Finset.mem_filter]
              constructor
              · rintro ⟨hh, h0⟩
                have hp' := (perm_eq_zero_iff_toHist ((toHistEquiv n).symm h) kf).mp h0
                refine ⟨hh, fun j hj => ?_⟩
                have := hp'.2 j (show kf < j by exact hj)
                have hEq : toHist ((toHistEquiv n).symm h) = h := Equiv.apply_symm_apply (toHistEquiv n) h
                rwa [hEq] at this
              · rintro ⟨hh, hall⟩
                refine ⟨hh, (perm_eq_zero_iff_toHist ((toHistEquiv n).symm h) kf).mpr ?_⟩
                simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hh
                have hhk : h kf = q := by
                  have := congrFun hh (Fin.last k)
                  simpa [takePref, snocPref_last, kf] using this
                refine ⟨?_, fun j hj => ?_⟩
                · have : toHist ((toHistEquiv n).symm h) kf = h kf := by
                    change toHistEquiv n ((toHistEquiv n).symm h) kf = h kf; simp
                  rw [this, hhk, hq0]
                · have : toHist ((toHistEquiv n).symm h) j = h j := by
                    change toHistEquiv n ((toHistEquiv n).symm h) j = h j; simp
                  rw [this]
                  exact hall j hj
            · rw [if_neg hq0, Finset.filter_eq_empty_iff]
              intro h hh h0
              have hp' := (perm_eq_zero_iff_toHist ((toHistEquiv n).symm h) kf).mp h0
              simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hh
              have hhk : h kf = q := by
                have := congrFun hh (Fin.last k); simpa [takePref, snocPref_last, kf] using this
              have : toHist ((toHistEquiv n).symm h) kf = h kf := by
                change toHistEquiv n ((toHistEquiv n).symm h) kf = h kf; simp
              rw [this, hhk] at hp'
              exact hq0 hp'.1
          rw [hfilt_eq]
          split_ifs with hq0
          · simpa [Nat.cast_add, Nat.cast_one] using card_suffix_ne_zero (Nat.succ_pos k) hkl (snocPref p q)
          · simp
        have hlast_le : (((fiber hkl (snocPref p q)).filter fun h =>
            ((toHistEquiv n).symm h kf).val + 1 = n).card : ℚ) / (fiber hkl (snocPref p q)).card =
            if q.val = k then ((k : ℚ) + 1) / n else 0 := by
          have hfilt_eq : ((fiber hkl (snocPref p q)).filter fun h =>
              ((toHistEquiv n).symm h kf).val + 1 = n) =
              if q.val = k then
                (fiber hkl (snocPref p q)).filter fun h => ∀ j : Fin n, k + 1 ≤ j.val → (h j).val ≠ j.val
              else ∅ := by
            by_cases hqk : q.val = k
            · rw [if_pos hqk]
              ext h
              simp only [Finset.mem_filter]
              constructor
              · rintro ⟨hh, h0⟩
                have hp' := (perm_eq_last_iff_toHist ((toHistEquiv n).symm h) kf).mp h0
                refine ⟨hh, fun j hj => ?_⟩
                have := hp'.2 j (show kf < j by exact hj)
                have hEq : toHist ((toHistEquiv n).symm h) = h := Equiv.apply_symm_apply (toHistEquiv n) h
                rwa [hEq] at this
              · rintro ⟨hh, hall⟩
                refine ⟨hh, (perm_eq_last_iff_toHist ((toHistEquiv n).symm h) kf).mpr ?_⟩
                simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hh
                have hhk : h kf = q := by
                  have := congrFun hh (Fin.last k); simpa [takePref, snocPref_last, kf] using this
                refine ⟨?_, fun j hj => ?_⟩
                · have : toHist ((toHistEquiv n).symm h) kf = h kf := by
                    change toHistEquiv n ((toHistEquiv n).symm h) kf = h kf; simp
                  rw [this, hhk, hqk]
                · have : toHist ((toHistEquiv n).symm h) j = h j := by
                    change toHistEquiv n ((toHistEquiv n).symm h) j = h j; simp
                  rw [this]
                  exact hall j hj
            · rw [if_neg hqk, Finset.filter_eq_empty_iff]
              intro h hh h0
              have hp' := (perm_eq_last_iff_toHist ((toHistEquiv n).symm h) kf).mp h0
              simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hh
              have hhk : h kf = q := by
                have := congrFun hh (Fin.last k); simpa [takePref, snocPref_last, kf] using this
              have : toHist ((toHistEquiv n).symm h) kf = h kf := by
                change toHistEquiv n ((toHistEquiv n).symm h) kf = h kf; simp
              rw [this, hhk] at hp'
              exact hqk hp'.1
          rw [hfilt_eq]
          split_ifs with hqk
          · simpa [Nat.cast_add, Nat.cast_one] using card_suffix_ne_last (Nat.succ_pos k) hkl (snocPref p q)
          · simp
        have htot : (((fiber hkl (snocPref p q)).filter (E k)).card : ℚ) / (fiber hkl (snocPref p q)).card ≤
            (if q.val = 0 then ((k : ℚ) + 1) / n else 0) + (if q.val = k then ((k : ℚ) + 1) / n else 0) := by
          rw [← hzero_le, ← hlast_le, ← add_div]
          exact div_le_div_of_nonneg_right hcard_le (le_of_lt hfib_q_pos)
        by_cases hk0 : k = 0
        · subst hk0
          have hq0 : q.val = 0 := by have := q.isLt; omega
          simp only [↓reduceIte, hq0, Nat.cast_zero, zero_add] at htot ⊢
          have h2 : (1 : ℚ) / n + 1 / n = 2 / n := by ring
          rw [h2] at htot
          exact le_trans htot (le_max_left _ _)
        · rw [if_neg hk0]
          by_cases hqext : q.val = 0 ∨ q.val = k
          · rw [if_pos hqext]
            rcases hqext with hq0 | hqk
            · have hnek : ¬ q.val = k := by omega
              rw [if_pos hq0, if_neg hnek, add_zero] at htot
              exact le_trans htot (le_max_left _ _)
            · have hne0 : ¬ q.val = 0 := by omega
              rw [if_neg hne0, if_pos hqk, zero_add] at htot
              exact le_trans htot (le_max_left _ _)
          · rw [if_neg hqext]
            rw [not_or] at hqext
            simp only [hqext.1, hqext.2, ↓reduceIte, add_zero] at htot
            have hbw_nn : 0 ≤ bwBound n (k + 1) := by
              unfold bwBound bwQ
              have hn2 : (2 : ℚ) ≤ n := by exact_mod_cast hn
              have hdiv_le : ((n / 2 : ℕ) : ℚ) ≤ n := by exact_mod_cast Nat.div_le_self n 2
              have hk1_le : ((k + 1 : ℕ) : ℚ) ≤ n := by exact_mod_cast hkl
              split_ifs
              · exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (by nlinarith)
              · exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (by nlinarith)
            exact le_trans htot hbw_nn
    -- 对 q : Fin (k + 1) 求平均
    have havg : (((fiber hk p).filter (E k)).card : ℚ) / (fiber hk p).card =
        (1 / ((k : ℚ) + 1)) * ∑ q : Fin (k + 1),
          (((fiber hkl (snocPref p q)).filter (E k)).card : ℚ) / (fiber hkl (snocPref p q)).card := by
      rw [hsplit, Nat.cast_sum, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [hcard_q q]
      have hne_fib : ((fiber hk p).card : ℚ) ≠ 0 := ne_of_gt hfib_pos
      have hne_k1 : (k : ℚ) + 1 ≠ 0 := by positivity
      field_simp
    rw [havg]
    by_cases hk0 : k = 0
    · subst hk0
      simp only [↓reduceIte, Nat.cast_zero, zero_add, div_one, one_mul]
      rw [Fin.sum_univ_one]
      have h0 := hbound_q 0
      simpa using h0
    · rw [if_neg hk0]
      have hsum_le : ∑ q : Fin (k + 1),
            (((fiber hkl (snocPref p q)).filter (E k)).card : ℚ) / (fiber hkl (snocPref p q)).card ≤
          ∑ q : Fin (k + 1),
            (if q.val = 0 ∨ q.val = k then max (((k : ℚ) + 1) / n) (bwBound n (k + 1))
             else bwBound n (k + 1)) := by
        refine Finset.sum_le_sum fun q _ => ?_
        have hq := hbound_q q
        rwa [if_neg hk0] at hq
      have hcard_ext : (Finset.univ.filter fun q : Fin (k + 1) => q.val = 0 ∨ q.val = k).card = 2 := by
        have hset : (Finset.univ.filter fun q : Fin (k + 1) => q.val = 0 ∨ q.val = k) =
            {⟨0, Nat.succ_pos k⟩, ⟨k, Nat.lt_succ_self k⟩} := by
          ext q
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Fin.ext_iff]
        have hne : (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)) ≠ ⟨k, Nat.lt_succ_self k⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        rw [hset, Finset.card_pair hne]
      have hsum_eval : (∑ q : Fin (k + 1),
            (if q.val = 0 ∨ q.val = k then max (((k : ℚ) + 1) / n) (bwBound n (k + 1))
             else bwBound n (k + 1))) =
          2 * max (((k : ℚ) + 1) / n) (bwBound n (k + 1)) +
          ((k : ℚ) - 1) * bwBound n (k + 1) := by
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, hcard_ext]
        have hcomp : (Finset.univ.filter fun q : Fin (k + 1) => ¬ (q.val = 0 ∨ q.val = k)).card = k - 1 := by
          have htot_c := Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Fin (k + 1)))) (p := fun q => q.val = 0 ∨ q.val = k)
          rw [hcard_ext, Finset.card_univ, Fintype.card_fin] at htot_c
          omega
        rw [hcomp, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
        norm_num
      have hrec := bwBound_recurrence hn (by omega : 1 ≤ k) hkl
      calc (1 / ((k : ℚ) + 1)) * ∑ q : Fin (k + 1),
              (((fiber hkl (snocPref p q)).filter (E k)).card : ℚ) / (fiber hkl (snocPref p q)).card
          ≤ (1 / ((k : ℚ) + 1)) * (2 * max (((k : ℚ) + 1) / n) (bwBound n (k + 1)) +
              ((k : ℚ) - 1) * bwBound n (k + 1)) := by
            rw [← hsum_eval]
            exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = (2 / ((k : ℚ) + 1)) * max (((k : ℚ) + 1) / n) (bwBound n (k + 1)) +
              (((k : ℚ) - 1) / ((k : ℚ) + 1)) * bwBound n (k + 1) := by ring
        _ ≤ bwBound n k := hrec

private lemma bestOrWorst_upper_general {n : ℕ} (hn : 2 ≤ n) (s : Rule n) (hs : Adapted s) :
    successProb 1 (BestOrWorst n) s ≤ max (2 / (n : ℚ)) (bwQ n (n / 2)) := by
  have hmain := bw_fiber_le hn s hs 0 (Nat.zero_le n) (fun i => Fin.elim0 i)
  simp only [↓reduceIte, fiber_zero, Finset.card_univ, card_hist] at hmain
  have hbw1 : bwBound n 1 = bwQ n (n / 2) := by
    unfold bwBound
    have : 1 ≤ n / 2 := by omega
    rw [if_pos this]
  rw [hbw1] at hmain
  unfold successProb
  have hcard_eq : (Finset.univ.filter fun σ : Arrival n => BestOrWorst n (chosenRanks 1 s σ)).card =
      (Finset.univ.filter fun h : Hist n =>
        ∃ idx : Fin n, 0 ≤ idx.val ∧
          ruleOnHist s h idx = true ∧
          (∀ j : Fin n, 0 ≤ j.val → j < idx → ruleOnHist s h j = false) ∧
          (((toHistEquiv n).symm h idx).val = 0 ∨ ((toHistEquiv n).symm h idx).val + 1 = n)).card := by
    refine Finset.card_bij (fun σ _ => toHistEquiv n σ) ?_ ?_ ?_
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      obtain ⟨r, hr_eq, hr_ext⟩ := hσ
      obtain ⟨k, hsk, hprev, hσk⟩ := (chosenRanks_one_eq_singleton_iff s σ r).mp hr_eq
      refine ⟨k, Nat.zero_le _, ?_, ?_, ?_⟩
      · simpa [ruleOnHist] using hsk
      · intro j _ hjk; simpa [ruleOnHist] using hprev j hjk
      · simpa [hσk] using hr_ext
    · intro a _ b _ hab; exact (toHistEquiv n).injective hab
    · intro h hh
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh
      obtain ⟨k, _, hsk, hprev, hwin⟩ := hh
      refine ⟨(toHistEquiv n).symm h, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨(toHistEquiv n).symm h k, ?_, hwin⟩
      exact (chosenRanks_one_eq_singleton_iff s _ _).mpr ⟨k, hsk, fun j hjk => hprev j (Nat.zero_le _) hjk, rfl⟩
  rw [hcard_eq]
  exact hmain

private lemma part1_odd (m : ℕ) (s : Rule (2 * m + 1)) (hs : Adapted s) :
    successProb 1 (BestOrWorst (2 * m + 1)) s ≤ ((m : ℚ) + 1) / (2 * (m : ℚ) + 1) := by
  by_cases hm0 : m = 0
  · subst hm0
    unfold successProb
    have hle : (Finset.univ.filter fun σ : Arrival 1 => BestOrWorst 1 (chosenRanks 1 s σ)).card ≤ 1 := by
      calc _ ≤ (Finset.univ : Finset (Arrival 1)).card := Finset.card_filter_le _ _
        _ = 1 := by simp
    norm_num
    exact_mod_cast hle
  · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
    have hup := bestOrWorst_upper_general (by omega : 2 ≤ 2 * m + 1) s hs
    have hdiv : (2 * m + 1) / 2 = m := by omega
    have hq_val : bwQ (2 * m + 1) ((2 * m + 1) / 2) = ((m : ℚ) + 1) / (2 * (m : ℚ) + 1) := by
      rw [hdiv]
      unfold bwQ
      push_cast
      have hm_ne : (m : ℚ) ≠ 0 := by exact_mod_cast hm0
      have h2m1_ne : 2 * (m : ℚ) + 1 ≠ 0 := by positivity
      field_simp; ring
    rw [hq_val] at hup
    have h2le : 2 / ((2 * m + 1 : ℕ) : ℚ) ≤ ((m : ℚ) + 1) / (2 * (m : ℚ) + 1) := by
      push_cast
      have hpos : (0 : ℚ) < 2 * (m : ℚ) + 1 := by positivity
      rw [div_le_div_iff_of_pos_right hpos]
      have : (1 : ℚ) ≤ m := by exact_mod_cast hm1
      linarith
    rwa [max_eq_right h2le] at hup

private lemma part2_even (m : ℕ) (s : Rule (2 * m + 2)) (hs : Adapted s) :
    successProb 1 (BestOrWorst (2 * m + 2)) s ≤ ((m : ℚ) + 1) / (2 * (m : ℚ) + 1) := by
  have hup := bestOrWorst_upper_general (by omega : 2 ≤ 2 * m + 2) s hs
  have hdiv : (2 * m + 2) / 2 = m + 1 := by omega
  have hq_val : bwQ (2 * m + 2) ((2 * m + 2) / 2) = ((m : ℚ) + 1) / (2 * (m : ℚ) + 1) := by
    rw [hdiv]
    unfold bwQ
    push_cast
    have hsub : 2 * (m : ℚ) + 2 - 1 = 2 * (m : ℚ) + 1 := by ring
    rw [hsub]
    have hm1_ne : (m : ℚ) + 1 ≠ 0 := by positivity
    have h2m1_ne : 2 * (m : ℚ) + 1 ≠ 0 := by positivity
    have h2m2_ne : 2 * (m : ℚ) + 2 ≠ 0 := by positivity
    field_simp; ring
  rw [hq_val] at hup
  have h2le : 2 / ((2 * m + 2 : ℕ) : ℚ) ≤ ((m : ℚ) + 1) / (2 * (m : ℚ) + 1) := by
    push_cast
    have h1 : (0 : ℚ) < 2 * (m : ℚ) + 2 := by positivity
    have h2 : (0 : ℚ) < 2 * (m : ℚ) + 1 := by positivity
    rw [div_le_div_iff₀ h1 h2]
    nlinarith
  rwa [max_eq_right h2le] at hup

/-! ### 4. 结论 3：Median 最优成功概率趋于 0 -/

/-- 初等中心二项系数上界：(C(t, j))^2 * (t + 1) ≤ 4^t（纯自然数归纳）。 -/
private lemma choose_sq_mul_le_four_pow (t j : ℕ) :
    (Nat.choose t j) ^ 2 * (t + 1) ≤ 4 ^ t := by
  have hcentral : ∀ r : ℕ, (Nat.choose (2 * r) r) ^ 2 * (2 * r + 1) ≤ 4 ^ (2 * r) := by
    intro r
    induction r with
    | zero => norm_num
    | succ r ih =>
      have hstep : Nat.choose (2 * (r + 1)) (r + 1) * (r + 1) =
          Nat.choose (2 * r) r * (2 * (2 * r + 1)) := by
        have h1 : Nat.choose (2 * r + 2) (r + 1) * (r + 1) =
            Nat.choose (2 * r + 1) r * (2 * r + 2) := by
          have := Nat.add_one_mul_choose_eq (2 * r + 1) r
          linarith
        have h2 : Nat.choose (2 * r + 1) r * (r + 1) = Nat.choose (2 * r) r * (2 * r + 1) := by
          have hsym : Nat.choose (2 * r + 1) (r + 1) = Nat.choose (2 * r + 1) r := by
            rw [← Nat.choose_symm (by omega : r ≤ 2 * r + 1)]
            congr 1; omega
          have h3 := Nat.add_one_mul_choose_eq (2 * r) r
          rw [hsym] at h3; linarith
        have hmul_both : Nat.choose (2 * r + 2) (r + 1) * (r + 1) * (r + 1) =
            Nat.choose (2 * r) r * (2 * (2 * r + 1)) * (r + 1) := by
          calc Nat.choose (2 * r + 2) (r + 1) * (r + 1) * (r + 1)
              = Nat.choose (2 * r + 1) r * (2 * r + 2) * (r + 1) := by rw [h1]
            _ = (Nat.choose (2 * r + 1) r * (r + 1)) * (2 * r + 2) := by ring
            _ = (Nat.choose (2 * r) r * (2 * r + 1)) * (2 * r + 2) := by rw [h2]
            _ = Nat.choose (2 * r) r * (2 * (2 * r + 1)) * (r + 1) := by ring
        exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos r) hmul_both
      have hsq : (Nat.choose (2 * (r + 1)) (r + 1)) ^ 2 * (r + 1) ^ 2 =
          (Nat.choose (2 * r) r) ^ 2 * (4 * (2 * r + 1) ^ 2) := by
        have := congrArg (· ^ 2) hstep
        linarith
      have hcomp : 4 * (2 * r + 1) * (2 * (r + 1) + 1) ≤ 16 * (r + 1) ^ 2 := by nlinarith
      have hgoal_mul : (Nat.choose (2 * (r + 1)) (r + 1)) ^ 2 * (2 * (r + 1) + 1) * (r + 1) ^ 2 ≤
          4 ^ (2 * (r + 1)) * (r + 1) ^ 2 := by
        calc (Nat.choose (2 * (r + 1)) (r + 1)) ^ 2 * (2 * (r + 1) + 1) * (r + 1) ^ 2
            = ((Nat.choose (2 * (r + 1)) (r + 1)) ^ 2 * (r + 1) ^ 2) * (2 * (r + 1) + 1) := by ring
          _ = ((Nat.choose (2 * r) r) ^ 2 * (2 * r + 1)) * (4 * (2 * r + 1) * (2 * (r + 1) + 1)) := by
              rw [hsq]; ring
          _ ≤ 4 ^ (2 * r) * (16 * (r + 1) ^ 2) := Nat.mul_le_mul ih hcomp
          _ = 4 ^ (2 * (r + 1)) * (r + 1) ^ 2 := by
              rw [show 2 * (r + 1) = 2 * r + 2 by omega, pow_add]; norm_num; ring
      exact Nat.le_of_mul_le_mul_right hgoal_mul (by positivity)
  have hle_mid : Nat.choose t j ≤ Nat.choose t (t / 2) := Nat.choose_le_middle j t
  have hsq_le : (Nat.choose t j) ^ 2 * (t + 1) ≤ (Nat.choose t (t / 2)) ^ 2 * (t + 1) :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hle_mid 2)
  refine le_trans hsq_le ?_
  rcases Nat.even_or_odd t with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · have hd : (r + r) / 2 = r := by omega
    rw [hd, show r + r = 2 * r by omega]
    exact hcentral r
  · have hd : (2 * r + 1) / 2 = r := by omega
    rw [hd]
    have hdbl : 2 * Nat.choose (2 * r + 1) r = Nat.choose (2 * (r + 1)) (r + 1) := by
      have hsym : Nat.choose (2 * r + 1) (r + 1) = Nat.choose (2 * r + 1) r := by
        rw [← Nat.choose_symm (by omega : r ≤ 2 * r + 1)]
        congr 1; omega
      rw [show 2 * (r + 1) = 2 * r + 1 + 1 by omega, Nat.choose_succ_succ, hsym]
      ring
    have h4 : 4 * ((Nat.choose (2 * r + 1) r) ^ 2 * (2 * r + 1 + 1)) ≤ 4 * 4 ^ (2 * r + 1) := by
      calc 4 * ((Nat.choose (2 * r + 1) r) ^ 2 * (2 * r + 1 + 1))
          = (2 * Nat.choose (2 * r + 1) r) ^ 2 * (2 * r + 2) := by ring
        _ = (Nat.choose (2 * (r + 1)) (r + 1)) ^ 2 * (2 * r + 2) := by rw [hdbl]
        _ ≤ (Nat.choose (2 * (r + 1)) (r + 1)) ^ 2 * (2 * (r + 1) + 1) :=
            Nat.mul_le_mul_left _ (by omega)
        _ ≤ 4 ^ (2 * (r + 1)) := hcentral (r + 1)
        _ = 4 * 4 ^ (2 * r + 1) := by
            rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega, pow_succ]; ring
    exact Nat.le_of_mul_le_mul_left h4 (by decide)

/-- 初等中心二项系数下界：4^(2m) ≤ (4m + 1) * C(2m, m)^2。 -/
private lemma four_pow_le_choose_sq (m : ℕ) :
    4 ^ (2 * m) ≤ (4 * m + 1) * (Nat.choose (2 * m) m) ^ 2 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hstep : Nat.choose (2 * (m + 1)) (m + 1) * (m + 1) =
        Nat.choose (2 * m) m * (2 * (2 * m + 1)) := by
      have h1 : Nat.choose (2 * m + 2) (m + 1) * (m + 1) =
          Nat.choose (2 * m + 1) m * (2 * m + 2) := by
        have := Nat.add_one_mul_choose_eq (2 * m + 1) m; linarith
      have h2 : Nat.choose (2 * m + 1) m * (m + 1) = Nat.choose (2 * m) m * (2 * m + 1) := by
        have hsym : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
          rw [← Nat.choose_symm (by omega : m ≤ 2 * m + 1)]; congr 1; omega
        have h3 := Nat.add_one_mul_choose_eq (2 * m) m
        rw [hsym] at h3; linarith
      have hmul_both : Nat.choose (2 * m + 2) (m + 1) * (m + 1) * (m + 1) =
          Nat.choose (2 * m) m * (2 * (2 * m + 1)) * (m + 1) := by
        calc Nat.choose (2 * m + 2) (m + 1) * (m + 1) * (m + 1)
            = Nat.choose (2 * m + 1) m * (2 * m + 2) * (m + 1) := by rw [h1]
          _ = (Nat.choose (2 * m + 1) m * (m + 1)) * (2 * m + 2) := by ring
          _ = (Nat.choose (2 * m) m * (2 * m + 1)) * (2 * m + 2) := by rw [h2]
          _ = Nat.choose (2 * m) m * (2 * (2 * m + 1)) * (m + 1) := by ring
      exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos m) hmul_both
    have hsq : (Nat.choose (2 * (m + 1)) (m + 1)) ^ 2 * (m + 1) ^ 2 =
        (Nat.choose (2 * m) m) ^ 2 * (4 * (2 * m + 1) ^ 2) := by
      have := congrArg (· ^ 2) hstep; linarith
    have hcomp : 16 * (m + 1) ^ 2 * (4 * m + 1) ≤ (4 * (m + 1) + 1) * (4 * (2 * m + 1) ^ 2) := by
      nlinarith
    have hgoal_mul : 4 ^ (2 * (m + 1)) * (m + 1) ^ 2 * (4 * m + 1) ≤
        (4 * (m + 1) + 1) * (Nat.choose (2 * (m + 1)) (m + 1)) ^ 2 * (m + 1) ^ 2 * (4 * m + 1) := by
      calc 4 ^ (2 * (m + 1)) * (m + 1) ^ 2 * (4 * m + 1)
          = 4 ^ (2 * m) * (16 * (m + 1) ^ 2 * (4 * m + 1)) := by
            rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]; norm_num; ring
        _ ≤ ((4 * m + 1) * (Nat.choose (2 * m) m) ^ 2) * ((4 * (m + 1) + 1) * (4 * (2 * m + 1) ^ 2)) :=
            Nat.mul_le_mul ih hcomp
        _ = (4 * (m + 1) + 1) * ((Nat.choose (2 * m) m) ^ 2 * (4 * (2 * m + 1) ^ 2)) * (4 * m + 1) := by ring
        _ = (4 * (m + 1) + 1) * (Nat.choose (2 * (m + 1)) (m + 1)) ^ 2 * (m + 1) ^ 2 * (4 * m + 1) := by
            rw [← hsq]; ring
    have h1 := Nat.le_of_mul_le_mul_right hgoal_mul (by positivity : 0 < 4 * m + 1)
    exact Nat.le_of_mul_le_mul_right h1 (by positivity : 0 < (m + 1) ^ 2)

/-- 精确条件分布：在给定前缀 p : Pref (k + 1) 的纤维中，第 k 位绝对排名等于 r 的个数。 -/
private lemma card_fiber_absRank_eq {n k : ℕ} (hk : k < n) (p : Pref (k + 1)) (r : Fin n) :
    ((fiber hk p).filter fun h => (toHistEquiv n).symm h ⟨k, hk⟩ = r).card =
      Nat.choose r.val (p (Fin.last k)).val *
      Nat.choose (n - 1 - r.val) (k - (p (Fin.last k)).val) *
      (n - (k + 1)).factorial := by
  -- 通过将前缀的绝对排名值集合 T（大小为 k+1）与剩余位置的排列双射，精确计数
  let qk : ℕ := (p (Fin.last k)).val
  let πp : Arrival (k + 1) := (toHistEquiv (k + 1)).symm p
  have hπp_last : (πp (Fin.last k)).val = qk := by
    have hhist : toHist πp = p := Equiv.apply_symm_apply (toHistEquiv (k + 1)) p
    have hcnt : ∀ x : Fin (k + 1), (Finset.univ.filter fun y : Fin (k + 1) => y < x).card = x.val := by
      intro x
      have hbij : (Finset.univ.filter fun y : Fin (k + 1) => y < x).card = (Finset.range x.val).card := by
        refine Finset.card_bij (fun y _ => y.val) ?_ ?_ ?_
        · intro y hy; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy; exact Finset.mem_range.mpr hy
        · intro a _ b _ hab; exact Fin.ext hab
        · intro m hm; have hm' := Finset.mem_range.mp hm; exact ⟨⟨m, lt_trans hm' x.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'⟩, rfl⟩
      simpa using hbij
    have hrel : (p (Fin.last k)).val = (Finset.univ.filter fun j : Fin (k + 1) => j < Fin.last k ∧ πp j < πp (Fin.last k)).card := by
      rw [← hhist]; rfl
    have hlt_all : (Finset.univ.filter fun j : Fin (k + 1) => j < Fin.last k ∧ πp j < πp (Fin.last k)) =
        Finset.univ.filter fun j : Fin (k + 1) => πp j < πp (Fin.last k) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · intro hlt
        refine ⟨lt_of_le_of_ne (Fin.le_last j) (fun heq => by rw [heq] at hlt; exact lt_irrefl _ hlt), hlt⟩
    rw [show qk = (p (Fin.last k)).val from rfl, hrel, hlt_all, ← hcnt (πp (Fin.last k))]
    symm
    refine Finset.card_bij (fun j _ => πp j) ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj
    · intro a _ b _ hab; exact πp.injective hab
    · intro y hy; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      exact ⟨πp.symm y, by simp [hy], by simp⟩
  -- 合法的前缀值集 T：含 r，且小于 r 的元素恰有 qk 个，大于 r 的元素恰有 k - qk 个
  let S_lt : Finset (Fin n) := Finset.univ.filter fun y : Fin n => y < r
  let S_gt : Finset (Fin n) := Finset.univ.filter fun y : Fin n => r < y
  have hS_lt_card : S_lt.card = r.val := by
    have hbij : S_lt.card = (Finset.range r.val).card := by
      refine Finset.card_bij (fun y _ => y.val) ?_ ?_ ?_
      · intro y hy; simp only [S_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hy; exact Finset.mem_range.mpr hy
      · intro a _ b _ hab; exact Fin.ext hab
      · intro m hm; have hm' := Finset.mem_range.mp hm; exact ⟨⟨m, lt_trans hm' r.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'⟩, rfl⟩
    simpa using hbij
  have hS_gt_card : S_gt.card = n - 1 - r.val := by
    have hbij : S_gt.card = (Finset.range (n - 1 - r.val)).card := by
      refine Finset.card_bij (fun y _ => y.val - (r.val + 1)) ?_ ?_ ?_
      · intro y hy; simp only [S_gt, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hy
        exact Finset.mem_range.mpr (by have := y.isLt; omega)
      · intro a ha b hb hab
        simp only [S_gt, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at ha hb
        exact Fin.ext (by omega)
      · intro m hm
        have hm' := Finset.mem_range.mp hm
        exact ⟨⟨m + r.val + 1, by omega⟩, by simp only [S_gt, Finset.mem_filter, Finset.mem_univ, true_and]; change r.val < m + r.val + 1; omega, by dsimp; omega⟩
    simpa using hbij
  -- 每个 (A, B, τ) ∈ powersetCard qk S_lt × powersetCard (k - qk) S_gt × Equiv.Perm (Fin (n - (k + 1)))
  -- 唯一对应纤维中满足 σ k = r 的一个排列
  let GoodT := S_lt.powersetCard qk ×ˢ S_gt.powersetCard (k - qk)
  have hGoodT_card : (GoodT ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin (n - (k + 1)))))).card =
      Nat.choose r.val qk * Nat.choose (n - 1 - r.val) (k - qk) * (n - (k + 1)).factorial := by
    rw [Finset.card_product, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
        hS_lt_card, hS_gt_card, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [← hGoodT_card]
  -- 构造从纤维筛选集到 GoodT × Perm(n - (k+1)) 的双射
  let mkSet (h : Hist n) : Finset (Fin n) :=
    Finset.univ.image fun i : Fin (k + 1) => (toHistEquiv n).symm h ⟨i.val, lt_of_lt_of_le i.isLt hk⟩
  have hmk_card : ∀ h : Hist n, (mkSet h).card = k + 1 := by
    intro h
    rw [Finset.card_image_of_injective]
    · simp
    · intro a b hab
      have := ((toHistEquiv n).symm h).injective hab
      exact Fin.ext (congrArg (fun x : Fin n => x.val) this)
  -- 对每个 (A, B, τ) 唯一构造 σ ∈ Arrival n
  symm
  have hT_card : ∀ ab ∈ GoodT, (ab.1 ∪ ab.2 ∪ {r}).card = k + 1 := by
    rintro ⟨A, B⟩ hab
    simp only [GoodT, Finset.mem_product, Finset.mem_powersetCard] at hab
    have hAB : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro x hxA hxB
      have h1 := (Finset.mem_filter.mp (hab.1.1 hxA)).2
      have h2 := (Finset.mem_filter.mp (hab.2.1 hxB)).2
      exact lt_asymm h1 h2
    have hr_not : r ∉ A ∪ B := by
      intro hr
      rcases Finset.mem_union.mp hr with hrA | hrB
      · exact lt_irrefl r (Finset.mem_filter.mp (hab.1.1 hrA)).2
      · exact lt_irrefl r (Finset.mem_filter.mp (hab.2.1 hrB)).2
    rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr hr_not),
        Finset.card_union_of_disjoint hAB, hab.1.2, hab.2.2, Finset.card_singleton]
    have hqk_le : qk ≤ k := Nat.le_of_lt_succ (p (Fin.last k)).isLt
    omega
  -- 利用双射：((A, B), τ) ↦ toHist σ
  have hcompl_card : ∀ ab ∈ GoodT, ((ab.1 ∪ ab.2 ∪ {r})ᶜ : Finset (Fin n)).card = n - (k + 1) := by
    intro ab hab
    rw [Finset.card_compl, Fintype.card_fin, hT_card ab hab]
  let buildPerm (ab : Finset (Fin n) × Finset (Fin n)) (hab : ab ∈ GoodT)
      (τ : Equiv.Perm (Fin (n - (k + 1)))) : Arrival n :=
    let T := ab.1 ∪ ab.2 ∪ {r}
    let eT : Fin (k + 1) ↪o Fin n := T.orderEmbOfFin (hT_card ab hab)
    let eC : Fin (n - (k + 1)) ↪o Fin n := Tᶜ.orderEmbOfFin (hcompl_card ab hab)
    let f : Fin n → Fin n := fun j =>
      if hj : j.val < k + 1 then eT (πp ⟨j.val, hj⟩)
      else eC (τ ⟨j.val - (k + 1), by have := j.isLt; omega⟩)
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨(by
      intro a b hab_eq
      dsimp only [f] at hab_eq
      split_ifs at hab_eq with ha hb hb'
      · have := πp.injective (eT.injective hab_eq)
        exact Fin.ext (congrArg (fun x : Fin (k + 1) => x.val) this)
      · have h1 : eT (πp ⟨a.val, ha⟩) ∈ T := Finset.orderEmbOfFin_mem T (hT_card ab hab) (πp ⟨a.val, ha⟩)
        have h2 : eC (τ ⟨b.val - (k + 1), by have := b.isLt; omega⟩) ∈ Tᶜ :=
          Finset.orderEmbOfFin_mem Tᶜ (hcompl_card ab hab) (τ ⟨b.val - (k + 1), by have := b.isLt; omega⟩)
        rw [hab_eq] at h1
        exact False.elim ((Finset.mem_compl.mp h2) h1)
      · have h1 : eC (τ ⟨a.val - (k + 1), by have := a.isLt; omega⟩) ∈ Tᶜ :=
          Finset.orderEmbOfFin_mem Tᶜ (hcompl_card ab hab) (τ ⟨a.val - (k + 1), by have := a.isLt; omega⟩)
        have h2 : eT (πp ⟨b.val, hb'⟩) ∈ T := Finset.orderEmbOfFin_mem T (hT_card ab hab) (πp ⟨b.val, hb'⟩)
        rw [hab_eq] at h1
        exact False.elim ((Finset.mem_compl.mp h1) h2)
      · have := τ.injective (eC.injective hab_eq)
        have hval := congrArg (fun x : Fin (n - (k + 1)) => x.val) this
        dsimp at hval
        exact Fin.ext (by omega)), rfl⟩)
  refine Finset.card_bij
    (fun x hx => toHist (buildPerm x.1 (Finset.mem_product.mp hx).1 x.2)) ?_ ?_ ?_
  · rintro ⟨⟨A, B⟩, τ⟩ hx
    have hab : (A, B) ∈ GoodT := (Finset.mem_product.mp hx).1
    let σ := buildPerm (A, B) hab τ
    have hσ_lt : ∀ i : Fin (k + 1),
        σ ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ =
          ((A ∪ B ∪ {r}).orderEmbOfFin (hT_card (A, B) hab)) (πp i) := by
      intro i
      change (if hj : i.val < k + 1 then _ else _) = _
      simp [i.isLt]
    simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · -- 前缀相对排名等于 p
      have hsame : ∀ i j : Fin (k + 1),
          σ ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ < σ ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ ↔
          πp i < πp j := by
        intro i j
        rw [hσ_lt i, hσ_lt j]
        exact ((A ∪ B ∪ {r}).orderEmbOfFin (hT_card (A, B) hab)).lt_iff_lt
      have hhist_eq : takePref (k + 1) hk (toHist σ) = toHist πp := by
        funext i
        apply Fin.ext
        change (Finset.univ.filter fun j : Fin n => j < ⟨i.val, _⟩ ∧ σ j < σ ⟨i.val, _⟩).card =
          (Finset.univ.filter fun j : Fin (k + 1) => j < i ∧ πp j < πp i).card
        refine Finset.card_bij (fun j hj => ⟨j.val, lt_trans (Finset.mem_filter.mp hj).2.1 i.isLt⟩) ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          exact ⟨hj.1, (hsame ⟨j.val, lt_trans hj.1 i.isLt⟩ i).mp hj.2⟩
        · intro a _ b _ h; exact Fin.ext (congrArg (fun x : Fin (k + 1) => x.val) h)
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          refine ⟨⟨j.val, lt_of_lt_of_le j.isLt hk⟩, ?_, Fin.ext rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hj.1, (hsame j i).mpr hj.2⟩
      rw [hhist_eq]
      exact Equiv.apply_symm_apply (toHistEquiv (k + 1)) p
    · -- 第 k 步绝对排名恰为 r
      have hsym : (toHistEquiv n).symm (toHist σ) = σ := Equiv.symm_apply_apply (toHistEquiv n) σ
      rw [hsym]
      have hval := hσ_lt (Fin.last k)
      change σ ⟨k, hk⟩ = r
      have hk_cast : (⟨(Fin.last k).val, lt_of_lt_of_le (Fin.last k).isLt hk⟩ : Fin n) = ⟨k, hk⟩ := rfl
      rw [← hk_cast, hval]
      -- (orderEmbOfFin T) (πp (last k)) = r 因为 T 中小于 r 的元素恰为 A（基数 qk = (πp (last k)).val）
      let T := A ∪ B ∪ {r}
      let eT := T.orderEmbOfFin (hT_card (A, B) hab)
      have hrT : r ∈ T := by simp [T]
      obtain ⟨idx_r, hidx_r⟩ : ∃ idx_r : Fin (k + 1), eT idx_r = r := by
        have hmem : r ∈ Set.range eT := by rw [Finset.range_orderEmbOfFin]; exact hrT
        exact hmem
      have hidx_val : idx_r.val = qk := by
        have hcnt_idx : (Finset.univ.filter fun u : Fin (k + 1) => u < idx_r).card = idx_r.val := by
          have hbij : (Finset.univ.filter fun u : Fin (k + 1) => u < idx_r).card = (Finset.range idx_r.val).card := by
            refine Finset.card_bij (fun u _ => u.val) ?_ ?_ ?_
            · intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu; exact Finset.mem_range.mpr hu
            · intro a _ b _ h; exact Fin.ext h
            · intro m hm; have hm' := Finset.mem_range.mp hm; exact ⟨⟨m, lt_trans hm' idx_r.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'⟩, rfl⟩
          simpa using hbij
        rw [← hcnt_idx]
        have hA_card : A.card = qk := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hab).1).2
        rw [← hA_card]
        refine Finset.card_bij (fun u _ => eT u) ?_ ?_ ?_
        · intro u hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
          have hlt_r : eT u < r := hidx_r ▸ eT.lt_iff_lt.mpr hu
          have hmemT : eT u ∈ A ∪ B ∪ {r} := Finset.orderEmbOfFin_mem T (hT_card (A, B) hab) u
          simp only [Finset.mem_union, Finset.mem_singleton] at hmemT
          rcases hmemT with (hA | hB) | hr_eq
          · exact hA
          · have hB_gt := (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (Finset.mem_product.mp hab).2).1 hB)).2
            exact False.elim (lt_asymm hlt_r hB_gt)
          · exact False.elim (lt_irrefl r (hr_eq ▸ hlt_r))
        · intro a _ b _ h; exact eT.injective h
        · intro y hyA
          have hyT : y ∈ T := by simp [T, hyA]
          have hmem : y ∈ Set.range eT := by rw [Finset.range_orderEmbOfFin]; exact hyT
          obtain ⟨u, hu⟩ := hmem
          have hlt_r : y < r := (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (Finset.mem_product.mp hab).1).1 hyA)).2
          have hu_lt : u < idx_r := eT.lt_iff_lt.mp (by rw [hu, hidx_r]; exact hlt_r)
          exact ⟨u, by simp [hu_lt], hu⟩
      have heq_idx : πp (Fin.last k) = idx_r := Fin.ext (hπp_last.trans hidx_val.symm)
      rw [heq_idx, hidx_r]
  · rintro ⟨⟨A₁, B₁⟩, τ₁⟩ hx₁ ⟨⟨A₂, B₂⟩, τ₂⟩ hx₂ heq
    have hab₁ := (Finset.mem_product.mp hx₁).1
    have hab₂ := (Finset.mem_product.mp hx₂).1
    have hperm_eq : buildPerm (A₁, B₁) hab₁ τ₁ = buildPerm (A₂, B₂) hab₂ τ₂ :=
      toHist_injective n heq
    -- 两者的前缀像集相等
    have hT_eq : A₁ ∪ B₁ ∪ {r} = A₂ ∪ B₂ ∪ {r} := by
      have himg : ∀ (ab : Finset (Fin n) × Finset (Fin n)) (hab : ab ∈ GoodT) τ,
          Finset.univ.image (fun i : Fin (k + 1) => buildPerm ab hab τ ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) =
            ab.1 ∪ ab.2 ∪ {r} := by
        intro ab hab τ
        ext y
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, rfl⟩
          change (if hj : i.val < k + 1 then _ else _) ∈ _
          simp only [i.isLt, ↓reduceDIte]
          exact Finset.orderEmbOfFin_mem _ (hT_card ab hab) _
        · intro hy
          have hmem : y ∈ Set.range ((ab.1 ∪ ab.2 ∪ {r}).orderEmbOfFin (hT_card ab hab)) := by
            rw [Finset.range_orderEmbOfFin]; exact hy
          obtain ⟨u, hu⟩ := hmem
          refine ⟨πp.symm u, ?_⟩
          change (if hj : (πp.symm u).val < k + 1 then _ else _) = y
          simp only [(πp.symm u).isLt, ↓reduceDIte]
          simpa using hu
      rw [← himg (A₁, B₁) hab₁ τ₁, ← himg (A₂, B₂) hab₂ τ₂, hperm_eq]
    have hA_eq : A₁ = A₂ := by
      ext y
      have h1 : y ∈ A₁ ↔ y ∈ A₁ ∪ B₁ ∪ {r} ∧ y < r := by
        constructor
        · intro hy; exact ⟨by simp [hy], (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (Finset.mem_product.mp hab₁).1).1 hy)).2⟩
        · rintro ⟨hyT, hylt⟩
          simp only [Finset.mem_union, Finset.mem_singleton] at hyT
          rcases hyT with (hA | hB) | hr_eq
          · exact hA
          · exact False.elim (lt_asymm hylt (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (Finset.mem_product.mp hab₁).2).1 hB)).2)
          · exact False.elim (lt_irrefl r (hr_eq ▸ hylt))
      have h2 : y ∈ A₂ ↔ y ∈ A₂ ∪ B₂ ∪ {r} ∧ y < r := by
        constructor
        · intro hy; exact ⟨by simp [hy], (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (Finset.mem_product.mp hab₂).1).1 hy)).2⟩
        · rintro ⟨hyT, hylt⟩
          simp only [Finset.mem_union, Finset.mem_singleton] at hyT
          rcases hyT with (hA | hB) | hr_eq
          · exact hA
          · exact False.elim (lt_asymm hylt (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (Finset.mem_product.mp hab₂).2).1 hB)).2)
          · exact False.elim (lt_irrefl r (hr_eq ▸ hylt))
      rw [h1, h2, hT_eq]
    have hB_eq : B₁ = B₂ := by
      ext y
      have h1 : y ∈ B₁ ↔ y ∈ A₁ ∪ B₁ ∪ {r} ∧ r < y := by
        constructor
        · intro hy; exact ⟨by simp [hy], (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (Finset.mem_product.mp hab₁).2).1 hy)).2⟩
        · rintro ⟨hyT, hygt⟩
          simp only [Finset.mem_union, Finset.mem_singleton] at hyT
          rcases hyT with (hA | hB) | hr_eq
          · exact False.elim (lt_asymm hygt (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (Finset.mem_product.mp hab₁).1).1 hA)).2)
          · exact hB
          · exact False.elim (lt_irrefl r (hr_eq ▸ hygt))
      have h2 : y ∈ B₂ ↔ y ∈ A₂ ∪ B₂ ∪ {r} ∧ r < y := by
        constructor
        · intro hy; exact ⟨by simp [hy], (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (Finset.mem_product.mp hab₂).2).1 hy)).2⟩
        · rintro ⟨hyT, hygt⟩
          simp only [Finset.mem_union, Finset.mem_singleton] at hyT
          rcases hyT with (hA | hB) | hr_eq
          · exact False.elim (lt_asymm hygt (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (Finset.mem_product.mp hab₂).1).1 hA)).2)
          · exact hB
          · exact False.elim (lt_irrefl r (hr_eq ▸ hygt))
      rw [h1, h2, hT_eq]
    subst hA_eq; subst hB_eq
    have hτ_eq : τ₁ = τ₂ := by
      ext j
      have hjj : j.val + (k + 1) < n := by have := j.isLt; omega
      have hpe := congrArg (fun σ : Arrival n => σ ⟨j.val + (k + 1), hjj⟩) hperm_eq
      change (if hj : j.val + (k + 1) < k + 1 then _ else _) =
        (if hj : j.val + (k + 1) < k + 1 then _ else _) at hpe
      have hnot : ¬ j.val + (k + 1) < k + 1 := by omega
      simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel] at hpe
      exact congrArg Fin.val ((Finset.orderEmbOfFin _ _).injective hpe)
    rw [hτ_eq]
  · -- 满射性：从纤维中任意满足 σ k = r 的 h 反推出 (A, B, τ)
    intro h hh
    simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hh
    let σ := (toHistEquiv n).symm h
    let T := mkSet h
    let A := T.filter fun y : Fin n => y < r
    let B := T.filter fun y : Fin n => r < y
    have hrT : r ∈ T := by
      simp only [T, mkSet, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨Fin.last k, hh.2⟩
    have hA_card : A.card = qk := by
      have hhk : h ⟨k, hk⟩ = p (Fin.last k) := by
        have := congrFun hh.1 (Fin.last k); simpa [takePref] using this
      have hrel : (toHist σ ⟨k, hk⟩).val = qk := by
        have : toHist σ = h := Equiv.apply_symm_apply (toHistEquiv n) h
        rw [this, hhk]
      rw [← hrel]
      change (T.filter fun y : Fin n => y < r).card =
        (Finset.univ.filter fun j : Fin n => j < ⟨k, hk⟩ ∧ σ j < σ ⟨k, hk⟩).card
      symm
      refine Finset.card_bij (fun j _ => σ j) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        refine Finset.mem_filter.mpr ⟨?_, by rw [← hh.2]; exact hj.2⟩
        simp only [T, mkSet, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨⟨j.val, Nat.lt_succ_of_lt hj.1⟩, rfl⟩
      · intro a _ b _ hab; exact σ.injective hab
      · intro y hy
        simp only [Finset.mem_filter] at hy
        simp only [T, mkSet, Finset.mem_image, Finset.mem_univ, true_and] at hy
        obtain ⟨⟨i, rfl⟩, hylt⟩ := hy
        have hine : i.val ≠ k := fun heq => by
          have : σ ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ = r := by
            have heq' : (⟨i.val, lt_of_lt_of_le i.isLt hk⟩ : Fin n) = ⟨k, hk⟩ := Fin.ext heq
            rw [heq']; exact hh.2
          rw [this] at hylt; exact lt_irrefl r hylt
        refine ⟨⟨i.val, lt_of_lt_of_le i.isLt hk⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨by change i.val < k; have := i.isLt; omega, by rw [hh.2]; exact hylt⟩
    have hT_eq : A ∪ B ∪ {r} = T := by
      ext y
      simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ((⟨hy, _⟩ | ⟨hy, _⟩) | rfl) <;> assumption
      · intro hy
        rcases lt_trichotomy y r with hlt | rfl | hgt
        · exact Or.inl (Or.inl ⟨hy, hlt⟩)
        · exact Or.inr rfl
        · exact Or.inl (Or.inr ⟨hy, hgt⟩)
    have hB_card : B.card = k - qk := by
      have hAB : Disjoint A B := by
        rw [Finset.disjoint_left]; intro y h1 h2
        exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      have hrnot : r ∉ A ∪ B := by
        intro hr; rcases Finset.mem_union.mp hr with h1 | h2
        · exact lt_irrefl r (Finset.mem_filter.mp h1).2
        · exact lt_irrefl r (Finset.mem_filter.mp h2).2
      have htot := hmk_card h
      dsimp only [T] at hT_eq
      rw [← hT_eq, Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr hrnot),
          Finset.card_union_of_disjoint hAB, hA_card, Finset.card_singleton] at htot
      omega
    have hab : (A, B) ∈ GoodT := by
      simp only [GoodT, Finset.mem_product, Finset.mem_powersetCard]
      refine ⟨⟨fun y hy => by simp [S_lt, (Finset.mem_filter.mp hy).2], hA_card⟩,
              ⟨fun y hy => by simp [S_gt, (Finset.mem_filter.mp hy).2], hB_card⟩⟩
    -- 构造后缀排列 τ : Equiv.Perm (Fin (n - (k + 1)))
    let eC := (A ∪ B ∪ {r})ᶜ.orderEmbOfFin (hcompl_card (A, B) hab)
    have hmem_compl : ∀ j : Fin (n - (k + 1)),
        σ ⟨j.val + (k + 1), by have := j.isLt; omega⟩ ∈ (A ∪ B ∪ {r})ᶜ := by
      intro j
      rw [Finset.mem_compl, hT_eq]
      intro hmem
      simp only [T, mkSet, Finset.mem_image, Finset.mem_univ, true_and] at hmem
      obtain ⟨i, hi⟩ := hmem
      have := σ.injective hi
      have hv := congrArg Fin.val this
      dsimp at hv; have := i.isLt; omega
    let τ_fun : Fin (n - (k + 1)) → Fin (n - (k + 1)) := fun j =>
      Classical.choose (show σ ⟨j.val + (k + 1), by have := j.isLt; omega⟩ ∈ Set.range eC by
        rw [Finset.range_orderEmbOfFin]; exact hmem_compl j)
    have hτ_spec : ∀ j : Fin (n - (k + 1)),
        eC (τ_fun j) = σ ⟨j.val + (k + 1), by have := j.isLt; omega⟩ := fun j =>
      Classical.choose_spec (show σ ⟨j.val + (k + 1), by have := j.isLt; omega⟩ ∈ Set.range eC by
        rw [Finset.range_orderEmbOfFin]; exact hmem_compl j)
    let τ : Equiv.Perm (Fin (n - (k + 1))) :=
      Equiv.ofBijective τ_fun ((Fintype.bijective_iff_injective_and_card τ_fun).mpr ⟨by
        intro a b heq
        have h1 := congrArg eC heq
        rw [hτ_spec a, hτ_spec b] at h1
        have hv := congrArg Fin.val (σ.injective h1)
        dsimp at hv; exact Fin.ext (by omega), rfl⟩)
    refine ⟨((A, B), τ), Finset.mem_product.mpr ⟨hab, Finset.mem_univ _⟩, ?_⟩
    -- 证明 buildPerm (A, B) hab τ = σ
    have hσ_eq : buildPerm (A, B) hab τ = σ := by
      -- 两者的前缀同序且集合同为 T，后缀逐点相等
      let σ' := buildPerm (A, B) hab τ
      have hpre_ord : ∀ i j : Fin (k + 1),
          σ' ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ < σ' ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ ↔
          σ ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ < σ ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ := by
        intro i j
        have h1 : σ' ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ < σ' ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ ↔
            πp i < πp j := by
          change (if hj : i.val < k + 1 then _ else _) < (if hj : j.val < k + 1 then _ else _) ↔ _
          simp only [i.isLt, j.isLt, ↓reduceDIte]
          exact ((A ∪ B ∪ {r}).orderEmbOfFin (hT_card (A, B) hab)).lt_iff_lt
        rw [h1]
        -- 由 takePref (k+1) hk (toHist σ) = p = toHist πp 得前缀同序
        have hσ_hist : toHist σ = h := Equiv.apply_symm_apply (toHistEquiv n) h
        let eT_σ := T.orderEmbOfFin (hmk_card h)
        -- 直接通过构造 σ 在 T 上的保序拉回与 πp 相等
        have hpre_same : ∀ u : Fin (k + 1),
            (Finset.univ.filter fun v : Fin (k + 1) => v < u ∧
              σ ⟨v.val, lt_of_lt_of_le v.isLt hk⟩ < σ ⟨u.val, lt_of_lt_of_le u.isLt hk⟩).card =
            (p u).val := by
          intro u
          have hu := congrFun hh.1 u
          rw [← hσ_hist] at hu
          change _ = (p u).val
          rw [← hu]
          change _ = (Finset.univ.filter fun v : Fin n => v < ⟨u.val, _⟩ ∧ σ v < σ ⟨u.val, _⟩).card
          refine Finset.card_bij (fun v _ => ⟨v.val, lt_of_lt_of_le v.isLt hk⟩) ?_ ?_ ?_
          · intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢; exact hv
          · intro a _ b _ h; exact Fin.ext (congrArg (fun x : Fin n => x.val) h)
          · intro v hv
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
            exact ⟨⟨v.val, lt_trans hv.1 u.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv.1, hv.2⟩, Fin.ext rfl⟩
        -- 构造 πσ : Arrival (k+1) 满足 σ i = eT_σ (πσ i)
        let πσ_fun : Fin (k + 1) → Fin (k + 1) := fun u =>
          Classical.choose (show σ ⟨u.val, lt_of_lt_of_le u.isLt hk⟩ ∈ Set.range eT_σ by
            rw [Finset.range_orderEmbOfFin]
            exact Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩)
        have hπσ_spec : ∀ u : Fin (k + 1), eT_σ (πσ_fun u) = σ ⟨u.val, lt_of_lt_of_le u.isLt hk⟩ :=
          fun u => Classical.choose_spec (show σ ⟨u.val, lt_of_lt_of_le u.isLt hk⟩ ∈ Set.range eT_σ by
            rw [Finset.range_orderEmbOfFin]
            exact Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩)
        let πσ : Arrival (k + 1) :=
          Equiv.ofBijective πσ_fun ((Fintype.bijective_iff_injective_and_card πσ_fun).mpr ⟨(by
            intro a b h'
            have := congrArg eT_σ h'
            rw [hπσ_spec a, hπσ_spec b] at this
            exact Fin.ext (congrArg (fun x : Fin n => x.val) (σ.injective this))), rfl⟩)
        have hπσ_eq : πσ = πp := by
          apply toHist_injective (k + 1)
          have hp_eq : toHist πp = p := Equiv.apply_symm_apply (toHistEquiv (k + 1)) p
          rw [hp_eq]
          funext u
          apply Fin.ext
          rw [← hpre_same u]
          change (Finset.univ.filter fun v : Fin (k + 1) => v < u ∧ πσ v < πσ u).card = _
          congr 1; ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have : πσ v < πσ u ↔ σ ⟨v.val, lt_of_lt_of_le v.isLt hk⟩ < σ ⟨u.val, lt_of_lt_of_le u.isLt hk⟩ := by
            rw [← hπσ_spec v, ← hπσ_spec u]
            exact eT_σ.lt_iff_lt.symm
          rw [this]
        rw [← hπσ_eq, ← hπσ_spec i, ← hπσ_spec j]
        exact eT_σ.lt_iff_lt.symm
      ext j
      by_cases hj : j.val < k + 1
      · -- 前缀位置：因为 σ' 与 σ 在前缀上同序且值集均为 T，故逐点相等
        let eT1 := (A ∪ B ∪ {r}).orderEmbOfFin (hT_card (A, B) hab)
        have h1 : σ' j ∈ T := by
          rw [← hT_eq]
          change (if h' : j.val < k + 1 then _ else _) ∈ _
          simp only [hj, ↓reduceDIte]
          exact Finset.orderEmbOfFin_mem _ (hT_card (A, B) hab) _
        have h2 : σ j ∈ T := by
          simp only [T, mkSet, Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨⟨j.val, hj⟩, rfl⟩
        -- 比较 σ' j 与 σ j 在 T 中小于它的元素个数（相等，故值相等）
        have hcnt_eq : (T.filter fun y => y < σ' j).card = (T.filter fun y => y < σ j).card := by
          have hL : (T.filter fun y => y < σ' j).card =
              (Finset.univ.filter fun i : Fin (k + 1) => σ' ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ < σ' j).card := by
            symm
            refine Finset.card_bij (fun i _ => σ' ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) ?_ ?_ ?_
            · intro i hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
              refine ⟨?_, hi⟩
              rw [← hT_eq]
              change (if h' : i.val < k + 1 then _ else _) ∈ _
              simp only [i.isLt, ↓reduceDIte]
              exact Finset.orderEmbOfFin_mem _ (hT_card (A, B) hab) _
            · intro a _ b _ h; exact Fin.ext (congrArg (fun x : Fin n => x.val) (σ'.injective h))
            · intro y hy
              simp only [Finset.mem_filter] at hy
              rw [← hT_eq] at hy
              have hm : y ∈ Set.range eT1 := by rw [Finset.range_orderEmbOfFin]; exact hy.1
              obtain ⟨u, hu⟩ := hm
              have hval : σ' ⟨(πp.symm u).val, lt_of_lt_of_le (πp.symm u).isLt hk⟩ = y := by
                change (if h' : (πp.symm u).val < k + 1 then _ else _) = y
                simp only [(πp.symm u).isLt, ↓reduceDIte]
                have hpi : πp ⟨(πp.symm u).val, (πp.symm u).isLt⟩ = u := by simp
                rw [hpi]
                exact hu
              refine ⟨πp.symm u, ?_, hval⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              rw [hval]; exact hy.2
          have hR : (T.filter fun y => y < σ j).card =
              (Finset.univ.filter fun i : Fin (k + 1) => σ ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ < σ j).card := by
            symm
            refine Finset.card_bij (fun i _ => σ ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) ?_ ?_ ?_
            · intro i hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
              exact ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, hi⟩
            · intro a _ b _ h; exact Fin.ext (congrArg (fun x : Fin n => x.val) (σ.injective h))
            · intro y hy
              simp only [Finset.mem_filter] at hy
              simp only [T, mkSet, Finset.mem_image, Finset.mem_univ, true_and] at hy
              obtain ⟨⟨i, rfl⟩, hlt⟩ := hy
              exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
          rw [hL, hR]
          congr 1; ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact hpre_ord i ⟨j.val, hj⟩
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hss : (T.filter fun y => y < σ' j) ⊂ (T.filter fun y => y < σ j) := by
            rw [Finset.ssubset_iff_of_subset (fun y hy => by
              simp only [Finset.mem_filter] at hy ⊢; exact ⟨hy.1, lt_trans hy.2 hlt⟩)]
            exact ⟨σ' j, Finset.mem_filter.mpr ⟨h1, hlt⟩, by simp⟩
          exact (Finset.card_lt_card hss).ne hcnt_eq
        · have hss : (T.filter fun y => y < σ j) ⊂ (T.filter fun y => y < σ' j) := by
            rw [Finset.ssubset_iff_of_subset (fun y hy => by
              simp only [Finset.mem_filter] at hy ⊢; exact ⟨hy.1, lt_trans hy.2 hgt⟩)]
            exact ⟨σ j, Finset.mem_filter.mpr ⟨h2, hgt⟩, by simp⟩
          exact (Finset.card_lt_card hss).ne hcnt_eq.symm
      · -- 后缀位置：由 τ 的构造直接相等
        apply congrArg Fin.val
        change (if h' : j.val < k + 1 then _ else _) = σ j
        simp only [hj, ↓reduceDIte]
        have hspec := hτ_spec ⟨j.val - (k + 1), by have := j.isLt; omega⟩
        change eC (τ_fun ⟨j.val - (k + 1), _⟩) = σ j
        rw [hspec]
        congr 1; exact Fin.ext (by dsimp; omega)
    rw [hσ_eq]
    exact Equiv.apply_symm_apply (toHistEquiv n) h

/-- 单步条件中位数概率上界（对 K ≤ k < 2m + 1 - K 与 k < K 统一控制）。 -/
private lemma median_cond_bound {m K k p : ℕ} (hK : 1 ≤ K) (hKm : K ≤ m)
    (hk : k < 2 * m + 1 - K) (hp : p ≤ k) :
    ((Nat.choose m p * Nat.choose m (k - p) : ℕ) : ℝ) / (Nat.choose (2 * m + 1) (k + 1) : ℝ) ≤
      max ((K : ℝ) / (2 * m + 1)) (Real.sqrt (5 / (K : ℝ))) := by
  by_cases hvalid : p ≤ m ∧ k - p ≤ m
  · obtain ⟨hpm, hkpm⟩ := hvalid
    have hk_le : k ≤ 2 * m := by omega
    -- 阶乘恒等式：C(m, p) * C(m, k-p) * (2m+1) * C(2m, m) = C(k, p) * C(2m-k, m-p) * (k+1) * C(2m+1, k+1)
    have hid : Nat.choose m p * Nat.choose m (k - p) * (2 * m + 1) * Nat.choose (2 * m) m =
        Nat.choose k p * Nat.choose (2 * m - k) (m - p) * (k + 1) * Nat.choose (2 * m + 1) (k + 1) := by
      have hc1 := Nat.choose_mul_factorial_mul_factorial hpm
      have hc2 := Nat.choose_mul_factorial_mul_factorial hkpm
      have hc3 : Nat.choose (2 * m) m * m.factorial * m.factorial = (2 * m).factorial := by
        have h := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * m)
        rwa [show 2 * m - m = m by omega] at h
      have hc4 := Nat.choose_mul_factorial_mul_factorial hp
      have hc5 : Nat.choose (2 * m - k) (m - p) * (m - p).factorial * (m - (k - p)).factorial =
          (2 * m - k).factorial := by
        have h := Nat.choose_mul_factorial_mul_factorial (by omega : m - p ≤ 2 * m - k)
        rwa [show 2 * m - k - (m - p) = m - (k - p) by omega] at h
      have hc6 : Nat.choose (2 * m + 1) (k + 1) * (k + 1).factorial * (2 * m - k).factorial =
          (2 * m + 1).factorial := by
        have h := Nat.choose_mul_factorial_mul_factorial (by omega : k + 1 ≤ 2 * m + 1)
        rwa [show 2 * m + 1 - (k + 1) = 2 * m - k by omega] at h
      let D := p.factorial * (m - p).factorial * (k - p).factorial * (m - (k - p)).factorial *
        (m.factorial * m.factorial) * ((k + 1).factorial * (2 * m - k).factorial)
      have hD_pos : 0 < D := by positivity
      have hmul : (Nat.choose m p * Nat.choose m (k - p) * (2 * m + 1) * Nat.choose (2 * m) m) * D =
          (Nat.choose k p * Nat.choose (2 * m - k) (m - p) * (k + 1) * Nat.choose (2 * m + 1) (k + 1)) * D := by
        have hL : (Nat.choose m p * Nat.choose m (k - p) * (2 * m + 1) * Nat.choose (2 * m) m) * D =
            (Nat.choose m p * p.factorial * (m - p).factorial) *
            (Nat.choose m (k - p) * (k - p).factorial * (m - (k - p)).factorial) *
            ((2 * m + 1) * (Nat.choose (2 * m) m * m.factorial * m.factorial)) *
            ((k + 1).factorial * (2 * m - k).factorial) := by dsimp [D]; ring
        have hR : (Nat.choose k p * Nat.choose (2 * m - k) (m - p) * (k + 1) * Nat.choose (2 * m + 1) (k + 1)) * D =
            ((k + 1) * (Nat.choose k p * p.factorial * (k - p).factorial)) *
            (Nat.choose (2 * m - k) (m - p) * (m - p).factorial * (m - (k - p)).factorial) *
            (Nat.choose (2 * m + 1) (k + 1) * (k + 1).factorial * (2 * m - k).factorial) *
            (m.factorial * m.factorial) := by dsimp [D]; ring
        rw [hL, hR, hc1, hc2, hc3, hc4, hc5, hc6]
        have hf1 : (2 * m + 1) * (2 * m).factorial = (2 * m + 1).factorial := Nat.factorial_succ (2 * m)
        have hf2 : (k + 1) * k.factorial = (k + 1).factorial := Nat.factorial_succ k
        rw [hf1, hf2]
        ring
      exact Nat.eq_of_mul_eq_mul_right hD_pos hmul
    have hch1_pos : (0 : ℝ) < (Nat.choose (2 * m + 1) (k + 1) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : k + 1 ≤ 2 * m + 1)
    have hch2_pos : (0 : ℝ) < (Nat.choose (2 * m) m : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : m ≤ 2 * m)
    have h2m1_pos : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
    have hratio : ((Nat.choose m p * Nat.choose m (k - p) : ℕ) : ℝ) / (Nat.choose (2 * m + 1) (k + 1) : ℝ) =
        (((Nat.choose k p * Nat.choose (2 * m - k) (m - p) : ℕ) : ℝ) / (Nat.choose (2 * m) m : ℝ)) *
          (((k : ℝ) + 1) / (2 * (m : ℝ) + 1)) := by
      have hidR : ((Nat.choose m p * Nat.choose m (k - p) : ℕ) : ℝ) * (2 * (m : ℝ) + 1) * (Nat.choose (2 * m) m : ℝ) =
          ((Nat.choose k p * Nat.choose (2 * m - k) (m - p) : ℕ) : ℝ) * ((k : ℝ) + 1) * (Nat.choose (2 * m + 1) (k + 1) : ℝ) := by
        exact_mod_cast hid
      have hne1 : (Nat.choose (2 * m + 1) (k + 1) : ℝ) ≠ 0 := ne_of_gt hch1_pos
      have hne2 : (Nat.choose (2 * m) m : ℝ) ≠ 0 := ne_of_gt hch2_pos
      have hne3 : 2 * (m : ℝ) + 1 ≠ 0 := ne_of_gt h2m1_pos
      field_simp
      linarith
    rw [hratio]
    by_cases hkK : k < K
    · -- k < K：由组合单射得 C(k, p) * C(2m - k, m - p) ≤ C(2m, m)，第二因子 ≤ K / (2m + 1)
      have hvand : Nat.choose k p * Nat.choose (2 * m - k) (m - p) ≤ Nat.choose (2 * m) m := by
        let S1 := (Finset.range k).powersetCard p
        let S2 := (Finset.Ico k (2 * m)).powersetCard (m - p)
        let S3 := (Finset.range (2 * m)).powersetCard m
        have hcard12 : (S1 ×ˢ S2).card = Nat.choose k p * Nat.choose (2 * m - k) (m - p) := by
          rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
              Finset.card_range, Nat.card_Ico]
        have hcard3 : S3.card = Nat.choose (2 * m) m := by
          rw [Finset.card_powersetCard, Finset.card_range]
        rw [← hcard12, ← hcard3]
        refine Finset.card_le_card_of_injOn (fun ab => ab.1 ∪ ab.2) ?_ ?_
        · rintro ⟨A, B⟩ hab
          simp only [S1, S2, S3, Finset.mem_coe, Finset.mem_product, Finset.mem_powersetCard] at hab ⊢
          have hdisjAB : Disjoint A B := by
            rw [Finset.disjoint_left]
            intro x hxA hxB
            have h1 := Finset.mem_range.mp (hab.1.1 hxA)
            have h2 := (Finset.mem_Ico.mp (hab.2.1 hxB)).1
            omega
          refine ⟨?_, ?_⟩
          · intro x hx
            rcases Finset.mem_union.mp hx with hxA | hxB
            · exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp (hab.1.1 hxA)) hk_le)
            · exact Finset.mem_range.mpr (Finset.mem_Ico.mp (hab.2.1 hxB)).2
          · rw [Finset.card_union_of_disjoint hdisjAB, hab.1.2, hab.2.2]
            omega
        · rintro ⟨A₁, B₁⟩ h1 ⟨A₂, B₂⟩ h2 heq
          simp only [S1, S2, Finset.mem_coe, Finset.mem_product, Finset.mem_powersetCard] at h1 h2
          dsimp only at heq
          have hA : A₁ = A₂ := by
            ext x
            have h1x : x ∈ A₁ ↔ x ∈ A₁ ∪ B₁ ∧ x < k := by
              constructor
              · intro hx; exact ⟨Finset.mem_union_left _ hx, Finset.mem_range.mp (h1.1.1 hx)⟩
              · rintro ⟨hx, hlt⟩
                rcases Finset.mem_union.mp hx with hxA | hxB
                · exact hxA
                · have := (Finset.mem_Ico.mp (h1.2.1 hxB)).1; omega
            have h2x : x ∈ A₂ ↔ x ∈ A₂ ∪ B₂ ∧ x < k := by
              constructor
              · intro hx; exact ⟨Finset.mem_union_left _ hx, Finset.mem_range.mp (h2.1.1 hx)⟩
              · rintro ⟨hx, hlt⟩
                rcases Finset.mem_union.mp hx with hxA | hxB
                · exact hxA
                · have := (Finset.mem_Ico.mp (h2.2.1 hxB)).1; omega
            rw [h1x, h2x, heq]
          have hB : B₁ = B₂ := by
            ext x
            have h1x : x ∈ B₁ ↔ x ∈ A₁ ∪ B₁ ∧ k ≤ x := by
              constructor
              · intro hx; exact ⟨Finset.mem_union_right _ hx, (Finset.mem_Ico.mp (h1.2.1 hx)).1⟩
              · rintro ⟨hx, hge⟩
                rcases Finset.mem_union.mp hx with hxA | hxB
                · have := Finset.mem_range.mp (h1.1.1 hxA); omega
                · exact hxB
            have h2x : x ∈ B₂ ↔ x ∈ A₂ ∪ B₂ ∧ k ≤ x := by
              constructor
              · intro hx; exact ⟨Finset.mem_union_right _ hx, (Finset.mem_Ico.mp (h2.2.1 hx)).1⟩
              · rintro ⟨hx, hge⟩
                rcases Finset.mem_union.mp hx with hxA | hxB
                · have := Finset.mem_range.mp (h2.1.1 hxA); omega
                · exact hxB
            rw [h1x, h2x, heq]
          exact Prod.ext hA hB
      have hfac1 : (((Nat.choose k p * Nat.choose (2 * m - k) (m - p) : ℕ) : ℝ) / (Nat.choose (2 * m) m : ℝ)) ≤ 1 := by
        rw [div_le_one hch2_pos]
        exact_mod_cast hvand
      have hfac2 : ((k : ℝ) + 1) / (2 * (m : ℝ) + 1) ≤ (K : ℝ) / (2 * (m : ℝ) + 1) := by
        rw [div_le_div_iff_of_pos_right h2m1_pos]
        exact_mod_cast (by omega : k + 1 ≤ K)
      calc (((Nat.choose k p * Nat.choose (2 * m - k) (m - p) : ℕ) : ℝ) / (Nat.choose (2 * m) m : ℝ)) *
              (((k : ℝ) + 1) / (2 * (m : ℝ) + 1))
          ≤ 1 * ((K : ℝ) / (2 * (m : ℝ) + 1)) :=
            mul_le_mul hfac1 hfac2 (by positivity) zero_le_one
        _ = (K : ℝ) / (2 * (m : ℝ) + 1) := one_mul _
        _ ≤ max ((K : ℝ) / (2 * m + 1)) (Real.sqrt (5 / (K : ℝ))) := le_max_left _ _
    · -- K ≤ k < 2m + 1 - K：两段长度均 ≥ K，结合中心二项系数界得 ≤ √(5 / K)
      have hK_le_k : K ≤ k := Nat.le_of_not_lt hkK
      have hK_le_rem : K ≤ 2 * m - k := by omega
      have hfac2 : ((k : ℝ) + 1) / (2 * (m : ℝ) + 1) ≤ 1 := by
        rw [div_le_one h2m1_pos]
        exact_mod_cast (by omega : k + 1 ≤ 2 * m + 1)
      have hprod_le : K * (m + 1) ≤ (k + 1) * (2 * m - k + 1) := by
        have hsub : k + (2 * m - k) = 2 * m := by omega
        zify [hk_le]
        nlinarith
      have hb1 := choose_sq_mul_le_four_pow k p
      have hb2 := choose_sq_mul_le_four_pow (2 * m - k) (m - p)
      have hb3 := four_pow_le_choose_sq m
      have hsq_nat : (Nat.choose k p * Nat.choose (2 * m - k) (m - p)) ^ 2 * (K * (m + 1)) ≤
          (5 * (m + 1)) * (Nat.choose (2 * m) m) ^ 2 := by
        calc (Nat.choose k p * Nat.choose (2 * m - k) (m - p)) ^ 2 * (K * (m + 1))
            ≤ (Nat.choose k p * Nat.choose (2 * m - k) (m - p)) ^ 2 * ((k + 1) * (2 * m - k + 1)) :=
              Nat.mul_le_mul_left _ hprod_le
          _ = ((Nat.choose k p) ^ 2 * (k + 1)) * ((Nat.choose (2 * m - k) (m - p)) ^ 2 * (2 * m - k + 1)) := by
              ring
          _ ≤ 4 ^ k * 4 ^ (2 * m - k) := Nat.mul_le_mul hb1 hb2
          _ = 4 ^ (2 * m) := by rw [← pow_add, show k + (2 * m - k) = 2 * m by omega]
          _ ≤ (4 * m + 1) * (Nat.choose (2 * m) m) ^ 2 := hb3
          _ ≤ (5 * (m + 1)) * (Nat.choose (2 * m) m) ^ 2 := Nat.mul_le_mul_right _ (by omega)
      have hsq_nat2 : (Nat.choose k p * Nat.choose (2 * m - k) (m - p)) ^ 2 * K ≤
          5 * (Nat.choose (2 * m) m) ^ 2 := by
        have hrew : ((Nat.choose k p * Nat.choose (2 * m - k) (m - p)) ^ 2 * K) * (m + 1) ≤
            (5 * (Nat.choose (2 * m) m) ^ 2) * (m + 1) := by
          linarith
        exact Nat.le_of_mul_le_mul_right hrew (Nat.succ_pos m)
      have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
      have hsq_real : (((Nat.choose k p * Nat.choose (2 * m - k) (m - p) : ℕ) : ℝ) /
          (Nat.choose (2 * m) m : ℝ)) ^ 2 ≤ 5 / (K : ℝ) := by
        rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hch2_pos) hK_pos]
        exact_mod_cast hsq_nat2
      have hfac1 : (((Nat.choose k p * Nat.choose (2 * m - k) (m - p) : ℕ) : ℝ) /
          (Nat.choose (2 * m) m : ℝ)) ≤ Real.sqrt (5 / (K : ℝ)) :=
        Real.le_sqrt_of_sq_le hsq_real
      calc (((Nat.choose k p * Nat.choose (2 * m - k) (m - p) : ℕ) : ℝ) / (Nat.choose (2 * m) m : ℝ)) *
              (((k : ℝ) + 1) / (2 * (m : ℝ) + 1))
          ≤ Real.sqrt (5 / (K : ℝ)) * 1 :=
            mul_le_mul hfac1 hfac2 (by positivity) (Real.sqrt_nonneg _)
        _ = Real.sqrt (5 / (K : ℝ)) := mul_one _
        _ ≤ max ((K : ℝ) / (2 * m + 1)) (Real.sqrt (5 / (K : ℝ))) := le_max_right _ _
  · -- 若 p > m 或 k - p > m，则对应二项系数为 0，左端直接为 0
    have hzero : Nat.choose m p * Nat.choose m (k - p) = 0 := by
      by_cases hpm : p ≤ m
      · have hgt : m < k - p := by omega
        rw [Nat.choose_eq_zero_of_lt hgt, mul_zero]
      · have hgt : m < p := by omega
        rw [Nat.choose_eq_zero_of_lt hgt, zero_mul]
    rw [hzero, Nat.cast_zero, zero_div]
    exact le_trans (by positivity) (le_max_left _ _)

/-- 固定位置与绝对排名：满足 σ idx = r 的排列恰好有 (n - 1)! 个。 -/
private lemma card_perm_apply_eq {n : ℕ} (idx r : Fin n) :
    (Finset.univ.filter fun σ : Arrival n => σ idx = r).card = (n - 1).factorial := by
  have hsame : ∀ r₁ r₂ : Fin n,
      (Finset.univ.filter fun σ : Arrival n => σ idx = r₁).card =
      (Finset.univ.filter fun σ : Arrival n => σ idx = r₂).card := by
    intro r₁ r₂
    refine Finset.card_bij (fun σ _ => σ.trans (Equiv.swap r₁ r₂)) ?_ ?_ ?_
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      simp [hσ]
    · intro a _ b _ hab
      ext x
      have := congrArg (fun τ : Arrival n => (Equiv.swap r₁ r₂) (τ x)) hab
      have h' : a x = b x := by simpa using this
      exact congrArg Fin.val h'
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      refine ⟨σ.trans (Equiv.swap r₁ r₂), ?_, ?_⟩
      · simp [hσ]
      · ext x; simp
  have hsum : ∑ r' : Fin n, (Finset.univ.filter fun σ : Arrival n => σ idx = r').card = n.factorial := by
    have hpart : (Finset.univ : Finset (Arrival n)) =
        Finset.univ.biUnion (fun r' : Fin n => Finset.univ.filter fun σ : Arrival n => σ idx = r') := by
      ext σ; simp
    have hdisj : Set.PairwiseDisjoint (Set.univ : Set (Fin n))
        (fun r' : Fin n => Finset.univ.filter fun σ : Arrival n => σ idx = r') := by
      intro a _ b _ hab
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro σ h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hab (h1.symm.trans h2)
    have hc : (Finset.univ : Finset (Arrival n)).card = n.factorial := by
      rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    rw [← hc]
    conv_rhs => rw [hpart]
    rw [Finset.card_biUnion (fun a _ b _ hab => hdisj (Set.mem_univ a) (Set.mem_univ b) hab)]
  have hcongr : ∑ r' : Fin n, (Finset.univ.filter fun σ : Arrival n => σ idx = r').card =
      n * (Finset.univ.filter fun σ : Arrival n => σ idx = r).card := by
    rw [Finset.sum_congr rfl (fun r' _ => hsame r' r), Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
  rw [hcongr] at hsum
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (by have := r.isLt; omega)
  have hfac : n * (n - 1).factorial = n.factorial := by
    cases n with
    | zero => omega
    | succ m => simp [Nat.factorial_succ]
  rw [← hfac] at hsum
  exact Nat.eq_of_mul_eq_mul_left hn_pos hsum

/-- 对任意适应策略与 m ≥ 4，选中位数的成功概率不超过 2*√m/(2m+1) + √(5/√m)。 -/
private lemma median_upper_bound {m : ℕ} (hm : 4 ≤ m) (s : Rule (2 * m + 1)) (hs : Adapted s) :
    (successProb 1 (Median (2 * m + 1)) s : ℝ) ≤
      2 * ((Nat.sqrt m : ℝ) / (2 * (m : ℝ) + 1)) + Real.sqrt (5 / (Nat.sqrt m : ℝ)) := by
  classical
  let n : ℕ := 2 * m + 1
  let K : ℕ := Nat.sqrt m
  have hK1 : 1 ≤ K := by
    have : 2 ≤ K := by
      rw [Nat.le_sqrt]
      omega
    omega
  have hKm : K ≤ m := Nat.sqrt_le_self m
  have hK_lt_n : K < n := by omega
  let rMed : Fin n := ⟨m, by omega⟩
  -- 将成功事件转移到 Hist n 上，并按首次接受位置 idx < n - K（早期）或 ≥ n - K（晚期）分解
  let W : Finset (Hist n) := Finset.univ.filter fun h : Hist n =>
    Median n (chosenRanks 1 s ((toHistEquiv n).symm h))
  have hprob_eq : (successProb 1 (Median n) s : ℝ) = (W.card : ℝ) / (n.factorial : ℝ) := by
    unfold successProb
    have hcard : (Finset.univ.filter fun σ : Arrival n => Median n (chosenRanks 1 s σ)).card = W.card := by
      refine Finset.card_bij (fun σ _ => toHistEquiv n σ) ?_ ?_ ?_
      · intro σ hσ
        simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        simpa using hσ
      · intro a _ b _ hab; exact (toHistEquiv n).injective hab
      · intro h hh
        simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at hh
        exact ⟨(toHistEquiv n).symm h, by simp [hh], by simp⟩
    rw [hcard]
    push_cast
    rfl
  let W_late : Finset (Hist n) := Finset.univ.filter fun h : Hist n =>
    ∃ idx : Fin n, n - K ≤ idx.val ∧ (toHistEquiv n).symm h idx = rMed
  let FirstAt (k : ℕ) (hk : k < n) (p : Pref (k + 1)) : Prop :=
    ∃ h ∈ fiber hk p, ruleOnHist s h ⟨k, hk⟩ = true ∧
      ∀ j : Fin n, j < ⟨k, hk⟩ → ruleOnHist s h j = false
  have hFirstAt_all : ∀ {k : ℕ} (hk : k < n) (p : Pref (k + 1)),
      FirstAt k hk p → ∀ h ∈ fiber hk p, ruleOnHist s h ⟨k, hk⟩ = true ∧
        ∀ j : Fin n, j < ⟨k, hk⟩ → ruleOnHist s h j = false := by
    intro k hk p ⟨h₀, hh₀, ht₀, hp₀⟩ h hh
    simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hh₀ hh
    have hpre : ∀ i : Fin n, i ≤ ⟨k, hk⟩ → h i = h₀ i := by
      intro i hi
      have hilt : i.val < k + 1 := Nat.lt_succ_of_le hi
      have h1 := congrFun hh ⟨i.val, hilt⟩
      have h2 := congrFun hh₀ ⟨i.val, hilt⟩
      simpa [takePref] using h1.trans h2.symm
    refine ⟨?_, fun j hj => ?_⟩
    · rw [ruleOnHist_eq_of_prefix hs hpre]; exact ht₀
    · rw [ruleOnHist_eq_of_prefix hs (fun i hij => hpre i (le_trans hij (le_of_lt hj)))]
      exact hp₀ j hj
  let W_early : Finset (Hist n) :=
    (Finset.range (n - K)).biUnion fun k =>
      if hk : k < n then
        (Finset.univ.filter (FirstAt k hk)).biUnion fun p =>
          (fiber hk p).filter fun h => (toHistEquiv n).symm h ⟨k, hk⟩ = rMed
      else ∅
  have hW_sub : W ⊆ W_early ∪ W_late := by
    intro h hh
    simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at hh
    obtain ⟨r, hr_eq, hr_med⟩ := hh
    have hr_is_med : r = rMed := Fin.ext (by change r.val = m; omega)
    subst hr_is_med
    obtain ⟨idx, hsk, hprev, hσk⟩ := (chosenRanks_one_eq_singleton_iff s ((toHistEquiv n).symm h) rMed).mp hr_eq
    rw [Finset.mem_union]
    by_cases hlt : idx.val < n - K
    · left
      simp only [W_early, Finset.mem_biUnion, Finset.mem_range]
      refine ⟨idx.val, hlt, ?_⟩
      rw [dif_pos idx.isLt]
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨takePref (idx.val + 1) idx.isLt h, ?_, ?_, ?_⟩
      · exact ⟨h, by simp [fiber], hsk, hprev⟩
      · simp [fiber]
      · exact hσk
    · right
      simp only [W_late, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨idx, Nat.le_of_not_lt hlt, hσk⟩
  -- 估计晚期概率：|W_late| ≤ K * (n - 1)!
  have hlate_card : W_late.card ≤ K * (n - 1).factorial := by
    have hsub : W_late ⊆ (Finset.univ.filter fun idx : Fin n => n - K ≤ idx.val).biUnion
        (fun idx => Finset.univ.filter fun h : Hist n => (toHistEquiv n).symm h idx = rMed) := by
      intro h hh
      simp only [W_late, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hh ⊢
      obtain ⟨idx, hge, heq⟩ := hh
      exact ⟨idx, hge, heq⟩
    have hterm_card : ∀ idx : Fin n,
        (Finset.univ.filter fun h : Hist n => (toHistEquiv n).symm h idx = rMed).card = (n - 1).factorial := by
      intro idx
      rw [← card_perm_apply_eq idx rMed]
      refine Finset.card_bij (fun h _ => (toHistEquiv n).symm h) ?_ ?_ ?_
      · intro h hh; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢; exact hh
      · intro a _ b _ hab; exact (toHistEquiv n).symm.injective hab
      · intro σ hσ; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
        exact ⟨toHistEquiv n σ, by simp [hσ], by simp⟩
    have hidx_card : (Finset.univ.filter fun idx : Fin n => n - K ≤ idx.val).card = K := by
      have hbij : (Finset.univ.filter fun idx : Fin n => n - K ≤ idx.val).card = (Finset.range K).card := by
        refine Finset.card_bij (fun idx _ => idx.val - (n - K)) ?_ ?_ ?_
        · intro idx hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact Finset.mem_range.mpr (by have := idx.isLt; omega)
        · intro a ha b hb hab
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          exact Fin.ext (by omega)
        · intro t ht
          have ht' := Finset.mem_range.mp ht
          exact ⟨⟨t + (n - K), by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega, by dsimp; omega⟩
      simpa using hbij
    calc W_late.card
        ≤ ((Finset.univ.filter fun idx : Fin n => n - K ≤ idx.val).biUnion
            (fun idx => Finset.univ.filter fun h : Hist n => (toHistEquiv n).symm h idx = rMed)).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ idx ∈ Finset.univ.filter (fun idx : Fin n => n - K ≤ idx.val),
            (Finset.univ.filter fun h : Hist n => (toHistEquiv n).symm h idx = rMed).card :=
          Finset.card_biUnion_le
      _ = ∑ _idx ∈ Finset.univ.filter (fun idx : Fin n => n - K ≤ idx.val), (n - 1).factorial :=
          Finset.sum_congr rfl fun idx _ => hterm_card idx
      _ = K * (n - 1).factorial := by rw [Finset.sum_const, hidx_card, smul_eq_mul]
  -- 估计早期概率：对每个 (k, p) 使用条件概率上界 B，并对互斥纤维求和 ≤ n!
  let B : ℝ := max ((K : ℝ) / (2 * m + 1)) (Real.sqrt (5 / (K : ℝ)))
  have hB_nn : 0 ≤ B := le_trans (by positivity) (le_max_left _ _)
  have hcond_le : ∀ (k : ℕ) (hk : k < n - K) (p : Pref (k + 1)),
      (((fiber (by omega : k < n) p).filter fun h =>
          (toHistEquiv n).symm h ⟨k, by omega⟩ = rMed).card : ℝ) ≤
        B * ((fiber (by omega : k < n) p).card : ℝ) := by
    intro k hk p
    have hkn : k < n := by omega
    have hnum := card_fiber_absRank_eq hkn p rMed
    have hfib := card_fiber hkn p
    let qk : ℕ := (p (Fin.last k)).val
    have hqk_le : qk ≤ k := Nat.le_of_lt_succ (p (Fin.last k)).isLt
    have hmed_eq : n - 1 - rMed.val = m := by dsimp [rMed, n]; omega
    have hfac_eq : Nat.choose n (k + 1) * (k + 1).factorial * (n - (k + 1)).factorial = n.factorial :=
      Nat.choose_mul_factorial_mul_factorial hkn
    -- 将比值化为 C(m, qk) * C(m, k - qk) / C(2m + 1, k + 1)
    have hratio_eq : (((fiber hkn p).filter fun h => (toHistEquiv n).symm h ⟨k, hkn⟩ = rMed).card : ℝ) /
        ((fiber hkn p).card : ℝ) =
        ((Nat.choose m qk * Nat.choose m (k - qk) : ℕ) : ℝ) / (Nat.choose (2 * m + 1) (k + 1) : ℝ) := by
      have hfib_pos : (0 : ℝ) < ((fiber hkn p).card : ℝ) := by
        have hne : (fiber hkn p).card ≠ 0 := fun h0 => by
          rw [h0, zero_mul] at hfib; exact (Nat.factorial_pos n).ne hfib
        exact_mod_cast Nat.pos_of_ne_zero hne
      have hch_pos : (0 : ℝ) < (Nat.choose (2 * m + 1) (k + 1) : ℝ) := by
        exact_mod_cast Nat.choose_pos (by omega : k + 1 ≤ 2 * m + 1)
      rw [div_eq_div_iff (ne_of_gt hfib_pos) (ne_of_gt hch_pos)]
      have hnat_eq : ((fiber hkn p).filter fun h => (toHistEquiv n).symm h ⟨k, hkn⟩ = rMed).card *
            Nat.choose (2 * m + 1) (k + 1) * (k + 1).factorial =
          (Nat.choose m qk * Nat.choose m (k - qk)) * (fiber hkn p).card * (k + 1).factorial := by
        rw [hnum, hmed_eq]
        change Nat.choose m qk * Nat.choose m (k - qk) * (n - (k + 1)).factorial *
            Nat.choose n (k + 1) * (k + 1).factorial =
          Nat.choose m qk * Nat.choose m (k - qk) * (fiber hkn p).card * (k + 1).factorial
        calc Nat.choose m qk * Nat.choose m (k - qk) * (n - (k + 1)).factorial *
                Nat.choose n (k + 1) * (k + 1).factorial
            = Nat.choose m qk * Nat.choose m (k - qk) *
                (Nat.choose n (k + 1) * (k + 1).factorial * (n - (k + 1)).factorial) := by ring
          _ = Nat.choose m qk * Nat.choose m (k - qk) * n.factorial := by rw [hfac_eq]
          _ = Nat.choose m qk * Nat.choose m (k - qk) * ((fiber hkn p).card * (k + 1).factorial) := by
              rw [hfib]
          _ = Nat.choose m qk * Nat.choose m (k - qk) * (fiber hkn p).card * (k + 1).factorial := by ring
      have hnat_eq2 : ((fiber hkn p).filter fun h => (toHistEquiv n).symm h ⟨k, hkn⟩ = rMed).card *
            Nat.choose (2 * m + 1) (k + 1) =
          (Nat.choose m qk * Nat.choose m (k - qk)) * (fiber hkn p).card :=
        Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos _) hnat_eq
      exact_mod_cast hnat_eq2
    have hfib_pos : (0 : ℝ) < ((fiber hkn p).card : ℝ) := by
      have hne : (fiber hkn p).card ≠ 0 := fun h0 => by
        rw [h0, zero_mul] at hfib; exact (Nat.factorial_pos n).ne hfib
      exact_mod_cast Nat.pos_of_ne_zero hne
    rw [← div_le_iff₀ hfib_pos, hratio_eq]
    exact median_cond_bound hK1 hKm hk hqk_le
  -- 所有 FirstAt k hk p 对应的纤维互不相交，故其基数和 ≤ n!
  have hfib_sum_le : (∑ k ∈ Finset.range (n - K),
      if hk : k < n then ∑ p ∈ Finset.univ.filter (FirstAt k hk), (fiber hk p).card else 0) ≤
      n.factorial := by
    let block (k : ℕ) : Finset (Hist n) :=
      if hk : k < n then (Finset.univ.filter (FirstAt k hk)).biUnion (fun p => fiber hk p) else ∅
    have hblock_card : ∀ k ∈ Finset.range (n - K),
        (block k).card = if hk : k < n then ∑ p ∈ Finset.univ.filter (FirstAt k hk), (fiber hk p).card else 0 := by
      intro k _
      dsimp only [block]
      split_ifs with hk
      · rw [Finset.card_biUnion]
        intro p₁ _ p₂ _ hne
        dsimp [Function.onFun]
        rw [Finset.disjoint_left]
        intro h h1 h2
        simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact hne (h1.symm.trans h2)
      · simp
    have hblocks_disj : Set.PairwiseDisjoint (Finset.range (n - K) : Set ℕ) block := by
      intro k₁ hk₁ k₂ hk₂ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro h h1 h2
      have hk1 : k₁ < n := by have := Finset.mem_range.mp hk₁; omega
      have hk2 : k₂ < n := by have := Finset.mem_range.mp hk₂; omega
      simp only [block, hk1, hk2, ↓reduceDIte, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
        true_and] at h1 h2
      obtain ⟨p₁, hp₁, hfib₁⟩ := h1
      obtain ⟨p₂, hp₂, hfib₂⟩ := h2
      have hact₁ := hFirstAt_all hk1 p₁ hp₁ h hfib₁
      have hact₂ := hFirstAt_all hk2 p₂ hp₂ h hfib₂
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hfalse := hact₂.2 ⟨k₁, hk1⟩ hlt
        rw [hact₁.1] at hfalse; cases hfalse
      · have hfalse := hact₁.2 ⟨k₂, hk2⟩ hgt
        rw [hact₂.1] at hfalse; cases hfalse
    have htot : (∑ k ∈ Finset.range (n - K),
        if hk : k < n then ∑ p ∈ Finset.univ.filter (FirstAt k hk), (fiber hk p).card else 0) =
        ((Finset.range (n - K)).biUnion block).card := by
      rw [Finset.card_biUnion hblocks_disj]
      exact Finset.sum_congr rfl fun k hk => (hblock_card k hk).symm
    rw [htot]
    calc ((Finset.range (n - K)).biUnion block).card
        ≤ (Finset.univ : Finset (Hist n)).card := Finset.card_le_univ _
      _ = n.factorial := by rw [Finset.card_univ, card_hist]
  have hearly_le : (W_early.card : ℝ) ≤ B * (n.factorial : ℝ) := by
    have hcard1 : (W_early.card : ℝ) ≤
        ∑ k ∈ Finset.range (n - K),
          if hk : k < n then
            ∑ p ∈ Finset.univ.filter (FirstAt k hk),
              (((fiber hk p).filter fun h => (toHistEquiv n).symm h ⟨k, hk⟩ = rMed).card : ℝ)
          else 0 := by
      have hnat : W_early.card ≤ ∑ k ∈ Finset.range (n - K),
          if hk : k < n then
            ∑ p ∈ Finset.univ.filter (FirstAt k hk),
              ((fiber hk p).filter fun h => (toHistEquiv n).symm h ⟨k, hk⟩ = rMed).card
          else 0 := by
        refine le_trans Finset.card_biUnion_le ?_
        refine Finset.sum_le_sum fun k _ => ?_
        split_ifs with hk
        · exact Finset.card_biUnion_le
        · simp
      have hR : (W_early.card : ℝ) ≤ ((∑ k ∈ Finset.range (n - K),
          if hk : k < n then
            ∑ p ∈ Finset.univ.filter (FirstAt k hk),
              ((fiber hk p).filter fun h => (toHistEquiv n).symm h ⟨k, hk⟩ = rMed).card
          else 0 : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at hR
      convert hR using 2 with k
      split_ifs <;> simp
    have hcard2 : (∑ k ∈ Finset.range (n - K),
          if hk : k < n then
            ∑ p ∈ Finset.univ.filter (FirstAt k hk),
              (((fiber hk p).filter fun h => (toHistEquiv n).symm h ⟨k, hk⟩ = rMed).card : ℝ)
          else 0) ≤
        B * ((∑ k ∈ Finset.range (n - K),
          if hk : k < n then ∑ p ∈ Finset.univ.filter (FirstAt k hk), (fiber hk p).card else 0 : ℕ) : ℝ) := by
      rw [Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      have hk_lt : k < n - K := Finset.mem_range.mp hk
      have hkn : k < n := by omega
      simp only [hkn, ↓reduceDIte, Nat.cast_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun p _ => hcond_le k hk_lt p
    exact le_trans hcard1 (le_trans hcard2 (mul_le_mul_of_nonneg_left (by exact_mod_cast hfib_sum_le) hB_nn))
  -- 合并早期与晚期估计
  have hW_card : (W.card : ℝ) ≤ (W_early.card : ℝ) + (W_late.card : ℝ) := by
    exact_mod_cast le_trans (Finset.card_le_card hW_sub) (Finset.card_union_le _ _)
  have hnf_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hlate_div : (W_late.card : ℝ) / (n.factorial : ℝ) ≤ (K : ℝ) / (2 * (m : ℝ) + 1) := by
    have h1 : (W_late.card : ℝ) ≤ (K : ℝ) * ((n - 1).factorial : ℝ) := by exact_mod_cast hlate_card
    have hfac : (n : ℝ) * ((n - 1).factorial : ℝ) = (n.factorial : ℝ) := by
      have : n * (n - 1).factorial = n.factorial := by
        dsimp [n]; exact Nat.factorial_succ (2 * m)
      exact_mod_cast this
    have hn_pos : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
    rw [div_le_div_iff₀ hnf_pos hn_pos]
    have hn_eq : (n : ℝ) = 2 * (m : ℝ) + 1 := by dsimp [n]; push_cast; ring
    rw [← hn_eq, ← hfac]
    nlinarith
  have hearly_div : (W_early.card : ℝ) / (n.factorial : ℝ) ≤ B := by
    rw [div_le_iff₀ hnf_pos]
    exact hearly_le
  have hB_le : B ≤ (K : ℝ) / (2 * (m : ℝ) + 1) + Real.sqrt (5 / (K : ℝ)) := by
    dsimp [B]
    exact max_le (le_add_of_nonneg_right (Real.sqrt_nonneg _)) (le_add_of_nonneg_left (by positivity))
  rw [hprob_eq]
  calc (W.card : ℝ) / (n.factorial : ℝ)
      ≤ ((W_early.card : ℝ) + (W_late.card : ℝ)) / (n.factorial : ℝ) :=
        div_le_div_of_nonneg_right hW_card (le_of_lt hnf_pos)
    _ = (W_early.card : ℝ) / (n.factorial : ℝ) + (W_late.card : ℝ) / (n.factorial : ℝ) := add_div _ _ _
    _ ≤ B + (K : ℝ) / (2 * (m : ℝ) + 1) := add_le_add hearly_div hlate_div
    _ ≤ ((K : ℝ) / (2 * (m : ℝ) + 1) + Real.sqrt (5 / (K : ℝ))) + (K : ℝ) / (2 * (m : ℝ) + 1) :=
        add_le_add hB_le le_rfl
    _ = 2 * ((K : ℝ) / (2 * (m : ℝ) + 1)) + Real.sqrt (5 / (K : ℝ)) := by ring

private lemma part3_median_tendsto_zero :
    Tendsto (fun m : ℕ => optValue 1 (Median (2 * m + 1))) atTop (𝓝 0) := by
  -- 用夹逼定理：0 ≤ optValue 1 (Median (2m+1)) ≤ 2 * √m/(2m+1) + √(5/√m) → 0
  have hnonneg : ∀ m : ℕ, 0 ≤ optValue 1 (Median (2 * m + 1)) := by
    intro m
    unfold optValue
    let s₀ : Rule (2 * m + 1) := fun _ _ => false
    have hs₀ : Adapted s₀ := fun _ _ _ _ => rfl
    have hbdd : BddAbove ((fun s : Rule (2 * m + 1) => (successProb 1 (Median (2 * m + 1)) s : ℝ)) ''
        {s | Adapted s}) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨s, _, rfl⟩
      unfold successProb
      have hle : (Finset.univ.filter fun σ : Arrival (2 * m + 1) =>
          Median (2 * m + 1) (chosenRanks 1 s σ)).card ≤ (2 * m + 1).factorial := by
        calc _ ≤ (Finset.univ : Finset (Arrival (2 * m + 1))).card := Finset.card_filter_le _ _
          _ = (2 * m + 1).factorial := by rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
      have hpos : (0 : ℚ) < ((2 * m + 1).factorial : ℚ) := by exact_mod_cast Nat.factorial_pos _
      have hq : ((Finset.univ.filter fun σ : Arrival (2 * m + 1) =>
          Median (2 * m + 1) (chosenRanks 1 s σ)).card : ℚ) / ((2 * m + 1).factorial : ℚ) ≤ 1 := by
        rw [div_le_one hpos]; exact_mod_cast hle
      dsimp only
      exact_mod_cast hq
    have h0 : (0 : ℝ) ≤ (successProb 1 (Median (2 * m + 1)) s₀ : ℝ) := by
      unfold successProb; positivity
    exact le_trans h0 (le_csSup hbdd ⟨s₀, hs₀, rfl⟩)
  have hupper : ∀ᶠ m : ℕ in atTop,
      optValue 1 (Median (2 * m + 1)) ≤
        2 * ((Nat.sqrt m : ℝ) / (2 * (m : ℝ) + 1)) + Real.sqrt (5 / (Nat.sqrt m : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop 4] with m hm
    unfold optValue
    have hne : ((fun s : Rule (2 * m + 1) => (successProb 1 (Median (2 * m + 1)) s : ℝ)) ''
        {s | Adapted s}).Nonempty := ⟨_, ⟨fun _ _ => false, fun _ _ _ _ => rfl, rfl⟩⟩
    refine csSup_le hne ?_
    rintro _ ⟨s, hs, rfl⟩
    exact median_upper_bound hm s hs
  have hsqrt_atTop : Tendsto (fun m : ℕ => (Nat.sqrt m : ℝ)) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨(Nat.ceil (max b 0)) ^ 2, fun m hm => ?_⟩
    have h1 : Nat.ceil (max b 0) ≤ Nat.sqrt m := by
      rw [Nat.le_sqrt]
      simpa [sq] using hm
    have h2 : max b 0 ≤ (Nat.ceil (max b 0) : ℝ) := Nat.le_ceil _
    exact le_trans (le_max_left b 0) (le_trans h2 (by exact_mod_cast h1))
  have hinv_zero : Tendsto (fun m : ℕ => (Nat.sqrt m : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hsqrt_atTop
  have hterm1 : Tendsto (fun m : ℕ => 2 * ((Nat.sqrt m : ℝ) / (2 * (m : ℝ) + 1))) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun m => by positivity) ?_
      (by simpa using hinv_zero.const_mul (2 : ℝ))
    filter_upwards [Filter.eventually_ge_atTop 4] with m hm
    have hK_pos : (0 : ℝ) < (Nat.sqrt m : ℝ) := by
      have : 2 ≤ Nat.sqrt m := by rw [Nat.le_sqrt]; omega
      exact_mod_cast (by omega : 0 < Nat.sqrt m)
    have hsq : (Nat.sqrt m : ℝ) ^ 2 ≤ 2 * (m : ℝ) + 1 := by
      have h1 : Nat.sqrt m * Nat.sqrt m ≤ m := Nat.sqrt_le m
      have h1R : (Nat.sqrt m : ℝ) * (Nat.sqrt m : ℝ) ≤ (m : ℝ) := by exact_mod_cast h1
      nlinarith
    have hdiv : (Nat.sqrt m : ℝ) / (2 * (m : ℝ) + 1) ≤ (Nat.sqrt m : ℝ)⁻¹ := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (m : ℝ) + 1)]
      have h1 : (Nat.sqrt m : ℝ) * (Nat.sqrt m : ℝ)⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hK_pos)
      calc (Nat.sqrt m : ℝ)
          = (Nat.sqrt m : ℝ)⁻¹ * (Nat.sqrt m : ℝ) ^ 2 := by
            rw [sq, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hK_pos), one_mul]
        _ ≤ (Nat.sqrt m : ℝ)⁻¹ * (2 * (m : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
    linarith
  have hterm2 : Tendsto (fun m : ℕ => Real.sqrt (5 / (Nat.sqrt m : ℝ))) atTop (𝓝 0) := by
    have hinner : Tendsto (fun m : ℕ => 5 / (Nat.sqrt m : ℝ)) atTop (𝓝 0) := by
      have := hinv_zero.const_mul (5 : ℝ)
      simpa [div_eq_mul_inv] using this
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hinner
  have hsum : Tendsto (fun m : ℕ =>
      2 * ((Nat.sqrt m : ℝ) / (2 * (m : ℝ) + 1)) + Real.sqrt (5 / (Nat.sqrt m : ℝ))) atTop (𝓝 0) := by
    simpa using hterm1.add hterm2
  exact squeeze_zero' (Eventually.of_forall hnonneg) hupper hsum

/-! ### 5. 结论 4：两次选择同时选出最好和最差的最优成功概率趋于 e⁻² -/

/-- 调和尾和 H_tail n k = ∑_{j=k}^{n-1} 1 / (j - 1)（要求 k ≥ 2）。 -/
private def H_tail (n k : ℕ) : ℚ :=
  ∑ j ∈ Finset.Ico k n, (1 : ℚ) / ((j : ℚ) - 1)

private lemma H_tail_self (n : ℕ) : H_tail n n = 0 := by
  simp [H_tail]

private lemma H_tail_nonneg {n k : ℕ} (hk : 2 ≤ k) : 0 ≤ H_tail n k := by
  unfold H_tail
  refine Finset.sum_nonneg fun j hj => ?_
  have hj2 : 2 ≤ j := le_trans hk (Finset.mem_Ico.mp hj).1
  have h1 : (2 : ℚ) ≤ j := by exact_mod_cast hj2
  exact div_nonneg zero_le_one (by linarith)

private lemma H_tail_succ {n k : ℕ} (hkn : k < n) :
    H_tail n k = 1 / ((k : ℚ) - 1) + H_tail n (k + 1) := by
  unfold H_tail
  exact Finset.sum_eq_sum_Ico_succ_bot hkn (fun j => (1 : ℚ) / ((j : ℚ) - 1))

private lemma H_tail_antitone {n k₁ k₂ : ℕ} (hk1 : 2 ≤ k₁) (hle : k₁ ≤ k₂) :
    H_tail n k₂ ≤ H_tail n k₁ := by
  unfold H_tail
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left hle) ?_
  intro j hj _
  have hj2 : 2 ≤ j := le_trans hk1 (Finset.mem_Ico.mp hj).1
  have h1 : (2 : ℚ) ≤ j := by exact_mod_cast hj2
  exact div_nonneg zero_le_one (by linarith)

/-- 阈值 rStar n：满足 2 ≤ r < n 且 H_tail n r ≥ 1 的最大整数 r。 -/
private def rStar (n : ℕ) : ℕ :=
  ((Finset.Ico 2 n).filter fun r => (1 : ℚ) ≤ H_tail n r).sup id

private lemma rStar_spec {n : ℕ} (hn : 6 ≤ n) :
    3 ≤ rStar n ∧ rStar n < n ∧ (1 : ℚ) ≤ H_tail n (rStar n) ∧ H_tail n (rStar n + 1) < 1 := by
  let S := (Finset.Ico 2 n).filter fun r => (1 : ℚ) ≤ H_tail n r
  have h3_mem : 3 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have hsub : ({3, 4, 5} : Finset ℕ) ⊆ Finset.Ico 3 n := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Finset.mem_Ico]
      rcases hx with rfl | rfl | rfl <;> omega
    have hsum_le : (∑ j ∈ ({3, 4, 5} : Finset ℕ), (1 : ℚ) / ((j : ℚ) - 1)) ≤ H_tail n 3 := by
      unfold H_tail
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun j hj _ => ?_
      have hj3 : 3 ≤ j := (Finset.mem_Ico.mp hj).1
      have : (3 : ℚ) ≤ j := by exact_mod_cast hj3
      exact div_nonneg zero_le_one (by linarith)
    have hval : (∑ j ∈ ({3, 4, 5} : Finset ℕ), (1 : ℚ) / ((j : ℚ) - 1)) = 13 / 12 := by norm_num
    linarith
  have hne : S.Nonempty := ⟨3, h3_mem⟩
  obtain ⟨r₀, hr₀_mem, hr₀_eq⟩ := Finset.exists_mem_eq_sup S hne id
  have hr_eq : rStar n = r₀ := hr₀_eq
  have hr_mem : rStar n ∈ S := hr_eq ▸ hr₀_mem
  have hr_ge3 : 3 ≤ rStar n := Finset.le_sup (f := id) h3_mem
  simp only [S, Finset.mem_filter, Finset.mem_Ico] at hr_mem
  refine ⟨hr_ge3, hr_mem.1.2, hr_mem.2, ?_⟩
  by_contra hnot
  push Not at hnot
  by_cases hlt : rStar n + 1 < n
  · have hmem1 : rStar n + 1 ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨by omega, hlt⟩, hnot⟩
    have hle1 : rStar n + 1 ≤ rStar n := Finset.le_sup (f := id) hmem1
    omega
  · have heq : rStar n + 1 = n := by omega
    rw [heq, H_tail_self] at hnot
    norm_num at hnot

/-- 调和尾和与对数的双边比较：log((n-1)/(r-1)) ≤ H_tail n r ≤ log((n-2)/(r-2))。 -/
private lemma H_tail_log_bounds {n r : ℕ} (hr : 3 ≤ r) (hrn : r ≤ n) :
    Real.log (((n : ℝ) - 1) / ((r : ℝ) - 1)) ≤ (H_tail n r : ℝ) ∧
    (H_tail n r : ℝ) ≤ Real.log (((n : ℝ) - 2) / ((r : ℝ) - 2)) := by
  have hcast : (H_tail n r : ℝ) = ∑ j ∈ Finset.Ico r n, (1 : ℝ) / ((j : ℝ) - 1) := by
    unfold H_tail
    push_cast
    rfl
  rw [hcast]
  have hlog_step : ∀ x : ℝ, 0 < x →
      1 / (x + 1) ≤ Real.log ((x + 1) / x) ∧ Real.log ((x + 1) / x) ≤ 1 / x := by
    intro x hx
    constructor
    · have h1 := Real.log_le_sub_one_of_pos (div_pos hx (by linarith : 0 < x + 1))
      have hneg : Real.log (x / (x + 1)) = - Real.log ((x + 1) / x) := by
        rw [Real.log_div (ne_of_gt hx) (by linarith), Real.log_div (by linarith) (ne_of_gt hx)]
        ring
      have hsub : x / (x + 1) - 1 = -(1 / (x + 1)) := by field_simp; ring
      linarith
    · have h1 := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < x + 1) hx)
      have hsub : (x + 1) / x - 1 = 1 / x := by field_simp; ring
      linarith
  -- 下界：逐项用 log(j/(j-1)) ≤ 1/(j-1) 并裂项求和
  have hlo : Real.log (((n : ℝ) - 1) / ((r : ℝ) - 1)) ≤ ∑ j ∈ Finset.Ico r n, (1 : ℝ) / ((j : ℝ) - 1) := by
    clear hcast
    induction n, hrn using Nat.le_induction with
    | base =>
      have hr3R : (3 : ℝ) ≤ r := by exact_mod_cast hr
      have hr1 : (r : ℝ) - 1 ≠ 0 := by linarith
      simp [div_self hr1]
    | succ m hrm ih =>
      rw [Finset.sum_Ico_succ_top hrm]
      have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast le_trans hr hrm
      have hr3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
      have hstep := (hlog_step ((m : ℝ) - 1) (by linarith)).2
      have hdiv_eq : (((m + 1 : ℕ) : ℝ) - 1) / ((r : ℝ) - 1) =
          (((m : ℝ) - 1) / ((r : ℝ) - 1)) * ((((m : ℝ) - 1) + 1) / ((m : ℝ) - 1)) := by
        have hm1 : (m : ℝ) - 1 ≠ 0 := by linarith
        have hr1 : (r : ℝ) - 1 ≠ 0 := by linarith
        push_cast; field_simp; ring
      have hp1 : 0 < ((m : ℝ) - 1) / ((r : ℝ) - 1) := div_pos (by linarith) (by linarith)
      have hp2 : 0 < (((m : ℝ) - 1) + 1) / ((m : ℝ) - 1) := div_pos (by linarith) (by linarith)
      rw [hdiv_eq, Real.log_mul (ne_of_gt hp1) (ne_of_gt hp2)]
      linarith
  -- 上界：逐项用 1/(j-1) ≤ log((j-1)/(j-2)) 并裂项求和
  have hhi : ∑ j ∈ Finset.Ico r n, (1 : ℝ) / ((j : ℝ) - 1) ≤ Real.log (((n : ℝ) - 2) / ((r : ℝ) - 2)) := by
    clear hcast hlo
    induction n, hrn using Nat.le_induction with
    | base =>
      have hr3R : (3 : ℝ) ≤ r := by exact_mod_cast hr
      have hr2 : (r : ℝ) - 2 ≠ 0 := by linarith
      simp [div_self hr2]
    | succ m hrm ih =>
      rw [Finset.sum_Ico_succ_top hrm]
      have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast le_trans hr hrm
      have hr3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
      have hstep := (hlog_step ((m : ℝ) - 2) (by linarith)).1
      have hstep' : (1 : ℝ) / ((m : ℝ) - 1) ≤ Real.log (((m : ℝ) - 1) / ((m : ℝ) - 2)) := by
        have : ((m : ℝ) - 2) + 1 = (m : ℝ) - 1 := by ring
        rwa [this] at hstep
      have hdiv_eq : (((m + 1 : ℕ) : ℝ) - 2) / ((r : ℝ) - 2) =
          (((m : ℝ) - 2) / ((r : ℝ) - 2)) * (((m : ℝ) - 1) / ((m : ℝ) - 2)) := by
        have hm2 : (m : ℝ) - 2 ≠ 0 := by linarith
        have hr2 : (r : ℝ) - 2 ≠ 0 := by linarith
        push_cast; field_simp; ring
      have hp1 : 0 < ((m : ℝ) - 2) / ((r : ℝ) - 2) := div_pos (by linarith) (by linarith)
      have hp2 : 0 < ((m : ℝ) - 1) / ((m : ℝ) - 2) := div_pos (by linarith) (by linarith)
      rw [hdiv_eq, Real.log_mul (ne_of_gt hp1) (ne_of_gt hp2)]
      linarith
  exact ⟨hlo, hhi⟩

/-- 渐近极限：rStar n / n → e⁻¹ 且 H_tail n (rStar n) → 1。 -/
private lemma rStar_div_tendsto :
    Tendsto (fun n : ℕ => (rStar n : ℝ) / (n : ℝ)) atTop (𝓝 (Real.exp (-1))) := by
  have hlo : ∀ᶠ n : ℕ in atTop, (((n : ℝ) - 1) / (n : ℝ)) * Real.exp (-1) ≤ (rStar n : ℝ) / (n : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 6] with n hn
    obtain ⟨hr3, hrn, _, hlt1⟩ := rStar_spec hn
    have hlog := (H_tail_log_bounds (by omega : 3 ≤ rStar n + 1) (by omega : rStar n + 1 ≤ n)).1
    have hlt1R : (H_tail n (rStar n + 1) : ℝ) < 1 := by exact_mod_cast hlt1
    have hlog_lt : Real.log (((n : ℝ) - 1) / (rStar n : ℝ)) ≤ 1 := by
      have hsub : ((rStar n + 1 : ℕ) : ℝ) - 1 = (rStar n : ℝ) := by push_cast; ring
      rw [hsub] at hlog
      linarith
    have hr_pos : (0 : ℝ) < (rStar n : ℝ) := by exact_mod_cast (by omega : 0 < rStar n)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn6R : (6 : ℝ) ≤ n := by exact_mod_cast hn
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    have hexp : ((n : ℝ) - 1) / (rStar n : ℝ) ≤ Real.exp 1 := by
      rw [← Real.exp_log (div_pos hn1_pos hr_pos)]
      exact Real.exp_le_exp.mpr hlog_lt
    have hmul : (n : ℝ) - 1 ≤ Real.exp 1 * (rStar n : ℝ) :=
      (div_le_iff₀ hr_pos).mp hexp
    have hmul2 : ((n : ℝ) - 1) * Real.exp (-1) ≤ (rStar n : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hmul (le_of_lt (Real.exp_pos (-1)))
      have hinv : Real.exp 1 * (rStar n : ℝ) * Real.exp (-1) = (rStar n : ℝ) := by
        rw [mul_right_comm, ← Real.exp_add]; simp
      rwa [hinv] at h1
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hmul2 (le_of_lt hn_pos)
  have hhi : ∀ᶠ n : ℕ in atTop, (rStar n : ℝ) / (n : ℝ) ≤ Real.exp (-1) + 2 / (n : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 6] with n hn
    obtain ⟨hr3, hrn, hge1, _⟩ := rStar_spec hn
    have hlog := (H_tail_log_bounds hr3 (le_of_lt hrn)).2
    have hge1R : (1 : ℝ) ≤ (H_tail n (rStar n) : ℝ) := by exact_mod_cast hge1
    have hlog_ge : 1 ≤ Real.log (((n : ℝ) - 2) / ((rStar n : ℝ) - 2)) := le_trans hge1R hlog
    have hr3R : (3 : ℝ) ≤ rStar n := by exact_mod_cast hr3
    have hr2_pos : (0 : ℝ) < (rStar n : ℝ) - 2 := by linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn6R : (6 : ℝ) ≤ n := by exact_mod_cast hn
    have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by linarith
    have hexp : Real.exp 1 ≤ ((n : ℝ) - 2) / ((rStar n : ℝ) - 2) := by
      rw [← Real.exp_log (div_pos hn2_pos hr2_pos)]
      exact Real.exp_le_exp.mpr hlog_ge
    have hmul : Real.exp 1 * ((rStar n : ℝ) - 2) ≤ (n : ℝ) - 2 := by
      rwa [le_div_iff₀ hr2_pos] at hexp
    have hmul2 : (rStar n : ℝ) - 2 ≤ ((n : ℝ) - 2) * Real.exp (-1) := by
      have h1 := mul_le_mul_of_nonneg_right hmul (le_of_lt (Real.exp_pos (-1)))
      have hinv : Real.exp 1 * ((rStar n : ℝ) - 2) * Real.exp (-1) = (rStar n : ℝ) - 2 := by
        rw [mul_right_comm, ← Real.exp_add]; simp
      rwa [hinv] at h1
    have hle : (rStar n : ℝ) ≤ (n : ℝ) * Real.exp (-1) + 2 := by
      have : 0 ≤ Real.exp (-1) := le_of_lt (Real.exp_pos (-1))
      nlinarith
    rw [div_le_iff₀ hn_pos]
    have hrew : (Real.exp (-1) + 2 / (n : ℝ)) * (n : ℝ) = (n : ℝ) * Real.exp (-1) + 2 := by
      have hne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
      field_simp
    linarith
  have hinv0 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have ht_lo : Tendsto (fun n : ℕ => (((n : ℝ) - 1) / (n : ℝ)) * Real.exp (-1)) atTop (𝓝 (Real.exp (-1))) := by
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) - (n : ℝ)⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hinv0
    have h2 : Tendsto (fun n : ℕ => ((1 : ℝ) - (n : ℝ)⁻¹) * Real.exp (-1)) atTop (𝓝 (Real.exp (-1))) := by
      simpa using h1.mul_const (Real.exp (-1))
    refine h2.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    field_simp
  have ht_hi : Tendsto (fun n : ℕ => Real.exp (-1) + 2 / (n : ℝ)) atTop (𝓝 (Real.exp (-1))) := by
    have h2 : Tendsto (fun n : ℕ => 2 * (n : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa using hinv0.const_mul (2 : ℝ)
    simpa [div_eq_mul_inv] using tendsto_const_nhds.add h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' ht_lo ht_hi hlo hhi

private lemma H_tail_rStar_tendsto :
    Tendsto (fun n : ℕ => (H_tail n (rStar n) : ℝ)) atTop (𝓝 1) := by
  have hr_atTop : Tendsto (fun n : ℕ => (rStar n : ℝ)) atTop atTop := by
    have h1 : Tendsto (fun n : ℕ => ((rStar n : ℝ) / (n : ℝ)) * (n : ℝ)) atTop atTop :=
      Filter.Tendsto.pos_mul_atTop (Real.exp_pos (-1)) rStar_div_tendsto tendsto_natCast_atTop_atTop
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    field_simp
  have hinv_r : Tendsto (fun n : ℕ => ((rStar n : ℝ) - 1)⁻¹) atTop (𝓝 0) := by
    have hsub : Tendsto (fun n : ℕ => (rStar n : ℝ) - 1) atTop atTop :=
      Filter.Tendsto.atTop_add hr_atTop tendsto_const_nhds
    exact tendsto_inv_atTop_zero.comp hsub
  have hlo : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ (H_tail n (rStar n) : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 6] with n hn
    exact_mod_cast (rStar_spec hn).2.2.1
  have hhi : ∀ᶠ n : ℕ in atTop, (H_tail n (rStar n) : ℝ) ≤ 1 + ((rStar n : ℝ) - 1)⁻¹ := by
    filter_upwards [Filter.eventually_ge_atTop 6] with n hn
    obtain ⟨_, hrn, _, hlt1⟩ := rStar_spec hn
    have hsucc := H_tail_succ hrn
    have hsuccR : (H_tail n (rStar n) : ℝ) = 1 / ((rStar n : ℝ) - 1) + (H_tail n (rStar n + 1) : ℝ) := by
      exact_mod_cast hsucc
    have hlt1R : (H_tail n (rStar n + 1) : ℝ) < 1 := by exact_mod_cast hlt1
    rw [hsuccR, one_div]
    linarith
  have ht_hi : Tendsto (fun n : ℕ => (1 : ℝ) + ((rStar n : ℝ) - 1)⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hinv_r
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht_hi hlo hhi

/-- 阶段 1 与阶段 2 的显式上界值函数（用于两次选择 BestAndWorst 的倒向归纳）。 -/
private def U1 (n k : ℕ) : ℚ :=
  if rStar n ≤ k then
    ((k : ℚ) * ((k : ℚ) - 1)) / ((n : ℚ) * ((n : ℚ) - 1)) * H_tail n k
  else
    ((k : ℚ) * ((rStar n : ℚ) - 1)) / ((n : ℚ) * ((n : ℚ) - 1)) * H_tail n (rStar n)

private def M_bound (n : ℕ) : ℚ :=
  (((rStar n : ℚ) * ((rStar n : ℚ) - 1)) / ((n : ℚ) * ((n : ℚ) - 1))) * (H_tail n (rStar n)) ^ 2

private def U2 (n k : ℕ) : ℚ :=
  if rStar n ≤ k then
    ((k : ℚ) * ((k : ℚ) - 1)) / ((n : ℚ) * ((n : ℚ) - 1)) * (H_tail n k) ^ 2
  else
    M_bound n

private lemma U1_nonneg {n k : ℕ} (hn : 6 ≤ n) : 0 ≤ U1 n k := by
  obtain ⟨hr3, _, hge1, _⟩ := rStar_spec hn
  unfold U1
  have hn2 : (6 : ℚ) ≤ n := by exact_mod_cast hn
  have hr3q : (3 : ℚ) ≤ rStar n := by exact_mod_cast hr3
  split_ifs with hle
  · have hk3 : (3 : ℚ) ≤ k := le_trans hr3q (by exact_mod_cast hle)
    exact mul_nonneg (div_nonneg (mul_nonneg (by positivity) (by linarith)) (by nlinarith))
      (H_tail_nonneg (by omega))
  · exact mul_nonneg (div_nonneg (mul_nonneg (by positivity) (by linarith)) (by nlinarith))
      (by linarith)

private lemma U2_nonneg {n k : ℕ} (hn : 6 ≤ n) : 0 ≤ U2 n k := by
  obtain ⟨hr3, _, hge1, _⟩ := rStar_spec hn
  unfold U2 M_bound
  have hn2 : (6 : ℚ) ≤ n := by exact_mod_cast hn
  have hr3q : (3 : ℚ) ≤ rStar n := by exact_mod_cast hr3
  split_ifs with hle
  · have hk3 : (3 : ℚ) ≤ k := le_trans hr3q (by exact_mod_cast hle)
    exact mul_nonneg (div_nonneg (mul_nonneg (by positivity) (by linarith)) (by nlinarith)) (sq_nonneg _)
  · exact mul_nonneg (div_nonneg (mul_nonneg (by positivity) (by linarith)) (by nlinarith)) (sq_nonneg _)

private lemma U1_recurrence {n k : ℕ} (hn : 6 ≤ n) (hk1 : 1 ≤ k) (hkn : k < n) :
    (1 / ((k : ℚ) + 1)) * max ((((k : ℚ) + 1) * (k : ℚ)) / ((n : ℚ) * ((n : ℚ) - 1))) (U1 n (k + 1)) +
      (((k : ℚ) - 1) / ((k : ℚ) + 1)) * U1 n (k + 1) ≤ U1 n k := by
  obtain ⟨hr3, hrn, hge1, hlt1⟩ := rStar_spec hn
  have hn6 : (6 : ℚ) ≤ n := by exact_mod_cast hn
  have hnn1_pos : (0 : ℚ) < (n : ℚ) * ((n : ℚ) - 1) := by nlinarith
  have hk1_pos : (0 : ℚ) < (k : ℚ) + 1 := by positivity
  by_cases hle : rStar n ≤ k
  · have hle1 : rStar n ≤ k + 1 := by omega
    have hk3 : (3 : ℚ) ≤ k := by exact_mod_cast le_trans hr3 hle
    have hH_le : H_tail n (k + 1) ≤ 1 := by
      have h1 := H_tail_antitone (n := n) (by omega : 2 ≤ rStar n + 1) (by omega : rStar n + 1 ≤ k + 1)
      linarith
    have hU1_k1 : U1 n (k + 1) = ((((k : ℚ) + 1) * (k : ℚ)) / ((n : ℚ) * ((n : ℚ) - 1))) * H_tail n (k + 1) := by
      unfold U1; rw [if_pos hle1]; push_cast; ring
    have hU1_k : U1 n k = (((k : ℚ) * ((k : ℚ) - 1)) / ((n : ℚ) * ((n : ℚ) - 1))) * H_tail n k := by
      unfold U1; rw [if_pos hle]
    have hmax : U1 n (k + 1) ≤ (((k : ℚ) + 1) * (k : ℚ)) / ((n : ℚ) * ((n : ℚ) - 1)) := by
      rw [hU1_k1]
      have hcoef : 0 ≤ (((k : ℚ) + 1) * (k : ℚ)) / ((n : ℚ) * ((n : ℚ) - 1)) := by positivity
      nlinarith
    rw [max_eq_left hmax, hU1_k1, hU1_k, H_tail_succ hkn]
    have hne1 : (k : ℚ) + 1 ≠ 0 := ne_of_gt hk1_pos
    have hne2 : (k : ℚ) - 1 ≠ 0 := by linarith
    have hne3 : (n : ℚ) ≠ 0 := by linarith
    have hne4 : (n : ℚ) - 1 ≠ 0 := by linarith
    exact le_of_eq (by field_simp)
  · have hlt : k < rStar n := Nat.lt_of_not_ge hle
    have hU1_k1 : U1 n (k + 1) = ((((k : ℚ) + 1) * ((rStar n : ℚ) - 1)) / ((n : ℚ) * ((n : ℚ) - 1))) *
        H_tail n (rStar n) := by
      unfold U1
      by_cases heq : rStar n ≤ k + 1
      · have hkr : k + 1 = rStar n := by omega
        have hkrQ : (k : ℚ) + 1 = (rStar n : ℚ) := by exact_mod_cast hkr
        rw [if_pos heq, hkr, ← hkrQ]
      · rw [if_neg heq]; push_cast; ring
    have hU1_k : U1 n k = (((k : ℚ) * ((rStar n : ℚ) - 1)) / ((n : ℚ) * ((n : ℚ) - 1))) *
        H_tail n (rStar n) := by
      unfold U1; rw [if_neg hle]
    have hmax : (((k : ℚ) + 1) * (k : ℚ)) / ((n : ℚ) * ((n : ℚ) - 1)) ≤ U1 n (k + 1) := by
      rw [hU1_k1]
      have hkr : (k : ℚ) ≤ (rStar n : ℚ) - 1 := by
        have : k + 1 ≤ rStar n := hlt
        have hq : (k : ℚ) + 1 ≤ (rStar n : ℚ) := by exact_mod_cast this
        linarith
      have h1 : (((k : ℚ) + 1) * (k : ℚ)) / ((n : ℚ) * ((n : ℚ) - 1)) ≤
          (((k : ℚ) + 1) * ((rStar n : ℚ) - 1)) / ((n : ℚ) * ((n : ℚ) - 1)) := by
        rw [div_le_div_iff_of_pos_right hnn1_pos]
        nlinarith
      have h2 : 0 ≤ (((k : ℚ) + 1) * ((rStar n : ℚ) - 1)) / ((n : ℚ) * ((n : ℚ) - 1)) := by
        have : (1 : ℚ) ≤ k := by exact_mod_cast hk1
        exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (le_of_lt hnn1_pos)
      nlinarith
    rw [max_eq_right hmax, hU1_k1, hU1_k]
    have hne1 : (k : ℚ) + 1 ≠ 0 := ne_of_gt hk1_pos
    have hne3 : (n : ℚ) ≠ 0 := by linarith
    have hne4 : (n : ℚ) - 1 ≠ 0 := by linarith
    exact le_of_eq (by field_simp; ring)

private lemma U2_recurrence {n k : ℕ} (hn : 6 ≤ n) (hk1 : 1 ≤ k) (hkn : k < n) :
    (2 / ((k : ℚ) + 1)) * max (U1 n (k + 1)) (U2 n (k + 1)) +
      (((k : ℚ) - 1) / ((k : ℚ) + 1)) * U2 n (k + 1) ≤ U2 n k := by
  obtain ⟨hr3, hrn, hge1, hlt1⟩ := rStar_spec hn
  have hn6 : (6 : ℚ) ≤ n := by exact_mod_cast hn
  have hr3q : (3 : ℚ) ≤ rStar n := by exact_mod_cast hr3
  have hnn1_pos : (0 : ℚ) < (n : ℚ) * ((n : ℚ) - 1) := by nlinarith
  have hk1_pos : (0 : ℚ) < (k : ℚ) + 1 := by positivity
  by_cases hle : rStar n ≤ k
  · have hle1 : rStar n ≤ k + 1 := by omega
    have hk3 : (3 : ℚ) ≤ k := le_trans hr3q (by exact_mod_cast hle)
    have hH_le : H_tail n (k + 1) ≤ 1 := by
      have h1 := H_tail_antitone (n := n) (by omega : 2 ≤ rStar n + 1) (by omega : rStar n + 1 ≤ k + 1)
      linarith
    have hH_nn : 0 ≤ H_tail n (k + 1) := H_tail_nonneg (by omega)
    have hU1_k1 : U1 n (k + 1) = ((((k : ℚ) + 1) * (k : ℚ)) / ((n : ℚ) * ((n : ℚ) - 1))) * H_tail n (k + 1) := by
      unfold U1; rw [if_pos hle1]; push_cast; ring
    have hU2_k1 : U2 n (k + 1) = ((((k : ℚ) + 1) * (k : ℚ)) / ((n : ℚ) * ((n : ℚ) - 1))) * (H_tail n (k + 1)) ^ 2 := by
      unfold U2; rw [if_pos hle1]; push_cast; ring
    have hU2_k : U2 n k = (((k : ℚ) * ((k : ℚ) - 1)) / ((n : ℚ) * ((n : ℚ) - 1))) * (H_tail n k) ^ 2 := by
      unfold U2; rw [if_pos hle]
    have hmax : U2 n (k + 1) ≤ U1 n (k + 1) := by
      rw [hU1_k1, hU2_k1]
      have hcoef : 0 ≤ (((k : ℚ) + 1) * (k : ℚ)) / ((n : ℚ) * ((n : ℚ) - 1)) := by positivity
      have hsq : (H_tail n (k + 1)) ^ 2 ≤ H_tail n (k + 1) := by nlinarith
      exact mul_le_mul_of_nonneg_left hsq hcoef
    rw [max_eq_left hmax, hU1_k1, hU2_k1, hU2_k, H_tail_succ hkn]
    have hdiff : (((k : ℚ) * ((k : ℚ) - 1)) / ((n : ℚ) * ((n : ℚ) - 1))) *
          (1 / ((k : ℚ) - 1) + H_tail n (k + 1)) ^ 2 -
        ((2 / ((k : ℚ) + 1)) * ((((k : ℚ) + 1) * (k : ℚ)) / ((n : ℚ) * ((n : ℚ) - 1)) * H_tail n (k + 1)) +
          (((k : ℚ) - 1) / ((k : ℚ) + 1)) * ((((k : ℚ) + 1) * (k : ℚ)) / ((n : ℚ) * ((n : ℚ) - 1)) * (H_tail n (k + 1)) ^ 2)) =
        (k : ℚ) / (((k : ℚ) - 1) * ((n : ℚ) * ((n : ℚ) - 1))) := by
      have hne1 : (k : ℚ) + 1 ≠ 0 := ne_of_gt hk1_pos
      have hne2 : (k : ℚ) - 1 ≠ 0 := by linarith
      have hne3 : (n : ℚ) ≠ 0 := by linarith
      have hne4 : (n : ℚ) - 1 ≠ 0 := by linarith
      field_simp; ring
    have hpos : 0 ≤ (k : ℚ) / (((k : ℚ) - 1) * ((n : ℚ) * ((n : ℚ) - 1))) :=
      div_nonneg (by positivity) (mul_nonneg (by linarith) (le_of_lt hnn1_pos))
    linarith
  · have hlt : k < rStar n := Nat.lt_of_not_ge hle
    have hU2_k : U2 n k = M_bound n := by unfold U2; rw [if_neg hle]
    have hU2_k1 : U2 n (k + 1) = M_bound n := by
      unfold U2 M_bound
      by_cases heq : rStar n ≤ k + 1
      · have hkr : k + 1 = rStar n := by omega
        rw [if_pos heq, hkr]
      · rw [if_neg heq]
    have hU1_k1 : U1 n (k + 1) = ((((k : ℚ) + 1) * ((rStar n : ℚ) - 1)) / ((n : ℚ) * ((n : ℚ) - 1))) *
        H_tail n (rStar n) := by
      unfold U1
      by_cases heq : rStar n ≤ k + 1
      · have hkr : k + 1 = rStar n := by omega
        have hkrQ : (k : ℚ) + 1 = (rStar n : ℚ) := by exact_mod_cast hkr
        rw [if_pos heq, hkr, ← hkrQ]
      · rw [if_neg heq]; push_cast; ring
    have hmax : U1 n (k + 1) ≤ M_bound n := by
      rw [hU1_k1]
      unfold M_bound
      have hk1_le : (k : ℚ) + 1 ≤ (rStar n : ℚ) := by exact_mod_cast (show k + 1 ≤ rStar n by omega)
      have hcoef : ((((k : ℚ) + 1) * ((rStar n : ℚ) - 1)) / ((n : ℚ) * ((n : ℚ) - 1))) ≤
          (((rStar n : ℚ) * ((rStar n : ℚ) - 1)) / ((n : ℚ) * ((n : ℚ) - 1))) := by
        rw [div_le_div_iff_of_pos_right hnn1_pos]
        nlinarith
      have hnn : 0 ≤ (((rStar n : ℚ) * ((rStar n : ℚ) - 1)) / ((n : ℚ) * ((n : ℚ) - 1))) :=
        div_nonneg (mul_nonneg (by positivity) (by linarith)) (le_of_lt hnn1_pos)
      have hsq : H_tail n (rStar n) ≤ (H_tail n (rStar n)) ^ 2 := by nlinarith
      calc ((((k : ℚ) + 1) * ((rStar n : ℚ) - 1)) / ((n : ℚ) * ((n : ℚ) - 1))) * H_tail n (rStar n)
          ≤ (((rStar n : ℚ) * ((rStar n : ℚ) - 1)) / ((n : ℚ) * ((n : ℚ) - 1))) * H_tail n (rStar n) :=
            mul_le_mul_of_nonneg_right hcoef (by linarith)
        _ ≤ (((rStar n : ℚ) * ((rStar n : ℚ) - 1)) / ((n : ℚ) * ((n : ℚ) - 1))) * (H_tail n (rStar n)) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq hnn
    rw [hU2_k, hU2_k1, max_eq_right hmax]
    have hne1 : (k : ℚ) + 1 ≠ 0 := ne_of_gt hk1_pos
    exact le_of_eq (by field_simp; ring)

/-- 阶段 1 事件：已占有一个运行极值（由 wantMax 指定接下来需要选全局最大还是全局最小），
要求之后不打破已有极值且首次再接受者恰好为另一全局极值。 -/
private def E1 {n : ℕ} (s : Rule n) (wantMax : Bool) (k : ℕ) (h : Hist n) : Prop :=
  (∀ j : Fin n, k ≤ j.val → if wantMax then (h j).val ≠ 0 else (h j).val ≠ j.val) ∧
  ∃ idx : Fin n, k ≤ idx.val ∧
    ruleOnHist s h idx = true ∧
    (∀ j : Fin n, k ≤ j.val → j < idx → ruleOnHist s h j = false) ∧
    (if wantMax then ((toHistEquiv n).symm h idx).val + 1 = n
     else ((toHistEquiv n).symm h idx).val = 0)

open Classical in
/-- 阶段 1 倒向归纳上界：对任意 1 ≤ k ≤ n 与任意前缀 p，条件概率不超过 U1 n k。 -/
private lemma stage1_fiber_le {n : ℕ} (hn : 6 ≤ n) (s : Rule n) (hs : Adapted s) (wantMax : Bool) :
    ∀ k : ℕ, 1 ≤ k → (hk : k ≤ n) → ∀ p : Pref k,
      (((fiber hk p).filter (E1 s wantMax k)).card : ℚ) / (fiber hk p).card ≤ U1 n k := by
  classical
  intro k
  suffices hmain : ∀ d : ℕ, ∀ k : ℕ, k + d = n → 1 ≤ k → (hk : k ≤ n) → ∀ p : Pref k,
      (((fiber hk p).filter (E1 s wantMax k)).card : ℚ) / (fiber hk p).card ≤ U1 n k by
    intro hk1 hk p
    exact hmain (n - k) k (Nat.add_sub_of_le hk) hk1 hk p
  intro d
  induction d with
  | zero =>
    intro k hkd _ hk p
    have hkn : k = n := by omega
    subst k
    have hempty : (fiber hk p).filter (E1 s wantMax n) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      rintro h _ ⟨_, idx, hle, _⟩
      exact absurd hle (not_le_of_gt idx.isLt)
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
    exact U1_nonneg hn
  | succ d ih =>
    intro k hkd hk1 hk p
    have hkl : k < n := by omega
    let kf : Fin n := ⟨k, hkl⟩
    have hpart := fiber_partition hkl p
    have hdisj := fiber_disjoint hkl p
    have hfib_pos : (0 : ℚ) < (fiber hk p).card := by
      have h := card_fiber hk p
      exact_mod_cast Nat.pos_of_ne_zero (fun h0 => by rw [h0, zero_mul] at h; exact (Nat.factorial_pos n).ne h)
    have hcard_q : ∀ q : Fin (k + 1),
        ((fiber hkl (snocPref p q)).card : ℚ) = ((fiber hk p).card : ℚ) / (k + 1) := by
      intro q
      have h1 := card_fiber hk p
      have h2 := card_fiber hkl (snocPref p q)
      have hmul : (fiber hkl (snocPref p q)).card * (k + 1) = (fiber hk p).card := by
        rw [Nat.factorial_succ, ← mul_assoc] at h2
        exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos k) (h2.trans h1.symm)
      rw [eq_div_iff (by positivity : ((k : ℚ) + 1) ≠ 0)]
      exact_mod_cast hmul
    have hsplit : ((fiber hk p).filter (E1 s wantMax k)).card =
        ∑ q : Fin (k + 1), ((fiber hkl (snocPref p q)).filter (E1 s wantMax k)).card := by
      rw [hpart, Finset.filter_biUnion, Finset.card_biUnion]
      intro q₁ _ q₂ _ hne
      exact Finset.disjoint_filter_filter (hdisj (Set.mem_univ q₁) (Set.mem_univ q₂) hne)
    have hdec_const : ∀ q : Fin (k + 1), ∃ b : Bool,
        ∀ h ∈ fiber hkl (snocPref p q), ruleOnHist s h kf = b := by
      intro q
      have hne_fib : (fiber hkl (snocPref p q)).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro he
        have h := card_fiber hkl (snocPref p q)
        rw [he, Finset.card_empty, zero_mul] at h
        exact (Nat.factorial_pos n).ne h
      obtain ⟨h₀, hh₀⟩ := hne_fib
      refine ⟨ruleOnHist s h₀ kf, fun h hh => ?_⟩
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hh₀ hh
      apply ruleOnHist_eq_of_prefix hs
      intro i hik
      have hilt : i.val < k + 1 := Nat.lt_succ_of_le hik
      have h1 := congrFun hh ⟨i.val, hilt⟩
      have h2 := congrFun hh₀ ⟨i.val, hilt⟩
      simpa [takePref] using h1.trans h2.symm
    let qBad : Fin (k + 1) := if wantMax then ⟨0, Nat.succ_pos k⟩ else ⟨k, Nat.lt_succ_self k⟩
    let qGood : Fin (k + 1) := if wantMax then ⟨k, Nat.lt_succ_self k⟩ else ⟨0, Nat.succ_pos k⟩
    have hqBG_ne : qBad ≠ qGood := by
      intro heq
      have hv := congrArg Fin.val heq
      cases wantMax <;> dsimp [qBad, qGood] at hv <;> omega
    have hbound_q : ∀ q : Fin (k + 1),
        (((fiber hkl (snocPref p q)).filter (E1 s wantMax k)).card : ℚ) / (fiber hkl (snocPref p q)).card ≤
          if q = qBad then 0
          else if q = qGood then max ((((k : ℚ) + 1) * (k : ℚ)) / ((n : ℚ) * ((n : ℚ) - 1))) (U1 n (k + 1))
          else U1 n (k + 1) := by
      intro q
      have hfib_q_pos : (0 : ℚ) < (fiber hkl (snocPref p q)).card := by rw [hcard_q q]; positivity
      by_cases hqB : q = qBad
      · rw [if_pos hqB]
        have hempty : (fiber hkl (snocPref p q)).filter (E1 s wantMax k) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro h hh hE
          simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hh
          have hhk : h kf = q := by
            have := congrFun hh (Fin.last k); simpa [takePref, snocPref_last, kf] using this
          have hbad := hE.1 kf le_rfl
          rw [hhk, hqB] at hbad
          cases wantMax <;> simp [qBad, kf] at hbad
        rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
      · rw [if_neg hqB]
        obtain ⟨b, hb⟩ := hdec_const q
        cases b with
        | false =>
          have hsub : (fiber hkl (snocPref p q)).filter (E1 s wantMax k) ⊆
              (fiber hkl (snocPref p q)).filter (E1 s wantMax (k + 1)) := by
            intro h hh
            simp only [Finset.mem_filter] at hh ⊢
            refine ⟨hh.1, fun j hj => hh.2.1 j (by omega), ?_⟩
            obtain ⟨idx, hidx_ge, htrue, hprev, hwin⟩ := hh.2.2
            have hne_kf : idx ≠ kf := fun heq => by rw [heq, hb h hh.1] at htrue; cases htrue
            have hgt : k + 1 ≤ idx.val := by
              have : idx.val ≠ k := fun hv => hne_kf (Fin.ext hv); omega
            exact ⟨idx, hgt, htrue, fun j hj hji => hprev j (by omega) hji, hwin⟩
          have hle1 : (((fiber hkl (snocPref p q)).filter (E1 s wantMax k)).card : ℚ) /
              (fiber hkl (snocPref p q)).card ≤ U1 n (k + 1) :=
            le_trans (div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (le_of_lt hfib_q_pos))
              (ih (k + 1) (by omega) (by omega) hkl (snocPref p q))
          split_ifs
          · exact le_trans hle1 (le_max_right _ _)
          · exact hle1
        | true =>
          by_cases hqG : q = qGood
          · rw [if_pos hqG]
            have hsub : (fiber hkl (snocPref p q)).filter (E1 s wantMax k) ⊆
                (fiber hkl (snocPref p q)).filter fun h =>
                  ∀ j : Fin n, k + 1 ≤ j.val → (h j).val ≠ 0 ∧ (h j).val ≠ j.val := by
              intro h hh
              simp only [Finset.mem_filter] at hh ⊢
              refine ⟨hh.1, fun j hj => ?_⟩
              obtain ⟨hall, idx, hidx_ge, _, hprev, hwin⟩ := hh.2
              have hidx_eq : idx = kf := by
                by_contra hne
                have hlt : kf < idx := by
                  change k < idx.val
                  have : idx.val ≠ k := fun hv => hne (Fin.ext hv); omega
                have := hprev kf le_rfl hlt
                rw [hb h hh.1] at this; cases this
              subst hidx_eq
              have h1 := hall j (by omega)
              have hEq : toHist ((toHistEquiv n).symm h) = h := Equiv.apply_symm_apply (toHistEquiv n) h
              cases wantMax
              · simp only [Bool.false_eq_true, ↓reduceIte] at h1 hwin
                have hp' := ((perm_eq_zero_iff_toHist ((toHistEquiv n).symm h) kf).mp hwin).2 j hj
                rw [hEq] at hp'
                exact ⟨hp', h1⟩
              · simp only [↓reduceIte] at h1 hwin
                have hp' := ((perm_eq_last_iff_toHist ((toHistEquiv n).symm h) kf).mp hwin).2 j hj
                rw [hEq] at hp'
                exact ⟨h1, hp'⟩
            have hle1 : (((fiber hkl (snocPref p q)).filter (E1 s wantMax k)).card : ℚ) /
                (fiber hkl (snocPref p q)).card ≤
                ((((k : ℚ) + 1) * (k : ℚ)) / ((n : ℚ) * ((n : ℚ) - 1))) := by
              have hboth := card_suffix_both_ne (by omega : 2 ≤ k + 1) hkl (snocPref p q)
              have hcast : (((k + 1 : ℕ) : ℚ) * (((k + 1 : ℕ) : ℚ) - 1)) / ((n : ℚ) * ((n : ℚ) - 1)) =
                  (((k : ℚ) + 1) * (k : ℚ)) / ((n : ℚ) * ((n : ℚ) - 1)) := by push_cast; ring
              rw [← hcast, ← hboth]
              exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (le_of_lt hfib_q_pos)
            exact le_trans hle1 (le_max_left _ _)
          · rw [if_neg hqG]
            have hempty : (fiber hkl (snocPref p q)).filter (E1 s wantMax k) = ∅ := by
              rw [Finset.filter_eq_empty_iff]
              intro h hh hE
              obtain ⟨_, idx, hidx_ge, _, hprev, hwin⟩ := hE
              have hidx_eq : idx = kf := by
                by_contra hne
                have hlt : kf < idx := by
                  change k < idx.val
                  have : idx.val ≠ k := fun hv => hne (Fin.ext hv); omega
                have := hprev kf le_rfl hlt
                rw [hb h hh] at this; cases this
              subst hidx_eq
              simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hh
              have hhk : h kf = q := by
                have := congrFun hh (Fin.last k); simpa [takePref, snocPref_last, kf] using this
              have hEq : toHist ((toHistEquiv n).symm h) = h := Equiv.apply_symm_apply (toHistEquiv n) h
              cases wantMax
              · simp only [Bool.false_eq_true, ↓reduceIte] at hwin
                have hp' := ((perm_eq_zero_iff_toHist ((toHistEquiv n).symm h) kf).mp hwin).1
                rw [hEq, hhk] at hp'
                exact hqG (Fin.ext hp')
              · simp only [↓reduceIte] at hwin
                have hp' := ((perm_eq_last_iff_toHist ((toHistEquiv n).symm h) kf).mp hwin).1
                rw [hEq, hhk] at hp'
                exact hqG (Fin.ext hp')
            rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
            exact U1_nonneg hn
    have havg : (((fiber hk p).filter (E1 s wantMax k)).card : ℚ) / (fiber hk p).card =
        (1 / ((k : ℚ) + 1)) * ∑ q : Fin (k + 1),
          (((fiber hkl (snocPref p q)).filter (E1 s wantMax k)).card : ℚ) / (fiber hkl (snocPref p q)).card := by
      rw [hsplit, Nat.cast_sum, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [hcard_q q]
      have hne1 : ((fiber hk p).card : ℚ) ≠ 0 := ne_of_gt hfib_pos
      have hne2 : (k : ℚ) + 1 ≠ 0 := by positivity
      field_simp
    rw [havg]
    have hsum_le : ∑ q : Fin (k + 1),
          (((fiber hkl (snocPref p q)).filter (E1 s wantMax k)).card : ℚ) / (fiber hkl (snocPref p q)).card ≤
        ∑ q : Fin (k + 1),
          (if q = qBad then (0 : ℚ)
           else if q = qGood then max ((((k : ℚ) + 1) * (k : ℚ)) / ((n : ℚ) * ((n : ℚ) - 1))) (U1 n (k + 1))
           else U1 n (k + 1)) :=
      Finset.sum_le_sum fun q _ => hbound_q q
    have hsum_eval : (∑ q : Fin (k + 1),
          (if q = qBad then (0 : ℚ)
           else if q = qGood then max ((((k : ℚ) + 1) * (k : ℚ)) / ((n : ℚ) * ((n : ℚ) - 1))) (U1 n (k + 1))
           else U1 n (k + 1))) =
        max ((((k : ℚ) + 1) * (k : ℚ)) / ((n : ℚ) * ((n : ℚ) - 1))) (U1 n (k + 1)) +
        ((k : ℚ) - 1) * U1 n (k + 1) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ qBad), if_pos rfl, zero_add]
      have hmemG : qGood ∈ Finset.univ.erase qBad := Finset.mem_erase.mpr ⟨hqBG_ne.symm, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ hmemG, if_neg hqBG_ne.symm, if_pos rfl]
      have hrest : ∑ q ∈ (Finset.univ.erase qBad).erase qGood,
          (if q = qBad then (0 : ℚ)
           else if q = qGood then max ((((k : ℚ) + 1) * (k : ℚ)) / ((n : ℚ) * ((n : ℚ) - 1))) (U1 n (k + 1))
           else U1 n (k + 1)) = ((k : ℚ) - 1) * U1 n (k + 1) := by
        have hcongr : ∀ q ∈ (Finset.univ.erase qBad).erase qGood,
            (if q = qBad then (0 : ℚ)
             else if q = qGood then max ((((k : ℚ) + 1) * (k : ℚ)) / ((n : ℚ) * ((n : ℚ) - 1))) (U1 n (k + 1))
             else U1 n (k + 1)) = U1 n (k + 1) := by
          intro q hq
          have h1 : q ≠ qGood := (Finset.mem_erase.mp hq).1
          have h2 : q ≠ qBad := (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).1
          rw [if_neg h2, if_neg h1]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul,
            Finset.card_erase_of_mem hmemG, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, Fintype.card_fin]
        have hcast : ((k + 1 - 1 - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := by
          have : k + 1 - 1 - 1 = k - 1 := by omega
          rw [this, Nat.cast_sub hk1, Nat.cast_one]
        rw [hcast]
      rw [hrest]
    have hrec := U1_recurrence hn hk1 hkl
    calc (1 / ((k : ℚ) + 1)) * ∑ q : Fin (k + 1),
            (((fiber hkl (snocPref p q)).filter (E1 s wantMax k)).card : ℚ) / (fiber hkl (snocPref p q)).card
        ≤ (1 / ((k : ℚ) + 1)) * (max ((((k : ℚ) + 1) * (k : ℚ)) / ((n : ℚ) * ((n : ℚ) - 1))) (U1 n (k + 1)) +
            ((k : ℚ) - 1) * U1 n (k + 1)) := by
          rw [← hsum_eval]
          exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (1 / ((k : ℚ) + 1)) * max ((((k : ℚ) + 1) * (k : ℚ)) / ((n : ℚ) * ((n : ℚ) - 1))) (U1 n (k + 1)) +
            (((k : ℚ) - 1) / ((k : ℚ) + 1)) * U1 n (k + 1) := by ring
      _ ≤ U1 n k := hrec

/-- 阶段 2 事件：从第 k 步起尚未做任何选择，前两个被接受位置恰好分别为全局 0 与全局 n-1（任意顺序）。 -/
private def E2 {n : ℕ} (s : Rule n) (k : ℕ) (h : Hist n) : Prop :=
  ∃ idx₁ idx₂ : Fin n, k ≤ idx₁.val ∧ idx₁ < idx₂ ∧
    ruleOnHist s h idx₁ = true ∧ ruleOnHist s h idx₂ = true ∧
    (∀ j : Fin n, k ≤ j.val → j < idx₁ → ruleOnHist s h j = false) ∧
    (∀ j : Fin n, idx₁ < j → j < idx₂ → ruleOnHist s h j = false) ∧
    ((((toHistEquiv n).symm h idx₁).val = 0 ∧ ((toHistEquiv n).symm h idx₂).val + 1 = n) ∨
     (((toHistEquiv n).symm h idx₁).val + 1 = n ∧ ((toHistEquiv n).symm h idx₂).val = 0))

open Classical in
/-- 阶段 2 倒向归纳上界：对任意 0 ≤ k ≤ n 与前缀 p，条件概率不超过 U2 n k（k = 0 时为 M_bound n）。 -/
private lemma stage2_fiber_le {n : ℕ} (hn : 6 ≤ n) (s : Rule n) (hs : Adapted s) :
    ∀ k : ℕ, (hk : k ≤ n) → ∀ p : Pref k,
      (((fiber hk p).filter (E2 s k)).card : ℚ) / (fiber hk p).card ≤
        if k = 0 then M_bound n else U2 n k := by
  classical
  intro k
  suffices hmain : ∀ d : ℕ, ∀ k : ℕ, k + d = n → (hk : k ≤ n) → ∀ p : Pref k,
      (((fiber hk p).filter (E2 s k)).card : ℚ) / (fiber hk p).card ≤
        if k = 0 then M_bound n else U2 n k by
    intro hk p
    exact hmain (n - k) k (Nat.add_sub_of_le hk) hk p
  intro d
  induction d with
  | zero =>
    intro k hkd hk p
    have hkn : k = n := by omega
    subst k
    have hempty : (fiber hk p).filter (E2 s n) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      rintro h _ ⟨idx₁, _, hle, _⟩
      exact absurd hle (not_le_of_gt idx₁.isLt)
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
    rw [if_neg (by omega : n ≠ 0)]
    exact U2_nonneg hn
  | succ d ih =>
    intro k hkd hk p
    have hkl : k < n := by omega
    let kf : Fin n := ⟨k, hkl⟩
    have hpart := fiber_partition hkl p
    have hdisj := fiber_disjoint hkl p
    have hfib_pos : (0 : ℚ) < (fiber hk p).card := by
      have h := card_fiber hk p
      exact_mod_cast Nat.pos_of_ne_zero (fun h0 => by rw [h0, zero_mul] at h; exact (Nat.factorial_pos n).ne h)
    have hcard_q : ∀ q : Fin (k + 1),
        ((fiber hkl (snocPref p q)).card : ℚ) = ((fiber hk p).card : ℚ) / (k + 1) := by
      intro q
      have h1 := card_fiber hk p
      have h2 := card_fiber hkl (snocPref p q)
      have hmul : (fiber hkl (snocPref p q)).card * (k + 1) = (fiber hk p).card := by
        rw [Nat.factorial_succ, ← mul_assoc] at h2
        exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos k) (h2.trans h1.symm)
      rw [eq_div_iff (by positivity : ((k : ℚ) + 1) ≠ 0)]
      exact_mod_cast hmul
    have hsplit : ((fiber hk p).filter (E2 s k)).card =
        ∑ q : Fin (k + 1), ((fiber hkl (snocPref p q)).filter (E2 s k)).card := by
      rw [hpart, Finset.filter_biUnion, Finset.card_biUnion]
      intro q₁ _ q₂ _ hne
      exact Finset.disjoint_filter_filter (hdisj (Set.mem_univ q₁) (Set.mem_univ q₂) hne)
    have hdec_const : ∀ q : Fin (k + 1), ∃ b : Bool,
        ∀ h ∈ fiber hkl (snocPref p q), ruleOnHist s h kf = b := by
      intro q
      have hne_fib : (fiber hkl (snocPref p q)).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro he
        have h := card_fiber hkl (snocPref p q)
        rw [he, Finset.card_empty, zero_mul] at h
        exact (Nat.factorial_pos n).ne h
      obtain ⟨h₀, hh₀⟩ := hne_fib
      refine ⟨ruleOnHist s h₀ kf, fun h hh => ?_⟩
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hh₀ hh
      apply ruleOnHist_eq_of_prefix hs
      intro i hik
      have hilt : i.val < k + 1 := Nat.lt_succ_of_le hik
      have h1 := congrFun hh ⟨i.val, hilt⟩
      have h2 := congrFun hh₀ ⟨i.val, hilt⟩
      simpa [takePref] using h1.trans h2.symm
    have hbound_q : ∀ q : Fin (k + 1),
        (((fiber hkl (snocPref p q)).filter (E2 s k)).card : ℚ) / (fiber hkl (snocPref p q)).card ≤
          if k = 0 then M_bound n
          else if q.val = 0 ∨ q.val = k then max (U1 n (k + 1)) (U2 n (k + 1))
          else U2 n (k + 1) := by
      intro q
      have hfib_q_pos : (0 : ℚ) < (fiber hkl (snocPref p q)).card := by rw [hcard_q q]; positivity
      obtain ⟨b, hb⟩ := hdec_const q
      cases b with
      | false =>
        have hsub : (fiber hkl (snocPref p q)).filter (E2 s k) ⊆
            (fiber hkl (snocPref p q)).filter (E2 s (k + 1)) := by
          intro h hh
          simp only [Finset.mem_filter] at hh ⊢
          refine ⟨hh.1, ?_⟩
          obtain ⟨idx₁, idx₂, hge1, h12, ht1, ht2, hp1, hp2, hwin⟩ := hh.2
          have hne_kf : idx₁ ≠ kf := fun heq => by rw [heq, hb h hh.1] at ht1; cases ht1
          have hgt : k + 1 ≤ idx₁.val := by
            have : idx₁.val ≠ k := fun hv => hne_kf (Fin.ext hv); omega
          exact ⟨idx₁, idx₂, hgt, h12, ht1, ht2, fun j hj hji => hp1 j (by omega) hji, hp2, hwin⟩
        have hih := ih (k + 1) (by omega) hkl (snocPref p q)
        rw [if_neg (Nat.succ_ne_zero k)] at hih
        have hle1 : (((fiber hkl (snocPref p q)).filter (E2 s k)).card : ℚ) /
            (fiber hkl (snocPref p q)).card ≤ U2 n (k + 1) :=
          le_trans (div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (le_of_lt hfib_q_pos)) hih
        split_ifs with hk0 hqext
        · subst hk0
          obtain ⟨hr3, _, _, _⟩ := rStar_spec hn
          have hnot : ¬ rStar n ≤ 1 := by omega
          unfold U2 at hle1; rwa [if_neg hnot] at hle1
        · exact le_trans hle1 (le_max_right _ _)
        · exact hle1
      | true =>
        -- 接受 kf：第一个选择必为 kf，视情形退化到 E1 s true (k+1) 或 E1 s false (k+1)
        have hsub_union : (fiber hkl (snocPref p q)).filter (E2 s k) ⊆
            ((fiber hkl (snocPref p q)).filter (E1 s true (k + 1))) ∪
            ((fiber hkl (snocPref p q)).filter (E1 s false (k + 1))) := by
          intro h hh
          simp only [Finset.mem_filter, Finset.mem_union] at hh ⊢
          obtain ⟨idx₁, idx₂, hge1, h12, _, ht2, hp1, hp2, hwin⟩ := hh.2
          have hidx_eq : idx₁ = kf := by
            by_contra hne
            have hlt : kf < idx₁ := by
              change k < idx₁.val
              have : idx₁.val ≠ k := fun hv => hne (Fin.ext hv); omega
            have := hp1 kf le_rfl hlt
            rw [hb h hh.1] at this; cases this
          subst hidx_eq
          have hEq : toHist ((toHistEquiv n).symm h) = h := Equiv.apply_symm_apply (toHistEquiv n) h
          rcases hwin with ⟨h0, hn1⟩ | ⟨hn1, h0⟩
          · left
            refine ⟨hh.1, fun j hj => ?_, idx₂, h12, ht2, fun j hj hji => hp2 j hj hji, hn1⟩
            have hp' := ((perm_eq_zero_iff_toHist ((toHistEquiv n).symm h) kf).mp h0).2 j hj
            rw [hEq] at hp'
            simpa using hp'
          · right
            refine ⟨hh.1, fun j hj => ?_, idx₂, h12, ht2, fun j hj hji => hp2 j hj hji, h0⟩
            have hp' := ((perm_eq_last_iff_toHist ((toHistEquiv n).symm h) kf).mp hn1).2 j hj
            rw [hEq] at hp'
            simpa using hp'
        by_cases hk0 : k = 0
        · subst hk0
          rw [if_pos rfl]
          have hcard_le : (((fiber hkl (snocPref p q)).filter (E2 s 0)).card : ℚ) ≤
              (((fiber hkl (snocPref p q)).filter (E1 s true 1)).card : ℚ) +
              (((fiber hkl (snocPref p q)).filter (E1 s false 1)).card : ℚ) := by
            exact_mod_cast le_trans (Finset.card_le_card hsub_union) (Finset.card_union_le _ _)
          have hs1 := stage1_fiber_le hn s hs true 1 le_rfl hkl (snocPref p q)
          have hs2 := stage1_fiber_le hn s hs false 1 le_rfl hkl (snocPref p q)
          have h2U1 : 2 * U1 n 1 ≤ M_bound n := by
            obtain ⟨hr3, _, hge1, _⟩ := rStar_spec hn
            have hn6 : (6 : ℚ) ≤ n := by exact_mod_cast hn
            have hr3q : (3 : ℚ) ≤ rStar n := by exact_mod_cast hr3
            have hnot : ¬ rStar n ≤ 1 := by omega
            unfold U1 M_bound
            rw [if_neg hnot]
            push_cast
            have hnn : 0 ≤ (((rStar n : ℚ) - 1) / ((n : ℚ) * ((n : ℚ) - 1))) :=
              div_nonneg (by linarith) (by nlinarith)
            have h1 : 2 * ((1 : ℚ) * ((rStar n : ℚ) - 1) / ((n : ℚ) * ((n : ℚ) - 1)) * H_tail n (rStar n)) =
                (2 * H_tail n (rStar n)) * (((rStar n : ℚ) - 1) / ((n : ℚ) * ((n : ℚ) - 1))) := by ring
            have h2 : (rStar n : ℚ) * ((rStar n : ℚ) - 1) / ((n : ℚ) * ((n : ℚ) - 1)) * (H_tail n (rStar n)) ^ 2 =
                ((rStar n : ℚ) * (H_tail n (rStar n)) ^ 2) * (((rStar n : ℚ) - 1) / ((n : ℚ) * ((n : ℚ) - 1))) := by ring
            rw [h1, h2]
            exact mul_le_mul_of_nonneg_right (by nlinarith) hnn
          calc (((fiber hkl (snocPref p q)).filter (E2 s 0)).card : ℚ) / (fiber hkl (snocPref p q)).card
              ≤ (((fiber hkl (snocPref p q)).filter (E1 s true 1)).card : ℚ) / (fiber hkl (snocPref p q)).card +
                (((fiber hkl (snocPref p q)).filter (E1 s false 1)).card : ℚ) / (fiber hkl (snocPref p q)).card := by
                rw [← add_div]
                exact div_le_div_of_nonneg_right hcard_le (le_of_lt hfib_q_pos)
            _ ≤ U1 n 1 + U1 n 1 := add_le_add hs1 hs2
            _ = 2 * U1 n 1 := by ring
            _ ≤ M_bound n := h2U1
        · rw [if_neg hk0]
          by_cases hqext : q.val = 0 ∨ q.val = k
          · rw [if_pos hqext]
            rcases hqext with hq0 | hqk
            · -- q = 0：kf 不可能是全局最大（因为 k ≠ 0），故必落入 E1 s true (k+1)
              have hsub1 : (fiber hkl (snocPref p q)).filter (E2 s k) ⊆
                  (fiber hkl (snocPref p q)).filter (E1 s true (k + 1)) := by
                intro h hh
                simp only [Finset.mem_filter] at hh ⊢
                obtain ⟨idx₁, idx₂, hge1, h12, _, ht2, hp1, hp2, hwin⟩ := hh.2
                have hidx_eq : idx₁ = kf := by
                  by_contra hne
                  have hlt : kf < idx₁ := by
                    change k < idx₁.val; have : idx₁.val ≠ k := fun hv => hne (Fin.ext hv); omega
                  have := hp1 kf le_rfl hlt; rw [hb h hh.1] at this; cases this
                subst hidx_eq
                have hEq : toHist ((toHistEquiv n).symm h) = h := Equiv.apply_symm_apply (toHistEquiv n) h
                rcases hwin with ⟨h0, hn1⟩ | ⟨hn1, _⟩
                · refine ⟨hh.1, fun j hj => ?_, idx₂, h12, ht2, fun j hj hji => hp2 j hj hji, hn1⟩
                  have hp' := ((perm_eq_zero_iff_toHist ((toHistEquiv n).symm h) kf).mp h0).2 j hj
                  rw [hEq] at hp'; simpa using hp'
                · have hp' := ((perm_eq_last_iff_toHist ((toHistEquiv n).symm h) kf).mp hn1).1
                  have hhk : h kf = q := by
                    have hmem := hh.1
                    simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
                    have := congrFun hmem (Fin.last k); simpa [takePref, snocPref_last, kf] using this
                  rw [hEq, hhk, hq0] at hp'
                  dsimp [kf] at hp'
                  exact False.elim (hk0 hp'.symm)
              have hle1 : (((fiber hkl (snocPref p q)).filter (E2 s k)).card : ℚ) /
                  (fiber hkl (snocPref p q)).card ≤ U1 n (k + 1) :=
                le_trans (div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub1) (le_of_lt hfib_q_pos))
                  (stage1_fiber_le hn s hs true (k + 1) (by omega) hkl (snocPref p q))
              exact le_trans hle1 (le_max_left _ _)
            · -- q = k：kf 不可能是全局最小（因为 k ≠ 0），故必落入 E1 s false (k+1)
              have hsub2 : (fiber hkl (snocPref p q)).filter (E2 s k) ⊆
                  (fiber hkl (snocPref p q)).filter (E1 s false (k + 1)) := by
                intro h hh
                simp only [Finset.mem_filter] at hh ⊢
                obtain ⟨idx₁, idx₂, hge1, h12, _, ht2, hp1, hp2, hwin⟩ := hh.2
                have hidx_eq : idx₁ = kf := by
                  by_contra hne
                  have hlt : kf < idx₁ := by
                    change k < idx₁.val; have : idx₁.val ≠ k := fun hv => hne (Fin.ext hv); omega
                  have := hp1 kf le_rfl hlt; rw [hb h hh.1] at this; cases this
                subst hidx_eq
                have hEq : toHist ((toHistEquiv n).symm h) = h := Equiv.apply_symm_apply (toHistEquiv n) h
                rcases hwin with ⟨h0, _⟩ | ⟨hn1, h0⟩
                · have hp' := ((perm_eq_zero_iff_toHist ((toHistEquiv n).symm h) kf).mp h0).1
                  have hhk : h kf = q := by
                    have hmem := hh.1
                    simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
                    have := congrFun hmem (Fin.last k); simpa [takePref, snocPref_last, kf] using this
                  rw [hEq, hhk, hqk] at hp'
                  exact False.elim (hk0 hp')
                · refine ⟨hh.1, fun j hj => ?_, idx₂, h12, ht2, fun j hj hji => hp2 j hj hji, h0⟩
                  have hp' := ((perm_eq_last_iff_toHist ((toHistEquiv n).symm h) kf).mp hn1).2 j hj
                  rw [hEq] at hp'; simpa using hp'
              have hle1 : (((fiber hkl (snocPref p q)).filter (E2 s k)).card : ℚ) /
                  (fiber hkl (snocPref p q)).card ≤ U1 n (k + 1) :=
                le_trans (div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub2) (le_of_lt hfib_q_pos))
                  (stage1_fiber_le hn s hs false (k + 1) (by omega) hkl (snocPref p q))
              exact le_trans hle1 (le_max_left _ _)
          · rw [if_neg hqext]
            rw [not_or] at hqext
            have hempty : (fiber hkl (snocPref p q)).filter (E2 s k) = ∅ := by
              rw [Finset.filter_eq_empty_iff]
              intro h hh hE
              obtain ⟨idx₁, _, _, _, _, _, hp1, _, hwin⟩ := hE
              have hidx_eq : idx₁ = kf := by
                by_contra hne
                have hlt : kf < idx₁ := by
                  change k < idx₁.val; have : idx₁.val ≠ k := fun hv => hne (Fin.ext hv); omega
                have := hp1 kf le_rfl hlt; rw [hb h hh] at this; cases this
              subst hidx_eq
              have hEq : toHist ((toHistEquiv n).symm h) = h := Equiv.apply_symm_apply (toHistEquiv n) h
              have hhk : h kf = q := by
                simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hh
                have := congrFun hh (Fin.last k); simpa [takePref, snocPref_last, kf] using this
              rcases hwin with ⟨h0, _⟩ | ⟨hn1, _⟩
              · have hp' := ((perm_eq_zero_iff_toHist ((toHistEquiv n).symm h) kf).mp h0).1
                rw [hEq, hhk] at hp'; exact hqext.1 hp'
              · have hp' := ((perm_eq_last_iff_toHist ((toHistEquiv n).symm h) kf).mp hn1).1
                rw [hEq, hhk] at hp'; exact hqext.2 hp'
            rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
            exact U2_nonneg hn
    have havg : (((fiber hk p).filter (E2 s k)).card : ℚ) / (fiber hk p).card =
        (1 / ((k : ℚ) + 1)) * ∑ q : Fin (k + 1),
          (((fiber hkl (snocPref p q)).filter (E2 s k)).card : ℚ) / (fiber hkl (snocPref p q)).card := by
      rw [hsplit, Nat.cast_sum, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [hcard_q q]
      have hne1 : ((fiber hk p).card : ℚ) ≠ 0 := ne_of_gt hfib_pos
      have hne2 : (k : ℚ) + 1 ≠ 0 := by positivity
      field_simp
    rw [havg]
    by_cases hk0 : k = 0
    · subst hk0
      simp only [↓reduceIte, Nat.cast_zero, zero_add, div_one, one_mul]
      rw [Fin.sum_univ_one]
      have h0 := hbound_q 0
      simpa using h0
    · rw [if_neg hk0]
      have hsum_le : ∑ q : Fin (k + 1),
            (((fiber hkl (snocPref p q)).filter (E2 s k)).card : ℚ) / (fiber hkl (snocPref p q)).card ≤
          ∑ q : Fin (k + 1),
            (if q.val = 0 ∨ q.val = k then max (U1 n (k + 1)) (U2 n (k + 1))
             else U2 n (k + 1)) := by
        refine Finset.sum_le_sum fun q _ => ?_
        have hq := hbound_q q
        rwa [if_neg hk0] at hq
      have hcard_ext : (Finset.univ.filter fun q : Fin (k + 1) => q.val = 0 ∨ q.val = k).card = 2 := by
        have hset : (Finset.univ.filter fun q : Fin (k + 1) => q.val = 0 ∨ q.val = k) =
            {⟨0, Nat.succ_pos k⟩, ⟨k, Nat.lt_succ_self k⟩} := by
          ext q
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Fin.ext_iff]
        have hne : (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)) ≠ ⟨k, Nat.lt_succ_self k⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        rw [hset, Finset.card_pair hne]
      have hsum_eval : (∑ q : Fin (k + 1),
            (if q.val = 0 ∨ q.val = k then max (U1 n (k + 1)) (U2 n (k + 1))
             else U2 n (k + 1))) =
          2 * max (U1 n (k + 1)) (U2 n (k + 1)) + ((k : ℚ) - 1) * U2 n (k + 1) := by
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, hcard_ext]
        have hcomp : (Finset.univ.filter fun q : Fin (k + 1) => ¬ (q.val = 0 ∨ q.val = k)).card = k - 1 := by
          have htot_c := Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Fin (k + 1)))) (p := fun q => q.val = 0 ∨ q.val = k)
          rw [hcard_ext, Finset.card_univ, Fintype.card_fin] at htot_c
          omega
        rw [hcomp, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
        norm_num
      have hrec := U2_recurrence hn (by omega : 1 ≤ k) hkl
      calc (1 / ((k : ℚ) + 1)) * ∑ q : Fin (k + 1),
              (((fiber hkl (snocPref p q)).filter (E2 s k)).card : ℚ) / (fiber hkl (snocPref p q)).card
          ≤ (1 / ((k : ℚ) + 1)) * (2 * max (U1 n (k + 1)) (U2 n (k + 1)) +
              ((k : ℚ) - 1) * U2 n (k + 1)) := by
            rw [← hsum_eval]
            exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = (2 / ((k : ℚ) + 1)) * max (U1 n (k + 1)) (U2 n (k + 1)) +
              (((k : ℚ) - 1) / ((k : ℚ) + 1)) * U2 n (k + 1) := by ring
        _ ≤ U2 n k := hrec

open Classical in
/-- 对 n ≥ 6 与任意适应策略 s，BestAndWorst 的成功概率不超过 M_bound n。 -/
private lemma bestAndWorst_upper {n : ℕ} (hn : 6 ≤ n) (s : Rule n) (hs : Adapted s) :
    successProb 2 (BestAndWorst n) s ≤ M_bound n := by
  have hmain := stage2_fiber_le hn s hs 0 (Nat.zero_le n) (fun i => Fin.elim0 i)
  simp only [↓reduceIte, fiber_zero, Finset.card_univ, card_hist] at hmain
  unfold successProb
  refine le_trans (div_le_div_of_nonneg_right ?_ (by exact_mod_cast (Nat.factorial_pos n).le)) hmain
  have hcard_le : (Finset.univ.filter fun σ : Arrival n => BestAndWorst n (chosenRanks 2 s σ)).card ≤
      (Finset.univ.filter (E2 s 0)).card := by
    have hbij : (Finset.univ.filter fun σ : Arrival n => BestAndWorst n (chosenRanks 2 s σ)).card =
        (Finset.univ.filter fun h : Hist n => BestAndWorst n (chosenRanks 2 s ((toHistEquiv n).symm h))).card := by
      refine Finset.card_bij (fun σ _ => toHistEquiv n σ) ?_ ?_ ?_
      · intro σ hσ; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢; simpa using hσ
      · intro a _ b _ hab; exact (toHistEquiv n).injective hab
      · intro h hh; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh
        exact ⟨(toHistEquiv n).symm h, by simp [hh], by simp⟩
    rw [hbij]
    refine Finset.card_le_card fun h hh => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
    obtain ⟨b, w, hb0, hw1, hch⟩ := hh
    let σ := (toHistEquiv n).symm h
    have hbw_ne : b ≠ w := fun heq => by rw [heq] at hb0; omega
    have hpw : ((List.finRange n).filter fun j => s σ j).Pairwise (· < ·) := by
      refine List.Pairwise.filter _ ?_
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      rw [List.getElem_finRange, List.getElem_finRange]
      exact hij
    cases hfl : (List.finRange n).filter (fun j => s σ j) with
    | nil =>
      unfold chosenRanks at hch; rw [hfl] at hch
      have hne : b ∈ ({b, w} : Finset (Fin n)) := by simp
      rw [← hch] at hne; simp at hne
    | cons idx₁ rest =>
      cases rest with
      | nil =>
        unfold chosenRanks at hch; rw [hfl] at hch
        simp only [List.take_succ_cons, List.take_nil, List.map_cons, List.map_nil,
          List.toFinset_cons, List.toFinset_nil, insert_empty_eq] at hch
        have h1 : b ∈ ({σ idx₁} : Finset (Fin n)) := by rw [hch]; simp
        have h2 : w ∈ ({σ idx₁} : Finset (Fin n)) := by rw [hch]; simp
        simp only [Finset.mem_singleton] at h1 h2
        exact False.elim (hbw_ne (h1.trans h2.symm))
      | cons idx₂ rest₂ =>
        rw [hfl] at hpw
        have h12 : idx₁ < idx₂ := (List.pairwise_cons.mp hpw).1 idx₂ (by simp)
        have ht1 : s σ idx₁ = true := by
          have hm : idx₁ ∈ (List.finRange n).filter (fun j => s σ j) := by rw [hfl]; simp
          simpa using (List.mem_filter.mp hm).2
        have ht2 : s σ idx₂ = true := by
          have hm : idx₂ ∈ (List.finRange n).filter (fun j => s σ j) := by rw [hfl]; simp
          simpa using (List.mem_filter.mp hm).2
        have hp1 : ∀ j : Fin n, 0 ≤ j.val → j < idx₁ → s σ j = false := by
          intro j _ hji
          by_contra hnot
          have hsj : s σ j = true := by cases h' : s σ j <;> simp_all
          have hmem : j ∈ idx₁ :: idx₂ :: rest₂ := by
            rw [← hfl]; exact List.mem_filter.mpr ⟨List.mem_finRange j, hsj⟩
          rcases List.mem_cons.mp hmem with rfl | hrest
          · exact lt_irrefl _ hji
          · exact lt_asymm hji ((List.pairwise_cons.mp hpw).1 j hrest)
        have hp2 : ∀ j : Fin n, idx₁ < j → j < idx₂ → s σ j = false := by
          intro j h1j hj2
          by_contra hnot
          have hsj : s σ j = true := by cases h' : s σ j <;> simp_all
          have hmem : j ∈ idx₁ :: idx₂ :: rest₂ := by
            rw [← hfl]; exact List.mem_filter.mpr ⟨List.mem_finRange j, hsj⟩
          rcases List.mem_cons.mp hmem with rfl | hrest
          · exact lt_irrefl _ h1j
          · rcases List.mem_cons.mp hrest with rfl | hrest2
            · exact lt_irrefl _ hj2
            · have hpw2 := (List.pairwise_cons.mp hpw).2
              exact lt_asymm hj2 ((List.pairwise_cons.mp hpw2).1 j hrest2)
        unfold chosenRanks at hch
        rw [hfl] at hch
        simp only [List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil,
          List.toFinset_cons, List.toFinset_nil, insert_empty_eq] at hch
        change ({σ idx₁, σ idx₂} : Finset (Fin n)) = {b, w} at hch
        have hmem1 : σ idx₁ ∈ ({b, w} : Finset (Fin n)) := by rw [← hch]; simp
        have hmem2 : σ idx₂ ∈ ({b, w} : Finset (Fin n)) := by rw [← hch]; simp
        have hne12 : σ idx₁ ≠ σ idx₂ := σ.injective.ne (ne_of_lt h12)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
        refine ⟨idx₁, idx₂, Nat.zero_le _, h12, ht1, ht2, hp1, hp2, ?_⟩
        rcases hmem1 with h1b | h1w <;> rcases hmem2 with h2b | h2w
        · exact False.elim (hne12 (h1b.trans h2b.symm))
        · left; rw [h1b, h2w]; exact ⟨hb0, hw1⟩
        · right; rw [h1w, h2b]; exact ⟨hw1, hb0⟩
        · exact False.elim (hne12 (h1w.trans h2w.symm))
  exact_mod_cast hcard_le

/-- 显式双极值阈值策略：跳过前 r 位，随后接受首个相对最优者以及首个相对最差者。 -/
private def twoExtRule (n r : ℕ) : Rule n := fun σ k =>
  decide (r ≤ k.val ∧
    (((∀ j : Fin n, j < k → σ k < σ j) ∧
        ∀ i : Fin n, r ≤ i.val → i < k → ¬ ∀ j : Fin n, j < i → σ i < σ j) ∨
     ((∀ j : Fin n, j < k → σ j < σ k) ∧
        ∀ i : Fin n, r ≤ i.val → i < k → ¬ ∀ j : Fin n, j < i → σ j < σ i)))

private lemma twoExtRule_adapted (n r : ℕ) : Adapted (twoExtRule n r) := by
  intro σ τ k hsame
  simp only [twoExtRule, decide_eq_decide]
  refine and_congr_right fun _ => or_congr ?_ ?_
  · refine and_congr ?_ ?_
    · exact forall_congr' fun j => imp_congr_right fun hjk => hsame k j le_rfl (le_of_lt hjk)
    · exact forall_congr' fun i => imp_congr_right fun _ => imp_congr_right fun hik =>
        not_congr (forall_congr' fun j => imp_congr_right fun hji =>
          hsame i j (le_of_lt hik) (le_of_lt (lt_trans hji hik)))
  · refine and_congr ?_ ?_
    · exact forall_congr' fun j => imp_congr_right fun hjk => hsame j k (le_of_lt hjk) le_rfl
    · exact forall_congr' fun i => imp_congr_right fun _ => imp_congr_right fun hik =>
        not_congr (forall_congr' fun j => imp_congr_right fun hji =>
          hsame j i (le_of_lt (lt_trans hji hik)) (le_of_lt hik))

/-- 双阈值策略的下界估计（对 n ≥ 6 取 r = rStar n）。 -/
private lemma bestAndWorst_lower {n : ℕ} (hn : 6 ≤ n) :
    (((rStar n : ℚ) * ((rStar n : ℚ) - 1)) / ((n : ℚ) * ((n : ℚ) - 1))) *
        ((H_tail n (rStar n)) ^ 2 - (1 / ((rStar n : ℚ) - 1)) * H_tail n (rStar n)) ≤
      successProb 2 (BestAndWorst n) (twoExtRule n (rStar n)) := by
  classical
  let r := rStar n
  obtain ⟨hr3, hrn, _, _⟩ := rStar_spec hn
  -- 对每对不同位置 (b, w) ∈ [r, n)^2，定义无竞争的极值事件 WinPair b w
  let I : Finset (Fin n) := Finset.univ.filter fun j : Fin n => r ≤ j.val
  let Pairs : Finset (Fin n × Fin n) := (I ×ˢ I).filter fun bw => bw.1 ≠ bw.2
  let WinPair (bw : Fin n × Fin n) : Finset (Hist n) :=
    Finset.univ.filter fun h : Hist n =>
      (h bw.1).val = 0 ∧ (h bw.2).val = bw.2.val ∧
      (∀ j : Fin n, r ≤ j.val → j ≠ bw.1 → (h j).val ≠ 0) ∧
      (∀ j : Fin n, r ≤ j.val → j ≠ bw.2 → (h j).val ≠ j.val)
  -- 1. 相对极值刻画：对 σ = (toHistEquiv n).symm h，(h u).val = 0 ↔ ∀ j < u, σ u < σ j 等
  have hrel_min : ∀ (h : Hist n) (u : Fin n),
      (h u).val = 0 ↔ ∀ j : Fin n, j < u → (toHistEquiv n).symm h u < (toHistEquiv n).symm h j := by
    intro h u
    let σ := (toHistEquiv n).symm h
    have hEq : toHist σ = h := Equiv.apply_symm_apply (toHistEquiv n) h
    conv_lhs => rw [← hEq]
    change (Finset.univ.filter fun j : Fin n => j < u ∧ σ j < σ u).card = 0 ↔ ∀ j : Fin n, j < u → σ u < σ j
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    constructor
    · intro hf j hju
      have hnot := hf (Finset.mem_univ j)
      have hle : σ u ≤ σ j := le_of_not_gt fun hlt => hnot ⟨hju, hlt⟩
      exact lt_of_le_of_ne hle (σ.injective.ne (ne_of_lt hju).symm)
    · intro hall j _ ⟨hju, hlt⟩
      exact lt_asymm (hall j hju) hlt
  have hrel_max : ∀ (h : Hist n) (u : Fin n),
      (h u).val = u.val ↔ ∀ j : Fin n, j < u → (toHistEquiv n).symm h j < (toHistEquiv n).symm h u := by
    intro h u
    let σ := (toHistEquiv n).symm h
    have hEq : toHist σ = h := Equiv.apply_symm_apply (toHistEquiv n) h
    conv_lhs => rw [← hEq]
    have hS : (Finset.univ.filter fun j : Fin n => j < u).card = u.val := by
      have hbij : (Finset.univ.filter fun j : Fin n => j < u).card = (Finset.range u.val).card := by
        refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; exact Finset.mem_range.mpr hj
        · intro a _ b _ hab; exact Fin.ext hab
        · intro m hm; have hm' := Finset.mem_range.mp hm; exact ⟨⟨m, lt_trans hm' u.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'⟩, rfl⟩
      simpa using hbij
    change (Finset.univ.filter fun j : Fin n => j < u ∧ σ j < σ u).card = u.val ↔ ∀ j : Fin n, j < u → σ j < σ u
    rw [← hS]
    have hsub : (Finset.univ.filter fun j : Fin n => j < u ∧ σ j < σ u) ⊆
        Finset.univ.filter fun j : Fin n => j < u := by
      intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj.1
    constructor
    · intro hcard j hju
      have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
      have hmem : j ∈ Finset.univ.filter fun j : Fin n => j < u ∧ σ j < σ u := by
        rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hju⟩
      exact (Finset.mem_filter.mp hmem).2.2
    · intro hall
      congr 1; ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.1, fun hju => ⟨hju, hall j hju⟩⟩
  -- 2. 每个 WinPair bw 都包含在成功事件中
  have hsub_win : Pairs.biUnion WinPair ⊆
      Finset.univ.filter fun h : Hist n => BestAndWorst n (chosenRanks 2 (twoExtRule n r) ((toHistEquiv n).symm h)) := by
    intro h hh
    simp only [Finset.mem_biUnion, Pairs, I, WinPair, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      true_and] at hh ⊢
    obtain ⟨⟨b, w⟩, ⟨⟨hb_ge, hw_ge⟩, hbw_ne⟩, hwin⟩ := hh
    obtain ⟨hb0, hww, hno0, hnow⟩ := hwin
    let σ := (toHistEquiv n).symm h
    have hEq : toHist σ = h := Equiv.apply_symm_apply (toHistEquiv n) h
    have hacc_iff : ∀ k : Fin n, twoExtRule n r σ k = true ↔ k = b ∨ k = w := by
      intro k
      unfold twoExtRule
      rw [decide_eq_true_eq]
      constructor
      · rintro ⟨hk_ge, (⟨hmin, _⟩ | ⟨hmax, _⟩)⟩
        · by_contra hnot
          rw [not_or] at hnot
          have h0 := (hrel_min h k).mpr hmin
          exact hno0 k hk_ge hnot.1 h0
        · by_contra hnot
          rw [not_or] at hnot
          have hk' := (hrel_max h k).mpr hmax
          exact hnow k hk_ge hnot.2 hk'
      · rintro (hk_eq | hk_eq)
        · rw [hk_eq]
          refine ⟨hb_ge, Or.inl ⟨(hrel_min h b).mp hb0, fun i hi_ge hib hmin_i => ?_⟩⟩
          exact hno0 i hi_ge (ne_of_lt hib) ((hrel_min h i).mpr hmin_i)
        · rw [hk_eq]
          refine ⟨hw_ge, Or.inr ⟨(hrel_max h w).mp hww, fun i hi_ge hiw hmax_i => ?_⟩⟩
          exact hnow i hi_ge (ne_of_lt hiw) ((hrel_max h i).mpr hmax_i)
    -- 过滤后的列表长度恰好为 2（且不含重复），故 take 2 等于全列表
    have hfilt_nodup : ((List.finRange n).filter fun k => twoExtRule n r σ k).Nodup :=
      (List.nodup_finRange n).filter _
    have hfilt_toFinset : ((List.finRange n).filter fun k => twoExtRule n r σ k).toFinset = {b, w} := by
      ext k
      simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      exact hacc_iff k
    have hfilt_len : ((List.finRange n).filter fun k => twoExtRule n r σ k).length = 2 := by
      rw [← List.toFinset_card_of_nodup hfilt_nodup, hfilt_toFinset, Finset.card_pair hbw_ne]
    have hchosen : chosenRanks 2 (twoExtRule n r) σ = {σ b, σ w} := by
      unfold chosenRanks
      rw [List.take_of_length_le (le_of_eq hfilt_len)]
      ext y
      simp only [List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨k, hk, rfl⟩
        rcases (hacc_iff k).mp hk with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨b, (hacc_iff b).mpr (Or.inl rfl), rfl⟩
        · exact ⟨w, (hacc_iff w).mpr (Or.inr rfl), rfl⟩
    have hσb : (σ b).val = 0 := by
      rw [perm_eq_zero_iff_toHist, hEq]
      exact ⟨hb0, fun j hbj => hno0 j (le_trans hb_ge (le_of_lt hbj)) (ne_of_gt hbj)⟩
    have hσw : (σ w).val + 1 = n := by
      rw [perm_eq_last_iff_toHist, hEq]
      exact ⟨hww, fun j hwj => hnow j (le_trans hw_ge (le_of_lt hwj)) (ne_of_gt hwj)⟩
    exact ⟨σ b, σ w, hσb, hσw, hchosen⟩
  -- 3. 不同 (b, w) 对应的 WinPair 互不相交
  have hdisj : Set.PairwiseDisjoint (Pairs : Set (Fin n × Fin n)) WinPair := by
    intro x hx y hy hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro h h1 h2
    simp only [Pairs, I, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      true_and] at hx hy
    simp only [WinPair, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    by_cases h1eq : x.1 = y.1
    · have h2ne : x.2 ≠ y.2 := fun h2eq => hne (Prod.ext h1eq h2eq)
      exact h2.2.2.2 x.2 hx.1.2 h2ne h1.2.1
    · exact h2.2.2.1 x.1 hx.1.1 h1eq h1.1
  -- 4. 精确计算单个 WinPair bw 的概率
  have hpair_prob : ∀ bw ∈ Pairs,
      ((WinPair bw).card : ℚ) / (n.factorial : ℚ) =
        (((r : ℚ) * ((r : ℚ) - 1)) / ((n : ℚ) * ((n : ℚ) - 1))) *
          (1 / ((bw.1.val : ℚ) - 1)) * (1 / ((bw.2.val : ℚ) - 1)) := by
    rintro ⟨b, w⟩ hbw
    simp only [Pairs, I, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hbw
    obtain ⟨⟨hb_ge, hw_ge⟩, hbw_ne⟩ := hbw
    let P : ∀ j : Fin n, Fin (j.val + 1) → Prop := fun j q =>
      if j.val < r then True
      else if j = b then q.val = 0
      else if j = w then q.val = j.val
      else q.val ≠ 0 ∧ q.val ≠ j.val
    have hset_eq : WinPair (b, w) = (fiber (Nat.zero_le n) (fun i => Fin.elim0 i)).filter
        (fun h => ∀ j : Fin n, 0 ≤ j.val → P j (h j)) := by
      rw [fiber_zero]
      ext h
      simp only [WinPair, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hb0, hww, hno0, hnow⟩ j _
        dsimp only [P]
        by_cases hjr : j.val < r
        · rw [if_pos hjr]; trivial
        · rw [if_neg hjr]
          by_cases hjb : j = b
          · rw [if_pos hjb]; subst hjb; exact hb0
          · rw [if_neg hjb]
            by_cases hjw : j = w
            · rw [if_pos hjw]; subst hjw; exact hww
            · rw [if_neg hjw]
              exact ⟨hno0 j (Nat.le_of_not_lt hjr) hjb, hnow j (Nat.le_of_not_lt hjr) hjw⟩
      · intro hall
        have hbP := hall b (Nat.zero_le _)
        have hwP := hall w (Nat.zero_le _)
        have hnb : ¬ b.val < r := Nat.not_lt.mpr hb_ge
        have hnw : ¬ w.val < r := Nat.not_lt.mpr hw_ge
        dsimp only [P] at hbP hwP
        simp only [hnb, ↓reduceIte] at hbP
        simp only [hnw, hbw_ne.symm, ↓reduceIte] at hwP
        refine ⟨hbP, hwP, fun j hjr hjb => ?_, fun j hjr hjw => ?_⟩
        · have hjP := hall j (Nat.zero_le _)
          have hnj : ¬ j.val < r := Nat.not_lt.mpr hjr
          dsimp only [P] at hjP
          by_cases hjw : j = w
          · subst hjw; simp only [hnj, hbw_ne.symm, ↓reduceIte] at hjP; omega
          · simp only [hnj, hjb, hjw, ↓reduceIte] at hjP; exact hjP.1
        · have hjP := hall j (Nat.zero_le _)
          have hnj : ¬ j.val < r := Nat.not_lt.mpr hjr
          dsimp only [P] at hjP
          by_cases hjb : j = b
          · subst hjb; simp only [hnj, ↓reduceIte] at hjP; omega
          · simp only [hnj, hjb, hjw, ↓reduceIte] at hjP; exact hjP.2
    have hcnt := card_fiber_suffix_filter (Nat.zero_le n) (fun i => Fin.elim0 i) P
    rw [← hset_eq] at hcnt
    have hfilt_univ : (Finset.univ.filter fun j : Fin n => 0 ≤ j.val) = Finset.univ := by
      ext j; simp
    rw [hfilt_univ] at hcnt
    -- 计算每个坐标的可选数，乘上 (b-1)*(w-1) 后化为 r! * ∏_{m=r}^{n-1} (m-1)
    have hterm_lt : ∀ j : Fin n, j.val < r → (Finset.univ.filter (P j)).card = j.val + 1 := by
      intro j hj
      have : Finset.univ.filter (P j) = Finset.univ := by
        ext q; simp [P, hj]
      rw [this, Finset.card_univ, Fintype.card_fin]
    have hterm_b : (Finset.univ.filter (P b)).card = 1 := by
      have hnb : ¬ b.val < r := Nat.not_lt.mpr hb_ge
      have h1 : Finset.univ.filter (P b) = {⟨0, Nat.succ_pos _⟩} := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
        dsimp only [P]
        rw [if_neg hnb, if_pos rfl]
      rw [h1, Finset.card_singleton]
    have hterm_w : (Finset.univ.filter (P w)).card = 1 := by
      have hnw : ¬ w.val < r := Nat.not_lt.mpr hw_ge
      have h1 : Finset.univ.filter (P w) = {⟨w.val, Nat.lt_succ_self _⟩} := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
        dsimp only [P]
        rw [if_neg hnw, if_neg hbw_ne.symm, if_pos rfl]
      rw [h1, Finset.card_singleton]
    have hterm_other : ∀ j : Fin n, r ≤ j.val → j ≠ b → j ≠ w →
        (Finset.univ.filter (P j)).card = j.val - 1 := by
      intro j hjr hjb hjw
      have hnj : ¬ j.val < r := Nat.not_lt.mpr hjr
      have hj3 : 3 ≤ j.val := le_trans hr3 hjr
      have hne : (⟨0, Nat.succ_pos _⟩ : Fin (j.val + 1)) ≠ ⟨j.val, Nat.lt_succ_self _⟩ := by
        intro heq; have := congrArg Fin.val heq; dsimp at this; omega
      have h1 : Finset.univ.filter (P j) =
          (Finset.univ.erase ⟨0, Nat.succ_pos _⟩).erase ⟨j.val, Nat.lt_succ_self _⟩ := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
          Fin.ext_iff, and_true]
        dsimp only [P]
        rw [if_neg hnj, if_neg hjb, if_neg hjw]
        exact and_comm
      rw [h1, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    have hprod_mul : (WinPair (b, w)).card * (b.val - 1) * (w.val - 1) =
        (∏ j ∈ Finset.univ.filter (fun j : Fin n => j.val < r), (j.val + 1)) *
        (∏ j ∈ I, (j.val - 1)) := by
      rw [hcnt]
      have hpart_fin : (Finset.univ : Finset (Fin n)) =
          (Finset.univ.filter fun j : Fin n => j.val < r) ∪ I := by
        ext j
        simp only [I, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, true_iff]
        exact lt_or_ge j.val r
      have hdisj_fin : Disjoint (Finset.univ.filter fun j : Fin n => j.val < r) I := by
        rw [Finset.disjoint_left]; intro j h1 h2
        simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
      conv_lhs => rw [hpart_fin, Finset.prod_union hdisj_fin]
      have hleft : ∏ j ∈ Finset.univ.filter (fun j : Fin n => j.val < r), (Finset.univ.filter (P j)).card =
          ∏ j ∈ Finset.univ.filter (fun j : Fin n => j.val < r), (j.val + 1) :=
        Finset.prod_congr rfl fun j hj => hterm_lt j (Finset.mem_filter.mp hj).2
      have hright : (∏ j ∈ I, (Finset.univ.filter (P j)).card) * (b.val - 1) * (w.val - 1) =
          ∏ j ∈ I, (j.val - 1) := by
        have hbI : b ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb_ge⟩
        have hwI : w ∈ I.erase b := Finset.mem_erase.mpr ⟨hbw_ne.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_ge⟩⟩
        rw [← Finset.mul_prod_erase I _ hbI, ← Finset.mul_prod_erase (I.erase b) _ hwI, hterm_b, hterm_w]
        conv_rhs => rw [← Finset.mul_prod_erase I _ hbI, ← Finset.mul_prod_erase (I.erase b) _ hwI]
        have hcongr : ∏ j ∈ (I.erase b).erase w, (Finset.univ.filter (P j)).card =
            ∏ j ∈ (I.erase b).erase w, (j.val - 1) := by
          refine Finset.prod_congr rfl fun j hj => ?_
          have hjw := (Finset.mem_erase.mp hj).1
          have hjb := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          have hjr := (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).2).2
          exact hterm_other j hjr hjb hjw
        rw [hcongr]; ring
      rw [hleft, ← hright]
      ring
    -- 化简右侧两个乘积：r! 与 ∏_{m=r}^{n-1} (m - 1)
    have hprod_lt : (∏ j ∈ Finset.univ.filter (fun j : Fin n => j.val < r), (j.val + 1)) = r.factorial := by
      have hbij : (∏ j ∈ Finset.univ.filter (fun j : Fin n => j.val < r), (j.val + 1)) =
          ∏ m ∈ Finset.range r, (m + 1) := by
        refine Finset.prod_bij (fun j _ => j.val) ?_ ?_ ?_ ?_
        · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
        · intro a _ b _ hab; exact Fin.ext hab
        · intro m hm; have hm' := Finset.mem_range.mp hm
          exact ⟨⟨m, lt_trans hm' hrn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'⟩, rfl⟩
        · intro _ _; rfl
      rw [hbij]
      clear hbij
      induction r with
      | zero => simp
      | succ m ihm => rw [Finset.prod_range_succ, ihm, Nat.factorial_succ, mul_comm]
    have hprod_ge : (∏ j ∈ I, (j.val - 1)) * (n * (n - 1)) * (r - 2).factorial = n.factorial := by
      have hbij : (∏ j ∈ I, (j.val - 1)) = ∏ m ∈ Finset.Ico r n, (m - 1) := by
        refine Finset.prod_bij (fun j _ => j.val) ?_ ?_ ?_ ?_
        · intro j hj; exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hj).2, j.isLt⟩
        · intro a _ b _ hab; exact Fin.ext hab
        · intro m hm; obtain ⟨hrm, hmn⟩ := Finset.mem_Ico.mp hm
          exact ⟨⟨m, hmn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrm⟩, rfl⟩
        · intro _ _; rfl
      rw [hbij]
      have hle : r ≤ n := le_of_lt hrn
      have hr2 : 2 ≤ r := le_trans (by decide : 2 ≤ 3) hr3
      have htel : ∀ M : ℕ, r ≤ M →
          (∏ m ∈ Finset.Ico r M, (m - 1)) * (M * (M - 1)) * (r - 2).factorial = M.factorial := by
        intro M hleM
        induction M, hleM using Nat.le_induction with
        | base =>
          simp only [Finset.Ico_self, Finset.prod_empty, one_mul]
          obtain ⟨r', hr'⟩ : ∃ r', r = r' + 2 := ⟨r - 2, by omega⟩
          rw [hr']
          have h1 : r' + 2 - 1 = r' + 1 := by omega
          rw [h1]; simp only [Nat.add_sub_cancel, Nat.factorial_succ]; ring
        | succ m hrm ihm =>
          rw [Finset.prod_Ico_succ_top hrm]
          have hm2 : 2 ≤ m := le_trans hr2 hrm
          have heq1 : (∏ x ∈ Finset.Ico r m, (x - 1)) * (m - 1) * ((m + 1) * (m + 1 - 1)) * (r - 2).factorial =
              (m + 1) * ((∏ x ∈ Finset.Ico r m, (x - 1)) * (m * (m - 1)) * (r - 2).factorial) := by
            have : m + 1 - 1 = m := by omega
            rw [this]; ring
          rw [heq1, ihm, Nat.factorial_succ]
      exact htel n hle
    have hfac_r : r * (r - 1) * (r - 2).factorial = r.factorial := by
      obtain ⟨r', hr'⟩ : ∃ r', r = r' + 2 := ⟨r - 2, by omega⟩
      rw [hr']
      have h1 : r' + 2 - 1 = r' + 1 := by omega
      rw [h1]; simp only [Nat.add_sub_cancel, Nat.factorial_succ]; ring
    have hnat_id : (WinPair (b, w)).card * (b.val - 1) * (w.val - 1) * (n * (n - 1)) =
        r * (r - 1) * n.factorial := by
      have hmul : ((WinPair (b, w)).card * (b.val - 1) * (w.val - 1) * (n * (n - 1))) * (r - 2).factorial =
          (r * (r - 1) * n.factorial) * (r - 2).factorial := by
        rw [hprod_mul, hprod_lt]
        calc r.factorial * (∏ j ∈ I, (j.val - 1)) * (n * (n - 1)) * (r - 2).factorial
            = r.factorial * ((∏ j ∈ I, (j.val - 1)) * (n * (n - 1)) * (r - 2).factorial) := by ring
          _ = r.factorial * n.factorial := by rw [hprod_ge]
          _ = (r * (r - 1) * (r - 2).factorial) * n.factorial := by rw [← hfac_r]
          _ = r * (r - 1) * n.factorial * (r - 2).factorial := by ring
      exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos _) hmul
    -- 转到 ℚ 并做除式整理
    have hnat_q : ((WinPair (b, w)).card : ℚ) * ((b.val : ℚ) - 1) * ((w.val : ℚ) - 1) * ((n : ℚ) * ((n : ℚ) - 1)) =
        ((r : ℚ) * ((r : ℚ) - 1)) * (n.factorial : ℚ) := by
      have hq : (((WinPair (b, w)).card * (b.val - 1) * (w.val - 1) * (n * (n - 1)) : ℕ) : ℚ) =
          (((r * (r - 1) * n.factorial : ℕ) : ℚ)) := by exact_mod_cast hnat_id
      push_cast [Nat.cast_sub (by omega : 1 ≤ b.val), Nat.cast_sub (by omega : 1 ≤ w.val),
        Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 1 ≤ r)] at hq
      linarith
    have hnf_ne : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
    have hn_ne : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hn6Q : (6 : ℚ) ≤ n := by exact_mod_cast hn
    have hn1_ne : (n : ℚ) - 1 ≠ 0 := by linarith
    have hb3Q : (3 : ℚ) ≤ b.val := by exact_mod_cast le_trans hr3 hb_ge
    have hb1_ne : (b.val : ℚ) - 1 ≠ 0 := by linarith
    have hw3Q : (3 : ℚ) ≤ w.val := by exact_mod_cast le_trans hr3 hw_ge
    have hw1_ne : (w.val : ℚ) - 1 ≠ 0 := by linarith
    field_simp
    linarith
  -- 5. 对所有 (b, w) ∈ Pairs 求和
  have hprob_ge : (∑ bw ∈ Pairs, ((WinPair bw).card : ℚ) / (n.factorial : ℚ)) ≤
      successProb 2 (BestAndWorst n) (twoExtRule n r) := by
    unfold successProb
    rw [← Finset.sum_div]
    refine div_le_div_of_nonneg_right ?_ (by exact_mod_cast (Nat.factorial_pos n).le)
    have hbij : (Finset.univ.filter fun σ : Arrival n => BestAndWorst n (chosenRanks 2 (twoExtRule n r) σ)).card =
        (Finset.univ.filter fun h : Hist n => BestAndWorst n (chosenRanks 2 (twoExtRule n r) ((toHistEquiv n).symm h))).card := by
      refine Finset.card_bij (fun σ _ => toHistEquiv n σ) ?_ ?_ ?_
      · intro σ hσ; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢; simpa using hσ
      · intro a _ b _ hab; exact (toHistEquiv n).injective hab
      · intro h hh; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh
        exact ⟨(toHistEquiv n).symm h, by simp [hh], by simp⟩
    rw [hbij]
    have hsum_nat : ∑ bw ∈ Pairs, (WinPair bw).card = (Pairs.biUnion WinPair).card :=
      (Finset.card_biUnion hdisj).symm
    have hle_nat : ∑ bw ∈ Pairs, (WinPair bw).card ≤
        (Finset.univ.filter fun h : Hist n => BestAndWorst n (chosenRanks 2 (twoExtRule n r) ((toHistEquiv n).symm h))).card := by
      rw [hsum_nat]; exact Finset.card_le_card hsub_win
    exact_mod_cast hle_nat
  -- 6. 计算 Pairs 上的总和 = c * ((H_tail n r)^2 - ∑_{j=r}^{n-1} 1/(j-1)^2)
  have hsum_I : ∑ j ∈ I, (1 : ℚ) / ((j.val : ℚ) - 1) = H_tail n r := by
    unfold H_tail
    refine Finset.sum_bij (fun j _ => j.val) ?_ ?_ ?_ ?_
    · intro j hj; exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hj).2, j.isLt⟩
    · intro a _ b _ hab; exact Fin.ext hab
    · intro m hm; obtain ⟨hrm, hmn⟩ := Finset.mem_Ico.mp hm
      exact ⟨⟨m, hmn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrm⟩, rfl⟩
    · intro _ _; rfl
  have hdiag_le : ∑ j ∈ I, ((1 : ℚ) / ((j.val : ℚ) - 1)) * ((1 : ℚ) / ((j.val : ℚ) - 1)) ≤
      (1 / ((r : ℚ) - 1)) * H_tail n r := by
    rw [← hsum_I, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hjr : (r : ℚ) ≤ j.val := by exact_mod_cast (Finset.mem_filter.mp hj).2
    have hr3q : (3 : ℚ) ≤ r := by exact_mod_cast hr3
    have h1 : (1 : ℚ) / ((j.val : ℚ) - 1) ≤ 1 / ((r : ℚ) - 1) :=
      one_div_le_one_div_of_le (by linarith) (by linarith)
    have h2 : 0 ≤ (1 : ℚ) / ((j.val : ℚ) - 1) := div_nonneg zero_le_one (by linarith)
    exact mul_le_mul_of_nonneg_right h1 h2
  have hsum_pairs : ∑ bw ∈ Pairs, (1 / ((bw.1.val : ℚ) - 1)) * (1 / ((bw.2.val : ℚ) - 1)) =
      (H_tail n r) ^ 2 - ∑ j ∈ I, ((1 : ℚ) / ((j.val : ℚ) - 1)) * ((1 : ℚ) / ((j.val : ℚ) - 1)) := by
    have htot : ∑ bw ∈ I ×ˢ I, (1 / ((bw.1.val : ℚ) - 1)) * (1 / ((bw.2.val : ℚ) - 1)) = (H_tail n r) ^ 2 := by
      rw [Finset.sum_product]
      dsimp only
      rw [← Finset.sum_mul_sum, hsum_I, sq]
    have hsplit_p := Finset.sum_filter_add_sum_filter_not (I ×ˢ I) (fun bw : Fin n × Fin n => bw.1 ≠ bw.2)
      (fun bw => (1 / ((bw.1.val : ℚ) - 1)) * (1 / ((bw.2.val : ℚ) - 1)))
    have hdiag_eq : ∑ bw ∈ (I ×ˢ I).filter (fun bw : Fin n × Fin n => ¬ bw.1 ≠ bw.2),
        (1 / ((bw.1.val : ℚ) - 1)) * (1 / ((bw.2.val : ℚ) - 1)) =
        ∑ j ∈ I, ((1 : ℚ) / ((j.val : ℚ) - 1)) * ((1 : ℚ) / ((j.val : ℚ) - 1)) := by
      refine Finset.sum_bij (fun bw _ => bw.1) ?_ ?_ ?_ ?_
      · intro bw hbw; exact (Finset.mem_product.mp (Finset.mem_filter.mp hbw).1).1
      · intro a ha b hb hab
        have ha' : a.1 = a.2 := not_not.mp (Finset.mem_filter.mp ha).2
        have hb' : b.1 = b.2 := not_not.mp (Finset.mem_filter.mp hb).2
        exact Prod.ext hab (ha'.symm.trans (hab.trans hb'))
      · intro j hj
        exact ⟨(j, j), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hj, hj⟩, not_not.mpr rfl⟩, rfl⟩
      · intro bw hbw
        have h' : bw.1 = bw.2 := not_not.mp (Finset.mem_filter.mp hbw).2
        rw [h']
    rw [htot, hdiag_eq] at hsplit_p
    linarith
  have hsum_eval : ∑ bw ∈ Pairs, ((WinPair bw).card : ℚ) / (n.factorial : ℚ) =
      (((r : ℚ) * ((r : ℚ) - 1)) / ((n : ℚ) * ((n : ℚ) - 1))) *
        ((H_tail n r) ^ 2 - ∑ j ∈ I, ((1 : ℚ) / ((j.val : ℚ) - 1)) * ((1 : ℚ) / ((j.val : ℚ) - 1))) := by
    rw [Finset.sum_congr rfl hpair_prob, ← hsum_pairs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun bw _ => by ring
  have hcoef_nn : 0 ≤ (((r : ℚ) * ((r : ℚ) - 1)) / ((n : ℚ) * ((n : ℚ) - 1))) := by
    have hn6 : (6 : ℚ) ≤ n := by exact_mod_cast hn
    have hr3q : (3 : ℚ) ≤ r := by exact_mod_cast hr3
    exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (by nlinarith)
  refine le_trans ?_ hprob_ge
  rw [hsum_eval]
  exact mul_le_mul_of_nonneg_left (by linarith) hcoef_nn

private lemma part4_bestAndWorst_tendsto_exp_neg_two :
    Tendsto (fun n : ℕ => optValue 2 (BestAndWorst n)) atTop (𝓝 (Real.exp (-2))) := by
  -- 上下界夹逼：L n ≤ optValue 2 (BestAndWorst n) ≤ M_bound n，且两者均趋于 e⁻²
  let L (n : ℕ) : ℝ :=
    ((((rStar n : ℝ) * ((rStar n : ℝ) - 1)) / ((n : ℝ) * ((n : ℝ) - 1))) *
      ((H_tail n (rStar n) : ℝ) ^ 2 - (1 / ((rStar n : ℝ) - 1)) * (H_tail n (rStar n) : ℝ)))
  have hlo : ∀ᶠ n : ℕ in atTop, L n ≤ optValue 2 (BestAndWorst n) := by
    filter_upwards [Filter.eventually_ge_atTop 6] with n hn
    unfold optValue
    have hbdd : BddAbove ((fun s : Rule n => (successProb 2 (BestAndWorst n) s : ℝ)) '' {s | Adapted s}) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨s, _, rfl⟩
      unfold successProb
      have hle : (Finset.univ.filter fun σ : Arrival n => BestAndWorst n (chosenRanks 2 s σ)).card ≤ n.factorial := by
        calc _ ≤ (Finset.univ : Finset (Arrival n)).card := Finset.card_filter_le _ _
          _ = n.factorial := by rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
      have hq : ((Finset.univ.filter fun σ : Arrival n => BestAndWorst n (chosenRanks 2 s σ)).card : ℚ) /
          (n.factorial : ℚ) ≤ 1 := by
        rw [div_le_one (by exact_mod_cast Nat.factorial_pos n)]; exact_mod_cast hle
      dsimp only; exact_mod_cast hq
    have hlowR : L n ≤ (successProb 2 (BestAndWorst n) (twoExtRule n (rStar n)) : ℝ) := by
      have hq := bestAndWorst_lower hn
      have hcast : ((((rStar n : ℚ) * ((rStar n : ℚ) - 1)) / ((n : ℚ) * ((n : ℚ) - 1)) *
          ((H_tail n (rStar n)) ^ 2 - (1 / ((rStar n : ℚ) - 1)) * H_tail n (rStar n)) : ℚ) : ℝ) = L n := by
        dsimp [L]; push_cast; ring
      rw [← hcast]
      exact_mod_cast hq
    exact le_trans hlowR (le_csSup hbdd ⟨twoExtRule n (rStar n), twoExtRule_adapted n (rStar n), rfl⟩)
  have hhi : ∀ᶠ n : ℕ in atTop, optValue 2 (BestAndWorst n) ≤ (M_bound n : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 6] with n hn
    unfold optValue
    have hne : ((fun s : Rule n => (successProb 2 (BestAndWorst n) s : ℝ)) '' {s | Adapted s}).Nonempty :=
      ⟨_, ⟨fun _ _ => false, fun _ _ _ _ => rfl, rfl⟩⟩
    refine csSup_le hne ?_
    rintro _ ⟨s, hs, rfl⟩
    dsimp only
    exact_mod_cast bestAndWorst_upper hn s hs
  -- 公共因子极限：r*(r-1)/(n*(n-1)) → e⁻²
  have hinv_n : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hr_atTop : Tendsto (fun n : ℕ => (rStar n : ℝ)) atTop atTop := by
    have h1 : Tendsto (fun n : ℕ => ((rStar n : ℝ) / (n : ℝ)) * (n : ℝ)) atTop atTop :=
      Filter.Tendsto.pos_mul_atTop (Real.exp_pos (-1)) rStar_div_tendsto tendsto_natCast_atTop_atTop
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    field_simp
  have hfac2 : Tendsto (fun n : ℕ => ((rStar n : ℝ) - 1) / ((n : ℝ) - 1)) atTop (𝓝 (Real.exp (-1))) := by
    have hnum : Tendsto (fun n : ℕ => (rStar n : ℝ) / (n : ℝ) - (n : ℝ)⁻¹) atTop (𝓝 (Real.exp (-1))) := by
      simpa using rStar_div_tendsto.sub hinv_n
    have hden : Tendsto (fun n : ℕ => (1 : ℝ) - (n : ℝ)⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hinv_n
    have hdiv : Tendsto (fun n : ℕ => ((rStar n : ℝ) / (n : ℝ) - (n : ℝ)⁻¹) / ((1 : ℝ) - (n : ℝ)⁻¹))
        atTop (𝓝 (Real.exp (-1))) := by
      have h := hnum.div hden one_ne_zero
      rw [div_one] at h
      exact h
    refine hdiv.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hne1 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hn2R : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hne2 : (n : ℝ) - 1 ≠ 0 := by linarith
    field_simp
  have hcoef : Tendsto (fun n : ℕ => ((rStar n : ℝ) * ((rStar n : ℝ) - 1)) / ((n : ℝ) * ((n : ℝ) - 1)))
      atTop (𝓝 (Real.exp (-2))) := by
    have hmul := rStar_div_tendsto.mul hfac2
    have hexp2 : Real.exp (-1) * Real.exp (-1) = Real.exp (-2) := by rw [← Real.exp_add]; norm_num
    rw [hexp2] at hmul
    refine hmul.congr fun n => ?_
    exact div_mul_div_comm _ _ _ _
  have hH2 : Tendsto (fun n : ℕ => (H_tail n (rStar n) : ℝ) ^ 2) atTop (𝓝 1) := by
    simpa using H_tail_rStar_tendsto.pow 2
  have hM_lim : Tendsto (fun n : ℕ => (M_bound n : ℝ)) atTop (𝓝 (Real.exp (-2))) := by
    have h1 : Tendsto (fun n : ℕ => (((rStar n : ℝ) * ((rStar n : ℝ) - 1)) / ((n : ℝ) * ((n : ℝ) - 1))) *
        (H_tail n (rStar n) : ℝ) ^ 2) atTop (𝓝 (Real.exp (-2))) := by
      simpa using hcoef.mul hH2
    refine h1.congr fun n => ?_
    unfold M_bound
    push_cast
    rfl
  have hL_lim : Tendsto L atTop (𝓝 (Real.exp (-2))) := by
    have hinv_r : Tendsto (fun n : ℕ => (1 : ℝ) / ((rStar n : ℝ) - 1)) atTop (𝓝 0) := by
      have hsub : Tendsto (fun n : ℕ => (rStar n : ℝ) - 1) atTop atTop :=
        Filter.Tendsto.atTop_add hr_atTop tendsto_const_nhds
      simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp hsub
    have herr : Tendsto (fun n : ℕ => (1 / ((rStar n : ℝ) - 1)) * (H_tail n (rStar n) : ℝ)) atTop (𝓝 0) := by
      simpa using hinv_r.mul H_tail_rStar_tendsto
    have hbr : Tendsto (fun n : ℕ => (H_tail n (rStar n) : ℝ) ^ 2 -
        (1 / ((rStar n : ℝ) - 1)) * (H_tail n (rStar n) : ℝ)) atTop (𝓝 1) := by
      simpa using hH2.sub herr
    simpa [L] using hcoef.mul hbr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hL_lim hM_lim hlo hhi

end OMA.Proof_mo_81423_R1_H2

theorem OMA.solution : OMA.R_mo_81423_R1.H2 :=
  ⟨OMA.Proof_mo_81423_R1_H2.part1_odd,
   OMA.Proof_mo_81423_R1_H2.part2_even,
   OMA.Proof_mo_81423_R1_H2.part3_median_tendsto_zero,
   OMA.Proof_mo_81423_R1_H2.part4_bestAndWorst_tendsto_exp_neg_two⟩
