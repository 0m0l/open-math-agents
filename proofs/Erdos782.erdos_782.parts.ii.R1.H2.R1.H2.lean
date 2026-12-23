import OMAReductions.R_Erdos782_erdos_782_parts_ii_R1_H2_R1

-- Step Erdos782.erdos_782.parts.ii.R1.H2.R1.H2: hypothesis H2 of reduction Erdos782.erdos_782.parts.ii.R1.H2.R1
-- Credit: @zlutao663939-hub
-- H2 := ∀ K d : ℕ, 0 < K → ∃ n : ℕ, ∀ S : Finset (Finset (Fin n)),     2 ^ n ≤ K * S.card →       ∃ (base : Finset (Fin n)) (blocks : Fin d → Finset (Fin n)),         (∀ j, (blocks j).Nonempty) ∧         (∀ j, Disjoint base (blocks j)) ∧         Pairwise (fun i j => Disjoint (blocks i) (blocks j)) ∧         ∀ t : Finset (Fin d), base ∪ t.biUnion blocks ∈ S

namespace OMA.P_Erdos782_R1_H2_R1_H2

/-!
# 证明思路（简体中文说明）
目标为子集记号下的二元密度 Hales-Jewett 定理（对维度 d 作归纳）：
1. 中心二项式系数界：(2m + 1) * (Nat.choose (2m) m)^2 ≤ 2^(4m)（纯自然数归纳）。
2. Sperner / LYM 不等式：若 S ⊆ Finset (Fin n) 为反链，则通过全排列 Equiv.Perm (Fin n)
   上的双计数证明 S.card ≤ Nat.choose n (n / 2)。
3. d = 1 情形：取 n = 2 * K^2，由 (1) 与 (2) 推出 S 不可能为反链，故存在 A ⊂ B 均属于 S，
   取 base = A, block 0 = B \ A 即可。
4. 归纳步 d → d + 1：令 n1 为 (2K, d) 对应的维数，M = 2^(2^n1)，n2 为 (2KM, 1) 对应的维数，
   取 n = n1 + n2（经 finSumFinEquiv 同构于 Fin n1 ⊕ Fin n2）。按右侧坐标 T 切片，
   平均论证得至少 2^n2 / (2K) 个切片密度 ≥ 1/(2K)，鸽巢原理锁定同一个稠密切片 R* 出现至少
   2^n2 / (2KM) 次；对这些 T 应用 d = 1，再对 R* 应用维度 d 的归纳假设，拼合即得维度 d + 1 的方块。
-/

/-- 中心二项式递推关系：(m + 1) * C(2m + 2, m + 1) = (4m + 2) * C(2m, m)。 -/
private lemma mul_centralBinom_succ (m : ℕ) :
    (m + 1) * Nat.choose (2 * m + 2) (m + 1) = (4 * m + 2) * Nat.choose (2 * m) m := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show m + 1 ≤ 2 * m + 2 by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
  rw [show 2 * m + 2 - (m + 1) = m + 1 by omega] at h1
  rw [show 2 * m - m = m by omega] at h2
  have hfac1 : (m + 1).factorial = (m + 1) * m.factorial := Nat.factorial_succ m
  have hfac2 : (2 * m + 2).factorial = (2 * m + 2) * (2 * m + 1) * (2 * m).factorial := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; ring
  have hmul : ((m + 1) * Nat.choose (2 * m + 2) (m + 1)) * ((m + 1) * m.factorial * m.factorial) =
      ((4 * m + 2) * Nat.choose (2 * m) m) * ((m + 1) * m.factorial * m.factorial) := by
    calc ((m + 1) * Nat.choose (2 * m + 2) (m + 1)) * ((m + 1) * m.factorial * m.factorial)
        = Nat.choose (2 * m + 2) (m + 1) * ((m + 1) * m.factorial) * ((m + 1) * m.factorial) := by ring
      _ = Nat.choose (2 * m + 2) (m + 1) * (m + 1).factorial * (m + 1).factorial := by rw [← hfac1]
      _ = (2 * m + 2).factorial := h1
      _ = (2 * m + 2) * (2 * m + 1) * (2 * m).factorial := hfac2
      _ = (2 * m + 2) * (2 * m + 1) * (Nat.choose (2 * m) m * m.factorial * m.factorial) := by rw [← h2]
      _ = ((4 * m + 2) * Nat.choose (2 * m) m) * ((m + 1) * m.factorial * m.factorial) := by ring
  have hpos : 0 < (m + 1) * m.factorial * m.factorial := by
    have := Nat.factorial_pos m; positivity
  exact Nat.eq_of_mul_eq_mul_right hpos hmul

/-- 纯自然数中心二项式系数上界：(2m + 1) * C(2m, m)^2 ≤ 2^(4m)。 -/
private lemma centralBinom_sq_le (m : ℕ) :
    (2 * m + 1) * (Nat.choose (2 * m) m) ^ 2 ≤ 2 ^ (4 * m) := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hrec := mul_centralBinom_succ k
    have hsq : (k + 1) ^ 2 * (Nat.choose (2 * k + 2) (k + 1)) ^ 2 =
        4 * (2 * k + 1) ^ 2 * (Nat.choose (2 * k) k) ^ 2 := by
      calc (k + 1) ^ 2 * (Nat.choose (2 * k + 2) (k + 1)) ^ 2
          = ((k + 1) * Nat.choose (2 * k + 2) (k + 1)) ^ 2 := by ring
        _ = ((4 * k + 2) * Nat.choose (2 * k) k) ^ 2 := by rw [hrec]
        _ = 4 * (2 * k + 1) ^ 2 * (Nat.choose (2 * k) k) ^ 2 := by ring
    have hmul : (k + 1) ^ 2 * ((2 * (k + 1) + 1) * (Nat.choose (2 * (k + 1)) (k + 1)) ^ 2) ≤
        (k + 1) ^ 2 * 2 ^ (4 * (k + 1)) := by
      have h2k : 2 * (k + 1) = 2 * k + 2 := by omega
      rw [h2k]
      have hquad : 4 * (2 * k + 1) * (2 * k + 3) ≤ 16 * (k + 1) ^ 2 := by nlinarith
      calc (k + 1) ^ 2 * ((2 * k + 3) * (Nat.choose (2 * k + 2) (k + 1)) ^ 2)
          = (2 * k + 3) * ((k + 1) ^ 2 * (Nat.choose (2 * k + 2) (k + 1)) ^ 2) := by ring
        _ = (2 * k + 3) * (4 * (2 * k + 1) ^ 2 * (Nat.choose (2 * k) k) ^ 2) := by rw [hsq]
        _ = (4 * (2 * k + 1) * (2 * k + 3)) * ((2 * k + 1) * (Nat.choose (2 * k) k) ^ 2) := by ring
        _ ≤ (16 * (k + 1) ^ 2) * 2 ^ (4 * k) := Nat.mul_le_mul hquad ih
        _ = (k + 1) ^ 2 * (2 ^ 4 * 2 ^ (4 * k)) := by ring
        _ = (k + 1) ^ 2 * 2 ^ (4 * (k + 1)) := by rw [← pow_add]; ring_nf
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)

/-- 给定固定大小子集 A ⊆ Fin n，将前缀 {i | i < A.card} 映到 A 的全排列个数为 |A|! * (n - |A|)!。 -/
private lemma card_perm_prefix_eq {n : ℕ} (A : Finset (Fin n)) :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
      (Finset.univ.filter (fun i : Fin n => i.val < A.card)).image σ = A)).card =
    A.card.factorial * (n - A.card).factorial := by
  classical
  set P : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.val < A.card)
  have hPcard : P.card = A.card := by
    have hle : A.card ≤ n := by simpa using Finset.card_le_univ A
    have hbij : P.card = (Finset.range A.card).card := by
      apply Finset.card_bij (fun i _ => i.val)
      · intro i hi
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_range.mpr hi
      · intro i _ j _ hij
        exact Fin.ext hij
      · intro m hm
        have hm' : m < A.card := Finset.mem_range.mp hm
        exact ⟨⟨m, lt_of_lt_of_le hm' hle⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'⟩, rfl⟩
    rw [hbij, Finset.card_range]
  have hPc_card : Pᶜ.card = n - A.card := by
    rw [Finset.card_compl, Fintype.card_fin, hPcard]
  have hAc_card : Aᶜ.card = n - A.card := by
    rw [Finset.card_compl, Fintype.card_fin]
  -- 构造双射：{σ // P.image σ = A} ≃ (P ≃ A) × (Pᶜ ≃ Aᶜ)
  let S_perm := Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => P.image σ = A)
  have hcard_eq : Fintype.card {σ : Equiv.Perm (Fin n) // P.image σ = A} =
      Fintype.card (({x : Fin n // x ∈ P} ≃ {y : Fin n // y ∈ A}) ×
        ({x : Fin n // x ∈ Pᶜ} ≃ {y : Fin n // y ∈ Aᶜ})) := by
    apply Fintype.card_congr
    refine
      { toFun := fun ⟨σ, hσ⟩ =>
          (⟨fun x => ⟨σ x.1, hσ ▸ Finset.mem_image_of_mem σ x.2⟩,
            fun y => ⟨σ.symm y.1, by
              have hy : y.1 ∈ P.image σ := hσ.symm ▸ y.2
              rcases Finset.mem_image.mp hy with ⟨x, hx, hxy⟩
              simpa [← hxy] using hx⟩,
            fun x => Subtype.ext (σ.symm_apply_apply x.1),
            fun y => Subtype.ext (σ.apply_symm_apply y.1)⟩,
           ⟨fun x => ⟨σ x.1, by
              rw [Finset.mem_compl]; intro hmem
              have hy : σ x.1 ∈ P.image σ := hσ.symm ▸ hmem
              rcases Finset.mem_image.mp hy with ⟨z, hz, hzx⟩
              have heq : z = x.1 := σ.injective hzx
              exact (Finset.mem_compl.mp x.2) (heq ▸ hz)⟩,
            fun y => ⟨σ.symm y.1, by
              rw [Finset.mem_compl]; intro hmem
              have hy : y.1 ∈ A := by
                have := Finset.mem_image_of_mem σ hmem
                rw [σ.apply_symm_apply, hσ] at this
                exact this
              exact (Finset.mem_compl.mp y.2) hy⟩,
            fun x => Subtype.ext (σ.symm_apply_apply x.1),
            fun y => Subtype.ext (σ.apply_symm_apply y.1)⟩)
        invFun := fun ⟨e1, e2⟩ =>
          ⟨⟨fun x => if hx : x ∈ P then (e1 ⟨x, hx⟩).1 else (e2 ⟨x, Finset.mem_compl.mpr hx⟩).1,
            fun y => if hy : y ∈ A then (e1.symm ⟨y, hy⟩).1 else (e2.symm ⟨y, Finset.mem_compl.mpr hy⟩).1,
            fun x => by
              by_cases hx : x ∈ P
              · simp [hx]
              · have hnotA : (e2 ⟨x, Finset.mem_compl.mpr hx⟩).1 ∉ A :=
                  Finset.mem_compl.mp (e2 ⟨x, Finset.mem_compl.mpr hx⟩).2
                simp [hx, hnotA]
            ,
            fun y => by
              by_cases hy : y ∈ A
              · simp [hy]
              · have hnotP : (e2.symm ⟨y, Finset.mem_compl.mpr hy⟩).1 ∉ P :=
                  Finset.mem_compl.mp (e2.symm ⟨y, Finset.mem_compl.mpr hy⟩).2
                simp [hy, hnotP]⟩,
           by
             ext y
             simp only [Finset.mem_image, Equiv.coe_fn_mk]
             constructor
             · rintro ⟨x, hx, rfl⟩
               rw [dif_pos hx]
               exact (e1 ⟨x, hx⟩).2
             · intro hy
               refine ⟨(e1.symm ⟨y, hy⟩).1, (e1.symm ⟨y, hy⟩).2, ?_⟩
               rw [dif_pos (e1.symm ⟨y, hy⟩).2]
               simp⟩
        left_inv := fun ⟨σ, hσ⟩ => by
          apply Subtype.ext; ext x
          by_cases hx : x ∈ P <;> simp
        right_inv := fun ⟨e1, e2⟩ => by
          ext x
          · simp
          · simp [Finset.mem_compl.mp x.2] }
  rw [← Fintype.card_subtype]
  change Fintype.card {σ : Equiv.Perm (Fin n) // P.image σ = A} = _
  rw [hcard_eq, Fintype.card_prod]
  have he1 : Fintype.card ({x : Fin n // x ∈ P} ≃ {y : Fin n // y ∈ A}) = A.card.factorial := by
    have heq := Fintype.equivOfCardEq (by simp [hPcard] :
      Fintype.card {x : Fin n // x ∈ P} = Fintype.card {y : Fin n // y ∈ A})
    rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) heq.symm), Fintype.card_perm,
      Fintype.card_coe, hPcard]
  have he2 : Fintype.card ({x : Fin n // x ∈ Pᶜ} ≃ {y : Fin n // y ∈ Aᶜ}) = (n - A.card).factorial := by
    have heq := Fintype.equivOfCardEq (by simp [hPcard] :
      Fintype.card {x : Fin n // x ∈ Pᶜ} = Fintype.card {y : Fin n // y ∈ Aᶜ})
    rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) heq.symm), Fintype.card_perm,
      Fintype.card_coe, hPc_card]
  rw [he1, he2]

/-- Sperner 定理：若 S 中无严格包含对 A ⊂ B，则 S.card ≤ C(n, n / 2)。 -/
private lemma card_le_middle_of_no_ssubset {n : ℕ} (S : Finset (Finset (Fin n)))
    (hanti : ∀ A ∈ S, ∀ B ∈ S, ¬ A ⊂ B) :
    S.card ≤ Nat.choose n (n / 2) := by
  classical
  let chains (A : Finset (Fin n)) : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter (fun σ =>
      (Finset.univ.filter (fun i : Fin n => i.val < A.card)).image σ = A)
  have hdisj : Set.PairwiseDisjoint (S : Set (Finset (Fin n))) chains := by
    intro A hA B hB hne
    change Disjoint (chains A) (chains B)
    rw [Finset.disjoint_left]
    intro σ hσA hσB
    have eqA := (Finset.mem_filter.mp hσA).2
    have eqB := (Finset.mem_filter.mp hσB).2
    rcases lt_trichotomy A.card B.card with hlt | heq | hgt
    · apply hanti A hA B hB
      refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, hne⟩
      rw [← eqA, ← eqB]
      apply Finset.image_subset_image
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      omega
    · apply hne
      rw [← eqA, ← eqB, heq]
    · apply hanti B hB A hA
      refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, hne.symm⟩
      rw [← eqA, ← eqB]
      apply Finset.image_subset_image
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      omega
  have hsum_le : ∑ A ∈ S, (chains A).card ≤ n.factorial := by
    calc ∑ A ∈ S, (chains A).card
        = (S.biUnion chains).card := (Finset.card_biUnion hdisj).symm
      _ ≤ (Finset.univ : Finset (Equiv.Perm (Fin n))).card := Finset.card_le_univ _
      _ = n.factorial := by rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  have hterm : ∀ A ∈ S, n.factorial ≤ Nat.choose n (n / 2) * (chains A).card := by
    intro A _
    rw [card_perm_prefix_eq A]
    have hle : A.card ≤ n := by simpa using Finset.card_le_univ A
    calc n.factorial
        = Nat.choose n A.card * (A.card.factorial * (n - A.card).factorial) := by
          have := Nat.choose_mul_factorial_mul_factorial hle
          linarith
      _ ≤ Nat.choose n (n / 2) * (A.card.factorial * (n - A.card).factorial) :=
          Nat.mul_le_mul_right _ (Nat.choose_le_middle A.card n)
  have hmul : S.card * n.factorial ≤ Nat.choose n (n / 2) * n.factorial := by
    calc S.card * n.factorial
        = ∑ _A ∈ S, n.factorial := by simp
      _ ≤ ∑ A ∈ S, Nat.choose n (n / 2) * (chains A).card := Finset.sum_le_sum hterm
      _ = Nat.choose n (n / 2) * ∑ A ∈ S, (chains A).card := (Finset.mul_sum _ _ _).symm
      _ ≤ Nat.choose n (n / 2) * n.factorial := Nat.mul_le_mul_left _ hsum_le
  exact Nat.le_of_mul_le_mul_right hmul (Nat.factorial_pos n)

/-- d = 1 情形：对任意 K > 0，取 n = 2 * K^2，则密度 ≥ 1/K 的子集族必含一对严格包含关系 A ⊂ B。 -/
private lemma exists_ssubset_of_dense {K : ℕ} (_hK : 0 < K) :
    ∃ n : ℕ, ∀ S : Finset (Finset (Fin n)), 2 ^ n ≤ K * S.card →
      ∃ A ∈ S, ∃ B ∈ S, A ⊂ B := by
  refine ⟨2 * K ^ 2, fun S hS => ?_⟩
  by_contra hno
  push Not at hno
  have hcard : S.card ≤ Nat.choose (2 * K ^ 2) (K ^ 2) := by
    have := card_le_middle_of_no_ssubset S hno
    simpa [Nat.mul_div_cancel_left (K ^ 2) (by decide : 0 < 2)] using this
  have hpow : 2 ^ (2 * K ^ 2) ≤ K * Nat.choose (2 * K ^ 2) (K ^ 2) :=
    le_trans hS (Nat.mul_le_mul_left K hcard)
  have hsq : 2 ^ (4 * K ^ 2) ≤ K ^ 2 * (Nat.choose (2 * K ^ 2) (K ^ 2)) ^ 2 := by
    calc 2 ^ (4 * K ^ 2)
        = (2 ^ (2 * K ^ 2)) ^ 2 := by rw [← pow_mul]; ring_nf
      _ ≤ (K * Nat.choose (2 * K ^ 2) (K ^ 2)) ^ 2 := Nat.pow_le_pow_left hpow 2
      _ = K ^ 2 * (Nat.choose (2 * K ^ 2) (K ^ 2)) ^ 2 := mul_pow _ _ 2
  have hcb := centralBinom_sq_le (K ^ 2)
  have hpos : 0 < (Nat.choose (2 * K ^ 2) (K ^ 2)) ^ 2 :=
    Nat.pow_pos (Nat.choose_pos (by nlinarith))
  have hlt : K ^ 2 * (Nat.choose (2 * K ^ 2) (K ^ 2)) ^ 2 <
      (2 * K ^ 2 + 1) * (Nat.choose (2 * K ^ 2) (K ^ 2)) ^ 2 :=
    Nat.mul_lt_mul_of_pos_right (by omega) hpos
  omega

/-- 嵌入左右坐标到 Fin (n1 + n2)。 -/
private def embL (n1 n2 : ℕ) : Fin n1 ↪ Fin (n1 + n2) :=
  (Function.Embedding.inl.trans (finSumFinEquiv (m := n1) (n := n2)).toEmbedding)

private def embR (n1 n2 : ℕ) : Fin n2 ↪ Fin (n1 + n2) :=
  (Function.Embedding.inr.trans (finSumFinEquiv (m := n1) (n := n2)).toEmbedding)

private lemma disjoint_map_embL_embR {n1 n2 : ℕ} (U : Finset (Fin n1)) (T : Finset (Fin n2)) :
    Disjoint (U.map (embL n1 n2)) (T.map (embR n1 n2)) := by
  rw [Finset.disjoint_left]
  intro x hxL hxR
  rcases Finset.mem_map.mp hxL with ⟨u, _, rfl⟩
  rcases Finset.mem_map.mp hxR with ⟨t, _, ht⟩
  exact Sum.inr_ne_inl ((finSumFinEquiv (m := n1) (n := n2)).injective (by simpa [embL, embR] using ht))

private lemma disjoint_map_of_disjoint {α β : Type*} {s t : Finset α} (f : α ↪ β)
    (h : Disjoint s t) : Disjoint (s.map f) (t.map f) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
  rcases Finset.mem_map.mp hy with ⟨b, hb, hab⟩
  exact Finset.disjoint_left.mp h ha (f.injective hab ▸ hb)

/-- 主归纳：二元密度 Hales-Jewett 定理（子集记号）。 -/
theorem density_hales_jewett_binary :
    ∀ d K : ℕ, 0 < K → ∃ n : ℕ, ∀ S : Finset (Finset (Fin n)),
      2 ^ n ≤ K * S.card →
        ∃ (base : Finset (Fin n)) (blocks : Fin d → Finset (Fin n)),
          (∀ j, (blocks j).Nonempty) ∧
          (∀ j, Disjoint base (blocks j)) ∧
          Pairwise (fun i j => Disjoint (blocks i) (blocks j)) ∧
          ∀ t : Finset (Fin d), base ∪ t.biUnion blocks ∈ S := by
  classical
  intro d
  induction d with
  | zero =>
    intro K _
    refine ⟨0, fun S hS => ?_⟩
    have hpos : 0 < S.card := by
      by_contra h0
      have : S.card = 0 := by omega
      simp [this] at hS
    obtain ⟨A, hA⟩ := Finset.card_pos.mp hpos
    have hAe : A = ∅ := by
      ext x; exact Fin.elim0 x
    refine ⟨∅, Fin.elim0, fun j => Fin.elim0 j, fun j => Fin.elim0 j,
      fun i => Fin.elim0 i, fun t => ?_⟩
    have hte : t = ∅ := by ext x; exact Fin.elim0 x
    simpa [hte, hAe] using hA
  | succ d ih =>
    intro K hK
    obtain ⟨n1, hn1⟩ := ih (2 * K) (by omega)
    set M := 2 ^ (2 ^ n1)
    have hMpos : 0 < M := Nat.pow_pos (by omega)
    obtain ⟨n2, hn2⟩ := exists_ssubset_of_dense (K := 2 * K * M) (by positivity)
    refine ⟨n1 + n2, fun S hS => ?_⟩
    let mapL (U : Finset (Fin n1)) : Finset (Fin (n1 + n2)) := U.map (embL n1 n2)
    let mapR (T : Finset (Fin n2)) : Finset (Fin (n1 + n2)) := T.map (embR n1 n2)
    let slice (T : Finset (Fin n2)) : Finset (Finset (Fin n1)) :=
      Finset.univ.filter (fun U => mapL U ∪ mapR T ∈ S)
    -- 切片总和等于 S.card
    have hsum_slice : ∑ T : Finset (Fin n2), (slice T).card = S.card := by
      rw [← Finset.card_sigma]
      apply Finset.card_bij (fun p _ => mapL p.2 ∪ mapR p.1)
      · intro p hp
        have hmem := (Finset.mem_sigma.mp hp).2
        exact (Finset.mem_filter.mp hmem).2
      · intro p1 _ p2 _ heq
        have hT : p1.1 = p2.1 := by
          ext x
          have hmem : embR n1 n2 x ∈ mapL p1.2 ∪ mapR p1.1 ↔
              embR n1 n2 x ∈ mapL p2.2 ∪ mapR p2.1 := by rw [heq]
          have hnot1 : embR n1 n2 x ∉ mapL p1.2 := by
            intro h; rcases Finset.mem_map.mp h with ⟨u, _, hu⟩
            exact Sum.inl_ne_inr ((finSumFinEquiv (m := n1) (n := n2)).injective hu)
          have hnot2 : embR n1 n2 x ∉ mapL p2.2 := by
            intro h; rcases Finset.mem_map.mp h with ⟨u, _, hu⟩
            exact Sum.inl_ne_inr ((finSumFinEquiv (m := n1) (n := n2)).injective hu)
          simpa [mapR, hnot1, hnot2] using hmem
        have hU : p1.2 = p2.2 := by
          ext x
          have hmem : embL n1 n2 x ∈ mapL p1.2 ∪ mapR p1.1 ↔
              embL n1 n2 x ∈ mapL p2.2 ∪ mapR p2.1 := by rw [heq]
          have hnot1 : embL n1 n2 x ∉ mapR p1.1 := by
            intro h; rcases Finset.mem_map.mp h with ⟨t, _, ht⟩
            exact Sum.inr_ne_inl ((finSumFinEquiv (m := n1) (n := n2)).injective ht)
          have hnot2 : embL n1 n2 x ∉ mapR p2.1 := by
            intro h; rcases Finset.mem_map.mp h with ⟨t, _, ht⟩
            exact Sum.inr_ne_inl ((finSumFinEquiv (m := n1) (n := n2)).injective ht)
          simpa [mapL, hnot1, hnot2] using hmem
        exact Sigma.ext hT (heq_of_eq hU)
      · intro A hA
        let U : Finset (Fin n1) := Finset.univ.filter (fun u => embL n1 n2 u ∈ A)
        let T : Finset (Fin n2) := Finset.univ.filter (fun t => embR n1 n2 t ∈ A)
        have hUT : mapL U ∪ mapR T = A := by
          ext x
          obtain ⟨y, rfl⟩ := (finSumFinEquiv (m := n1) (n := n2)).surjective x
          cases y with
          | inl u =>
            have hnotR : embL n1 n2 u ∉ mapR T := by
              intro h; rcases Finset.mem_map.mp h with ⟨t, _, ht⟩
              exact Sum.inr_ne_inl ((finSumFinEquiv (m := n1) (n := n2)).injective
                (by simpa [embL, embR] using ht))
            change embL n1 n2 u ∈ mapL U ∪ mapR T ↔ embL n1 n2 u ∈ A
            rw [Finset.mem_union, or_iff_left hnotR]
            simp [mapL, U]
          | inr t =>
            have hnotL : embR n1 n2 t ∉ mapL U := by
              intro h; rcases Finset.mem_map.mp h with ⟨u, _, hu⟩
              exact Sum.inl_ne_inr ((finSumFinEquiv (m := n1) (n := n2)).injective
                (by simpa [embL, embR] using hu))
            change embR n1 n2 t ∈ mapL U ∪ mapR T ↔ embR n1 n2 t ∈ A
            rw [Finset.mem_union, or_iff_right hnotL]
            simp [mapR, T]
        refine ⟨⟨T, U⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hUT.symm ▸ hA⟩⟩, hUT⟩
    -- 筛出稠密切片对应的 T
    let denseT : Finset (Finset (Fin n2)) :=
      Finset.univ.filter (fun T => 2 ^ n1 ≤ 2 * K * (slice T).card)
    have hdenseT : 2 ^ n2 ≤ 2 * K * denseT.card := by
      have h1 : 2 * 2 ^ (n1 + n2) ≤ 2 * K * S.card := by linarith
      have h2 : 2 * K * S.card = ∑ T : Finset (Fin n2), 2 * K * (slice T).card := by
        rw [← hsum_slice, Finset.mul_sum]
      have hsplit : ∑ T : Finset (Fin n2), 2 * K * (slice T).card =
          (∑ T ∈ denseT, 2 * K * (slice T).card) +
          (∑ T ∈ denseTᶜ, 2 * K * (slice T).card) := by
        rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
      have hpart1 : ∑ T ∈ denseT, 2 * K * (slice T).card ≤ denseT.card * (2 * K * 2 ^ n1) := by
        calc ∑ T ∈ denseT, 2 * K * (slice T).card
            ≤ ∑ _T ∈ denseT, (2 * K * 2 ^ n1) := by
              apply Finset.sum_le_sum; intro T _
              apply Nat.mul_le_mul_left
              simpa [Fintype.card_finset] using Finset.card_le_univ (slice T)
          _ = denseT.card * (2 * K * 2 ^ n1) := by simp
      have hpart2 : ∑ T ∈ denseTᶜ, 2 * K * (slice T).card ≤ 2 ^ n2 * 2 ^ n1 := by
        calc ∑ T ∈ denseTᶜ, 2 * K * (slice T).card
            ≤ ∑ _T ∈ denseTᶜ, 2 ^ n1 := by
              apply Finset.sum_le_sum; intro T hT
              have hnot : ¬ (2 ^ n1 ≤ 2 * K * (slice T).card) := by
                simpa [denseT] using hT
              omega
          _ = denseTᶜ.card * 2 ^ n1 := by simp
          _ ≤ 2 ^ n2 * 2 ^ n1 := by
              apply Nat.mul_le_mul_right
              simpa [Fintype.card_finset] using Finset.card_le_univ denseTᶜ
      have hcomb : 2 ^ n2 * 2 ^ n1 ≤ (2 * K * denseT.card) * 2 ^ n1 := by
        rw [pow_add] at h1
        linarith
      exact Nat.le_of_mul_le_mul_right hcomb (Nat.pow_pos (by omega))
    -- 鸽巢原理找到出现次数最多的稠密切片 R*
    have hsum_fiber : ∑ R : Finset (Finset (Fin n1)),
        (denseT.filter (fun T => slice T = R)).card = denseT.card := by
      have := Finset.card_eq_sum_card_fiberwise (f := slice) (s := denseT)
        (t := (Finset.univ : Finset (Finset (Finset (Fin n1))))) (fun _ _ => Finset.mem_univ _)
      exact this.symm
    have hexR : ∃ R : Finset (Finset (Fin n1)),
        denseT.card ≤ M * (denseT.filter (fun T => slice T = R)).card := by
      by_contra hno
      push Not at hno
      have hcardM : (Finset.univ : Finset (Finset (Finset (Fin n1)))).card = M := by
        simp [M, Fintype.card_finset]
      have hlt : M * ∑ R : Finset (Finset (Fin n1)), (denseT.filter (fun T => slice T = R)).card <
          M * denseT.card := by
        rw [Finset.mul_sum]
        calc ∑ R : Finset (Finset (Fin n1)), M * (denseT.filter (fun T => slice T = R)).card
            < ∑ _R : Finset (Finset (Fin n1)), denseT.card := by
              apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
              intro R _; exact hno R
          _ = M * denseT.card := by simp [hcardM]
      rw [hsum_fiber] at hlt
      omega
    obtain ⟨Rstar, hRstar⟩ := hexR
    let F : Finset (Finset (Fin n2)) := denseT.filter (fun T => slice T = Rstar)
    have hFdense : 2 ^ n2 ≤ (2 * K * M) * F.card := by
      calc 2 ^ n2 ≤ 2 * K * denseT.card := hdenseT
        _ ≤ 2 * K * (M * F.card) := Nat.mul_le_mul_left _ hRstar
        _ = (2 * K * M) * F.card := by ring
    -- 对 F 应用 d = 1
    obtain ⟨base2, hbase2F, B2, hB2F, hssub⟩ := hn2 F hFdense
    let block2 : Finset (Fin n2) := B2 \ base2
    have hblock2_ne : block2.Nonempty := Finset.sdiff_nonempty.mpr (not_subset_of_ssubset hssub)
    have hblock2_disj : Disjoint base2 block2 := Finset.disjoint_sdiff
    have hbase2_union : base2 ∪ block2 = B2 := Finset.union_sdiff_of_subset hssub.le
    have hslice_base2 : slice base2 = Rstar := (Finset.mem_filter.mp hbase2F).2
    have hslice_B2 : slice B2 = Rstar := (Finset.mem_filter.mp hB2F).2
    -- Rstar 本身是稠密切片，应用维度 d 的归纳假设
    have hRstar_dense : 2 ^ n1 ≤ 2 * K * Rstar.card := by
      have hmem := (Finset.mem_filter.mp hbase2F).1
      rw [← hslice_base2]
      exact (Finset.mem_filter.mp hmem).2
    obtain ⟨base1, blocks1, hbl1_ne, hbl1_base, hbl1_pair, hbl1_mem⟩ := hn1 Rstar hRstar_dense
    -- 拼合维度 d + 1 的方块
    let base : Finset (Fin (n1 + n2)) := mapL base1 ∪ mapR base2
    let blocks : Fin (d + 1) → Finset (Fin (n1 + n2)) :=
      Fin.snoc (fun i => mapL (blocks1 i)) (mapR block2)
    refine ⟨base, blocks, ?_, ?_, ?_, ?_⟩
    · intro j
      refine Fin.lastCases ?_ ?_ j
      · simpa [blocks, mapR] using Finset.Nonempty.map (f := embR n1 n2) hblock2_ne
      · intro i
        simpa [blocks, mapL] using Finset.Nonempty.map (f := embL n1 n2) (hbl1_ne i)
    · intro j
      refine Fin.lastCases ?_ ?_ j
      · simp only [blocks, Fin.snoc_last, base]
        exact Finset.disjoint_union_left.mpr
          ⟨disjoint_map_embL_embR base1 block2, disjoint_map_of_disjoint (embR n1 n2) hblock2_disj⟩
      · intro i
        simp only [blocks, Fin.snoc_castSucc, base]
        exact Finset.disjoint_union_left.mpr
          ⟨disjoint_map_of_disjoint (embL n1 n2) (hbl1_base i),
            (disjoint_map_embL_embR (blocks1 i) base2).symm⟩
    · intro i j
      refine Fin.lastCases ?_ ?_ i <;> refine Fin.lastCases ?_ ?_ j
      · intro hij; exact (hij rfl).elim
      · intro j' _
        simp only [blocks, Fin.snoc_last, Fin.snoc_castSucc]
        exact (disjoint_map_embL_embR (blocks1 j') block2).symm
      · intro i' _
        simp only [blocks, Fin.snoc_last, Fin.snoc_castSucc]
        exact disjoint_map_embL_embR (blocks1 i') block2
      · intro i' j' hij
        have hij' : j' ≠ i' := fun h => hij (by rw [h])
        simp only [blocks, Fin.snoc_castSucc]
        exact disjoint_map_of_disjoint (embL n1 n2) (hbl1_pair hij')
    · intro t
      let t1 : Finset (Fin d) := Finset.univ.filter (fun i => i.castSucc ∈ t)
      have hUmem : base1 ∪ t1.biUnion blocks1 ∈ Rstar := hbl1_mem t1
      by_cases hlast : Fin.last d ∈ t
      · have heq : base ∪ t.biUnion blocks = mapL (base1 ∪ t1.biUnion blocks1) ∪ mapR B2 := by
          ext x
          simp only [base, mapL, mapR, Finset.mem_union, Finset.mem_biUnion, Finset.mem_map]
          constructor
          · rintro ((⟨u, hu, rfl⟩ | ⟨v, hv, rfl⟩) | ⟨j, hjt, hjx⟩)
            · exact Or.inl ⟨u, Or.inl hu, rfl⟩
            · exact Or.inr ⟨v, hssub.le hv, rfl⟩
            · refine Fin.lastCases ?_ ?_ j hjt hjx
              · intro _ hmem
                simp only [blocks, Fin.snoc_last, mapR, Finset.mem_map] at hmem
                rcases hmem with ⟨v, hv, rfl⟩
                exact Or.inr ⟨v, (Finset.mem_sdiff.mp hv).1, rfl⟩
              · intro i hi hmem
                simp only [blocks, Fin.snoc_castSucc, mapL, Finset.mem_map] at hmem
                rcases hmem with ⟨u, hu, rfl⟩
                exact Or.inl ⟨u, Or.inr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, hu⟩, rfl⟩
          · rintro (⟨u, hu, rfl⟩ | ⟨v, hv, rfl⟩)
            · rcases hu with hu1 | ⟨i, hi, hui⟩
              · exact Or.inl (Or.inl ⟨u, hu1, rfl⟩)
              · refine Or.inr ⟨i.castSucc, (Finset.mem_filter.mp hi).2, ?_⟩
                simp only [blocks, Fin.snoc_castSucc, mapL, Finset.mem_map]
                exact ⟨u, hui, rfl⟩
            · by_cases hv2 : v ∈ base2
              · exact Or.inl (Or.inr ⟨v, hv2, rfl⟩)
              · refine Or.inr ⟨Fin.last d, hlast, ?_⟩
                simp only [blocks, Fin.snoc_last, mapR, Finset.mem_map]
                exact ⟨v, Finset.mem_sdiff.mpr ⟨hv, hv2⟩, rfl⟩
        rw [heq]
        rw [← hslice_B2] at hUmem
        exact (Finset.mem_filter.mp hUmem).2
      · have heq : base ∪ t.biUnion blocks = mapL (base1 ∪ t1.biUnion blocks1) ∪ mapR base2 := by
          ext x
          simp only [base, mapL, mapR, Finset.mem_union, Finset.mem_biUnion, Finset.mem_map]
          constructor
          · rintro ((⟨u, hu, rfl⟩ | ⟨v, hv, rfl⟩) | ⟨j, hjt, hjx⟩)
            · exact Or.inl ⟨u, Or.inl hu, rfl⟩
            · exact Or.inr ⟨v, hv, rfl⟩
            · refine Fin.lastCases ?_ ?_ j hjt hjx
              · intro hmem _; exact (hlast hmem).elim
              · intro i hi hmem
                simp only [blocks, Fin.snoc_castSucc, mapL, Finset.mem_map] at hmem
                rcases hmem with ⟨u, hu, rfl⟩
                exact Or.inl ⟨u, Or.inr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, hu⟩, rfl⟩
          · rintro (⟨u, hu, rfl⟩ | ⟨v, hv, rfl⟩)
            · rcases hu with hu1 | ⟨i, hi, hui⟩
              · exact Or.inl (Or.inl ⟨u, hu1, rfl⟩)
              · refine Or.inr ⟨i.castSucc, (Finset.mem_filter.mp hi).2, ?_⟩
                simp only [blocks, Fin.snoc_castSucc, mapL, Finset.mem_map]
                exact ⟨u, hui, rfl⟩
            · exact Or.inl (Or.inr ⟨v, hv, rfl⟩)
        rw [heq]
        rw [← hslice_base2] at hUmem
        exact (Finset.mem_filter.mp hUmem).2

end OMA.P_Erdos782_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Erdos782_erdos_782_parts_ii_R1_H2_R1.H2 := by
  intro K d hK
  exact OMA.P_Erdos782_R1_H2_R1_H2.density_hales_jewett_binary d K hK
