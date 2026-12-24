import OMAStatements.S_arxiv_1905_03386
import Mathlib

open OMA.S_arxiv_1905_03386

private lemma zariski_quad {ι : Type} [Fintype ι] (M : Matrix ι ι ℝ) (m : ι → ℝ)
    (hsym : M.IsSymm) (hm : ∀ i, 0 < m i) (hMm : M.mulVec m = 0) (x : ι → ℝ) :
    dotProduct x (M.mulVec x) =
      -(1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, M i j * m i * m j * (x i / m i - x j / m j) ^ 2 := by
  have hrow : ∀ i, ∑ j : ι, M i j * m j = 0 := fun i => congrFun hMm i
  have hcol : ∀ j, ∑ i : ι, M i j * m i = 0 := fun j => by
    have := hrow j
    refine Eq.trans ?_ this
    refine Finset.sum_congr rfl fun i _ => ?_
    have hij : M i j = M j i := congrFun (congrFun hsym j) i
    rw [hij]
  have hexp : ∀ i j : ι,
      M i j * m i * m j * (x i / m i - x j / m j) ^ 2 =
        x i ^ 2 / m i * (M i j * m j) + x j ^ 2 / m j * (M i j * m i) - 2 * x i * (M i j * x j) := by
    intro i j
    have hi : m i ≠ 0 := (hm i).ne'
    have hj : m j ≠ 0 := (hm j).ne'
    field_simp [hi, hj]
    ring
  simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 : ∑ i : ι, ∑ j : ι, x i ^ 2 / m i * (M i j * m j) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Finset.mul_sum, hrow i, mul_zero]
  have h2 : ∑ i : ι, ∑ j : ι, x j ^ 2 / m j * (M i j * m i) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Finset.mul_sum, hcol j, mul_zero]
  rw [h1, h2, zero_add, zero_sub]
  have hdot : dotProduct x (M.mulVec x) = ∑ i : ι, ∑ j : ι, x i * (M i j * x j) := by
    simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [hdot]
  have hfac : ∑ i : ι, ∑ j : ι, 2 * x i * (M i j * x j) =
      2 * ∑ i : ι, ∑ j : ι, x i * (M i j * x j) := by
    simp_rw [Finset.mul_sum, mul_assoc]
  rw [hfac]
  ring

private lemma zariski_of_conn {ι : Type} [Fintype ι] [Nonempty ι]
    (M : Matrix ι ι ℝ) (m : ι → ℝ)
    (hsym : M.IsSymm) (hoff : ∀ i j, i ≠ j → 0 ≤ M i j)
    (hm : ∀ i, 0 < m i) (hMm : M.mulVec m = 0)
    (hconn : ∀ i j : ι, Relation.ReflTransGen (fun a b => a ≠ b ∧ 0 < M a b) i j) :
    IsZariski ι M m := by
  have hle : ∀ x : ι → ℝ, dotProduct x (M.mulVec x) ≤ 0 := by
    intro x
    rw [zariski_quad M m hsym hm hMm x]
    have hsum : 0 ≤ ∑ i : ι, ∑ j : ι, M i j * m i * m j * (x i / m i - x j / m j) ^ 2 :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        by
          by_cases h : i = j
          · subst h; simp
          · exact mul_nonneg (mul_nonneg (mul_nonneg (hoff i j h) (hm i).le) (hm j).le) (sq_nonneg _)
    linarith
  have hq0 : ∀ x : ι → ℝ, dotProduct x (M.mulVec x) = 0 ↔ ∃ c : ℝ, x = c • m := by
    intro x
    constructor
    · intro hx
      rw [zariski_quad M m hsym hm hMm x] at hx
      have hsum : ∑ i : ι, ∑ j : ι, M i j * m i * m j * (x i / m i - x j / m j) ^ 2 = 0 := by
        linarith
      have hterm0 : ∀ i j : ι, M i j * m i * m j * (x i / m i - x j / m j) ^ 2 = 0 := by
        intro i j
        have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i' _ => Finset.sum_nonneg fun j' _ =>
          by
            by_cases h : i' = j'
            · subst h; simp
            · exact mul_nonneg (mul_nonneg (mul_nonneg (hoff i' j' h) (hm i').le) (hm j').le) (sq_nonneg _))).mp hsum i (Finset.mem_univ i)
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun j' _ =>
          by
            by_cases h : i = j'
            · subst h; simp
            · exact mul_nonneg (mul_nonneg (mul_nonneg (hoff i j' h) (hm i).le) (hm j').le) (sq_nonneg _))).mp hi j (Finset.mem_univ j)
      have hratio : ∀ i j : ι, i ≠ j → 0 < M i j → x i / m i = x j / m j := by
        intro i j _ hpos
        have h0 := hterm0 i j
        have hprod : M i j * m i * m j ≠ 0 := (mul_pos (mul_pos hpos (hm i)) (hm j)).ne'
        have hsq : (x i / m i - x j / m j) ^ 2 = 0 := (mul_eq_zero.mp h0).resolve_left hprod
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
      obtain ⟨i₀⟩ := ‹Nonempty ι›
      refine ⟨x i₀ / m i₀, ?_⟩
      funext j
      have heq : x i₀ / m i₀ = x j / m j := by
        induction hconn i₀ j with
        | refl => rfl
        | tail _ hstep ih => exact ih.trans (hratio _ _ hstep.1 hstep.2)
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [heq, div_mul_cancel₀ _ (hm j).ne']
    · rintro ⟨c, rfl⟩
      simp [Matrix.mulVec_smul, hMm]
  have hker : ∀ x : ι → ℝ, M.mulVec x = 0 ↔ ∃ c : ℝ, x = c • m := by
    intro x
    constructor
    · intro hx; exact (hq0 x).mp (by simp [hx])
    · rintro ⟨c, rfl⟩; simp [Matrix.mulVec_smul, hMm]
  have hker_eq : LinearMap.ker M.mulVecLin = Submodule.span ℝ {m} := by
    ext x
    change M.mulVec x = 0 ↔ x ∈ Submodule.span ℝ {m}
    rw [hker x, Submodule.mem_span_singleton]
    exact ⟨fun ⟨c, hc⟩ => ⟨c, hc.symm⟩, fun ⟨c, hc⟩ => ⟨c, hc.symm⟩⟩
  have hm_ne : m ≠ 0 := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    intro h0
    have := congrFun h0 i₀
    change m i₀ = 0 at this
    linarith [hm i₀]
  have hker_dim : Module.finrank ℝ (LinearMap.ker M.mulVecLin) = 1 := by
    rw [hker_eq, finrank_span_singleton hm_ne]
  have hrn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [hker_dim, Module.finrank_pi] at hrn
  have hdim : Module.finrank ℝ (LinearMap.range M.mulVecLin) = Fintype.card ι - 1 := by
    omega
  exact ⟨hm, hMm, hle, hq0, hker, hdim⟩

private lemma adjMatrix_symm {ι : Type} [DecidableEq ι] [Fintype ι]
    (adj : ι → ι → Prop) [DecidableRel adj]
    (hsym : ∀ i j, adj i j ↔ adj j i) : (adjMatrix adj).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, adjMatrix]
  by_cases h : i = j
  · subst h; simp
  · rw [if_neg h, if_neg (Ne.symm h)]
    by_cases hij : adj i j
    · rw [if_pos hij, if_pos ((hsym i j).mp hij)]
    · rw [if_neg hij, if_neg (mt (hsym i j).mpr hij)]

private lemma adjMatrix_off {ι : Type} [DecidableEq ι] [Fintype ι]
    (adj : ι → ι → Prop) [DecidableRel adj] :
    ∀ i j, i ≠ j → 0 ≤ adjMatrix adj i j := by
  intro i j hij
  simp only [adjMatrix, if_neg hij]
  split_ifs <;> norm_num

private lemma adjMatrix_mulVec {ι : Type} [DecidableEq ι] [Fintype ι]
    (adj : ι → ι → Prop) [DecidableRel adj] (hirr : ∀ i, ¬ adj i i)
    (m : ι → ℝ) (hdeg : ∀ i, ∑ j ∈ Finset.univ.filter (fun k => adj i k), m j = 2 * m i) :
    (adjMatrix adj).mulVec m = 0 := by
  funext i
  change ∑ j : ι, adjMatrix adj i j * m j = 0
  have hsplit : ∑ j : ι, adjMatrix adj i j * m j =
      adjMatrix adj i i * m i + ∑ j ∈ Finset.univ.erase i, adjMatrix adj i j * m j := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  rw [hsplit]
  have hdiag : adjMatrix adj i i = -2 := by simp [adjMatrix]
  rw [hdiag]
  have hoff_sum : ∑ j ∈ Finset.univ.erase i, adjMatrix adj i j * m j =
      ∑ j ∈ Finset.univ.filter (fun k => adj i k), m j := by
    have hsub : Finset.univ.filter (fun k => adj i k) ⊆ Finset.univ.erase i := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      exact Finset.mem_erase.mpr ⟨fun heq => hirr i (heq ▸ hk), Finset.mem_univ k⟩
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hne : i ≠ j := (Finset.mem_erase.mp (hsub hj)).1.symm
      have hadj : adj i j := (Finset.mem_filter.mp hj).2
      simp [adjMatrix, hne, hadj]
    · intro j hj hnot
      have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      have hnad : ¬ adj i j := by simpa [Finset.mem_filter] using hnot
      simp [adjMatrix, hne, hnad]
  rw [hoff_sum, hdeg i]
  ring

private lemma adjMatrix_pos {ι : Type} [DecidableEq ι] [Fintype ι]
    (adj : ι → ι → Prop) [DecidableRel adj] (hirr : ∀ i, ¬ adj i i)
    {i j : ι} (h : adj i j) : i ≠ j ∧ 0 < adjMatrix adj i j := by
  have hne : i ≠ j := fun heq => hirr i (heq ▸ h)
  exact ⟨hne, by simp [adjMatrix, hne, h]⟩

private lemma conn_via_zero {ι : Type} [DecidableEq ι] [Fintype ι]
    (adj : ι → ι → Prop) [DecidableRel adj] (hirr : ∀ i, ¬ adj i i)
    (hsym : ∀ i j, adj i j ↔ adj j i) (z : ι)
    (hreach : ∀ i : ι, Relation.ReflTransGen adj z i) :
    ∀ i j : ι, Relation.ReflTransGen (fun a b => a ≠ b ∧ 0 < adjMatrix adj a b) i j := by
  have hto : ∀ i : ι, Relation.ReflTransGen (fun a b => a ≠ b ∧ 0 < adjMatrix adj a b) z i := by
    intro i
    induction hreach i with
    | refl => exact .refl
    | tail _ hstep ih => exact ih.tail (adjMatrix_pos adj hirr hstep)
  have hfrom : ∀ i : ι, Relation.ReflTransGen (fun a b => a ≠ b ∧ 0 < adjMatrix adj a b) i z := by
    intro i
    induction hreach i with
    | refl => exact .refl
    | tail _ hstep ih => exact Relation.ReflTransGen.head (adjMatrix_pos adj hirr ((hsym _ _).mp hstep)) ih
  intro i j
  exact (hfrom i).trans (hto j)

private lemma kodairaA_zariski (k : ℕ) (hk : 2 ≤ k) :
    IsZariski (Fin k) (kodairaA k) (multA k) := by
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  by_cases hk2 : k = 2
  · subst hk2
    refine zariski_of_conn (kodairaA 2) (multA 2) ?_ ?_ (fun _ => by norm_num [multA]) ?_ ?_
    · ext i j; change kodairaA 2 j i = kodairaA 2 i j; fin_cases i <;> fin_cases j <;> rfl
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [kodairaA]
    · funext i; fin_cases i <;> simp [kodairaA, multA, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · intro i j
      fin_cases i <;> fin_cases j
      · exact .refl
      · exact .single ⟨by decide, by simp [kodairaA]⟩
      · exact .single ⟨by decide, by simp [kodairaA]⟩
      · exact .refl
  · let adj : Fin k → Fin k → Prop :=
      fun i j => i ≠ j ∧ ((i.1 + 1) % k = j.1 ∨ (j.1 + 1) % k = i.1)
    have heqM : kodairaA k = adjMatrix adj := by simp [kodairaA, hk2, adj]
    rw [heqM]
    have hirr : ∀ i : Fin k, ¬ adj i i := fun i h => h.1 rfl
    have hsym : ∀ i j : Fin k, adj i j ↔ adj j i := by
      intro i j; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1.symm, h2.symm⟩
    have hdeg : ∀ i : Fin k, ∑ j ∈ Finset.univ.filter (fun t => adj i t), multA k j =
        2 * multA k i := by
      intro i
      have hcard : (Finset.univ.filter (fun t : Fin k => adj i t)) =
          {⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩, ⟨(i.1 + k - 1) % k, Nat.mod_lt _ (by omega)⟩} := by
        ext ⟨j, hj⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, adj,
          Finset.mem_insert, Finset.mem_singleton, Fin.mk.injEq, ne_eq]
        constructor
        · rintro ⟨hne, h1 | h2⟩
          · exact Or.inl h1.symm
          · right
            have : (j + 1) % k = i.1 := h2
            by_cases hj' : j + 1 < k
            · rw [Nat.mod_eq_of_lt hj'] at this
              have hi' : i.1 + k - 1 = j + k := by omega
              rw [hi', Nat.add_mod_right, Nat.mod_eq_of_lt hj]
            · have hjk : j = k - 1 := by omega
              subst hjk
              rw [show k - 1 + 1 = k by omega, Nat.mod_self] at this
              rw [← this, zero_add, Nat.mod_eq_of_lt (by omega)]
        · rintro (rfl | rfl)
          · refine ⟨?_, Or.inl rfl⟩
            intro heq
            have hv := congrArg Fin.val heq
            dsimp only at hv
            by_cases h1 : i.1 + 1 < k
            · rw [Nat.mod_eq_of_lt h1] at hv; omega
            · rw [show i.1 + 1 = k by omega, Nat.mod_self] at hv; omega
          · refine ⟨?_, Or.inr ?_⟩
            · intro heq
              have hv := congrArg Fin.val heq
              dsimp only at hv
              by_cases h0 : i.1 = 0
              · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)] at hv; omega
              · rw [show i.1 + k - 1 = (i.1 - 1) + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega
            · by_cases h0 : i.1 = 0
              · rw [h0, zero_add, Nat.mod_eq_of_lt (show k - 1 < k by omega),
                  show k - 1 + 1 = k by omega, Nat.mod_self]
              · rw [show i.1 + k - 1 = (i.1 - 1) + k by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (show i.1 - 1 < k by omega),
                  show i.1 - 1 + 1 = i.1 by omega, Nat.mod_eq_of_lt i.2]
      rw [hcard]
      have hne12 : (⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) ≠
          ⟨(i.1 + k - 1) % k, Nat.mod_lt _ (by omega)⟩ := by
        intro heq
        have hv := congrArg Fin.val heq
        dsimp only at hv
        by_cases h0 : i.1 = 0
        · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
        · by_cases hlast : i.1 + 1 = k
          · rw [hlast, Nat.mod_self, show i.1 + k - 1 = (i.1 - 1) + k by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega
          · rw [Nat.mod_eq_of_lt (by omega), show i.1 + k - 1 = (i.1 - 1) + k by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega
      rw [Finset.sum_pair hne12]
      norm_num [multA]
    have hreach : ∀ i : Fin k, Relation.ReflTransGen adj ⟨0, by omega⟩ i := by
      intro ⟨i, hi⟩
      induction i with
      | zero => exact .refl
      | succ t ih =>
        have ht : t < k := by omega
        have hstep : adj ⟨t, ht⟩ ⟨t + 1, hi⟩ := by
          refine ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega, Or.inl ?_⟩
          exact Nat.mod_eq_of_lt hi
        exact (ih ht).tail hstep
    exact zariski_of_conn (adjMatrix adj) (multA k) (adjMatrix_symm adj hsym)
      (adjMatrix_off adj) (fun _ => by norm_num [multA]) (adjMatrix_mulVec adj hirr (multA k) hdeg)
      (conn_via_zero adj hirr hsym ⟨0, by omega⟩ hreach)

private lemma kodairaD0_zariski : IsZariski (Fin 5) (adjMatrix adjD0) multD0 := by
  have hirr : ∀ i : Fin 5, ¬ adjD0 i i := by intro i; fin_cases i <;> decide
  have hsym : ∀ i j : Fin 5, adjD0 i j ↔ adjD0 j i := by intro i j; fin_cases i <;> fin_cases j <;> decide
  have hdeg : ∀ i : Fin 5, ∑ j ∈ Finset.univ.filter (fun t => adjD0 i t), multD0 j = 2 * multD0 i := by
    intro i; fin_cases i
    · simp [Finset.sum_filter, Fin.sum_univ_succ, adjD0, multD0]; norm_num
    · simp [Finset.sum_filter, adjD0, multD0]
    · simp [Finset.sum_filter, adjD0, multD0]
    · simp [Finset.sum_filter, adjD0, multD0]
    · simp [Finset.sum_filter, adjD0, multD0]
  have hreach : ∀ i : Fin 5, Relation.ReflTransGen adjD0 0 i := by
    intro i; fin_cases i
    · exact .refl
    · exact .single (by decide)
    · exact .single (by decide)
    · exact .single (by decide)
    · exact .single (by decide)
  exact zariski_of_conn (adjMatrix adjD0) multD0 (adjMatrix_symm adjD0 hsym)
    (adjMatrix_off adjD0) (fun i => by fin_cases i <;> norm_num [multD0])
    (adjMatrix_mulVec adjD0 hirr multD0 hdeg) (conn_via_zero adjD0 hirr hsym 0 hreach)

private lemma kodairaD_zariski (k : ℕ) (hk : 1 ≤ k) :
    IsZariski (Fin (k + 5)) (adjMatrix (adjD k)) (multD k) := by
  have hirr : ∀ i : Fin (k + 5), ¬ adjD k i i := by
    intro ⟨i, hi⟩; simp [adjD]; omega
  have hsym : ∀ i j : Fin (k + 5), adjD k i j ↔ adjD k j i := by
    intro i j; unfold adjD
    constructor <;>
      rintro (h | h | h | h | h | h)
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  have hnbr : ∀ i : Fin (k + 5),
      Finset.univ.filter (fun j : Fin (k + 5) => adjD k i j) =
      if i.1 = 0 then {⟨1, by omega⟩, ⟨k + 1, by omega⟩, ⟨k + 2, by omega⟩}
      else if i.1 = k then {⟨k - 1, by omega⟩, ⟨k + 3, by omega⟩, ⟨k + 4, by omega⟩}
      else if hlt : i.1 < k then {⟨i.1 - 1, by omega⟩, ⟨i.1 + 1, by omega⟩}
      else if i.1 = k + 1 ∨ i.1 = k + 2 then {⟨0, by omega⟩}
      else {⟨k, by omega⟩} := by
    intro ⟨i, hi⟩
    have hmem : ∀ j : Fin (k + 5), j ∈ Finset.univ.filter (fun t => adjD k ⟨i, hi⟩ t) ↔ adjD k ⟨i, hi⟩ j := fun j => by
      simp
    by_cases h0 : i = 0
    · rw [if_pos h0]; ext ⟨j, hj⟩
      rw [hmem]; unfold adjD
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.mk.injEq, h0]
      subst h0
      exact ⟨fun h => by rcases h with h | h | h | h | h | h <;> omega,
             fun h => by rcases h with rfl | rfl | rfl <;> (try exact Or.inl ⟨by omega, rfl⟩) <;>
               exact Or.inr (Or.inr (Or.inl ⟨trivial, by omega⟩))⟩
    · by_cases hkt : i = k
      · rw [if_neg h0, if_pos hkt]; ext ⟨j, hj⟩
        rw [hmem]; unfold adjD
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.mk.injEq, hkt]
        subst hkt
        exact ⟨fun h => by rcases h with h | h | h | h | h | h <;> omega,
               fun h => by rcases h with rfl | rfl | rfl <;> (try exact Or.inr (Or.inl ⟨by omega, by omega⟩)) <;>
                 exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨trivial, by omega⟩))))⟩
      · by_cases hlt : i < k
        · rw [if_neg h0, if_neg hkt, dif_pos hlt]; ext ⟨j, hj⟩
          rw [hmem]; unfold adjD
          simp only [Finset.mem_insert, Finset.mem_singleton, Fin.mk.injEq]
          omega
        · by_cases h12 : i = k + 1 ∨ i = k + 2
          · rw [if_neg h0, if_neg hkt, dif_neg hlt, if_pos h12]; ext ⟨j, hj⟩
            rw [hmem]; unfold adjD
            simp only [Finset.mem_singleton, Fin.mk.injEq]
            omega
          · rw [if_neg h0, if_neg hkt, dif_neg hlt, if_neg h12]; ext ⟨j, hj⟩
            rw [hmem]; unfold adjD
            simp only [Finset.mem_singleton, Fin.mk.injEq]
            omega
  have hdeg : ∀ i : Fin (k + 5), ∑ j ∈ Finset.univ.filter (fun t => adjD k i t), multD k j = 2 * multD k i := by
    intro i
    rw [hnbr i]
    by_cases h0 : i.1 = 0
    · rw [if_pos h0]
      rw [Finset.sum_insert (by simp; omega),
          Finset.sum_insert (by simp [Fin.mk.injEq]),
          Finset.sum_singleton]
      simp [multD, h0, show 1 ≤ k by omega]
      norm_num
    · by_cases hkt : i.1 = k
      · rw [if_neg h0, if_pos hkt]
        rw [Finset.sum_insert (by simp [Fin.mk.injEq]; omega),
            Finset.sum_insert (by simp [Fin.mk.injEq]),
            Finset.sum_singleton]
        simp [multD, hkt, show k - 1 ≤ k by omega]
        norm_num
      · by_cases hlt : i.1 < k
        · rw [if_neg h0, if_neg hkt, dif_pos hlt]
          rw [Finset.sum_insert (by simp [Fin.mk.injEq]),
              Finset.sum_singleton]
          simp [multD, show i.1 - 1 ≤ k by omega, show i.1 + 1 ≤ k by omega, show i.1 ≤ k by omega]
          norm_num
        · by_cases h12 : i.1 = k + 1 ∨ i.1 = k + 2
          · rw [if_neg h0, if_neg hkt, dif_neg hlt, if_pos h12, Finset.sum_singleton]
            simp [multD, show ¬ i.1 ≤ k by omega]
          · rw [if_neg h0, if_neg hkt, dif_neg hlt, if_neg h12, Finset.sum_singleton]
            simp [multD, show ¬ i.1 ≤ k by omega]
  have hspine : ∀ t : ℕ, (ht : t ≤ k) → Relation.ReflTransGen (adjD k) ⟨0, by omega⟩ ⟨t, by omega⟩ := by
    intro t
    induction t with
    | zero => intro _; exact .refl
    | succ t ih =>
      intro ht
      exact (ih (by omega)).tail (Or.inl ⟨by dsimp only; omega, rfl⟩)
  have hreach : ∀ i : Fin (k + 5), Relation.ReflTransGen (adjD k) ⟨0, by omega⟩ i := by
    intro ⟨i, hi⟩
    by_cases hle : i ≤ k
    · exact hspine i hle
    · by_cases h1 : i = k + 1
      · subst h1; exact .single (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)))
      · by_cases h2 : i = k + 2
        · subst h2; exact .single (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)))
        · by_cases h3 : i = k + 3
          · subst h3; exact (hspine k le_rfl).tail (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)))))
          · have h4 : i = k + 4 := by omega
            subst h4; exact (hspine k le_rfl).tail (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)))))
  exact zariski_of_conn (adjMatrix (adjD k)) (multD k) (adjMatrix_symm (adjD k) hsym)
    (adjMatrix_off (adjD k)) (fun i => by unfold multD; split_ifs <;> norm_num)
    (adjMatrix_mulVec (adjD k) hirr (multD k) hdeg) (conn_via_zero (adjD k) hirr hsym ⟨0, by omega⟩ hreach)

private lemma kodairaE6_zariski : IsZariski (Fin 7) (adjMatrix adjE6) multE6 := by
  have hirr : ∀ i : Fin 7, ¬ adjE6 i i := by intro i; fin_cases i <;> decide
  have hsym : ∀ i j : Fin 7, adjE6 i j ↔ adjE6 j i := by intro i j; fin_cases i <;> fin_cases j <;> decide
  have hdeg : ∀ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun t => adjE6 i t), multE6 j = 2 * multE6 i := by
    intro i; fin_cases i <;> simp [Finset.sum_filter, Fin.sum_univ_succ, adjE6, multE6] <;> norm_num
  have hreach : ∀ i : Fin 7, Relation.ReflTransGen adjE6 0 i := by
    intro i; fin_cases i
    · exact .refl
    · exact .single (by decide)
    · exact .single (by decide)
    · exact .single (by decide)
    · exact (Relation.ReflTransGen.single (b := (1 : Fin 7)) (by decide)).tail (by decide)
    · exact (Relation.ReflTransGen.single (b := (2 : Fin 7)) (by decide)).tail (by decide)
    · exact (Relation.ReflTransGen.single (b := (3 : Fin 7)) (by decide)).tail (by decide)
  exact zariski_of_conn (adjMatrix adjE6) multE6 (adjMatrix_symm adjE6 hsym)
    (adjMatrix_off adjE6) (fun i => by fin_cases i <;> norm_num [multE6])
    (adjMatrix_mulVec adjE6 hirr multE6 hdeg) (conn_via_zero adjE6 hirr hsym 0 hreach)

private lemma kodairaE7_zariski : IsZariski (Fin 8) (adjMatrix adjE7) multE7 := by
  have hirr : ∀ i : Fin 8, ¬ adjE7 i i := by intro i; fin_cases i <;> decide
  have hsym : ∀ i j : Fin 8, adjE7 i j ↔ adjE7 j i := by intro i j; fin_cases i <;> fin_cases j <;> decide
  have hdeg : ∀ i : Fin 8, ∑ j ∈ Finset.univ.filter (fun t => adjE7 i t), multE7 j = 2 * multE7 i := by
    intro i; fin_cases i <;> simp [Finset.sum_filter, Fin.sum_univ_succ, adjE7, multE7] <;> norm_num
  have hreach : ∀ i : Fin 8, Relation.ReflTransGen adjE7 0 i := by
    have h01 : Relation.ReflTransGen adjE7 0 1 := .single (by decide)
    have h02 : Relation.ReflTransGen adjE7 0 2 := h01.tail (by decide)
    have h03 : Relation.ReflTransGen adjE7 0 3 := h02.tail (by decide)
    have h04 : Relation.ReflTransGen adjE7 0 4 := .single (by decide)
    have h05 : Relation.ReflTransGen adjE7 0 5 := h04.tail (by decide)
    have h06 : Relation.ReflTransGen adjE7 0 6 := h05.tail (by decide)
    have h07 : Relation.ReflTransGen adjE7 0 7 := .single (by decide)
    intro i; fin_cases i
    · exact .refl
    · exact h01
    · exact h02
    · exact h03
    · exact h04
    · exact h05
    · exact h06
    · exact h07
  exact zariski_of_conn (adjMatrix adjE7) multE7 (adjMatrix_symm adjE7 hsym)
    (adjMatrix_off adjE7) (fun i => by fin_cases i <;> norm_num [multE7])
    (adjMatrix_mulVec adjE7 hirr multE7 hdeg) (conn_via_zero adjE7 hirr hsym 0 hreach)

private lemma kodairaE8_zariski : IsZariski (Fin 9) (adjMatrix adjE8) multE8 := by
  have hirr : ∀ i : Fin 9, ¬ adjE8 i i := by intro i; fin_cases i <;> decide
  have hsym : ∀ i j : Fin 9, adjE8 i j ↔ adjE8 j i := by intro i j; fin_cases i <;> fin_cases j <;> decide
  have hdeg : ∀ i : Fin 9, ∑ j ∈ Finset.univ.filter (fun t => adjE8 i t), multE8 j = 2 * multE8 i := by
    intro i; fin_cases i <;> simp [Finset.sum_filter, Fin.sum_univ_succ, adjE8, multE8] <;> norm_num
  have hreach : ∀ i : Fin 9, Relation.ReflTransGen adjE8 0 i := by
    have h01 : Relation.ReflTransGen adjE8 0 1 := .single (by decide)
    have h02 : Relation.ReflTransGen adjE8 0 2 := h01.tail (by decide)
    have h03 : Relation.ReflTransGen adjE8 0 3 := h02.tail (by decide)
    have h04 : Relation.ReflTransGen adjE8 0 4 := h03.tail (by decide)
    have h05 : Relation.ReflTransGen adjE8 0 5 := h04.tail (by decide)
    have h06 : Relation.ReflTransGen adjE8 0 6 := .single (by decide)
    have h07 : Relation.ReflTransGen adjE8 0 7 := h06.tail (by decide)
    have h08 : Relation.ReflTransGen adjE8 0 8 := .single (by decide)
    intro i; fin_cases i
    · exact .refl
    · exact h01
    · exact h02
    · exact h03
    · exact h04
    · exact h05
    · exact h06
    · exact h07
    · exact h08
  exact zariski_of_conn (adjMatrix adjE8) multE8 (adjMatrix_symm adjE8 hsym)
    (adjMatrix_off adjE8) (fun i => by fin_cases i <;> norm_num [multE8])
    (adjMatrix_mulVec adjE8 hirr multE8 hdeg) (conn_via_zero adjE8 hirr hsym 0 hreach)

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_03386.main := by
  refine ⟨?_, kodairaA_zariski, kodairaD0_zariski, kodairaD_zariski,
    kodairaE6_zariski, kodairaE7_zariski, kodairaE8_zariski, ?_⟩
  · intro ι _ _ M m hsym hoff hm hMm
    exact ⟨zariski_quad M m hsym hm hMm,
      fun hconn => zariski_of_conn M m hsym hoff hm hMm hconn⟩
  · intro R E₂ E₃ E₄ _ _ _ _ p₂ hp2ne hp2ord
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨⟨x, y⟩, t, z, s⟩
      simp [add_assoc, hp2ord]
    · rintro ⟨⟨x, y⟩, t, z, s⟩ heq
      have hz : z + p₂ = z := by
        simpa using congrArg (fun q : (R × R) × E₂ × E₃ × E₄ => q.2.2.1) heq
      exact hp2ne (add_left_cancel (a := z) (by rw [hz, add_zero]))
    · intro y dx dt dz ds hy
      field_simp [hy]
