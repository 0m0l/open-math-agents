import OMAStatements.S_arxiv_2204_08930
import Mathlib

namespace OMA.arxiv_2204_08930_proof

open OMA.S_arxiv_2204_08930

abbrev K := ZMod 2
abbrev V (r : ℕ) := Fin r → ZMod 2

lemma vadd_self {r : ℕ} (x : V r) : x + x = 0 := by
  funext i
  exact CharTwo.add_self_eq_zero (x i)

lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

lemma key {r : ℕ} (S : Set (V r)) (v1 v2 v3 : V r)
    (h : v3 ∈ Submodule.span K (insert v1 (insert v2 S)))
    (h0 : v3 ∉ Submodule.span K S) (h1 : v3 + v1 ∉ Submodule.span K S)
    (h2 : v3 + v2 ∉ Submodule.span K S) :
    v3 + v1 + v2 ∈ Submodule.span K S := by
  obtain ⟨a, z, hz, rfl⟩ := Submodule.mem_span_insert.1 h
  obtain ⟨b, w, hw, rfl⟩ := Submodule.mem_span_insert.1 hz
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
  · simp only [zero_smul, zero_add] at h0
    exact absurd hw h0
  · have e : (0 : K) • v1 + ((1 : K) • v2 + w) + v2 = w + (v2 + v2) := by
      simp only [zero_smul, one_smul, zero_add]; abel
    rw [e, vadd_self, add_zero] at h2
    exact absurd hw h2
  · have e : (1 : K) • v1 + ((0 : K) • v2 + w) + v1 = w + (v1 + v1) := by
      simp only [zero_smul, one_smul, zero_add]; abel
    rw [e, vadd_self, add_zero] at h1
    exact absurd hw h1
  · have e : (1 : K) • v1 + ((1 : K) • v2 + w) + v1 + v2 = w + (v1 + v1) + (v2 + v2) := by
      simp only [one_smul]; abel
    rw [e, vadd_self, vadd_self, add_zero, add_zero]
    exact hw

noncomputable def Fam (r N : ℕ) (φ : Fin N → V r) : Finset (Finset (Fin N)) := by
  classical
  exact Finset.univ.filter (fun A => A.card = r ∧ LinearIndepOn K φ (A : Set (Fin N)))

lemma mem_Fam {r N : ℕ} {φ : Fin N → V r} {A : Finset (Fin N)} :
    A ∈ Fam r N φ ↔ A.card = r ∧ LinearIndepOn K φ (A : Set (Fin N)) := by
  unfold Fam
  simp

lemma span_top {r N : ℕ} {φ : Fin N → V r} {T : Finset (Fin N)} (hc : T.card = r)
    (hT : LinearIndepOn K φ (T : Set (Fin N))) :
    Submodule.span K (φ '' (T : Set (Fin N))) = ⊤ := by
  have h := LinearIndependent.span_eq_top_of_card_eq_finrank' (K := K) hT
    (by rw [Module.finrank_fin_fun]; simp [hc])
  rw [Set.image_eq_range]
  exact h

lemma daisy_free {r N : ℕ} (φ : Fin N → V r) : ¬ HasDaisy 2 r (Fam r N φ) := by
  classical
  rintro ⟨s, u, hs, hus, hF⟩
  have hpair : ∀ a b : Fin (2 * 2), a ≠ b →
      (insert (u a) (insert (u b) s)).card = r ∧
      LinearIndepOn K φ (insert (u a) (insert (u b) (s : Set (Fin N)))) := by
    intro a b hab
    have h := mem_Fam.1 (hF {a, b} (Finset.card_pair hab))
    have e : s ∪ Finset.map u {a, b} = insert (u a) (insert (u b) s) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_map, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (h | ⟨y, (rfl | rfl), rfl⟩)
        · exact Or.inr (Or.inr h)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · rintro (rfl | rfl | h)
        · exact Or.inr ⟨a, Or.inl rfl, rfl⟩
        · exact Or.inr ⟨b, Or.inr rfl, rfl⟩
        · exact Or.inl h
    rw [e] at h
    refine ⟨h.1, ?_⟩
    have h2 := h.2
    simpa only [Finset.coe_insert] using h2
  set S : Set (V r) := φ '' (s : Set (Fin N)) with hS
  have F1 : ∀ a b : Fin (2 * 2), a ≠ b →
      φ (u a) ∉ Submodule.span K (insert (φ (u b)) S) := by
    intro a b hab
    have hb := (hpair a b hab).2
    have h' : LinearIndepOn K φ (insert (u b) (s : Set (Fin N))) :=
      hb.mono (Set.subset_insert _ _)
    have hnot : u a ∉ insert (u b) (s : Set (Fin N)) := by
      rw [Set.mem_insert_iff, not_or]
      exact ⟨fun h => hab (u.injective h), by simpa using hus a⟩
    have := (h'.notMem_span_iff).2 ⟨hb, hnot⟩
    rwa [Set.image_insert_eq] at this
  have G0 : ∀ a b : Fin (2 * 2), a ≠ b → φ (u a) ∉ Submodule.span K S := by
    intro a b hab h
    exact F1 a b hab (Submodule.span_mono (Set.subset_insert _ _) h)
  have G1 : ∀ a b : Fin (2 * 2), a ≠ b →
      φ (u a) + φ (u b) ∉ Submodule.span K S := by
    intro a b hab h
    apply F1 a b hab
    have e : φ (u a) = (φ (u a) + φ (u b)) + φ (u b) := by
      rw [add_assoc, vadd_self, add_zero]
    rw [e]
    exact Submodule.add_mem _ (Submodule.span_mono (Set.subset_insert _ _) h)
      (Submodule.subset_span (Set.mem_insert _ _))
  let i0 : Fin (2 * 2) := ⟨0, by norm_num⟩
  let i1 : Fin (2 * 2) := ⟨1, by norm_num⟩
  let i2 : Fin (2 * 2) := ⟨2, by norm_num⟩
  let i3 : Fin (2 * 2) := ⟨3, by norm_num⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1]
  have h20 : i2 ≠ i0 := by simp [i0, i2]
  have h21 : i2 ≠ i1 := by simp [i1, i2]
  have h30 : i3 ≠ i0 := by simp [i0, i3]
  have h31 : i3 ≠ i1 := by simp [i1, i3]
  have h23 : i2 ≠ i3 := by simp [i2, i3]
  obtain ⟨hc01, hl01⟩ := hpair i0 i1 h01
  have top := span_top hc01 (by simpa only [Finset.coe_insert] using hl01)
  rw [Finset.coe_insert, Finset.coe_insert, Set.image_insert_eq, Set.image_insert_eq] at top
  have m2 : φ (u i2) ∈ Submodule.span K (insert (φ (u i0)) (insert (φ (u i1)) S)) := by
    rw [top]; exact Submodule.mem_top
  have m3 : φ (u i3) ∈ Submodule.span K (insert (φ (u i0)) (insert (φ (u i1)) S)) := by
    rw [top]; exact Submodule.mem_top
  have k2 := key S _ _ _ m2 (G0 i2 i0 h20) (G1 i2 i0 h20) (G1 i2 i1 h21)
  have k3 := key S _ _ _ m3 (G0 i3 i0 h30) (G1 i3 i0 h30) (G1 i3 i1 h31)
  apply G1 i2 i3 h23
  have e : φ (u i2) + φ (u i3) =
      (φ (u i2) + φ (u i0) + φ (u i1)) + (φ (u i3) + φ (u i0) + φ (u i1)) := by
    have a0 := vadd_self (φ (u i0))
    have a1 := vadd_self (φ (u i1))
    calc φ (u i2) + φ (u i3)
        = φ (u i2) + φ (u i3) + (φ (u i0) + φ (u i0)) + (φ (u i1) + φ (u i1)) := by
          rw [a0, a1, add_zero, add_zero]
      _ = _ := by abel
  rw [e]
  exact Submodule.add_mem _ k2 k3


noncomputable def P (r : ℕ) : ℝ := ∏ i : Fin r, (1 - (1 / 2 : ℝ) ^ (i.val + 1))

lemma P_bound (r : ℕ) (hr : 1 ≤ r) : 1 / 4 + (1 / 2 : ℝ) ^ (r + 1) ≤ P r := by
  induction r, hr using Nat.le_induction with
  | base => simp [P]; norm_num
  | succ m hm ih =>
    have hstep : P (m + 1) = P m * (1 - (1 / 2 : ℝ) ^ (m + 1)) := by
      unfold P
      rw [Fin.prod_univ_castSucc]
      simp
    rw [hstep]
    have hy : (1 / 2 : ℝ) ^ (m + 1) ≤ 1 / 4 := by
      calc (1 / 2 : ℝ) ^ (m + 1) ≤ (1 / 2) ^ 2 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ = 1 / 4 := by norm_num
    have hy0 : 0 ≤ (1 / 2 : ℝ) ^ (m + 1) := by positivity
    have e : (1 / 2 : ℝ) ^ (m + 1 + 1) = (1 / 2) ^ (m + 1) / 2 := by
      rw [pow_succ]; ring
    rw [e]
    have h1 : 0 ≤ 1 - (1 / 2 : ℝ) ^ (m + 1) := by linarith
    nlinarith [mul_le_mul_of_nonneg_right ih h1]

lemma prod_bound (r : ℕ) :
    (2 ^ r) ^ r ≤ 4 * ∏ i : Fin r, (2 ^ r - 2 ^ (i : ℕ)) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  have hcast : ((∏ i : Fin r, (2 ^ r - 2 ^ (i : ℕ)) : ℕ) : ℝ) =
      ((2 : ℝ) ^ r) ^ r * P r := by
    rw [Nat.cast_prod]
    have : ∀ i : Fin r, (((2 ^ r - 2 ^ (i : ℕ) : ℕ)) : ℝ) =
        (2 : ℝ) ^ r * (1 - (1 / 2 : ℝ) ^ ((Fin.rev i).val + 1)) := by
      intro i
      have hi : (i : ℕ) < r := i.isLt
      rw [Nat.cast_sub (Nat.pow_le_pow_right (by norm_num) hi.le)]
      push_cast
      have hrev : (Fin.rev i).val + 1 = r - i := by rw [Fin.val_rev]; omega
      rw [hrev]
      have h2 : (2 : ℝ) ^ r = 2 ^ (i : ℕ) * 2 ^ (r - i) := by
        rw [← pow_add, Nat.add_sub_cancel' hi.le]
      rw [h2, one_div_pow]
      have : (2 : ℝ) ^ (r - (i : ℕ)) ≠ 0 := by positivity
      field_simp
    rw [Finset.prod_congr rfl (fun i _ => this i), Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    unfold P
    exact Equiv.prod_comp Fin.revPerm (fun i : Fin r => (1 - (1 / 2 : ℝ) ^ (i.val + 1)))
  have hP := P_bound r hr
  have hq : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (r + 1) := by positivity
  have hpos : (0 : ℝ) ≤ ((2 : ℝ) ^ r) ^ r := by positivity
  have : (((2 ^ r) ^ r : ℕ) : ℝ) ≤ ((4 * ∏ i : Fin r, (2 ^ r - 2 ^ (i : ℕ)) : ℕ) : ℝ) := by
    rw [Nat.cast_mul, hcast]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hP hpos]
  exact_mod_cast this

lemma count_bound (r L N : ℕ) (e : V r × Fin L ≃ Fin N) :
    N.choose r ≤ 4 * (Fam r N (fun i => (e.symm i).1)).card := by
  classical
  set φ : Fin N → V r := fun i => (e.symm i).1 with hφ
  have hN : N = 2 ^ r * L := by
    have := Fintype.card_congr e
    simp at this
    linarith
  set S : Finset ((Fin r → V r) × (Fin r → Fin L)) :=
    (Finset.univ.filter (fun b => LinearIndependent K b)) ×ˢ Finset.univ with hSdef
  have hS : S.card = (∏ i : Fin r, (2 ^ r - 2 ^ (i : ℕ))) * L ^ r := by
    rw [hSdef, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin]
    congr 1
    have := card_linearIndependent (K := K) (V := V r) (k := r) (by simp)
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at this
    simpa using this
  let Ψ : (Fin r → V r) × (Fin r → Fin L) → Finset (Fin N) :=
    fun bc => Finset.univ.image (fun k => e (bc.1 k, bc.2 k))
  have hb : ∀ bc ∈ S, LinearIndependent K bc.1 := by
    intro bc hbc
    exact (Finset.mem_filter.1 (Finset.mem_product.1 hbc).1).2
  have hg_inj : ∀ bc ∈ S, Function.Injective (fun k => e (bc.1 k, bc.2 k)) := by
    intro bc hbc k l hkl
    have := congrArg Prod.fst (e.injective hkl)
    exact (hb bc hbc).injective this
  have hmaps : ∀ bc ∈ S, Ψ bc ∈ Fam r N φ := by
    intro bc hbc
    rw [mem_Fam]
    refine ⟨?_, ?_⟩
    · simp only [Ψ]
      rw [Finset.card_image_of_injective _ (hg_inj bc hbc)]
      simp
    · have hc : ((Ψ bc : Finset (Fin N)) : Set (Fin N)) =
          Set.range (fun k => e (bc.1 k, bc.2 k)) := by
        simp [Ψ]
      rw [hc, linearIndepOn_range_iff (hg_inj bc hbc)]
      have : φ ∘ (fun k => e (bc.1 k, bc.2 k)) = bc.1 := by
        funext k; simp [φ]
      rw [this]
      exact hb bc hbc
  have hfib : ∀ A ∈ Fam r N φ, (S.filter (fun bc => Ψ bc = A)).card ≤ r.factorial := by
    intro A hA
    have hAc : A.card = r := (mem_Fam.1 hA).1
    calc (S.filter (fun bc => Ψ bc = A)).card
        ≤ (Finset.univ : Finset (Fin r ↪ A)).card := by
          apply Finset.card_le_card_of_surjOn
            (fun f : Fin r ↪ A => ((fun k => (e.symm (f k)).1), (fun k => (e.symm (f k)).2)))
          intro bc hbc
          rw [Finset.mem_coe, Finset.mem_filter] at hbc
          obtain ⟨hbcS, hΨ⟩ := hbc
          have hmem : ∀ k, e (bc.1 k, bc.2 k) ∈ A := by
            intro k
            rw [← hΨ]
            exact Finset.mem_image_of_mem _ (Finset.mem_univ k)
          refine ⟨⟨fun k => ⟨e (bc.1 k, bc.2 k), hmem k⟩, ?_⟩,
            Finset.mem_coe.2 (Finset.mem_univ _), ?_⟩
          · intro k l hkl
            exact hg_inj bc hbcS (congrArg Subtype.val hkl)
          · show ((fun k => (e.symm (e (bc.1 k, bc.2 k))).1), (fun k => (e.symm (e (bc.1 k, bc.2 k))).2)) = bc
            simp
      _ = r.factorial := by
          rw [Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe,
            hAc, Nat.descFactorial_self]
  have hSle : S.card ≤ r.factorial * (Fam r N φ).card :=
    Finset.card_le_mul_card_image_of_maps_to hmaps _ hfib
  have h1 : N.choose r * r.factorial ≤ 4 * (Fam r N φ).card * r.factorial := by
    calc N.choose r * r.factorial = N.descFactorial r := by
          rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
      _ ≤ N ^ r := Nat.descFactorial_le_pow N r
      _ = (2 ^ r) ^ r * L ^ r := by rw [hN, mul_pow]
      _ ≤ (4 * ∏ i : Fin r, (2 ^ r - 2 ^ (i : ℕ))) * L ^ r :=
          Nat.mul_le_mul_right _ (prod_bound r)
      _ = 4 * S.card := by rw [hS]; ring
      _ ≤ 4 * (r.factorial * (Fam r N φ).card) := Nat.mul_le_mul_left _ hSle
      _ = 4 * (Fam r N φ).card * r.factorial := by ring
  exact Nat.le_of_mul_le_mul_right h1 (Nat.factorial_pos r)

lemma le_extremal {r n : ℕ} (F : Finset (Finset (Fin n))) (h1 : ∀ s ∈ F, s.card = r)
    (h2 : ¬ HasDaisy 2 r F) : F.card ≤ extremal 2 r n := by
  classical
  unfold extremal
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩)

lemma ext_spec (r n : ℕ) : ∃ F : Finset (Finset (Fin n)), (∀ s ∈ F, s.card = r) ∧
    ¬ HasDaisy 2 r F ∧ extremal 2 r n = F.card := by
  classical
  have hne : ¬ HasDaisy 2 r (∅ : Finset (Finset (Fin n))) := by
    rintro ⟨s, u, -, -, hp⟩
    have := hp ({(⟨0, by norm_num⟩ : Fin (2 * 2)), ⟨1, by norm_num⟩} : Finset (Fin (2 * 2))) (Finset.card_pair (by simp))
    simp at this
  have key : ∀ T : Finset (Finset (Finset (Fin n))), ∅ ∈ T →
      (∀ F ∈ T, (∀ s ∈ F, s.card = r) ∧ ¬ HasDaisy 2 r F) →
      ∃ F : Finset (Finset (Fin n)), (∀ s ∈ F, s.card = r) ∧
        ¬ HasDaisy 2 r F ∧ T.sup Finset.card = F.card := by
    intro T h0 hT
    obtain ⟨F, hF, hEq⟩ := Finset.exists_mem_eq_sup T ⟨∅, h0⟩ Finset.card
    exact ⟨F, (hT F hF).1, (hT F hF).2, hEq⟩
  unfold extremal
  exact key _ (by simp [hne]) (fun F hF => by simpa using hF)

lemma map_filter_succAbove {n : ℕ} (v : Fin (n + 1)) (B : Finset (Fin (n + 1)))
    (hv : v ∉ B) :
    (Finset.univ.filter (fun i => v.succAbove i ∈ B)).map v.succAboveEmb = B := by
  ext x
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, rfl⟩
    simpa using hi
  · intro hx
    have hxv : x ≠ v := fun h => hv (h ▸ hx)
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hxv
    exact ⟨i, hx, by simp⟩

lemma restrict_free {r n : ℕ} (v : Fin (n + 1)) (F : Finset (Finset (Fin (n + 1))))
    (hD : ¬ HasDaisy 2 r F) :
    ¬ HasDaisy 2 r (Finset.univ.filter (fun A : Finset (Fin n) => A.map v.succAboveEmb ∈ F)) := by
  rintro ⟨s, u, hs, hus, hp⟩
  apply hD
  refine ⟨s.map v.succAboveEmb, u.trans v.succAboveEmb, by simpa using hs, ?_, ?_⟩
  · intro i
    rw [Function.Embedding.trans_apply, Finset.mem_map']
    exact hus i
  · intro p hp'
    have := (Finset.mem_filter.1 (hp p hp')).2
    rw [Finset.map_union, Finset.map_map] at this
    exact this

lemma ext_mono (r n : ℕ) :
    extremal 2 r (n + 1) * (n + 1 - r) ≤ extremal 2 r n * (n + 1) := by
  classical
  obtain ⟨F, hFr, hFd, hE⟩ := ext_spec r (n + 1)
  rw [hE]
  have hsum : ∑ v : Fin (n + 1), (F.filter (fun A => v ∉ A)).card = F.card * (n + 1 - r) := by
    have h1 : ∀ v : Fin (n + 1),
        (F.filter (fun A => v ∉ A)).card = ∑ A ∈ F, if v ∉ A then 1 else 0 := by
      intro v
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    have h2 : ∀ A ∈ F, (∑ v : Fin (n + 1), if v ∉ A then 1 else 0) = n + 1 - r := by
      intro A hA
      rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
      have : (Finset.univ.filter (fun v => v ∉ A)) = Aᶜ := by
        ext x; simp
      rw [this, Finset.card_compl, Fintype.card_fin, hFr A hA]
    rw [Finset.sum_congr rfl (fun v _ => h1 v), Finset.sum_comm, Finset.sum_congr rfl h2,
      Finset.sum_const, smul_eq_mul]
  by_contra hlt
  push_neg at hlt
  have hall : ∀ v : Fin (n + 1),
      (n + 1) * (F.filter (fun A => v ∉ A)).card < F.card * (n + 1 - r) := by
    intro v
    let G := Finset.univ.filter (fun A : Finset (Fin n) => A.map v.succAboveEmb ∈ F)
    have hG : G.card ≤ extremal 2 r n := by
      apply le_extremal G _ (restrict_free v F hFd)
      intro A hA
      have := hFr _ (Finset.mem_filter.1 hA).2
      simpa using this
    have hGc : (F.filter (fun A => v ∉ A)).card ≤ G.card := by
      apply Finset.card_le_card_of_injOn
        (fun B => Finset.univ.filter (fun i => v.succAbove i ∈ B))
      · intro B hB
        rw [Finset.mem_coe, Finset.mem_filter] at hB
        simp only [Finset.mem_coe, G, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [map_filter_succAbove v B hB.2]
        exact hB.1
      · intro B1 hB1 B2 hB2 h
        rw [Finset.mem_coe, Finset.mem_filter] at hB1 hB2
        rw [← map_filter_succAbove v B1 hB1.2, ← map_filter_succAbove v B2 hB2.2]
        exact congrArg (fun X => Finset.map v.succAboveEmb X) h
    calc (n + 1) * (F.filter (fun A => v ∉ A)).card ≤ (n + 1) * extremal 2 r n :=
          Nat.mul_le_mul_left _ (hGc.trans hG)
      _ = extremal 2 r n * (n + 1) := mul_comm _ _
      _ < F.card * (n + 1 - r) := hlt
  have := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun v _ => hall v)
  rw [← Finset.mul_sum, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at this
  exact lt_irrefl _ this

noncomputable def ratio (r n : ℕ) : ℝ := (extremal 2 r n : ℝ) / (n.choose r : ℕ)

lemma ratio_succ {r n : ℕ} (h : r ≤ n) : ratio r (n + 1) ≤ ratio r n := by
  unfold ratio
  have hc0 : 0 < n.choose r := Nat.choose_pos h
  have hc1 : 0 < (n + 1).choose r := Nat.choose_pos (by omega)
  rw [div_le_div_iff₀ (by exact_mod_cast hc1) (by exact_mod_cast hc0)]
  have hpos : 0 < n + 1 - r := by omega
  have key : extremal 2 r (n + 1) * n.choose r * (n + 1 - r) ≤
      extremal 2 r n * (n + 1).choose r * (n + 1 - r) := by
    calc extremal 2 r (n + 1) * n.choose r * (n + 1 - r)
        = extremal 2 r (n + 1) * (n + 1 - r) * n.choose r := by ring
      _ ≤ extremal 2 r n * (n + 1) * n.choose r := Nat.mul_le_mul_right _ (ext_mono r n)
      _ = extremal 2 r n * (n.choose r * (n + 1)) := by ring
      _ = extremal 2 r n * ((n + 1).choose r * (n + 1 - r)) := by rw [Nat.choose_mul_succ_eq]
      _ = extremal 2 r n * (n + 1).choose r * (n + 1 - r) := by ring
  have := Nat.le_of_mul_le_mul_right key hpos
  exact_mod_cast this

lemma ratio_le {r n : ℕ} (h : r ≤ n) (k : ℕ) : ratio r (n + k) ≤ ratio r n := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc ratio r (n + (k + 1)) = ratio r (n + k + 1) := by rw [Nat.add_succ]
      _ ≤ ratio r (n + k) := ratio_succ (by omega)
      _ ≤ ratio r n := ih

lemma density_ge (r : ℕ) (hr : 2 ≤ r) : (1 / 4 : ℝ) ≤ density 2 r := by
  unfold density
  have : Nonempty {k : ℕ // r ≤ k} := ⟨⟨r, le_rfl⟩⟩
  apply le_ciInf
  rintro ⟨n, hn⟩
  show (1 / 4 : ℝ) ≤ ratio r n
  have hcard : Fintype.card (V r × Fin n) = 2 ^ r * n := by simp
  let e : V r × Fin n ≃ Fin (2 ^ r * n) := Fintype.equivFinOfCardEq hcard
  have hc := count_bound r n (2 ^ r * n) e
  have hx := le_extremal (Fam r (2 ^ r * n) (fun i => (e.symm i).1))
    (fun s hs => (mem_Fam.1 hs).1) (daisy_free _)
  have hNn : n ≤ 2 ^ r * n := Nat.le_mul_of_pos_left n (by positivity)
  have hN : (1 / 4 : ℝ) ≤ ratio r (2 ^ r * n) := by
    unfold ratio
    have hpos : (0 : ℝ) < ((2 ^ r * n).choose r : ℕ) := by
      exact_mod_cast Nat.choose_pos (le_trans hn hNn)
    rw [le_div_iff₀ hpos]
    have : (2 ^ r * n).choose r ≤ 4 * extremal 2 r (2 ^ r * n) :=
      hc.trans (Nat.mul_le_mul_left _ hx)
    have : (((2 ^ r * n).choose r : ℕ) : ℝ) ≤ 4 * (extremal 2 r (2 ^ r * n) : ℝ) := by
      exact_mod_cast this
    linarith
  have := ratio_le hn (2 ^ r * n - n)
  rw [Nat.add_sub_cancel' hNn] at this
  linarith

end OMA.arxiv_2204_08930_proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2204_08930.main) := by
  intro h
  have ht := h 2 le_rfl
  have hev : ∀ᶠ r in Filter.atTop, OMA.S_arxiv_2204_08930.density 2 r < 1 / 4 :=
    ht.eventually (eventually_lt_nhds (by norm_num))
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.1 hev
  have h1 := hR (max R 2) (le_max_left _ _)
  have h2 := OMA.arxiv_2204_08930_proof.density_ge (max R 2) (le_max_right _ _)
  linarith
