import OMAStatements.S_mo_422152
import Mathlib

open Finset
open OMA.S_mo_422152

private lemma hSym_eq_sum_antidiag : ∀ (n : ℕ) (α : Fin (n + 1) → ℂ) (k : ℕ),
    hSym α k = ∑ i ∈ range (k + 1), α (Fin.last n) ^ i * hSym (fun j : Fin n ↦ α j.castSucc) (k - i) := by
  intro n α k
  unfold hSym
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_sigma (range (k + 1))
    (fun i ↦ (Fintype.piFinset fun _ : Fin n ↦ range (k - i + 1)).filter (fun m : Fin n → ℕ ↦ (∑ j : Fin n, m j) = k - i))
    (fun p ↦ α (Fin.last n) ^ p.1 * ∏ j : Fin n, α j.castSucc ^ p.2 j)]
  refine Finset.sum_bij (fun m _ ↦ ⟨m (Fin.last n), fun j ↦ m j.castSucc⟩) ?_ ?_ ?_ ?_
  · intro m hm
    simp only [mem_filter, Fintype.mem_piFinset, mem_range] at hm
    have hsum : (∑ j : Fin n, m j.castSucc) + m (Fin.last n) = k := by
      simpa [Fin.sum_univ_castSucc] using hm.2
    simp only [mem_sigma, mem_range, mem_filter, Fintype.mem_piFinset]
    exact ⟨by omega, fun j ↦ by have hle' : m j.castSucc ≤ ∑ r : Fin n, m r.castSucc := Finset.single_le_sum (f := fun r : Fin n ↦ m r.castSucc) (fun _ _ ↦ Nat.zero_le _) (mem_univ j); omega, by omega⟩
  · intro a _ b _ hab
    simp only [Sigma.mk.inj_iff] at hab
    obtain ⟨hlast, hinit⟩ := hab
    have hinit' : (fun j : Fin n ↦ a j.castSucc) = (fun j : Fin n ↦ b j.castSucc) :=
      eq_of_heq hinit
    funext j
    refine Fin.lastCases hlast (fun i ↦ congrFun hinit' i) j
  · intro p hp
    simp only [mem_sigma, mem_range, mem_filter, Fintype.mem_piFinset] at hp
    obtain ⟨hi, hbound, hsum⟩ := hp
    refine ⟨Fin.snoc p.2 p.1, ?_, ?_⟩
    · simp only [mem_filter, Fintype.mem_piFinset, mem_range]
      refine ⟨?_, ?_⟩
      · intro j
        refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · simp [Fin.snoc_last]; omega
        · simp [Fin.snoc_castSucc]; have := hbound i; omega
      · rw [Fin.sum_univ_castSucc]; simp [Fin.snoc_last, Fin.snoc_castSucc]; omega
    · simp [Fin.snoc_last, Fin.snoc_castSucc]
  · intro m _
    rw [Fin.prod_univ_castSucc]; ring

private lemma hSym_zero_n (α : Fin 0 → ℂ) (k : ℕ) :
    hSym α k = if k = 0 then 1 else 0 := by
  unfold hSym
  by_cases hk : k = 0
  · subst hk
    rw [if_pos rfl]
    have hset : ((Fintype.piFinset fun _ : Fin 0 ↦ range 1).filter
        fun m : Fin 0 → ℕ ↦ (∑ j : Fin 0, m j) = 0) = {default} := by
      ext m
      constructor
      · intro _; exact Finset.mem_singleton.mpr (funext fun i : Fin 0 ↦ Fin.elim0 i)
      · intro h; rw [Finset.mem_singleton.mp h]; simp; exact funext fun i ↦ Fin.elim0 i
    rw [hset]; simp
  · rw [if_neg hk]
    have hset : ((Fintype.piFinset fun _ : Fin 0 ↦ range (k + 1)).filter
        fun m : Fin 0 → ℕ ↦ (∑ j : Fin 0, m j) = k) = ∅ := by
      ext m; simp [Ne.symm hk]
    rw [hset]; simp

private lemma hasSum_cauchy_range {f g : ℕ → ℂ} {a b : ℂ}
    (h1 : HasSum f a) (h2 : HasSum g b)
    (hn1 : Summable (fun i ↦ ‖f i‖)) (hn2 : Summable (fun j ↦ ‖g j‖)) :
    HasSum (fun k : ℕ ↦ ∑ i ∈ range (k + 1), f i * g (k - i)) (a * b) ∧
    Summable (fun k : ℕ ↦ ‖∑ i ∈ range (k + 1), f i * g (k - i)‖) := by
  let h : ℕ → Finset (ℕ × ℕ) := fun k ↦ (range (k + 1)).image fun i ↦ (i, k - i)
  have hdisj : Set.PairwiseDisjoint (Set.univ : Set ℕ) h := by
    intro k₁ _ k₂ _ hne
    refine Finset.disjoint_left.mpr fun p hp1 hp2 ↦ ?_
    obtain ⟨i₁, hi₁, rfl⟩ := Finset.mem_image.mp hp1
    obtain ⟨i₂, hi₂, heq⟩ := Finset.mem_image.mp hp2
    have h1' : i₂ = i₁ := congrArg Prod.fst heq
    have h2' : k₂ - i₂ = k₁ - i₁ := congrArg Prod.snd heq
    have hle1 : i₁ ≤ k₁ := Nat.lt_succ_iff.mp (mem_range.mp hi₁)
    have hle2 : i₂ ≤ k₂ := Nat.lt_succ_iff.mp (mem_range.mp hi₂)
    exact hne (by omega)
  have hsum_h : ∀ k : ℕ, ∑ p ∈ h k, f p.1 * g p.2 = ∑ i ∈ range (k + 1), f i * g (k - i) := fun k ↦
    Finset.sum_image fun i _ j _ hij ↦ congrArg Prod.fst hij
  have hpm_n : Summable (fun p : ℕ × ℕ ↦ ‖f p.1‖ * ‖g p.2‖) :=
    hn1.mul_of_nonneg hn2 (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  have hpm : Summable (fun p : ℕ × ℕ ↦ f p.1 * g p.2) :=
    Summable.of_norm_bounded hpm_n fun p ↦ by rw [norm_mul]
  have hprod_eq : ∑' p : ℕ × ℕ, f p.1 * g p.2 = a * b := by
    rw [hpm.tsum_prod]
    simp_rw [tsum_mul_left, h2.tsum_eq, tsum_mul_right, h1.tsum_eq]
  have hcsum : HasSum (fun k : ℕ ↦ ∑ i ∈ range (k + 1), f i * g (k - i)) (a * b) := by
    rw [← hprod_eq, HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop]
    intro ε hε
    have hpm_m := hpm.hasSum; rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop] at hpm_m
    obtain ⟨T, hT⟩ := hpm_m ε hε
    let T' : Finset (ℕ × ℕ) := ∅
    let U : Finset (ℕ × ℕ) := T ∪ T'
    refine ⟨U.image fun p ↦ p.1 + p.2, fun s hs ↦ ?_⟩
    have hU_sub : U ⊆ s.biUnion h := by
      intro p hp
      refine Finset.mem_biUnion.mpr ⟨p.1 + p.2, hs (Finset.mem_image_of_mem _ hp), ?_⟩
      exact Finset.mem_image.mpr ⟨p.1, mem_range.mpr (by omega), by ext <;> simp⟩
    have hbi_eq : ∑ k ∈ s, ∑ i ∈ range (k + 1), f i * g (k - i) =
        ∑ p ∈ s.biUnion h, f p.1 * g p.2 := by
      rw [Finset.sum_biUnion (hdisj.subset fun _ _ ↦ Set.mem_univ _)]
      exact Finset.sum_congr rfl fun k _ ↦ (hsum_h k).symm
    rw [hbi_eq]
    have hT_sub : T ⊆ s.biUnion h := Finset.subset_union_left.trans hU_sub
    have h1d := hT (s.biUnion h) hT_sub
    rw [dist_eq_norm] at h1d ⊢
    linarith
  have hcnorm : Summable (fun k : ℕ ↦ ‖∑ i ∈ range (k + 1), f i * g (k - i)‖) := by
    refine summable_of_sum_le (c := ∑' p : ℕ × ℕ, ‖f p.1‖ * ‖g p.2‖)
      (fun _ ↦ norm_nonneg _) fun s ↦ ?_
    calc ∑ k ∈ s, ‖∑ i ∈ range (k + 1), f i * g (k - i)‖
        ≤ ∑ k ∈ s, ∑ i ∈ range (k + 1), ‖f i‖ * ‖g (k - i)‖ :=
          Finset.sum_le_sum fun k _ ↦ (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by rw [norm_mul])
      _ = ∑ k ∈ s, ∑ p ∈ h k, ‖f p.1‖ * ‖g p.2‖ :=
          Finset.sum_congr rfl fun k _ ↦ by
            have := Finset.sum_image (s := range (k + 1)) (g := fun i : ℕ ↦ (i, k - i))
              (f := fun p : ℕ × ℕ ↦ ‖f p.1‖ * ‖g p.2‖) (fun i _ j _ hij ↦ congrArg Prod.fst hij)
            exact this.symm
      _ = ∑ p ∈ s.biUnion h, ‖f p.1‖ * ‖g p.2‖ :=
          (Finset.sum_biUnion (hdisj.subset fun _ _ ↦ Set.mem_univ _)).symm
      _ ≤ ∑' p : ℕ × ℕ, ‖f p.1‖ * ‖g p.2‖ :=
          hpm_n.sum_le_tsum _ fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
  exact ⟨hcsum, hcnorm⟩

private lemma hSym_hasSum_and_norm : ∀ (n : ℕ) (α : Fin n → ℂ) (X : ℂ),
    (∀ j : Fin n, ‖α j * X‖ < 1) →
    HasSum (fun k : ℕ ↦ hSym α k * X ^ k) (satakePoly α X)⁻¹ ∧
    Summable (fun k : ℕ ↦ ‖hSym α k * X ^ k‖) := by
  intro n; induction n with
  | zero =>
    intro α X _
    simp only [satakePoly, Finset.univ_eq_empty, prod_empty, inv_one, hSym_zero_n]
    refine ⟨(hasSum_single 0 fun k hk ↦ by simp [hk]).trans_eq (by simp),
      summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by simp [Finset.mem_singleton.not.mp hk]⟩
  | succ n ih =>
    intro α X hlt
    have hlast_lt : ‖α (Fin.last n) * X‖ < 1 := hlt (Fin.last n)
    have hinit_lt : ∀ j : Fin n, ‖α j.castSucc * X‖ < 1 := fun j ↦ hlt j.castSucc
    have h1 : HasSum (fun i : ℕ ↦ (α (Fin.last n) * X) ^ i) (1 - α (Fin.last n) * X)⁻¹ :=
      hasSum_geometric_of_norm_lt_one hlast_lt
    have hn1 : Summable (fun i : ℕ ↦ ‖(α (Fin.last n) * X) ^ i‖) :=
      (summable_geometric_of_norm_lt_one hlast_lt).norm
    obtain ⟨h2, hn2⟩ := ih _ X hinit_lt
    obtain ⟨hc, hcn⟩ := hasSum_cauchy_range h1 h2 hn1 hn2
    have hterm_eq : ∀ k : ℕ,
        ∑ i ∈ range (k + 1),
          (α (Fin.last n) * X) ^ i * (hSym (fun r : Fin n ↦ α r.castSucc) (k - i) * X ^ (k - i)) =
        hSym α k * X ^ k := fun k ↦ by
      rw [hSym_eq_sum_antidiag n α k, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
      rw [mul_pow, show X ^ k = X ^ i * X ^ (k - i) by rw [← pow_add, Nat.add_sub_cancel' hik]]
      ring
    have hprod_eq : (1 - α (Fin.last n) * X)⁻¹ * (satakePoly (fun j : Fin n ↦ α j.castSucc) X)⁻¹ =
        (satakePoly α X)⁻¹ := by
      unfold satakePoly; rw [Fin.prod_univ_castSucc, mul_inv, mul_comm]
    exact ⟨hprod_eq ▸ hc.congr_fun (fun k ↦ (hterm_eq k).symm), hcn.congr fun k ↦ by rw [hterm_eq k]⟩

private lemma hSym_hasSum (n : ℕ) (α : Fin n → ℂ) (X : ℂ) (h : ∀ j : Fin n, ‖α j * X‖ < 1) :
    HasSum (fun k : ℕ ↦ hSym α k * X ^ k) (satakePoly α X)⁻¹ :=
  (hSym_hasSum_and_norm n α X h).1

private lemma eSym_step (n : ℕ) (α : Fin (n + 1) → ℂ) (r : ℕ) :
    eSym α (r + 1) =
      eSym (fun j : Fin n ↦ α j.castSucc) (r + 1) +
      α (Fin.last n) * eSym (fun j : Fin n ↦ α j.castSucc) r := by
  unfold eSym
  let s1 := ((univ : Finset (Fin (n + 1))).powersetCard (r + 1)).filter fun s ↦ Fin.last n ∉ s
  let s2 := ((univ : Finset (Fin (n + 1))).powersetCard (r + 1)).filter fun s ↦ Fin.last n ∈ s
  have hpart : (univ : Finset (Fin (n + 1))).powersetCard (r + 1) = s1 ∪ s2 := by
    ext s; simp only [s1, s2, mem_union, mem_filter]; by_cases h : Fin.last n ∈ s <;> tauto
  have hdisj : Disjoint s1 s2 := Finset.disjoint_left.mpr fun s h1 h2 ↦
    (mem_filter.mp h1).2 (mem_filter.mp h2).2
  rw [hpart, Finset.sum_union hdisj]
  congr 1
  · refine Finset.sum_bij (fun s _ ↦ s.preimage Fin.castSucc (Fin.castSucc_injective n).injOn) ?_ ?_ ?_ ?_
    · intro s hs
      simp only [s1, mem_filter, mem_powersetCard, subset_univ, true_and] at hs
      rw [mem_powersetCard]; refine ⟨subset_univ _, ?_⟩
      have hmap : (s.preimage Fin.castSucc (Fin.castSucc_injective n).injOn).image Fin.castSucc = s := by
        ext x; simp only [mem_image, mem_preimage]
        constructor
        · rintro ⟨j, hj, rfl⟩; exact hj
        · intro hx
          refine Fin.lastCases (fun h ↦ (hs.2 h).elim) (fun j h ↦ ⟨j, h, rfl⟩) x hx
      rw [← Finset.card_image_of_injective _ (Fin.castSucc_injective n), hmap, hs.1]
    · intro a ha b hb hab
      simp only [s1, mem_filter] at ha hb
      ext x
      refine Fin.lastCases (by simp [ha.2, hb.2]) (fun j ↦ ?_) x
      have := congrArg (fun t : Finset (Fin n) ↦ j ∈ t) hab
      simpa [mem_preimage] using this
    · intro t ht
      rw [mem_powersetCard] at ht
      refine ⟨t.image Fin.castSucc, ?_, ?_⟩
      · simp only [s1, mem_filter, mem_powersetCard, subset_univ, true_and]
        refine ⟨by rw [Finset.card_image_of_injective _ (Fin.castSucc_injective n), ht.2], ?_⟩
        simp [Fin.castSucc_ne_last]
      · ext j; simp [mem_preimage, (Fin.castSucc_injective n).eq_iff]
    · intro s hs
      simp only [s1, mem_filter] at hs
      have hmap : (s.preimage Fin.castSucc (Fin.castSucc_injective n).injOn).image Fin.castSucc = s := by
        ext x; simp only [mem_image, mem_preimage]
        constructor
        · rintro ⟨j, hj, rfl⟩; exact hj
        · intro hx; refine Fin.lastCases (fun h ↦ (hs.2 h).elim) (fun j h ↦ ⟨j, h, rfl⟩) x hx
      conv_lhs => rw [← hmap]
      rw [Finset.prod_image fun a _ b _ h ↦ (Fin.castSucc_injective n) h]
  · rw [Finset.mul_sum]
    refine Finset.sum_bij (fun s _ ↦ (s.erase (Fin.last n)).preimage Fin.castSucc (Fin.castSucc_injective n).injOn) ?_ ?_ ?_ ?_
    · intro s hs
      simp only [s2, mem_filter, mem_powersetCard, subset_univ, true_and] at hs
      rw [mem_powersetCard]; refine ⟨subset_univ _, ?_⟩
      have hmap : ((s.erase (Fin.last n)).preimage Fin.castSucc (Fin.castSucc_injective n).injOn).image Fin.castSucc = s.erase (Fin.last n) := by
        ext x; simp only [mem_image, mem_preimage, mem_erase]
        constructor
        · rintro ⟨j, hj, rfl⟩; exact hj
        · intro hx
          refine Fin.lastCases (fun h ↦ (h.1 rfl).elim) (fun j h ↦ ⟨j, ⟨Fin.castSucc_ne_last j, h.2⟩, rfl⟩) x hx
      rw [← Finset.card_image_of_injective _ (Fin.castSucc_injective n), hmap, Finset.card_erase_of_mem hs.2, hs.1]
      omega
    · intro a ha b hb hab
      simp only [s2, mem_filter] at ha hb
      ext x
      refine Fin.lastCases (by simp [ha.2, hb.2]) (fun j ↦ ?_) x
      have := congrArg (fun t : Finset (Fin n) ↦ j ∈ t) hab
      simpa [mem_preimage, mem_erase, Fin.castSucc_ne_last] using this
    · intro t ht
      rw [mem_powersetCard] at ht
      refine ⟨insert (Fin.last n) (t.image Fin.castSucc), ?_, ?_⟩
      · simp only [s2, mem_filter, mem_powersetCard, subset_univ, true_and]
        refine ⟨by
          rw [Finset.card_insert_of_notMem (by simp [Fin.castSucc_ne_last]),
            Finset.card_image_of_injective _ (Fin.castSucc_injective n), ht.2],
          mem_insert_self _ _⟩
      · ext j; simp [mem_preimage, Fin.castSucc_ne_last, (Fin.castSucc_injective n).eq_iff]
    · intro s hs
      simp only [s2, mem_filter] at hs
      have hmap : ((s.erase (Fin.last n)).preimage Fin.castSucc (Fin.castSucc_injective n).injOn).image Fin.castSucc = s.erase (Fin.last n) := by
        ext x; simp only [mem_image, mem_preimage, mem_erase]
        constructor
        · rintro ⟨j, hj, rfl⟩; exact hj
        · intro hx
          refine Fin.lastCases (fun h ↦ (h.1 rfl).elim) (fun j h ↦ ⟨j, ⟨Fin.castSucc_ne_last j, h.2⟩, rfl⟩) x hx
      rw [← Finset.mul_prod_erase s α hs.2]
      congr 1
      conv_lhs => rw [← hmap]
      rw [Finset.prod_image fun a _ b _ h ↦ (Fin.castSucc_injective n) h]

private lemma eSym_zero {n : ℕ} (α : Fin n → ℂ) : eSym α 0 = 1 := by
  unfold eSym; simp

private lemma eSym_gt {n : ℕ} (α : Fin n → ℂ) {r : ℕ} (hr : n < r) : eSym α r = 0 := by
  unfold eSym
  have h : (univ : Finset (Fin n)).powersetCard r = ∅ :=
    Finset.powersetCard_eq_empty.mpr (by simpa using hr)
  rw [h]; simp

private lemma satake_vieta : ∀ (n : ℕ) (α : Fin n → ℂ) (X : ℂ),
    satakePoly α X = ∑ r ∈ range (n + 1), (-1 : ℂ) ^ r * eSym α r * X ^ r := by
  intro n; induction n with
  | zero => intro α X; simp [satakePoly, eSym_zero]
  | succ n ih =>
    intro α X
    rw [satakePoly, Fin.prod_univ_castSucc, ← satakePoly, ih]
    rw [show ∑ r ∈ range (n + 1), (-1 : ℂ) ^ r * eSym (fun j : Fin n ↦ α j.castSucc) r * X ^ r =
        ∑ r ∈ range (n + 2), (-1 : ℂ) ^ r * eSym (fun j : Fin n ↦ α j.castSucc) r * X ^ r by
          conv_rhs => rw [sum_range_succ, eSym_gt _ (Nat.lt_succ_self n)]
          simp]
    rw [show (∑ r ∈ range (n + 2), (-1 : ℂ) ^ r * eSym (fun j : Fin n ↦ α j.castSucc) r * X ^ r) * (1 - α (Fin.last n) * X) =
        (∑ r ∈ range (n + 2), (-1 : ℂ) ^ r * eSym (fun j : Fin n ↦ α j.castSucc) r * X ^ r) -
        ∑ r ∈ range (n + 2), (-1 : ℂ) ^ r * α (Fin.last n) * eSym (fun j : Fin n ↦ α j.castSucc) r * X ^ (r + 1) by
          rw [mul_sub, mul_one, Finset.sum_mul]; congr 1; refine Finset.sum_congr rfl fun r _ ↦ by ring]
    rw [sum_range_succ' (f := fun r ↦ (-1 : ℂ) ^ r * eSym α r * X ^ r),
      sum_range_succ' (f := fun r ↦ (-1 : ℂ) ^ r * eSym (fun j : Fin n ↦ α j.castSucc) r * X ^ r),
      sum_range_succ (f := fun r ↦ (-1 : ℂ) ^ r * α (Fin.last n) * eSym (fun j : Fin n ↦ α j.castSucc) r * X ^ (r + 1)),
      eSym_gt _ (Nat.lt_succ_self n)]
    simp only [pow_zero, one_mul, mul_zero, zero_mul, add_zero, eSym_zero]
    rw [show (∑ k ∈ range (n + 1), (-1 : ℂ) ^ (k + 1) * eSym (fun j : Fin n ↦ α j.castSucc) (k + 1) * X ^ (k + 1) + 1) -
        ∑ r ∈ range (n + 1), (-1 : ℂ) ^ r * α (Fin.last n) * eSym (fun j : Fin n ↦ α j.castSucc) r * X ^ (r + 1) =
        (∑ k ∈ range (n + 1), ((-1 : ℂ) ^ (k + 1) * eSym (fun j : Fin n ↦ α j.castSucc) (k + 1) * X ^ (k + 1) -
          (-1 : ℂ) ^ k * α (Fin.last n) * eSym (fun j : Fin n ↦ α j.castSucc) k * X ^ (k + 1))) + 1 by
          rw [Finset.sum_sub_distrib]; ring]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [eSym_step n α r, pow_succ]; ring

private lemma eh_orthog : ∀ (n : ℕ) (α : Fin n → ℂ) (m : ℕ),
    ∑ r ∈ range (m + 1), (-1 : ℂ) ^ r * eSym α r * hSym α (m - r) =
      if m = 0 then 1 else 0 := by
  intro n α m
  -- Easier: use PowerSeries in ℂ directly via polynomial/series identity!
  -- Actually even simpler: induction on m using hSym_eq_sum_antidiag and eSym_step (pure 10-line induction on n!)
  induction n generalizing m with
  | zero =>
    rw [sum_range_succ']
    simp only [pow_zero, one_mul, eSym_zero, Nat.sub_zero, hSym_zero_n]
    have hrest : ∑ r ∈ range m, (-1 : ℂ) ^ (r + 1) * eSym α (r + 1) *
        (if m - (r + 1) = 0 then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by rw [eSym_gt α (Nat.succ_pos r)]; simp
    rw [hrest, zero_add]
  | succ n ih =>
    let α' : Fin n → ℂ := fun j ↦ α j.castSucc
    let a : ℂ := α (Fin.last n)
    have hstep_h : ∀ k : ℕ, hSym α k = a * (if k = 0 then 0 else hSym α (k - 1)) + hSym α' k := by
      intro k
      rw [hSym_eq_sum_antidiag n α k]
      cases k with
      | zero => simp [α']
      | succ k =>
        rw [if_neg (Nat.succ_ne_zero k), Nat.succ_sub_one, Finset.sum_range_succ',
          pow_zero, one_mul, Nat.sub_zero, hSym_eq_sum_antidiag n α k, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [pow_succ, show k + 1 - (i + 1) = k - i by omega]; ring
    have hzero_case : m = 0 → ∑ r ∈ range (m + 1), (-1 : ℂ) ^ r * eSym α r * hSym α (m - r) = 1 := by
      intro hm; subst hm; simp [eSym_zero, hstep_h 0, hSym_eq_sum_antidiag n α 0]
      have : hSym α' 0 = 1 := by
        have := ih α' 0; simpa [eSym_zero] using this
      exact this
    by_cases hm0 : m = 0
    · rw [if_pos hm0]; exact hzero_case hm0
    rw [if_neg hm0]
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
    calc ∑ r ∈ range (m' + 2), (-1 : ℂ) ^ r * eSym α r * hSym α (m' + 1 - r)
        = (∑ r ∈ range (m' + 2), (-1 : ℂ) ^ r * eSym α' r * hSym α (m' + 1 - r)) +
          ∑ r ∈ range (m' + 1), (-1 : ℂ) ^ (r + 1) * a * eSym α' r * hSym α (m' - r) := by
          rw [sum_range_succ' (f := fun r ↦ (-1 : ℂ) ^ r * eSym α r * hSym α (m' + 1 - r)),
            sum_range_succ' (f := fun r ↦ (-1 : ℂ) ^ r * eSym α' r * hSym α (m' + 1 - r))]
          simp only [pow_zero, one_mul, eSym_zero, Nat.sub_zero]
          have hsub : ∀ r : ℕ, (-1 : ℂ) ^ (r + 1) * eSym α (r + 1) * hSym α (m' + 1 - (r + 1)) =
              (-1 : ℂ) ^ (r + 1) * eSym α' (r + 1) * hSym α (m' + 1 - (r + 1)) +
              (-1 : ℂ) ^ (r + 1) * a * eSym α' r * hSym α (m' - r) := fun r ↦ by
            rw [eSym_step n α r, show m' + 1 - (r + 1) = m' - r by omega]; ring
          simp_rw [hsub, Finset.sum_add_distrib]; ring
      _ = ∑ r ∈ range (m' + 2), (-1 : ℂ) ^ r * eSym α' r * hSym α' (m' + 1 - r) := by
          have hsplit : ∀ r ∈ range (m' + 2),
              (-1 : ℂ) ^ r * eSym α' r * hSym α (m' + 1 - r) =
              (-1 : ℂ) ^ r * eSym α' r * hSym α' (m' + 1 - r) +
              (if r = m' + 1 then 0 else (-1 : ℂ) ^ r * a * eSym α' r * hSym α (m' - r)) := by
            intro r hr
            have hle : r ≤ m' + 1 := Nat.lt_succ_iff.mp (mem_range.mp hr)
            rw [hstep_h (m' + 1 - r)]
            by_cases hlast : r = m' + 1
            · subst hlast; simp
            · rw [if_neg hlast, if_neg (by omega), show m' + 1 - r - 1 = m' - r by omega]; ring
          rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_range_succ (f := fun r ↦ if r = m' + 1 then (0 : ℂ) else (-1 : ℂ) ^ r * a * eSym α' r * hSym α (m' - r)), if_pos rfl, add_zero]
          have hcancel : (∑ r ∈ range (m' + 1), if r = m' + 1 then 0 else (-1 : ℂ) ^ r * a * eSym α' r * hSym α (m' - r)) +
              ∑ r ∈ range (m' + 1), (-1 : ℂ) ^ (r + 1) * a * eSym α' r * hSym α (m' - r) = 0 := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_eq_zero fun r hr ↦ ?_
            rw [if_neg (by have := mem_range.mp hr; omega), pow_succ]; ring
          linear_combination hcancel
      _ = 0 := by simpa using ih α' (m' + 1)

theorem OMA.solution : type_of% @OMA.S_mo_422152.main := by
  refine ⟨?_, satake_vieta, hSym_hasSum, eh_orthog, ?_⟩
  · -- S_n Weyl-group invariance
    intro n α σ X k
    constructor
    · unfold satakePoly
      exact Equiv.prod_comp σ (fun j ↦ 1 - α j * X)
    · unfold hSym
      refine Finset.sum_bij (fun m _ ↦ m ∘ σ.symm) ?_ ?_ ?_ ?_
      · intro m hm
        simp only [mem_filter, Fintype.mem_piFinset, mem_range] at hm ⊢
        refine ⟨fun j ↦ hm.1 (σ.symm j), ?_⟩
        simpa [Function.comp_def] using (Equiv.sum_comp σ.symm m).trans hm.2
      · intro a _ b _ hab
        funext j
        have := congrFun hab (σ j)
        simpa [Function.comp_def] using this
      · intro m hm
        refine ⟨m ∘ σ, ?_, by funext j; simp [Function.comp_def]⟩
        simp only [mem_filter, Fintype.mem_piFinset, mem_range] at hm ⊢
        refine ⟨fun j ↦ hm.1 (σ j), ?_⟩
        simpa [Function.comp_def] using (Equiv.sum_comp σ m).trans hm.2
      · intro m _
        simpa using Equiv.prod_comp σ (fun j ↦ α j ^ m (σ.symm j))
  · -- Explicit GL₂ calculation
    intro α₁ α₂ X k
    have hsat : satakePoly ![α₁, α₂] X = 1 - (α₁ + α₂) * X + α₁ * α₂ * X ^ 2 := by
      unfold satakePoly; rw [Fin.prod_univ_two]; simp; ring
    have hh_eq : ∀ m : ℕ, hSym ![α₁, α₂] m = ∑ i ∈ range (m + 1), α₁ ^ i * α₂ ^ (m - i) := by
      intro m
      rw [hSym_eq_sum_antidiag 1 ![α₁, α₂] m]
      have hswap : (∑ i ∈ range (m + 1), ![α₁, α₂] (Fin.last 1) ^ i *
          hSym (fun j : Fin 1 ↦ ![α₁, α₂] j.castSucc) (m - i)) =
          ∑ i ∈ range (m + 1), α₁ ^ (m - i) * α₂ ^ i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have h1 : hSym (fun j : Fin 1 ↦ ![α₁, α₂] j.castSucc) (m - i) = α₁ ^ (m - i) := by
          rw [hSym_eq_sum_antidiag 0 _ (m - i)]
          simp_rw [hSym_zero_n]
          rw [Finset.sum_eq_single (m - i)]
          · simp
          · intro r hr hne; simp [show m - i - r ≠ 0 by have := mem_range.mp hr; omega]
          · intro h; exact (h (mem_range.mpr (Nat.lt_succ_self _))).elim
        rw [h1]; simp [Fin.last]; ring
      rw [hswap]
      rw [← Finset.sum_range_reflect (fun i ↦ α₁ ^ i * α₂ ^ (m - i)) (m + 1)]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have him : i ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hi)
      rw [show m + 1 - 1 - i = m - i by omega, show m - (m - i) = i by omega]
    have hgeom : ∀ m : ℕ, (α₁ - α₂) * hSym ![α₁, α₂] m = α₁ ^ (m + 1) - α₂ ^ (m + 1) := by
      intro m; rw [hh_eq m]
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, show m + 1 - (m + 1) = 0 by omega, pow_zero, mul_one,
          show ∑ i ∈ range (m + 1), α₁ ^ i * α₂ ^ (m + 1 - i) =
            α₂ * ∑ i ∈ range (m + 1), α₁ ^ i * α₂ ^ (m - i) by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
              rw [show m + 1 - i = (m - i) + 1 by have := mem_range.mp hi; omega, pow_succ]; ring,
          mul_add, show (α₁ - α₂) * (α₂ * ∑ i ∈ range (m + 1), α₁ ^ i * α₂ ^ (m - i)) =
            α₂ * ((α₁ - α₂) * ∑ i ∈ range (m + 1), α₁ ^ i * α₂ ^ (m - i)) by ring, ih]
        ring
    have hrec : hSym ![α₁, α₂] (k + 2) =
        (α₁ + α₂) * hSym ![α₁, α₂] (k + 1) - α₁ * α₂ * hSym ![α₁, α₂] k := by
      have h0 := eh_orthog 2 ![α₁, α₂] (k + 2)
      rw [if_neg (by omega)] at h0
      have he0 : eSym ![α₁, α₂] 0 = 1 := eSym_zero _
      have he1 : eSym ![α₁, α₂] 1 = α₁ + α₂ := by
        rw [eSym_step 1 ![α₁, α₂] 0, eSym_zero]
        have : eSym (fun j : Fin 1 ↦ ![α₁, α₂] j.castSucc) 1 = α₁ := by
          rw [eSym_step 0 _ 0, eSym_gt _ (Nat.lt_succ_self 0), eSym_zero]; simp
        rw [this]; simp [Fin.last]
      have he2 : eSym ![α₁, α₂] 2 = α₁ * α₂ := by
        rw [eSym_step 1 ![α₁, α₂] 1, eSym_gt _ (by norm_num : 1 < 2)]
        have : eSym (fun j : Fin 1 ↦ ![α₁, α₂] j.castSucc) 1 = α₁ := by
          rw [eSym_step 0 _ 0, eSym_gt _ (Nat.lt_succ_self 0), eSym_zero]; simp
        rw [this]; simp [Fin.last]; ring
      have hsplit : ∑ r ∈ range (k + 3), (-1 : ℂ) ^ r * eSym ![α₁, α₂] r * hSym ![α₁, α₂] (k + 2 - r) =
          eSym ![α₁, α₂] 0 * hSym ![α₁, α₂] (k + 2) -
          eSym ![α₁, α₂] 1 * hSym ![α₁, α₂] (k + 1) +
          eSym ![α₁, α₂] 2 * hSym ![α₁, α₂] k := by
        rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
        have hzero : ∑ r ∈ range k, (-1 : ℂ) ^ (r + 3) * eSym ![α₁, α₂] (r + 3) *
            hSym ![α₁, α₂] (k + 2 - (r + 3)) = 0 :=
          Finset.sum_eq_zero fun r _ ↦ by rw [eSym_gt _ (by omega : 2 < r + 3)]; simp
        rw [hzero]; norm_num; ring
      rw [hsplit, he0, he1, he2] at h0
      linear_combination h0
    exact ⟨hsat, hh_eq k, hgeom k, hrec⟩
