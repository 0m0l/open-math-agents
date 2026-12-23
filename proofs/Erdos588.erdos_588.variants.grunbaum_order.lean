import FormalConjectures.ErdosProblems.«588»

open Set Finset EuclideanGeometry
open scoped Affine EuclideanGeometry

private lemma sep_form {D : ℕ} (S : Finset (Fin D → ℝ)) (hs : ∀ v ∈ S, v ≠ 0) :
    ∃ g : (Fin D → ℝ) →ₗ[ℝ] ℝ, ∀ v ∈ S, g v ≠ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert w S _ ih =>
    obtain ⟨g, hg⟩ := ih fun v hv => hs v (mem_insert_of_mem hv)
    obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by by_contra! h; exact hs w (mem_insert_self _ _) (funext h)
    obtain ⟨t, ht⟩ := ((insert w S).image fun v => -g v / v i).finite_toSet.exists_notMem
    refine ⟨g + t • LinearMap.proj i, fun v hv hz => ?_⟩
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul] at hz
    by_cases h0 : v i = 0
    · exact hg v ((mem_insert.mp hv).resolve_left fun h => hi (h ▸ h0)) (by simpa [h0] using hz)
    · exact ht (mem_coe.mpr (mem_image.mpr ⟨v, hv, ((eq_div_iff h0).mpr (by linarith)).symm⟩))

private lemma exists_proj {D : ℕ} (T : Finset (Fin D → ℝ)) :
    ∃ F : (Fin D → ℝ) →ₗ[ℝ] ℝ², Set.InjOn F T ∧
      ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, a ≠ b → F c ∈ line[ℝ, F a, F b] → c ∈ line[ℝ, a, b] := by
  classical
  obtain ⟨f, hf⟩ := sep_form (((T ×ˢ T).image fun ab => ab.2 - ab.1).filter (· ≠ 0)) fun _ hv => (mem_filter.mp hv).2
  have hf' {a b} (ha : a ∈ T) (hb : b ∈ T) (hne : a ≠ b) : f (b - a) ≠ 0 :=
    hf _ (mem_filter.mpr ⟨mem_image.mpr ⟨(a, b), mem_product.mpr ⟨ha, hb⟩, rfl⟩, sub_ne_zero.mpr hne.symm⟩)
  let wd (p : (Fin D → ℝ) × (Fin D → ℝ) × (Fin D → ℝ)) := f (p.2.1 - p.1) • (p.2.2 - p.1) - f (p.2.2 - p.1) • (p.2.1 - p.1)
  obtain ⟨g, hg⟩ := sep_form (((T ×ˢ (T ×ˢ T)).image wd).filter (· ≠ 0)) fun _ hv => (mem_filter.mp hv).2
  let F : (Fin D → ℝ) →ₗ[ℝ] ℝ² := (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toLinearMap ∘ₗ LinearMap.pi ![f, g]
  refine ⟨F, fun a ha b hb he => by_contra fun hne => hf' ha hb hne (by rw [map_sub, sub_eq_zero]; exact congrArg (· 0) he.symm),
    fun a ha b hb c hc hab hl => ?_⟩
  obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hl
  rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] at hr
  have hV : F (c - a) = r • F (b - a) := by rw [map_sub, map_sub, ← hr, add_sub_cancel_right]
  have h1 : f (c - a) = r * f (b - a) := congrArg (fun p : ℝ² => p 0) hV
  have h2 : g (c - a) = r * g (b - a) := congrArg (fun p : ℝ² => p 1) hV
  have hw : wd (a, b, c) = 0 := by_contra fun hne =>
    hg _ (mem_filter.mpr ⟨mem_image.mpr ⟨(a, b, c), mem_product.mpr ⟨ha, mem_product.mpr ⟨hb, hc⟩⟩, rfl⟩, hne⟩)
      (by dsimp [wd]; rw [map_sub, map_smul, map_smul, h1, h2]; simp only [smul_eq_mul]; ring)
  have hv : c - a = r • (b - a) := sub_eq_zero.mp ((smul_eq_zero.mp (by rw [smul_sub, smul_smul, mul_comm (f (b - a)), ← h1]; exact hw)).resolve_left (hf' ha hb hab))
  exact mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨r, by rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, ← hv, sub_add_cancel]⟩

private noncomputable def sqSum {D : ℕ} (p : Fin D → ℝ) : ℝ := ∑ i, p i ^ 2

private lemma line_coord_inj {D : ℕ} {p q : Fin D → ℝ} (i : Fin D) (hpq : p i ≠ q i) :
    Set.InjOn (fun r => r i) (line[ℝ, p, q] : Set (Fin D → ℝ)) := fun r hr s hs heq => by
  obtain ⟨a, hra⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hr
  obtain ⟨b, hsb⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hs
  rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] at hra hsb
  have h1 : a * (q i - p i) + p i = r i := congrFun hra i
  have h2 : b * (q i - p i) + p i = s i := congrFun hsb i
  rw [← hra, ← hsb, mul_right_cancel₀ (sub_ne_zero.mpr hpq.symm) (by linarith : a * (q i - p i) = b * (q i - p i))]

private lemma extend_many {k : ℕ} (hk : 2 ≤ k) (e : ℕ) (S : Set ℝ²) (hS : S.Finite) (hnc : NonCollinearFor (k + 1) S) :
    ∃ T : Set ℝ², T.Finite ∧ T.ncard = S.ncard + e ∧ NonCollinearFor (k + 1) T ∧ linesWithPointsFor k S ⊆ linesWithPointsFor k T := by
  induction e generalizing S with
  | zero => exact ⟨S, hS, by simp, hnc, Subset.rfl⟩
  | succ e ih =>
    obtain ⟨x, hx⟩ := (hS.image fun p : ℝ² => p 0).exists_notMem
    obtain ⟨y, hy⟩ := ((hS.prod hS).image fun uv : ℝ² × ℝ² => uv.1 1 + (x - uv.1 0) / (uv.2 0 - uv.1 0) * (uv.2 1 - uv.1 1)).exists_notMem
    let p : ℝ² := WithLp.toLp 2 ![x, y]
    have hp : p ∉ S := fun h => hx ⟨p, h, rfl⟩
    have hoff : ∀ u ∈ S, ∀ v ∈ S, p ∉ line[ℝ, u, v] := fun u hu v hv hl => by
      obtain ⟨a, ha⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hl
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] at ha
      have h0 : a * (v 0 - u 0) + u 0 = x := congrArg (fun q : ℝ² => q 0) ha
      have h1 : a * (v 1 - u 1) + u 1 = y := congrArg (fun q : ℝ² => q 1) ha
      have ha' : a = (x - u 0) / (v 0 - u 0) := (eq_div_iff fun h => hx ⟨u, hu, by simpa [h] using h0⟩).mpr (by linarith)
      exact hy ⟨(u, v), ⟨hu, hv⟩, by dsimp; rw [← ha']; linarith⟩
    have hnc' : NonCollinearFor (k + 1) (insert p S) := fun A hA hAf hAc hcol => by
      by_cases hpa : p ∈ A
      · let _ : Finite (A \ {p} : Set ℝ²) := (hAf.subset Set.sdiff_subset).to_subtype
        have hc : (A \ {p}).ncard = k := by rw [ncard_sdiff_singleton_of_mem hpa, hAc]; omega
        obtain ⟨u, hu, v, hv, huv⟩ := one_lt_ncard_iff_nontrivial.mp (by omega : 1 < (A \ {p}).ncard)
        have hBS : A \ {p} ⊆ S := fun q hq => (mem_insert_iff.mp (hA hq.1)).resolve_left hq.2
        exact hoff u (hBS hu) v (hBS hv) (hcol.mem_affineSpan_of_mem_of_ne hu.1 hv.1 hpa huv)
      · exact hnc A (fun q hq => (mem_insert_iff.mp (hA hq)).resolve_left fun h => hpa (h ▸ hq)) hAf hAc hcol
    have hsub : linesWithPointsFor k S ⊆ linesWithPointsFor k (insert p S) := by
      rintro L ⟨⟨u, hu, v, hv, huv, rfl⟩, hc⟩
      refine ⟨⟨u, mem_insert_of_mem _ hu, v, mem_insert_of_mem _ hv, huv, rfl⟩, ?_⟩
      convert hc using 2; ext q; simp only [mem_inter_iff, mem_insert_iff]
      exact ⟨fun ⟨hq, h⟩ => ⟨hq, h.resolve_left fun h => hoff u hu v hv (h ▸ hq)⟩, fun ⟨hq, h⟩ => ⟨hq, Or.inr h⟩⟩
    obtain ⟨U, hU, hUc, hUnc, hTU⟩ := ih (insert p S) (hS.insert p) hnc'
    exact ⟨U, hU, by rw [hUc, ncard_insert_of_notMem hp hS]; omega, hUnc, hsub.trans hTU⟩

private lemma hd_lower (d M k n : ℕ) (hd : 3 ≤ d) (hM : 0 < M) (hk : 2 ≤ k) (hN : (k * M) ^ (d + 1) ≤ n) :
    M ^ (2 * d - 6) ≤ d ^ 3 * Erdos588.numLinesWithPointsMax k n := by
  classical
  have lfib {α : Type} (A : Finset α) (f : α → ℕ) {C : ℕ} (hC : 0 < C) (hr : ∀ a ∈ A, f a < C) :
      ∃ b, A.card ≤ C * (A.filter fun a => f a = b).card := by
    obtain ⟨b, _, hb⟩ := Finset.exists_max_image (Finset.range C) (fun b => (A.filter fun a => f a = b).card) (Finset.nonempty_range_iff.mpr hC.ne')
    refine ⟨b, ?_⟩
    calc A.card = (A.filter fun a => f a ∈ Finset.range C).card := by rw [Finset.filter_true_of_mem fun a ha => Finset.mem_range.mpr (hr a ha)]
      _ = ∑ j ∈ Finset.range C, (A.filter fun a => f a = j).card := (Finset.sum_card_fiberwise_eq_card_filter _ _ _).symm
      _ ≤ ∑ _ ∈ Finset.range C, (A.filter fun a => f a = b).card := Finset.sum_le_sum hb
      _ = C * (A.filter fun a => f a = b).card := by simp
  let C := d * M ^ 2; have hC : 0 < C := by positivity
  have hdot (x y : Fin d → Fin M) : ∑ j, (x j).val * (y j).val < C := calc
    _ < ∑ _ : Fin d, M ^ 2 := Finset.sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, mem_univ _⟩ fun j _ => by have := (x j).isLt; have := (y j).isLt; nlinarith
    _ = C := by simp [C]
  obtain ⟨R, hR⟩ := lfib (Finset.univ : Finset (Fin d → Fin M)) (fun x => ∑ j, (x j).val ^ 2) hC fun x _ => by simpa only [pow_two] using hdot x x
  let S0 := (Finset.univ : Finset (Fin d → Fin M)).filter fun x => ∑ j, (x j).val ^ 2 = R
  have hS0 : M ^ d ≤ C * S0.card := by simpa [S0] using hR
  obtain ⟨D, hD⟩ := lfib (S0 ×ˢ S0) (fun p => ∑ j, (p.1 j).val * (p.2 j).val) hC fun p _ => hdot p.1 p.2
  let P := (S0 ×ˢ S0).filter fun p => ∑ j, (p.1 j).val * (p.2 j).val = D
  have hP0 : S0.card ^ 2 ≤ C * P.card := by simpa [P, pow_two] using hD
  have hP (p : (Fin d → Fin M) × (Fin d → Fin M)) (hp : p ∈ P) :
      (∑ j, (p.1 j).val ^ 2) = R ∧ (∑ j, (p.2 j).val ^ 2) = R ∧ (∑ j, (p.1 j).val * (p.2 j).val) = D := by
    obtain ⟨hpr, hdp⟩ := mem_filter.mp hp; obtain ⟨h1, h2⟩ := mem_product.mp hpr
    exact ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2, hdp⟩
  have hcount : M ^ (2 * d - 6) ≤ d ^ 3 * P.card := Nat.le_of_mul_le_mul_left (calc
    M ^ 6 * M ^ (2 * d - 6) = (M ^ d) ^ 2 := by rw [← pow_add, ← pow_mul]; congr 1; omega
    _ ≤ (C * S0.card) ^ 2 := Nat.pow_le_pow_left hS0 2
    _ = C ^ 2 * S0.card ^ 2 := mul_pow _ _ _
    _ ≤ C ^ 2 * (C * P.card) := Nat.mul_le_mul_left _ hP0
    _ = M ^ 6 * (d ^ 3 * P.card) := by simp only [C]; ring) (by positivity)
  let pt (i : Fin k) (p : (Fin d → Fin M) × (Fin d → Fin M)) : Fin (d + 1) → ℝ :=
    Fin.cons (i.val : ℝ) fun j => (((k - 1 : ℕ) : ℝ) - i.val) * (p.1 j).val + (i.val : ℝ) * (p.2 j).val
  let T := ((Finset.univ : Finset (Fin k)) ×ˢ P).image fun ip => pt ip.1 ip.2
  obtain ⟨F, hFinj, hreflect⟩ := exists_proj T
  let S : Set ℝ² := F '' (T : Set (Fin (d + 1) → ℝ))
  have hS : S.Finite := T.finite_toSet.image F
  have hmem {i p} (hp : p ∈ P) : pt i p ∈ T := mem_image.mpr ⟨(i, p), mem_product.mpr ⟨mem_univ _, hp⟩, rfl⟩
  have hnorm {i p} (hp : p ∈ P) :
      sqSum (pt i p) = (i.val : ℝ) ^ 2 + (((k - 1 : ℕ) : ℝ) - i.val) ^ 2 * R + (i.val : ℝ) ^ 2 * R + 2 * (((k - 1 : ℕ) : ℝ) - i.val) * i.val * D := by
    obtain ⟨h1, h2, h3⟩ := hP p hp
    have e1 : ∑ j, ((p.1 j).val : ℝ) ^ 2 = R := by exact_mod_cast h1
    have e2 : ∑ j, ((p.2 j).val : ℝ) ^ 2 = R := by exact_mod_cast h2
    have e3 : ∑ j, ((p.1 j).val : ℝ) * (p.2 j).val = D := by exact_mod_cast h3
    rw [sqSum, Fin.sum_univ_succ]; simp only [pt, Fin.cons_zero, Fin.cons_succ]
    set a := ((k - 1 : ℕ) : ℝ) - i.val; set b := (i.val : ℝ)
    have hs : ∑ j, (a * (p.1 j).val + b * (p.2 j).val) ^ 2 =
        a ^ 2 * (∑ j, ((p.1 j).val : ℝ) ^ 2) + b ^ 2 * (∑ j, ((p.2 j).val : ℝ) ^ 2) + 2 * a * b * (∑ j, ((p.1 j).val : ℝ) * (p.2 j).val) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hs, e1, e2, e3]; ring
  have hsBound : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → (((line[ℝ, u, v] : AffineSubspace ℝ ℝ²) : Set ℝ²) ∩ S).ncard ≤ k := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
    have hab : a ≠ b := fun h => hne (congrArg F h)
    let U : Set (Fin (d + 1) → ℝ) := {x | x ∈ (T : Set _) ∧ F x ∈ line[ℝ, F a, F b]}
    have hFU : F '' U = ((line[ℝ, F a, F b] : AffineSubspace ℝ ℝ²) : Set ℝ²) ∩ S := by
      ext z; exact ⟨fun ⟨x, hx, h⟩ => h ▸ ⟨hx.2, x, hx.1, rfl⟩, fun ⟨hz, x, hx, h⟩ => ⟨x, ⟨hx, h.symm ▸ hz⟩, h⟩⟩
    rw [← hFU, (hFinj.mono fun _ hx => hx.1).ncard_image]
    have hline : ∀ x ∈ U, x ∈ line[ℝ, a, b] := fun x hx => hreflect a ha b hb x hx.1 hab hx.2
    by_cases h0 : a 0 = b 0
    · have hsub : U ⊆ {a, b} := fun x hx => by
        obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (hline x hx)
        rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] at ht
        have hx0 : x 0 = a 0 := by simpa [← h0] using (congrFun ht 0).symm
        have hsq (y) (hy : y ∈ T) (hy0 : y 0 = a 0) : sqSum y = sqSum a := by
          obtain ⟨⟨iy, py⟩, hpy, rfl⟩ := mem_image.mp hy; obtain ⟨⟨ia, pa⟩, hpa, rfl⟩ := mem_image.mp ha
          have hia : (iy.val : ℝ) = (ia.val : ℝ) := by simpa [pt] using hy0
          rw [hnorm (mem_product.mp hpy).2, hnorm (mem_product.mp hpa).2, hia]
        have hcombo : sqSum (t • (b - a) + a) = (1 - t) * sqSum a + t * sqSum b - t * (1 - t) * sqSum (b - a) := by
          simp only [sqSum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
        have hpos : 0 < sqSum (b - a) := by
          obtain ⟨i, hi⟩ : ∃ i, a i ≠ b i := by by_contra! h; exact hab (funext h)
          exact lt_of_lt_of_le (sq_pos_of_ne_zero (sub_ne_zero.mpr hi.symm)) (Finset.single_le_sum (fun j _ => sq_nonneg ((b - a) j)) (mem_univ i))
        rw [ht, hsq b hb h0.symm, hsq x hx.1 hx0] at hcombo
        rcases mul_eq_zero.mp ((mul_eq_zero.mp (by nlinarith : t * (1 - t) * sqSum (b - a) = 0)).resolve_right hpos.ne') with rfl | h1
        · simp [show x = a by simpa using ht.symm]
        · simp [show x = b by simpa [show t = 1 by linarith] using ht.symm]
      have h2 := Set.ncard_le_ncard hsub ((Set.finite_singleton b).insert a)
      rw [Set.ncard_pair hab] at h2; omega
    · calc U.ncard ≤ ((Nat.cast : ℕ → ℝ) '' Set.Iio k).ncard :=
            Set.ncard_le_ncard_of_injOn (fun x => x 0) (fun x hx => by obtain ⟨⟨i, _⟩, _, rfl⟩ := mem_image.mp hx.1; exact ⟨i.val, i.isLt, rfl⟩)
              (fun x hx y hy hxy => line_coord_inj 0 h0 (hline x hx) (hline y hy) hxy) ((Set.finite_Iio k).image _)
        _ ≤ (Set.Iio k).ncard := Set.ncard_image_le (Set.finite_Iio k)
        _ = k := by simp
  have hnc : NonCollinearFor (k + 1) S := fun A hAS hAf hAc hcol => by
    let _ : Finite A := hAf.to_subtype
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_ncard_iff_nontrivial.mp (by omega : 1 < A.ncard)
    have hs : A ⊆ ((line[ℝ, x, y] : AffineSubspace ℝ ℝ²) : Set ℝ²) ∩ S := fun a ha => ⟨hcol.mem_affineSpan_of_mem_of_ne hx hy ha hxy, hAS ha⟩
    have hc := Set.ncard_le_ncard hs (hS.subset Set.inter_subset_right)
    have hb := hsBound x (hAS hx) y (hAS hy) hxy; omega
  let a₀ : Fin k := ⟨0, by omega⟩; let a₁ : Fin k := ⟨k - 1, by omega⟩
  have hk1 : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - 1 by omega)
  let pLine (p : (Fin d → Fin M) × (Fin d → Fin M)) : AffineSubspace ℝ ℝ² := line[ℝ, F (pt a₀ p), F (pt a₁ p)]
  have honLine (p) (i : Fin k) : F (pt i p) ∈ pLine p := by
    have hcombo : pt i p = ((i.val : ℝ) / ((k - 1 : ℕ) : ℝ)) • (pt a₁ p - pt a₀ p) + pt a₀ p := by
      funext j; refine Fin.cases ?_ (fun j => ?_) j
      · simp only [pt, a₀, a₁, Fin.cons_zero, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Nat.cast_zero, sub_zero, add_zero]; field_simp [hk1.ne']
      · simp only [pt, a₀, a₁, Fin.cons_succ, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Nat.cast_zero, sub_zero, zero_mul, add_zero, sub_self, zero_add]; field_simp [hk1.ne']; ring
    exact mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨(i.val : ℝ) / ((k - 1 : ℕ) : ℝ), by
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, hcombo, map_add, map_smul, map_sub]⟩
  have hlines : Set.MapsTo pLine (P : Set _) (linesWithPointsFor k S) := fun p hp => by
    have hs (i : Fin k) : F (pt i p) ∈ S := ⟨pt i p, hmem hp, rfl⟩
    have hne : F (pt a₀ p) ≠ F (pt a₁ p) := fun h => by
      have := congrFun (hFinj (hmem hp) (hmem hp) h) 0; simp only [pt, a₀, a₁, Fin.cons_zero, Nat.cast_zero] at this; linarith
    refine ⟨⟨_, hs a₀, _, hs a₁, hne, rfl⟩, le_antisymm (hsBound _ (hs a₀) _ (hs a₁) hne) ?_⟩
    have hinjI : Function.Injective fun i : Fin k => F (pt i p) := fun i j h => Fin.ext <| by
      have := congrFun (hFinj (hmem hp) (hmem hp) h) 0; simp only [pt, Fin.cons_zero] at this; exact_mod_cast this
    calc k = (Set.range fun i : Fin k => F (pt i p)).ncard := by rw [Set.ncard_range_of_injective hinjI]; simp
      _ ≤ _ := Set.ncard_le_ncard (by rintro _ ⟨i, rfl⟩; exact ⟨honLine p i, hs i⟩) (hS.subset Set.inter_subset_right)
  have hLineInj : Set.InjOn pLine (P : Set _) := fun p hp q hq hEq => by
    have h0ne : pt a₀ p 0 ≠ pt a₁ p 0 := by simp only [pt, a₀, a₁, Fin.cons_zero, Nat.cast_zero]; exact hk1.ne
    have hne : pt a₀ p ≠ pt a₁ p := fun h => h0ne (congrFun h 0)
    have hptEq (i : Fin k) : pt i p = pt i q := by
      have hq' : F (pt i q) ∈ pLine p := hEq ▸ honLine q i
      exact line_coord_inj 0 h0ne (hreflect _ (hmem hp) _ (hmem hp) _ (hmem hp) hne (honLine p i))
        (hreflect _ (hmem hp) _ (hmem hp) _ (hmem hq) hne hq') rfl
    refine Prod.ext (funext fun j => Fin.ext ?_) (funext fun j => Fin.ext ?_)
    · have := congrFun (hptEq a₀) j.succ; simp only [pt, a₀, Fin.cons_succ, Nat.cast_zero, sub_zero, zero_mul, add_zero] at this
      exact_mod_cast mul_left_cancel₀ hk1.ne' this
    · have := congrFun (hptEq a₁) j.succ; simp only [pt, a₁, Fin.cons_succ, sub_self, zero_mul, zero_add] at this
      exact_mod_cast mul_left_cancel₀ hk1.ne' this
  have hTcard : T.card ≤ (k * M) ^ (d + 1) := by
    let box : Finset (Fin (d + 1) → ℝ) := Fintype.piFinset fun _ => (Finset.range (k * M)).image (Nat.cast : ℕ → ℝ)
    have hsub : T ⊆ box := fun x hx => by
      obtain ⟨⟨i, p⟩, _, rfl⟩ := mem_image.mp hx
      refine Fintype.mem_piFinset.mpr fun j => Fin.cases ?_ (fun j => ?_) j
      · exact mem_image.mpr ⟨i.val, mem_range.mpr (i.isLt.trans_le (by simpa using Nat.mul_le_mul_left k hM)), rfl⟩
      · refine mem_image.mpr ⟨(k - 1 - i.val) * (p.1 j).val + i.val * (p.2 j).val, mem_range.mpr ?_, by simp [pt, Nat.cast_sub (show i.val ≤ k - 1 by omega)]⟩
        have hi : i.val ≤ k - 1 := by omega
        calc (k - 1 - i.val) * (p.1 j).val + i.val * (p.2 j).val
            ≤ (k - 1 - i.val) * M + i.val * M := Nat.add_le_add (Nat.mul_le_mul_left _ (p.1 j).isLt.le) (Nat.mul_le_mul_left _ (p.2 j).isLt.le)
          _ = (k - 1) * M := by rw [← Nat.add_mul, Nat.sub_add_cancel hi]
          _ < k * M := Nat.mul_lt_mul_of_pos_right (by omega) hM
    calc T.card ≤ box.card := Finset.card_le_card hsub
      _ = ∏ _ : Fin (d + 1), ((Finset.range (k * M)).image (Nat.cast : ℕ → ℝ)).card := Fintype.card_piFinset _
      _ ≤ ∏ _ : Fin (d + 1), (k * M) := Finset.prod_le_prod' fun _ _ => Finset.card_image_le.trans (by simp)
      _ = (k * M) ^ (d + 1) := by simp
  have hsCard : S.ncard ≤ n := by rw [hFinj.ncard_image, Set.ncard_coe_finset]; exact hTcard.trans hN
  obtain ⟨U, hU, hUc, hUnc, hSU⟩ := extend_many hk (n - S.ncard) S hS hnc
  have lsub (X : Set ℝ²) : linesWithPointsFor k X ⊆ (fun pq : ℝ² × ℝ² => line[ℝ, pq.1, pq.2]) '' (X ×ˢ X) := by
    rintro L ⟨⟨x, hx, y, hy, -, rfl⟩, -⟩; exact ⟨(x, y), ⟨hx, hy⟩, rfl⟩
  have hLineCard : P.card ≤ (linesWithPointsFor k U).ncard := by
    rw [← Set.ncard_coe_finset P]
    exact Set.ncard_le_ncard_of_injOn pLine (fun p hp => hSU (hlines hp)) hLineInj (((hU.prod hU).image _).subset (lsub U))
  have hmax : (linesWithPointsFor k U).ncard ≤ Erdos588.numLinesWithPointsMax k n :=
    le_csSup ⟨n ^ 2, by
      rintro _ ⟨X, hXc, hXf, -, rfl⟩
      have hp := hXf.prod hXf
      calc (linesWithPointsFor k X).ncard ≤ ((fun pq : ℝ² × ℝ² => line[ℝ, pq.1, pq.2]) '' (X ×ˢ X)).ncard := Set.ncard_le_ncard (lsub X) (hp.image _)
        _ ≤ (X ×ˢ X).ncard := Set.ncard_image_le hp
        _ = n ^ 2 := by simp [Set.ncard_prod, hXc, pow_two]⟩ ⟨U, by omega, hU, hUnc, rfl⟩
  exact hcount.trans (Nat.mul_le_mul_left _ (hLineCard.trans hmax))

theorem OMA.solution : type_of% @Erdos588.erdos_588.variants.grunbaum_order := by
  intro k hk hO
  have hk0 : (0 : ℝ) < k := by positivity
  let c : ℝ := 1 / ((2 * (k : ℝ)) ^ 40 * (23 : ℝ) ^ 3)
  have hc : 0 < c := by positivity
  have h53 : ∀ᶠ n : ℕ in Filter.atTop, c * (n : ℝ) ^ ((5 : ℝ) / 3) ≤ (Erdos588.numLinesWithPointsMax k n : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop ((2 * k) ^ 24)] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < (2 * k) ^ 24 by positivity).trans_le hn
    set r := (n : ℝ) ^ ((1 : ℝ) / 24)
    have hr24 : r ^ 24 = (n : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
    have hr2k : 2 * (k : ℝ) ≤ r := le_of_pow_le_pow_left₀ (by norm_num : 24 ≠ 0) (by positivity) (by rw [hr24]; exact_mod_cast hn)
    set M := ⌊r / (k : ℝ)⌋₊
    have h2 : 2 ≤ r / (k : ℝ) := (le_div_iff₀ hk0).mpr hr2k
    have hM : 0 < M := Nat.le_floor (by norm_num; linarith)
    have hMlo : r / (2 * (k : ℝ)) ≤ M := by
      have : r / (k : ℝ) < (M : ℝ) + 1 := Nat.lt_floor_add_one (r / (k : ℝ))
      rw [mul_comm 2, ← div_div]; linarith
    have hN : (k * M) ^ 24 ≤ n := by
      have h1 : (k : ℝ) * M ≤ r := by rw [mul_comm]; exact (le_div_iff₀ hk0).mp (Nat.floor_le (by positivity))
      exact_mod_cast (pow_le_pow_left₀ (by positivity) h1 24).trans_eq hr24
    have hraw : (M : ℝ) ^ 40 ≤ (23 : ℝ) ^ 3 * (Erdos588.numLinesWithPointsMax k n : ℝ) := by
      exact_mod_cast hd_lower 23 M k n (by omega) hM (by omega) hN
    have hr40 : r ^ 40 = (n : ℝ) ^ ((5 : ℝ) / 3) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
    have hpow := pow_le_pow_left₀ (by positivity) hMlo 40
    rw [div_pow, hr40, div_le_iff₀ (by positivity)] at hpow
    rw [show c * (n : ℝ) ^ ((5 : ℝ) / 3) = (n : ℝ) ^ ((5 : ℝ) / 3) / ((2 * (k : ℝ)) ^ 40 * (23 : ℝ) ^ 3) by dsimp [c]; ring,
      div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hraw (show (0 : ℝ) ≤ (2 * (k : ℝ)) ^ 40 by positivity)]
  obtain ⟨C, hCpos, hC⟩ := hO.exists_pos
  have hexp : 1 + 1 / ((k : ℝ) - 2) ≤ (3 : ℝ) / 2 := by
    have : (4 : ℝ) ≤ k := by exact_mod_cast hk
    linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) (by linarith : (2 : ℝ) ≤ (k : ℝ) - 2)]
  have htend : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 6)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  obtain ⟨n, ⟨⟨hlo, hhi⟩, hbig⟩, h1n⟩ := (((h53.and hC.bound).and (htend.eventually_gt_atTop (C / c))).and (Filter.eventually_ge_atTop 1)).exists
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.rpow_nonneg hn0.le _)] at hhi
  have h1 : (n : ℝ) ^ (1 + 1 / ((k : ℝ) - 2)) ≤ (n : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast h1n) hexp
  have h2 : C < c * (n : ℝ) ^ ((1 : ℝ) / 6) := by linarith [(div_lt_iff₀ hc).mp hbig]
  have hadd : (n : ℝ) ^ ((1 : ℝ) / 6) * (n : ℝ) ^ ((3 : ℝ) / 2) = (n : ℝ) ^ ((5 : ℝ) / 3) := by rw [← Real.rpow_add hn0]; norm_num
  have h3 : C * (n : ℝ) ^ ((3 : ℝ) / 2) < c * (n : ℝ) ^ ((5 : ℝ) / 3) := by
    have := mul_lt_mul_of_pos_right h2 (Real.rpow_pos_of_pos hn0 ((3 : ℝ) / 2))
    linarith [show c * (n : ℝ) ^ ((1 : ℝ) / 6) * (n : ℝ) ^ ((3 : ℝ) / 2) = c * (n : ℝ) ^ ((5 : ℝ) / 3) by rw [mul_assoc, hadd]]
  nlinarith [mul_le_mul_of_nonneg_left h1 hCpos.le]
