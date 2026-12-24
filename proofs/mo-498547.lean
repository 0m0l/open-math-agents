import OMAStatements.S_mo_498547

/- Based on the block estimate and approximation strategy in the desk notes
   #557975 and #558029 by ihor-sokoliuk. We add a dense sequence to the flag
   so the orthogonal blocks already span a dense subspace. -/

open scoped InnerProductSpace
open Set Submodule TopologicalSpace

namespace ApproximationBlocks

lemma powerBound {ι : Type} [Fintype ι] (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i)
    {p d : ℝ} (hp : 0 < p) (hlt : p < 2) (hd : 0 ≤ d)
    (h : ∑ i, a i ^ 2 ≤ d ^ 2) :
    ∑ i, a i ^ p ≤ (Fintype.card ι : ℝ) ^ (1 - p / 2) * d ^ p := by
  have hr : 1 ≤ 2 / p := (le_div_iff₀ hp).2 (by linarith)
  have h₁ := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg Finset.univ
    (f := fun i => a i ^ p) hr (fun i _ => Real.rpow_nonneg (ha i) _)
  have h₂ (i : ι) : (a i ^ p) ^ (2 / p) = a i ^ 2 := by
    rw [← Real.rpow_mul (ha i), show p * (2 / p) = 2 by field_simp, Real.rpow_two]
  simp only [h₂, Finset.card_univ] at h₁
  have ha₀ : 0 ≤ ∑ i, a i ^ p := Finset.sum_nonneg fun i _ => Real.rpow_nonneg (ha i) _
  have h₃ := Real.rpow_le_rpow (by positivity) (h₁.trans
    (mul_le_mul_of_nonneg_left h (by positivity))) (show 0 ≤ p / 2 by positivity)
  rw [← Real.rpow_mul (by positivity), show 2 / p * (p / 2) = 1 by field_simp,
    Real.rpow_one, Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul (by positivity), show (2 / p - 1) * (p / 2) = 1 - p / 2 by
      rw [sub_mul, one_mul, show 2 / p * (p / 2) = 1 by field_simp],
    ← Real.rpow_two d, ← Real.rpow_mul hd, show 2 * (p / 2) = p by ring] at h₃
  exact h₃

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

lemma blockBound {ι : Type} [Fintype ι] {v : ι → H} (hv : Orthonormal ℝ v)
    {V : Submodule ℝ H} (ho : ∀ i, v i ∈ Vᗮ) (x : H) {d : ℝ}
    (hx : Metric.infDist x (V : Set H) ≤ d) :
    ∑ i, ‖⟪v i, x⟫_ℝ‖ ^ 2 ≤ d ^ 2 := by
  apply (Real.sqrt_le_iff.mp (show Real.sqrt (∑ i, ‖⟪v i, x⟫_ℝ‖ ^ 2) ≤ d from ?_)).2
  refine le_trans ?_ hx
  apply (Metric.le_infDist (show (V : Set H).Nonempty from ⟨0, V.zero_mem⟩)).2
  intro y hy
  rw [dist_eq_norm, Real.sqrt_le_iff]
  refine ⟨norm_nonneg _, ?_⟩
  have h := hv.sum_inner_products_le (s := Finset.univ) (x - y)
  simpa only [inner_sub_right, fun i => (V.mem_orthogonal' _).mp (ho i) y hy, sub_zero] using h

lemma flag [SeparableSpace H] (V : ℕ → Submodule ℝ H)
    (hm : Monotone V) (hf : ∀ n, Module.Finite ℝ (V n))
    (hr : ∀ n, Module.finrank ℝ (V n) ≤ 2 ^ n) :
    ∃ B : ℕ → Submodule ℝ H, B 0 = ⊥ ∧ Monotone B ∧
      (∀ n, Module.Finite ℝ (B n)) ∧ (∀ n, Module.finrank ℝ (B n) ≤ 2 ^ n) ∧
      (∀ n, V n ≤ B (n+1)) ∧ (∀ n, denseSeq H n ∈ B (n+1)) := by
  classical
  let f (n : ℕ) (i : Fin (n+1)) := denseSeq H i.val
  let D (n : ℕ) := span ℝ (range (f n))
  have : ∀ n, Module.Finite ℝ (V n) := hf
  have hD (n : ℕ) : Module.Finite ℝ (D n) :=
    FiniteDimensional.span_of_finite ℝ (finite_range (f n))
  let B : ℕ → Submodule ℝ H := Nat.rec ⊥ (fun n _ => V n ⊔ D n)
  refine ⟨B, rfl, monotone_nat_of_le_succ ?_, ?_, ?_, fun n => le_sup_left, ?_⟩
  · rintro (_ | n)
    · exact bot_le
    · refine sup_le_sup (hm (Nat.le_succ n)) (span_mono ?_)
      rintro _ ⟨i, rfl⟩
      exact ⟨i.castSucc, rfl⟩
  · rintro (_ | n)
    · exact inferInstanceAs (Module.Finite ℝ (⊥ : Submodule ℝ H))
    · exact inferInstanceAs (Module.Finite ℝ (V n ⊔ D n : Submodule ℝ H))
  · rintro (_ | n)
    · simp [B]
    · change Module.finrank ℝ ↥(V n ⊔ D n) ≤ 2 ^ (n+1)
      have h₁ : Module.finrank ℝ (D n) ≤ n+1 := by
        simpa only [Fintype.card_fin] using! finrank_range_le_card (R := ℝ) (f n)
      have h₂ := (V n).finrank_sup_add_finrank_inf_eq (D n)
      have h₃ := hr n
      have h₄ := Nat.lt_two_pow_self (n := n)
      rw [pow_succ]
      omega
  · intro n
    exact (show D n ≤ V n ⊔ D n from le_sup_right)
      (subset_span (show denseSeq H n ∈ range (f n) from ⟨Fin.last n, rfl⟩))

lemma blocks [SeparableSpace H] (B : ℕ → Submodule ℝ H)
    (h0 : B 0 = ⊥) (hm : Monotone B) (hf : ∀ n, Module.Finite ℝ (B n))
    (hr : ∀ n, Module.finrank ℝ (B n) ≤ 2 ^ n) (hd : ∀ n, denseSeq H n ∈ B (n+1)) :
    ∃ (m : ℕ → ℕ) (v : (Σ n, Fin (m n)) → H), Orthonormal ℝ v ∧
      (⊤ : Submodule ℝ H) ≤ (span ℝ (range v)).topologicalClosure ∧
      (∀ n, m n ≤ 2 ^ (n+1)) ∧ (∀ n i, v ⟨n,i⟩ ∈ (B n)ᗮ) := by
  classical
  have : ∀ n, Module.Finite ℝ (B n) := hf
  let W (n : ℕ) := (B n)ᗮ ⊓ B (n+1)
  have hw (n : ℕ) : Module.Finite ℝ (W n) :=
    finiteDimensional_of_le (show W n ≤ B (n+1) from inf_le_right)
  let m (n : ℕ) := Module.finrank ℝ (W n)
  let b (n : ℕ) := stdOrthonormalBasis ℝ (W n)
  let v (i : Σ n, Fin (m n)) : H := b i.1 i.2
  have ho : OrthogonalFamily ℝ (fun i => ↥(W i)) (fun i => (W i).subtypeₗᵢ) := by
    intro i j hij u w
    rcases lt_or_gt_of_ne hij with h | h
    · exact ((B j).mem_orthogonal _).mp w.property.1 _ (hm h u.property.2)
    · exact ((B i).mem_orthogonal' _).mp u.property.1 _ (hm h w.property.2)
  refine ⟨m, v, ho.orthonormal_sigma_orthonormal (v_family := fun n => ⇑(b n))
    (fun n => (b n).orthonormal), ?_, fun n =>
      (finrank_mono (show W n ≤ B (n+1) from inf_le_right)).trans (hr _),
    fun n i => (b n i).property.1⟩
  let S := span ℝ (range v)
  have hW (n : ℕ) : W n ≤ S := by
    intro x hx
    let y : W n := ⟨x, hx⟩
    change (W n).subtype y ∈ S
    rw [← (b n).sum_repr y, map_sum]
    refine S.sum_mem fun i _ => ?_
    rw [map_smul]
    exact S.smul_mem _ (subset_span (show (W n).subtype (b n i) ∈ range v from ⟨⟨n,i⟩, rfl⟩))
  have hB (n : ℕ) : B n ≤ S := by
    induction n with
    | zero => rw [h0]; exact bot_le
    | succ n ih =>
      have he : B n ⊔ W n = B (n+1) :=
        sup_orthogonal_inf_of_hasOrthogonalProjection (hm (Nat.le_succ n))
      exact he ▸ sup_le ih (hW n)
  have hsub : range (denseSeq H) ⊆ (S : Set H) := by
    rintro _ ⟨n, rfl⟩
    exact hB _ (hd n)
  intro x _
  exact closure_mono hsub (denseRange_denseSeq H x)

lemma reindex [CompleteSpace H] {ι : Type} [Countable ι] (hi : ¬ Module.Finite ℝ H)
    (v : ι → H) (hv : Orthonormal ℝ v) (hs : ⊤ ≤ (span ℝ (range v)).topologicalClosure)
    (X : Set H) (p : ℝ) (h : ∀ x ∈ X, Summable (fun i => ‖⟪v i, x⟫_ℝ‖ ^ p)) :
    ∃ b : HilbertBasis ℕ ℝ H, ∀ x ∈ X, Summable (fun i => ‖b.repr x i‖ ^ p) := by
  have : Infinite ι := by
    refine ⟨fun hfin => hi ?_⟩
    let S := span ℝ (range v)
    have hS : Module.Finite ℝ S := FiniteDimensional.span_of_finite ℝ (finite_range v)
    apply Module.Finite.of_surjective S.subtype
    intro x
    have hx : x ∈ closure (S : Set H) := hs (mem_top (R := ℝ) (x := x))
    rw [S.closed_of_finiteDimensional.closure_eq] at hx
    exact ⟨⟨x,hx⟩, rfl⟩
  obtain ⟨e⟩ : Nonempty (ℕ ≃ ι) := nonempty_equiv_of_countable
  have he : ⊤ ≤ (span ℝ (range (v ∘ e))).topologicalClosure := by
    rwa [e.surjective.range_comp]
  refine ⟨HilbertBasis.mk (hv.comp e e.injective) he, fun x hx => ?_⟩
  simp only [HilbertBasis.repr_apply_apply, HilbertBasis.coe_mk, Function.comp_apply]
  exact e.summable_iff.mpr (h x hx)

end ApproximationBlocks

open ApproximationBlocks

theorem OMA.solution : type_of% @OMA.S_mo_498547.main := by
  intro H _ _ _ _ hi X p hp hlt V δ hm hf hr hd hx hs
  obtain ⟨B,h0,hB,hfB,hrB,hV,hdB⟩ := flag V hm hf hr
  obtain ⟨m,v,hv,hsp,hsize,ho⟩ := blocks B h0 hB hfB hrB hdB
  refine reindex hi v hv hsp X p ?_
  intro x hX
  rw [summable_sigma_of_nonneg (fun _ => by positivity)]
  refine ⟨fun n => (hasSum_fintype _).summable, ?_⟩
  simp only [tsum_fintype]
  apply (summable_nat_add_iff 1).mp
  refine Summable.of_nonneg_of_le (fun n => by positivity) ?_
    (hs.mul_left ((2 : ℝ) ^ (2 * (1 - p / 2))))
  intro n
  let w : Fin (m (n+1)) → H := fun i => v ⟨n+1,i⟩
  have hw : Orthonormal ℝ w := hv.comp (fun i => ⟨n+1,i⟩) (by
    intro i j hij
    exact (Sigma.mk.inj hij).2.eq)
  have hwV (i) : w i ∈ (V n)ᗮ := orthogonal_le (hV n) (ho (n+1) i)
  have hsq := blockBound hw hwV x (hx n x hX)
  refine le_trans (powerBound (fun i => ‖⟪w i, x⟫_ℝ‖) (fun i => norm_nonneg _)
    hp hlt (hd n) hsq) ?_
  rw [Fintype.card_fin, ← mul_assoc, ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (hd n) _)
  rw [show 2 * (1 - p / 2) + (n : ℝ) * (1 - p / 2) =
      ((↑(n + 1 + 1 : ℕ) : ℝ) * (1 - p / 2)) by push_cast; ring,
    Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
  exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hsize (n+1)) (by linarith)
