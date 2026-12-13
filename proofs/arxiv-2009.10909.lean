import OMAStatements.S_arxiv_2009_10909
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Tactic.Ring

open Module OMA.S_arxiv_2009_10909

private lemma stable_endomorphism_scalar
    {U W : Type*} [AddCommGroup U] [AddCommGroup W] [Module ℂ U] [Module ℂ W]
    [FiniteDimensional ℂ U] [FiniteDimensional ℂ W] [Nontrivial U]
    {a : Fin 2 → U →ₗ[ℂ] W} {b : Fin 2 → W →ₗ[ℂ] U}
    {c : End ℂ U} {d : End ℂ W} {s t : ℝ} (stable : Stable a b c d s t)
    (f : End ℂ U) (g : End ℂ W)
    (ha : ∀ i x, g (a i x) = a i (f x))
    (hb : ∀ j y, f (b j y) = b j (g y))
    (hc : ∀ x, f (c x) = c (f x))
    (hd : ∀ y, g (d y) = d (g y)) :
    ∃ μ : ℂ, (∀ x, f x = μ • x) ∧ (∀ y, g y = μ • y) := by
  obtain ⟨μ, hμ⟩ := f.exists_eigenvalue
  let F : End ℂ U := f - μ • 1
  let G : End ℂ W := g - μ • 1
  have hker : F.ker ≠ ⊥ := by
    simpa only [F, Module.End.hasEigenvalue_iff, Module.End.eigenspace_def] using hμ
  have hFa (i : Fin 2) (x : U) : G (a i x) = a i (F x) := by
    simp [F, G, map_sub, ha]
  have hGb (j : Fin 2) (y : W) : F (b j y) = b j (G y) := by
    simp [F, G, map_sub, hb]
  have hFc (x : U) : F (c x) = c (F x) := by
    simp [F, map_sub, hc]
  have hGd (y : W) : G (d y) = d (G y) := by
    simp [G, map_sub, hd]
  have hzero : F = 0 ∧ G = 0 := by
    by_contra h
    have hproper : F.ker ≠ ⊤ ∨ G.ker ≠ ⊤ := by
      simpa only [ne_eq, LinearMap.ker_eq_top, not_and_or] using h
    have hnonzero : F.range ≠ ⊥ ∨ G.range ≠ ⊥ := by
      simpa only [ne_eq, LinearMap.range_eq_bot, not_and_or] using h
    have hK := stable.2 F.ker G.ker
      (fun i x hx => LinearMap.mem_ker.mpr (by rw [hFa, LinearMap.mem_ker.mp hx, map_zero]))
      (fun j y hy => LinearMap.mem_ker.mpr (by rw [hGb, LinearMap.mem_ker.mp hy, map_zero]))
      (fun x hx => LinearMap.mem_ker.mpr (by rw [hFc, LinearMap.mem_ker.mp hx, map_zero]))
      (fun y hy => LinearMap.mem_ker.mpr (by rw [hGd, LinearMap.mem_ker.mp hy, map_zero]))
      (Or.inl hker) hproper
    have hR := stable.2 F.range G.range
      (by rintro i _ ⟨x, rfl⟩; exact ⟨a i x, hFa i x⟩)
      (by rintro j _ ⟨y, rfl⟩; exact ⟨b j y, hGb j y⟩)
      (by rintro _ ⟨x, rfl⟩; exact ⟨c x, hFc x⟩)
      (by rintro _ ⟨y, rfl⟩; exact ⟨d y, hGd y⟩)
      hnonzero (Or.inl (fun htop => hker (LinearMap.ker_eq_bot.mpr
        (LinearMap.injective_iff_surjective.mpr (LinearMap.range_eq_top.mp htop)))))
    have hsum : s * (finrank ℂ F.range : ℝ) + t * finrank ℂ G.range +
        (s * finrank ℂ F.ker + t * finrank ℂ G.ker) = 0 := calc
      _ = s * ((finrank ℂ F.range : ℝ) + finrank ℂ F.ker) +
          t * ((finrank ℂ G.range : ℝ) + finrank ℂ G.ker) := by ring
      _ = 0 := by
        rw [← Nat.cast_add, ← Nat.cast_add, F.finrank_range_add_finrank_ker,
          G.finrank_range_add_finrank_ker, stable.1]
    exact (add_neg hR hK).ne hsum
  refine ⟨μ, fun x => sub_eq_zero.mp ?_, fun y => sub_eq_zero.mp ?_⟩
  · simpa only [F, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
      LinearMap.zero_apply] using LinearMap.congr_fun hzero.1 x
  · simpa only [G, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
      LinearMap.zero_apply] using LinearMap.congr_fun hzero.2 y

theorem OMA.solution : type_of% @OMA.S_arxiv_2009_10909.main := by
  intro U W _ _ _ _ _ _ a b c d s t aba bab ca db stable
  by_cases ha : a = 0
  · exact Or.inr (Or.inl ha)
  by_cases hb : b = 0
  · exact Or.inr (Or.inr hb)
  have ha_point : ∃ i x, a i x ≠ 0 := by
    by_contra! h
    exact ha (funext fun i => LinearMap.ext fun x => by simpa using h i x)
  have hb_point : ∃ j y, b j y ≠ 0 := by
    by_contra! h
    exact hb (funext fun j => LinearMap.ext fun y => by simpa using h j y)
  obtain ⟨i₀, x, hax⟩ := ha_point
  obtain ⟨j₀, y, hby⟩ := hb_point
  have hx : x ≠ 0 := by
    rintro rfl
    exact hax (map_zero _)
  have : Nontrivial U := ⟨⟨x, 0, hx⟩⟩
  have : Nontrivial W := ⟨⟨a i₀ x, 0, hax⟩⟩
  have dimU_pos : (0 : ℝ) < finrank ℂ U := Nat.cast_pos.mpr finrank_pos
  have dimW_pos : (0 : ℝ) < finrank ℂ W := Nat.cast_pos.mpr finrank_pos
  have scalar_composite (i j : Fin 2) :
      ∃ μ : ℂ, (∀ u, b j (a i u) = μ • u) ∧ (∀ v, a i (b j v) = μ • v) := by
    apply stable_endomorphism_scalar stable ((b j).comp (a i)) ((a i).comp (b j))
    · exact fun k u => aba i j k u
    · exact fun k v => bab j i k v
    · intro u
      change b j (a i (c u)) = c (b j (a i u))
      rw [← ca, db]
    · intro v
      change a i (b j (d v)) = d (a i (b j v))
      rw [← db, ca]
  choose μ hU hW using scalar_composite
  by_cases hμ : ∃ i j, μ i j ≠ 0
  · obtain ⟨i, j, hij⟩ := hμ
    have injA : Function.Injective (a i) := by
      intro u v huv
      apply (smul_right_inj hij).mp
      rw [← hU i j u, ← hU i j v, huv]
    have injB : Function.Injective (b j) := by
      intro u v huv
      apply (smul_right_inj hij).mp
      rw [← hW i j u, ← hW i j v, huv]
    have equal_dim : finrank ℂ U = finrank ℂ W :=
      le_antisymm (LinearMap.finrank_le_finrank_of_injective injA)
        (LinearMap.finrank_le_finrank_of_injective injB)
    have hx' : a i x ≠ 0 := fun h => hx (injA (h.trans (map_zero _).symm))
    obtain ⟨z, hc, hd⟩ := stable_endomorphism_scalar stable c d ca db
      (fun _ => rfl) (fun _ => rfl)
    let P := Submodule.span ℂ {x}
    let Q := Submodule.span ℂ {a i x}
    have rankP : finrank ℂ P = 1 := finrank_span_singleton hx
    have rankQ : finrank ℂ Q = 1 := finrank_span_singleton hx'
    have mapA (k : Fin 2) : a k x = ((μ i j)⁻¹ * μ k j) • a i x := by
      apply (smul_right_inj hij).mp
      calc
        μ i j • a k x = a k (b j (a i x)) := by rw [hU, map_smul]
        _ = μ k j • a i x := hW k j _
        _ = μ i j • (((μ i j)⁻¹ * μ k j) • a i x) := by
          rw [smul_smul, ← mul_assoc, mul_inv_cancel₀ hij, one_mul]
    left
    by_contra hdim
    have proper : P ≠ ⊤ ∨ Q ≠ ⊤ := by
      apply not_and_or.mp
      rintro ⟨hP, hQ⟩
      exact hdim ⟨by rwa [hP, finrank_top] at rankP, by rwa [hQ, finrank_top] at rankQ⟩
    have hline := stable.2 P Q
      (by
        intro k u hu
        obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hu
        rw [map_smul, mapA]
        exact Q.smul_mem _ (Q.smul_mem _ (Submodule.mem_span_singleton_self _)))
      (by
        intro k v hv
        obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hv
        rw [map_smul, hU]
        exact P.smul_mem _ (P.smul_mem _ (Submodule.mem_span_singleton_self _)))
      (fun u hu => by rw [hc]; exact P.smul_mem z hu)
      (fun v hv => by rw [hd]; exact Q.smul_mem z hv)
      (Or.inl (fun h => hx (Submodule.span_singleton_eq_bot.mp h))) proper
    have negative : s + t < 0 := by simpa [rankP, rankQ] using hline
    have normalized : (s + t) * (finrank ℂ U : ℝ) = 0 := by
      simpa only [← equal_dim, ← add_mul] using stable.1
    exact (mul_neg_of_neg_of_pos negative dimU_pos).ne normalized
  · exfalso
    have zero_scalar (i j : Fin 2) : μ i j = 0 := by
      by_contra hij
      exact hμ ⟨i, j, hij⟩
    have rangeA : (a i₀).range ≠ ⊥ := by
      intro h
      have hm := LinearMap.mem_range_self (a i₀) x
      rw [h] at hm
      exact hax (by simpa using hm)
    have rangeB : (b j₀).range ≠ ⊥ := by
      intro h
      have hm := LinearMap.mem_range_self (b j₀) y
      rw [h] at hm
      exact hby (by simpa using hm)
    have weightA := stable.2 ⊥ (a i₀).range
      (by simp; exact ⟨0, map_zero _⟩)
      (by rintro j _ ⟨u, rfl⟩; simp [hU, zero_scalar])
      (by simp)
      (by rintro _ ⟨u, rfl⟩; exact ⟨c u, (ca i₀ u).symm⟩)
      (Or.inr rangeA) (Or.inl bot_ne_top)
    have weightB := stable.2 (b j₀).range ⊥
      (by rintro i _ ⟨v, rfl⟩; simp [hW, zero_scalar])
      (by simp; exact ⟨0, map_zero _⟩)
      (by rintro _ ⟨v, rfl⟩; exact ⟨d v, (db j₀ v).symm⟩)
      (by simp)
      (Or.inl rangeB) (Or.inr bot_ne_top)
    have ht : t * (finrank ℂ (a i₀).range : ℝ) < 0 := by simpa using weightA
    have hs : s * (finrank ℂ (b j₀).range : ℝ) < 0 := by simpa using weightB
    exact (add_neg (mul_neg_of_neg_of_pos (neg_of_mul_neg_left hs (Nat.cast_nonneg _)) dimU_pos)
      (mul_neg_of_neg_of_pos (neg_of_mul_neg_left ht (Nat.cast_nonneg _)) dimW_pos)).ne stable.1
