import OMAReductions.R_arxiv_2512_17451_R2
import Mathlib
open Finset OMA.S_arxiv_2512_17451
open scoped ENNReal NNReal Classical FinsetFamily

private theorem nonneg (β : ℝ≥0) (V : Finset ℤ) (s : Finset (ℤ × ℤ)) :
    0 ≤ weight β V s := by
  apply mul_nonneg (by positivity)
  apply prod_nonneg
  intro e _
  exact sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by positivity))

private theorem total_pos (β : ℝ≥0) (V : Finset ℤ) :
    0 < ∑ s ∈ (edgeUniverse V).powerset, weight β V s := by
  apply sum_pos' (fun s _ => nonneg β V s)
  refine ⟨∅, by simp, ?_⟩
  rw [weight, prod_empty, mul_one]
  positivity

private theorem larger {V W : Finset ℤ} {s t : Finset (ℤ × ℤ)} {v : ℤ} {R : ℕ}
    (h : V ⊆ W) (sub : s ⊆ t) (e : Escapes V s v R) : Escapes W t v R := by
  let i : finiteGraph V s →g finiteGraph W t :=
    { toFun := fun x => ⟨x.val,h x.property⟩
      map_rel' := by
        intro x y he
        exact ⟨fun eq => he.1 (Subtype.ext (congrArg (fun z : ↥W => z.val) eq)),he.2.imp (@sub _) (@sub _)⟩ }
  obtain ⟨x,y,hx,far,cn⟩ := e
  exact ⟨i x,i y,hx,far,cn.map i⟩

private theorem lattice (β : ℝ≥0) (V W : Finset ℤ) (s t : Finset (ℤ × ℤ))
    (h : Nat.card (finiteGraph V s).ConnectedComponent +
        Nat.card (finiteGraph W t).ConnectedComponent ≤
      Nat.card (finiteGraph V (s ∩ t)).ConnectedComponent +
        Nat.card (finiteGraph W (s ∪ t)).ConnectedComponent) :
    weight β V s * weight β W t ≤ weight β V (s ∩ t) * weight β W (s ∪ t) := by
  unfold weight
  rw [mul_mul_mul_comm, mul_mul_mul_comm (2 ^ Nat.card (finiteGraph V (s ∩ t)).ConnectedComponent),
    ← pow_add, ← pow_add, mul_comm (∏ e ∈ s ∩ t, _), prod_union_inter]
  apply mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h)
  exact mul_nonneg (prod_nonneg fun e _ => sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by positivity)))
    (prod_nonneg fun e _ => sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by positivity)))

theorem OMA.solution : OMA.R_arxiv_2512_17451_R2.H2 := by
  intro β v R n count
  let V := OMA.S_arxiv_2512_17451.box false n
  let W := OMA.S_arxiv_2512_17451.box true n
  have sub : V ⊆ W := by
    intro x h
    simp [V,W,OMA.S_arxiv_2512_17451.box] at h ⊢
    omega
  have edges : edgeUniverse V ⊆ edgeUniverse W := by
    intro e he
    obtain ⟨p,h⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨mem_product.mpr ⟨sub (mem_product.mp p).1,sub (mem_product.mp p).2⟩,h⟩
  let A := (edgeUniverse V).powerset.filter (fun s => Escapes V s v R)
  let B := (edgeUniverse W).powerset
  let f (s : Finset (ℤ × ℤ)) := if s ⊆ edgeUniverse V then weight β V s else 0
  have f0 : 0 ≤ f := by
    intro s
    change 0 ≤ f s
    unfold f
    split
    · exact nonneg _ _ _
    · exact le_rfl
  have nV : 0 ≤ weight β V := fun s => nonneg β V s
  have nW : 0 ≤ weight β W := fun s => nonneg β W s
  have h : ∀ ⦃s⦄, s ⊆ edgeUniverse W → ∀ ⦃t⦄, t ⊆ edgeUniverse W →
      f s * weight β W t ≤ weight β V (s ∩ t) * weight β W (s ∪ t) := by
    intro s _ t _
    unfold f
    split
    · rename_i hs
      exact lattice β V W s t (count s t hs)
    · rw [zero_mul]
      exact mul_nonneg (nonneg _ _ _) (nonneg _ _ _)
  have incl : A ⊆ B := fun s hs =>
    mem_powerset.mpr ((mem_powerset.mp (mem_filter.mp hs).1).trans edges)
  have bound := Finset.four_functions_theorem (edgeUniverse W) f0 nW nV nW h incl
    (show B ⊆ (edgeUniverse W).powerset from Subset.rfl)
  have ea : (∑ s ∈ A, f s) = ∑ s ∈ A, weight β V s := by
    apply sum_congr rfl
    intro s hs
    exact if_pos (mem_powerset.mp (mem_filter.mp hs).1)
  have inter : A ⊼ B ⊆ (edgeUniverse V).powerset := by
    intro c hc
    obtain ⟨s,hs,t,_,rfl⟩ := mem_infs.mp hc
    exact mem_powerset.mpr (Subset.trans inter_subset_left (mem_powerset.mp (mem_filter.mp hs).1))
  have united : A ⊻ B ⊆ B.filter (fun s => Escapes W s v R) := by
    intro c hc
    obtain ⟨s,hs,t,ht,rfl⟩ := mem_sups.mp hc
    exact mem_filter.mpr ⟨mem_powerset.mpr
      (union_subset (mem_powerset.mp (incl hs)) (mem_powerset.mp ht)),
      larger sub subset_union_left (mem_filter.mp hs).2⟩
  unfold escapeProbability
  apply ENNReal.ofReal_le_ofReal
  rw [div_le_div_iff₀ (total_pos β V) (total_pos β W)]
  rw [ea] at bound
  apply le_trans bound
  rw [mul_comm (∑ s ∈ B.filter (fun s => Escapes W s v R), weight β W s)]
  exact mul_le_mul
    (sum_le_sum_of_subset_of_nonneg inter (fun s _ _ => nonneg β V s))
    (sum_le_sum_of_subset_of_nonneg united (fun s _ _ => nonneg β W s))
    (sum_nonneg fun s _ => nonneg β W s) (total_pos β V).le
