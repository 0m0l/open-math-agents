import OMAStatements.S_mo_182

namespace OMA.R_mo_182_R1

open OMA.S_mo_182 (relativeCommutant IsJonesTower IsFiniteDepth IsSuperTransitive)
open scoped BigOperators

-- Credit: @bigdegenenergy

/-- The depth-two basic-construction span forces a rank bound at level three. -/
def H1 : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : ℕ → VonNeumannAlgebra H) (e : ℕ → H →L[ℂ] H),
    Module.rank ℂ (relativeCommutant (M 0) (M 2)) = 2 →
    (relativeCommutant (M 0) (M 3)).toSubalgebra.toSubmodule ≤
      Submodule.span ℂ {z | ∃ x y : relativeCommutant (M 0) (M 2),
        z = (x : H →L[ℂ] H) * e 1 * (y : H →L[ℂ] H)} →
    Module.rank ℂ (relativeCommutant (M 0) (M 3)) ≤ 4

/-- Realization with the depth-two span allowed as an exception to the graph certificate.
The positive eigenvector certifies the graph norm; rows 0 through 7 prescribe the
rooted path, with symmetry and looplessness also specifying the induced ball. -/
def H2 : Prop :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
    (M : ℕ → VonNeumannAlgebra H) (e : ℕ → H →L[ℂ] H) (Ω : H) (idx : ℝ),
    IsJonesTower M e Ω idx ∧
    Module.rank ℂ (relativeCommutant (M 0) (M 2)) = 2 ∧
    5 ≤ Module.rank ℂ (relativeCommutant (M 0) (M 3)) ∧
    (¬ ((relativeCommutant (M 0) (M 3)).toSubalgebra.toSubmodule ≤
      Submodule.span ℂ {z | ∃ x y : relativeCommutant (M 0) (M 2),
        z = (x : H →L[ℂ] H) * e 1 * (y : H →L[ℂ] H)}) →
    ∃ (n : ℕ) (W : Fin (n+9) → Fin (n+9) → ℕ) (δ : ℝ) (w : Fin (n+9) → ℝ)
      (p : ℕ → Fin (n+9) → ℕ),
      2 < δ ∧ idx = δ ^ 2 ∧
      (∀ i, 0 < w i ∧ (∑ j, (W i j : ℝ) * w j) = δ * w i) ∧
      (∀ i j, W i j = W j i) ∧ (∀ i, W i i = 0) ∧
      (∀ i j, i.val < 8 → W i j = if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0) ∧
      (∀ i, p 0 i = if i.val = 0 then 1 else 0) ∧
      (∀ k j, p (k+1) j = ∑ i, p k i * W i j) ∧
      (∀ k, Module.rank ℂ (relativeCommutant (M 0) (M k)) =
        ((∑ i, p k i ^ 2 : ℕ) : Cardinal)) ∧
      (∀ k, Module.rank ℂ (Subalgebra.center ℂ (relativeCommutant (M 0) (M k))) =
        ((∑ i, if p k i = 0 then (0 : ℕ) else 1) : Cardinal)))

theorem product_span_rank {B : Type} [Ring B] [Algebra ℂ B]
    (U V : Submodule ℂ B) (E : B) (hr : Module.rank ℂ U = 2)
    (hV : V ≤ Submodule.span ℂ {z | ∃ x y : U, z = (x : B) * E * (y : B)}) :
    Module.rank ℂ V ≤ 4 := by
  classical
  let : FiniteDimensional ℂ U := FiniteDimensional.of_rank_eq_nat (n := 2) (by simpa using hr)
  have hf : Module.finrank ℂ U = 2 := by
    simp [Module.finrank, hr]
  let b : Module.Basis (Fin 2) ℂ U := Module.finBasisOfFinrankEq ℂ U hf
  let f : Fin 2 × Fin 2 → B := fun ij => (b ij.1 : B) * E * (b ij.2 : B)
  let s : Finset B := Finset.univ.image f
  have hm : ∀ i j : Fin 2, f (i,j) ∈ Submodule.span ℂ (s : Set B) := by
    intro i j
    apply Submodule.subset_span
    exact Finset.mem_image_of_mem f (Finset.mem_univ (i,j))
  have expand (x : U) : (x : B) = ∑ i, b.repr x i • (b i : B) := by
    simpa only [map_sum, map_smul, Submodule.subtype_apply] using
      (congrArg (U.subtype : U →ₗ[ℂ] B) (b.sum_repr x)).symm
  have hv' : V ≤ Submodule.span ℂ (s : Set B) := by
    refine hV.trans (Submodule.span_le.mpr ?_)
    rintro z ⟨x, y, rfl⟩
    change (x : B) * E * (y : B) ∈ Submodule.span ℂ (s : Set B)
    rw [congrArg₂ (fun u v : B => u * E * v) (expand x) (expand y)]
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ <|
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hm i j)
  have hs : s.card ≤ 4 := by
    simpa [s] using (Finset.card_image_le (s := (Finset.univ : Finset (Fin 2 × Fin 2))) (f := f))
  exact (Submodule.rank_mono hv').trans ((rank_span_finset_le s).trans (by exact_mod_cast hs))

set_option maxHeartbeats 1000000 in
/-- Proof of the low-depth obstruction. -/
theorem depth_two_obstruction : H1 := by
  intro H _ _ _ M e h₂ hs
  exact product_span_rank
    (relativeCommutant (M 0) (M 2)).toSubalgebra.toSubmodule
    (relativeCommutant (M 0) (M 3)).toSubalgebra.toSubmodule (e 1) h₂ hs

/-- Propagate the rooted walk counts on the first nine vertices using only the local rows. -/
private theorem local_path_count (n : ℕ) (W : Fin (n+9) → Fin (n+9) → ℕ)
    (p : ℕ → Fin (n+9) → ℕ)
    (hW : ∀ i j, i.val < 8 → W i j = if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0)
    (h0 : ∀ i, p 0 i = if i.val = 0 then 1 else 0)
    (hs : ∀ k j, p (k+1) j = ∑ i, p k i * W i j)
    (k : ℕ) (hk : k ≤ 8) : (∑ i, p k i ^ 2) = catalan k := by
  have sumList (m : ℕ) (f : ℕ → ℕ) :
      (∑ i ∈ Finset.range m, f i) = ((List.range m).map f).sum := by
    rw [← List.toFinset_range, List.sum_toFinset f (List.nodup_range)]
  let q : ℕ → ℕ → ℕ := fun t => Nat.rec (fun j => if j = 0 then 1 else 0)
    (fun a f j => ((List.range (a+1)).map fun i =>
      f i * (if i + 1 = j ∨ j + 1 = i then 1 else 0)).sum) t
  have qstep (a j : ℕ) : q (a+1) j = ∑ i ∈ Finset.range (a+1),
      q a i * (if i + 1 = j ∨ j + 1 = i then 1 else 0) := (sumList _ _).symm
  have restrict (t : ℕ) (ht : t ≤ 8) (g : Fin (n+9) → ℕ)
      (hz : ∀ i : Fin (n+9), t < i.val → g i = 0) :
      (∑ i, g i) = ∑ i ∈ Finset.range (t+1), if h : i < n+9 then g ⟨i,h⟩ else 0 := by
    rw [Finset.sum_fin_eq_sum_range]
    symm
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro i hi hni
    have hil := Finset.mem_range.mp hi
    have hti : t < i := by
      exact Nat.lt_of_not_ge (fun he => hni (Finset.mem_range.mpr (Nat.lt_succ_of_le he)))
    simp only [dif_pos hil, hz ⟨i, hil⟩ hti]
  have walk (t : ℕ) (ht : t ≤ 8) :
      (∀ j, p t j = q t j.val) ∧ (∀ j : Fin (n+9), t < j.val → p t j = 0) := by
    induction t with
    | zero =>
      exact ⟨h0, fun j hj => by rw [h0, if_neg (by omega)]⟩
    | succ a ih =>
      obtain ⟨he, hz⟩ := ih (by omega)
      have step (j : Fin (n+9)) : p (a+1) j = q (a+1) j.val := by
        rw [hs, restrict a (by omega) _ (fun i hi => by simp [hz i hi]), qstep]
        apply Finset.sum_congr rfl
        intro i hi
        have hia := Finset.mem_range.mp hi
        have hin : i < n+9 := by omega
        rw [dif_pos hin, he, hW _ _ (show i < 8 by omega)]
      refine ⟨step, fun j hj => ?_⟩
      rw [step, qstep]
      apply Finset.sum_eq_zero
      intro i hi
      have hia := Finset.mem_range.mp hi
      rw [if_neg (by omega), mul_zero]
  obtain ⟨he, hz⟩ := walk k hk
  rw [restrict k hk _ (fun i hi => by simp [hz i hi])]
  calc
    _ = ∑ i ∈ Finset.range (k+1), (q k i)^2 := by
      apply Finset.sum_congr rfl
      intro i hi
      have h := Finset.mem_range.mp hi
      rw [dif_pos (show i < n+9 by omega), he]
    _ = catalan k := by
      rw [sumList, catalan_eq_centralBinom_div, Nat.centralBinom_eq_two_mul_choose]
      interval_cases k <;> decide +kernel

theorem main : H1 → H2 → type_of% @OMA.S_mo_182.main := by
  intro h₁ h₂
  obtain ⟨H, _, _, _, M, e, Ω, idx, hT, hr₂, hr₃, realize⟩ := h₂
  have hn : ¬ ((relativeCommutant (M 0) (M 3)).toSubalgebra.toSubmodule ≤
      Submodule.span ℂ {z | ∃ x y : relativeCommutant (M 0) (M 2),
        z = (x : H →L[ℂ] H) * e 1 * (y : H →L[ℂ] H)}) := by
    intro hs
    have hc : (5 : Cardinal) ≤ 4 := hr₃.trans (h₁ H M e hr₂ hs)
    have hd : ¬ (5 : Cardinal) ≤ 4 := by norm_num
    exact hd hc
  obtain ⟨n, W, δ, w, p, hδ, hidx, hw, hSym, hdiag, hW, h0, hs, hr, hc⟩ := realize hn
  refine ⟨H, ‹_›, ‹_›, ‹_›, M, e, Ω, idx, hT, ?_, ?_, ?_⟩
  · rw [hidx]
    nlinarith
  · refine ⟨n+9, fun k => ?_⟩
    rw [hc]
    exact_mod_cast (show (∑ i, if p k i = 0 then (0 : ℕ) else 1) ≤ n+9 by
      calc
        _ ≤ ∑ _i : Fin (n+9), (1 : ℕ) := Finset.sum_le_sum (fun i _ => by split <;> omega)
        _ = _ := by simp)
  · intro k hk
    rw [hr, local_path_count n W p hW h0 hs k hk]

end OMA.R_mo_182_R1
