import OMAStatements.S_mse_199784

/-!
We use the seven-strategy game in Cameron-Lyons's proof. After bounding the
value by the fully mixed strategy, the seven pure-strategy inequalities and
the normalization already force each probability. The same calculation shows
that a symmetry preserves the vector of seven distinct probabilities.
-/
namespace Game199784

open Finset Matrix OMA.S_mse_199784

abbrev V := Fin 7 → ℝ
abbrev M := Matrix (Fin 7) (Fin 7) ℝ

def A : M :=
  !![1, 1, -1, 1, -1, 1, -1;
     1, -1, 1, 1, 1, -1, -1;
     -1, 1, -1, 1, -1, -1, 1;
     1, 1, 1, -1, -1, -1, 1;
     -1, 1, -1, -1, 1, 1, -1;
     1, -1, -1, -1, 1, -1, 1;
     -1, -1, 1, 1, -1, 1, -1]

noncomputable def w : V := fun i => ((i.val : ℝ) + 1) / 28
noncomputable def v : ℝ := -1 / 14

lemma symm (i j : Fin 7) : A i j = A j i := by
  fin_cases i <;> fin_cases j <;> rfl

lemma aw (i : Fin 7) : (A *ᵥ w) i = v := by
  fin_cases i <;> norm_num [A, w, v, mulVec, dotProduct, Fin.sum_univ_succ]

lemma wpos (i : Fin 7) : 0 < w i := by
  unfold w
  positivity

lemma d : w ∈ stdSimplex ℝ (Fin 7) := by
  refine ⟨fun i => (wpos i).le, ?_⟩
  norm_num [w, Fin.sum_univ_succ]

lemma f (x y : V) : payoff A x y = ∑ i, x i * (A *ᵥ y) i := by
  simp only [payoff, mulVec, dotProduct, mul_sum, mul_assoc]

lemma c (x y : V) : payoff A x y = payoff A y x := by
  unfold payoff
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  rw [symm i j]
  ring

lemma b (x : V) (hx : x ∈ stdSimplex ℝ (Fin 7)) : payoff A x w = v := by
  rw [f]
  simp only [aw, ← sum_mul, hx.2, one_mul]

lemma k (i : Fin 7) (y : V) : payoff A (Pi.single i 1) y = (A *ᵥ y) i := by
  rw [f]
  simp [Pi.single_apply, ite_mul, eq_comm]

lemma recover (x : V) (hx : x ∈ stdSimplex ℝ (Fin 7))
    (h : (∀ i, (A *ᵥ x) i ≤ v) ∨ ∀ i, v ≤ (A *ᵥ x) i) : x = w := by
  have total := hx.2
  rcases h with h | h <;>
    norm_num [Fin.forall_fin_succ, A, v, mulVec, dotProduct, Fin.sum_univ_succ] at h total <;>
    funext i <;> fin_cases i <;> norm_num [w] <;> linarith!

lemma l (σ τ : Equiv.Perm (Fin 7)) (h : ∀ i j, A (σ i) (τ j) = A i j) :
    τ = 1 := by
  have e : (fun j => w (τ j)) = w := by
    apply recover
    · exact ⟨fun j => (wpos _).le, (Equiv.sum_comp τ w).trans d.2⟩
    left
    intro i
    rw [← aw (σ i)]
    apply le_of_eq
    change (∑ j, A i j * w (τ j)) = ∑ j, A (σ i) j * w j
    simp_rw [← h i]
    exact Equiv.sum_comp τ (fun j => A (σ i) j * w j)
  ext j
  have hj := congrFun e j
  simp only [w] at hj
  exact_mod_cast (show ((τ j).val : ℝ) = (j.val : ℝ) by linarith)

lemma unique (x y : V) (h : IsNashEquilibrium A x y) : x = w ∧ y = w := by
  obtain ⟨hx, hy, hrow, hcol⟩ := h
  have hu : payoff A x y = v := le_antisymm
    (by simpa only [b x hx] using hcol w d)
    (by simpa only [c w y, b y hy] using hrow w d)
  constructor
  · apply recover x hx
    right
    intro i
    have hi := hcol (Pi.single i 1) (single_mem_stdSimplex ℝ i)
    rw [hu, c x, k] at hi
    exact hi
  · apply recover y hy
    left
    intro i
    have hi := hrow (Pi.single i 1) (single_mem_stdSimplex ℝ i)
    rw [hu, k] at hi
    exact hi

end Game199784

open Game199784 in
theorem OMA.solution : type_of% @OMA.S_mse_199784.main := by
  refine ⟨7, 7, A, by decide, by decide, ?_, ?_, w, w, ⟨d, d, ?_, ?_⟩, wpos, wpos, unique⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [A]
  · intro σ τ h
    exact ⟨l τ σ (fun i j => by rw [symm, h, symm]), l σ τ h⟩
  · intro x hx
    rw [b x hx, b w d]
  · intro y hy
    rw [b w d, c w y, b y hy]
