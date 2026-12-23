import OMAStatements.S_mo_178876
import Mathlib

namespace OMA.W3014b

open OMA.S_mo_178876 Finset

section norms

variable {d : ℕ} (hd : 0 < d)

lemma col_le (M : Matrix (Fin d) (Fin d) ℝ) (j : Fin d) : ∑ i, |M i j| ≤ matL1Norm hd M := by
  unfold matL1Norm
  exact Finset.le_sup' (fun j : Fin d => ∑ i : Fin d, |M i j|) (Finset.mem_univ j)

lemma norm_le_of (M : Matrix (Fin d) (Fin d) ℝ) (c : ℝ) (h : ∀ j, ∑ i, |M i j| ≤ c) :
    matL1Norm hd M ≤ c := by
  unfold matL1Norm
  exact Finset.sup'_le _ _ (fun j _ => h j)

lemma norm_nonneg' (M : Matrix (Fin d) (Fin d) ℝ) : 0 ≤ matL1Norm hd M :=
  le_trans (Finset.sum_nonneg (fun i _ => abs_nonneg (M i ⟨0, hd⟩))) (col_le hd M ⟨0, hd⟩)

lemma mulVec_le (M : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    ∑ k, |(Matrix.mulVec M v) k| ≤ matL1Norm hd M * ∑ k, |v k| := by
  calc ∑ k, |(Matrix.mulVec M v) k| ≤ ∑ k, ∑ j, |M k j| * |v j| := by
        apply Finset.sum_le_sum; intro k _
        simp only [Matrix.mulVec, dotProduct]
        calc |∑ j, M k j * v j| ≤ ∑ j, |M k j * v j| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j, |M k j| * |v j| := by simp [abs_mul]
    _ = ∑ j, (∑ k, |M k j|) * |v j| := by rw [Finset.sum_comm]; simp [Finset.sum_mul]
    _ ≤ ∑ j, matL1Norm hd M * |v j| :=
        Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (col_le hd M j) (abs_nonneg _))
    _ = _ := by rw [Finset.mul_sum]

lemma norm_mul_le (M M' : Matrix (Fin d) (Fin d) ℝ) :
    matL1Norm hd (M * M') ≤ matL1Norm hd M * matL1Norm hd M' := by
  apply norm_le_of
  intro j
  have := mulVec_le hd M (fun k => M' k j)
  have e : ∀ i, (M * M') i j = (Matrix.mulVec M (fun k => M' k j)) i := fun i => by
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  simp only [e]
  calc _ ≤ _ := this
    _ ≤ matL1Norm hd M * matL1Norm hd M' :=
      mul_le_mul_of_nonneg_left (col_le hd M' j) (norm_nonneg' hd M)

omit hd in
lemma abs_det_le (M : Matrix (Fin d) (Fin d) ℝ) : |M.det| ≤ ∏ j, ∑ i, |M i j| := by
  rw [Matrix.det_apply]
  calc |∑ σ : Equiv.Perm (Fin d), Equiv.Perm.sign σ • ∏ i, M (σ i) i|
      ≤ ∑ σ : Equiv.Perm (Fin d), |Equiv.Perm.sign σ • ∏ i, M (σ i) i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ σ : Equiv.Perm (Fin d), ∏ i, |M (σ i) i| := by
        apply Finset.sum_congr rfl; intro σ _
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
          simp [h, Finset.abs_prod]
    _ ≤ ∑ f : Fin d → Fin d, ∏ i, |M (f i) i| := by
        let e : Equiv.Perm (Fin d) ↪ (Fin d → Fin d) := ⟨fun σ => ⇑σ, DFunLike.coe_injective⟩
        calc ∑ σ : Equiv.Perm (Fin d), ∏ i, |M (σ i) i|
            = ∑ f ∈ Finset.univ.map e, ∏ i, |M (f i) i| :=
              (Finset.sum_map Finset.univ e (fun f => ∏ i, |M (f i) i|)).symm
          _ ≤ ∑ f : Fin d → Fin d, ∏ i, |M (f i) i| :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                (fun f _ _ => Finset.prod_nonneg (fun i _ => abs_nonneg _))
    _ = ∏ j, ∑ i, |M i j| := by
        rw [Finset.prod_univ_sum]
        simp

lemma one_le_norm (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.det = 1) : 1 ≤ matL1Norm hd M := by
  have h1 : 1 ≤ matL1Norm hd M ^ d := by
    calc (1:ℝ) = |M.det| := by rw [hM]; simp
      _ ≤ ∏ j, ∑ i, |M i j| := abs_det_le M
      _ ≤ ∏ _j : Fin d, matL1Norm hd M :=
          Finset.prod_le_prod (fun j _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))
            (fun j _ => col_le hd M j)
      _ = matL1Norm hd M ^ d := by simp
  exact (one_le_pow_iff_of_nonneg (norm_nonneg' hd M) (by omega)).1 h1

end norms

section prods

variable {ι : Type} {d : ℕ} (A : ι → Matrix (Fin d) (Fin d) ℝ)

lemma matProd_succ {n : ℕ} (ω : Fin (n+1) → ι) :
    matProd A ω = A (ω (Fin.last n)) * matProd A (fun j => ω j.castSucc) := rfl

lemma matProd_snoc {n : ℕ} (ω : Fin n → ι) (x : ι) :
    matProd A (Fin.snoc ω x : Fin (n+1) → ι) = A x * matProd A ω := by
  rw [matProd_succ]; simp

lemma det_matProd (hA : ∀ i, (A i).det = 1) : ∀ {n : ℕ} (ω : Fin n → ι), (matProd A ω).det = 1
  | 0, _ => by simp [matProd]
  | n+1, ω => by rw [matProd_succ, Matrix.det_mul, hA, det_matProd hA, one_mul]

lemma matProd_append (m : ℕ) : ∀ (n : ℕ) (ω : Fin (m+n) → ι),
    matProd A ω = matProd A (fun j : Fin n => ω (Fin.natAdd m j)) *
      matProd A (fun j : Fin m => ω (Fin.castAdd n j))
  | 0, ω => by simp only [matProd, one_mul]; rfl
  | n+1, ω => by
    have h1 : matProd A ω = A (ω (Fin.last (m+n))) *
        matProd A (fun j : Fin (m+n) => ω j.castSucc) := rfl
    have h2 : matProd A (fun j : Fin (n+1) => ω (Fin.natAdd m j)) =
        A (ω (Fin.natAdd m (Fin.last n))) *
          matProd A (fun j : Fin n => ω (Fin.natAdd m j.castSucc)) := rfl
    rw [h1, h2, matProd_append m n (fun j => ω j.castSucc), mul_assoc]
    rfl

end prods

section markov

variable {ι : Type} [Fintype ι] (P : ι → ι → ℝ) (π : ι → ℝ)

lemma sum_snoc {k : ℕ} (f : (Fin (k+1) → ι) → ℝ) :
    ∑ ω : Fin (k+1) → ι, f ω = ∑ ω' : Fin k → ι, ∑ x : ι, f (Fin.snoc ω' x) := by
  rw [← (Fin.snocEquiv (fun _ => ι)).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

omit [Fintype ι] in
lemma snoc1 (ω : Fin 0 → ι) (x : ι) (j : Fin 1) : (Fin.snoc ω x : Fin 1 → ι) j = x := by
  rw [Fin.fin_one_eq_zero j]
  exact Fin.snoc_last (α := fun _ => ι) x ω

omit [Fintype ι] in
lemma mp_snoc0 (ω : Fin 0 → ι) (x : ι) :
    markovProb P π (Fin.snoc ω x : Fin 1 → ι) = π x := by
  simp only [markovProb, snoc1]
  simp

omit [Fintype ι] in
lemma mp_snoc {k : ℕ} (ω : Fin (k+1) → ι) (x : ι) :
    markovProb P π (Fin.snoc ω x : Fin (k+2) → ι) = markovProb P π ω * P (ω (Fin.last k)) x := by
  simp only [markovProb]
  rw [Fin.prod_univ_castSucc]
  have h0 : (Fin.snoc ω x : Fin (k+2) → ι) 0 = ω 0 := by
    rw [← Fin.castSucc_zero]; exact Fin.snoc_castSucc (α := fun _ => ι) _ _ _
  have hl : (Fin.snoc ω x : Fin (k+2) → ι) (Fin.last k).castSucc = ω (Fin.last k) :=
    Fin.snoc_castSucc (α := fun _ => ι) _ _ _
  have hl2 : (Fin.snoc ω x : Fin (k+2) → ι) (Fin.last k).succ = x :=
    Fin.snoc_last (α := fun _ => ι) _ _
  have hj : ∀ j : Fin k, P ((Fin.snoc ω x : Fin (k+2) → ι) j.castSucc.castSucc)
      ((Fin.snoc ω x : Fin (k+2) → ι) j.castSucc.succ) = P (ω j.castSucc) (ω j.succ) := by
    intro j
    rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
  rw [h0, hl, hl2]
  simp only [hj]
  ring

variable (hS : IsStationaryMarkov P π)
include hS

lemma mp_nonneg : ∀ {n : ℕ} (ω : Fin n → ι), 0 ≤ markovProb P π ω
  | 0, _ => by simp [markovProb]
  | n+1, ω => by
    simp only [markovProb]
    exact mul_nonneg (hS.2.2.1 _) (Finset.prod_nonneg (fun j _ => hS.1 _ _))

lemma mp_sum_snoc {k : ℕ} (ω : Fin k → ι) :
    ∑ x, markovProb P π (Fin.snoc ω x : Fin (k+1) → ι) = markovProb P π ω := by
  cases k with
  | zero => simp only [mp_snoc0]; rw [hS.2.2.2.1]; simp [markovProb]
  | succ k => simp only [mp_snoc]; rw [← Finset.mul_sum, hS.2.1, mul_one]

lemma mp_total : ∀ n, ∑ ω : Fin n → ι, markovProb P π ω = 1
  | 0 => by simp [markovProb]
  | n+1 => by rw [sum_snoc]; simp only [mp_sum_snoc P π hS]; exact mp_total n

lemma marg_init {k : ℕ} (G : (Fin k → ι) → ℝ) :
    ∑ ω : Fin (k+1) → ι, markovProb P π ω * G (Fin.init ω) = ∑ ω, markovProb P π ω * G ω := by
  rw [sum_snoc]; apply Finset.sum_congr rfl; intro ω _
  simp only [Fin.init_snoc, ← Finset.sum_mul, mp_sum_snoc P π hS]

lemma marg_last : ∀ (k : ℕ) (h : ι → ℝ),
    ∑ ω : Fin (k+1) → ι, markovProb P π ω * h (ω (Fin.last k)) = ∑ i, π i * h i
  | 0, h => by
    rw [sum_snoc]
    simp only [mp_snoc0]
    simp [snoc1]
  | k+1, h => by
    rw [sum_snoc]
    simp only [mp_snoc, Fin.snoc_last]
    have : ∀ ω' : Fin (k+1) → ι, ∑ x, markovProb P π ω' * P (ω' (Fin.last k)) x * h x =
        markovProb P π ω' * (fun y => ∑ x, P y x * h x) (ω' (Fin.last k)) := by
      intro ω'; simp only [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
    simp only [this]
    have hm := marg_last k (fun y => ∑ x, P y x * h x)
    rw [hm]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro x _
    rw [← hS.2.2.2.2 x, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro i _; ring

lemma marg_pair (k : ℕ) (h : ι → ι → ℝ) :
    ∑ ω : Fin (k+2) → ι, markovProb P π ω * h (ω (Fin.last k).castSucc) (ω (Fin.last (k+1))) =
      ∑ i, ∑ j, π i * P i j * h i j := by
  rw [sum_snoc]
  simp only [mp_snoc, Fin.snoc_last, Fin.snoc_castSucc]
  have : ∀ ω' : Fin (k+1) → ι,
      ∑ x, markovProb P π ω' * P (ω' (Fin.last k)) x * h (ω' (Fin.last k)) x =
        markovProb P π ω' * (fun y => ∑ x, P y x * h y x) (ω' (Fin.last k)) := by
    intro ω'; simp only [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
  simp only [this]
  have hm := marg_last P π hS k (fun y => ∑ x, P y x * h y x)
  rw [hm]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring

lemma marg_head (m : ℕ) : ∀ (n : ℕ) (g : (Fin m → ι) → ℝ),
    ∑ ω : Fin (m+n) → ι, markovProb P π ω * g (fun j => ω (Fin.castAdd n j)) =
      ∑ ω : Fin m → ι, markovProb P π ω * g ω
  | 0, g => rfl
  | n+1, g => by
    have := marg_init P π hS (k := m+n) (fun ω' => g (fun j => ω' (Fin.castAdd n j)))
    rw [← marg_head m n g, ← this]
    rfl

omit hS in
lemma snoc_natAdd {m n : ℕ} (ω : Fin (m + n) → ι) (x : ι) :
    (fun j : Fin (n+1) => (Fin.snoc ω x : Fin (m+n+1) → ι) (Fin.natAdd m j)) =
      Fin.snoc (fun j : Fin n => ω (Fin.natAdd m j)) x := by
  funext j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · have : (Fin.natAdd m (Fin.last n) : Fin (m + (n+1))) = Fin.last (m+n) := rfl
    rw [this, Fin.snoc_last, Fin.snoc_last]
  · have : (Fin.natAdd m (Fin.castSucc j) : Fin (m + (n+1))) = Fin.castSucc (Fin.natAdd m j) :=
      Fin.natAdd_castSucc
    rw [this, Fin.snoc_castSucc, Fin.snoc_castSucc]

lemma marg_tail (m : ℕ) : ∀ (n : ℕ) (g : (Fin n → ι) → ℝ),
    ∑ ω : Fin (m+n) → ι, markovProb P π ω * g (fun j => ω (Fin.natAdd m j)) =
      ∑ ω : Fin n → ι, markovProb P π ω * g ω
  | 0, g => by
    have e : ∀ ω : Fin (m+0) → ι, (fun j : Fin 0 => ω (Fin.natAdd m j)) = Fin.elim0 :=
      fun ω => funext (fun j => j.elim0)
    simp only [e]
    rw [← Finset.sum_mul, mp_total P π hS, Fintype.sum_unique]
    simp only [markovProb, one_mul]
    congr 1
  | n+1, g => by
    cases n with
    | zero =>
      have e1 : ∀ ω : Fin (m+1) → ι,
          (fun j : Fin 1 => ω (Fin.natAdd m j)) = fun _ => ω (Fin.last m) := by
        intro ω; funext j; rw [Fin.fin_one_eq_zero j]; rfl
      simp only [e1]
      have hm := marg_last P π hS m (fun y => g (fun _ => y))
      rw [hm, sum_snoc (k := 0), Fintype.sum_unique (ι := Fin 0 → ι)]
      apply Finset.sum_congr rfl; intro x _
      rw [mp_snoc0]
      congr 2
    | succ n =>
      have hsplit := sum_snoc (k := m + (n+1))
        (fun ω => markovProb P π ω * g (fun j : Fin (n+2) => ω (Fin.natAdd m j)))
      refine hsplit.trans ?_
      have e2 : ∀ (ω'' : Fin (m + (n+1)) → ι) (x : ι),
          markovProb P π (Fin.snoc ω'' x : Fin (m+(n+1)+1) → ι) *
            g (fun j : Fin (n+2) => (Fin.snoc ω'' x : Fin (m + (n+1)+1) → ι) (Fin.natAdd m j)) =
          markovProb P π ω'' * (P ((fun j : Fin (n+1) => ω'' (Fin.natAdd m j)) (Fin.last n)) x *
            g (Fin.snoc (fun j : Fin (n+1) => ω'' (Fin.natAdd m j)) x)) := by
        intro ω'' x
        rw [mp_snoc (k := m + n), snoc_natAdd]
        rw [mul_assoc]
        rfl
      simp only [e2, ← Finset.mul_sum]
      have ih := marg_tail m (n+1)
        (fun τ => ∑ x, P (τ (Fin.last n)) x * g (Fin.snoc τ x))
      rw [ih, sum_snoc (k := n+1)]
      apply Finset.sum_congr rfl; intro τ _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro x _
      rw [mp_snoc]
      ring

end markov

section parts12

variable {ι : Type} [Fintype ι] {d : ℕ} (hd : 0 < d) (P : ι → ι → ℝ) (π : ι → ℝ)
  (A : ι → Matrix (Fin d) (Fin d) ℝ)

theorem lyap_sub (hS : IsStationaryMarkov P π) (hA : ∀ i, (A i).det = 1) :
    Subadditive (fun n => lyapExpected hd P π A n) := by
  intro m n
  simp only [lyapExpected]
  have hpos : ∀ {k : ℕ} (ω : Fin k → ι), 1 ≤ matL1Norm hd (matProd A ω) :=
    fun ω => one_le_norm hd _ (det_matProd A hA ω)
  calc ∑ ω : Fin (m+n) → ι, markovProb P π ω * Real.log (matL1Norm hd (matProd A ω))
      ≤ ∑ ω : Fin (m+n) → ι,
          (markovProb P π ω *
              Real.log (matL1Norm hd (matProd A (fun j : Fin m => ω (Fin.castAdd n j)))) +
            markovProb P π ω *
              Real.log (matL1Norm hd (matProd A (fun j : Fin n => ω (Fin.natAdd m j))))) := by
        apply Finset.sum_le_sum; intro ω _
        rw [← mul_add]
        apply mul_le_mul_of_nonneg_left _ (mp_nonneg P π hS ω)
        have h1 := hpos (fun j : Fin m => ω (Fin.castAdd n j))
        have h2 := hpos (fun j : Fin n => ω (Fin.natAdd m j))
        have h0 := hpos ω
        rw [← Real.log_mul (ne_of_gt (by linarith)) (ne_of_gt (by linarith))]
        rw [matProd_append A m n ω] at h0 ⊢
        apply Real.log_le_log (by linarith)
        calc _ ≤ _ := norm_mul_le hd _ _
          _ = _ := mul_comm _ _
    _ = _ := by
        rw [Finset.sum_add_distrib]
        congr 1
        · exact marg_head P π hS m n (fun τ => Real.log (matL1Norm hd (matProd A τ)))
        · exact marg_tail P π hS m n (fun τ => Real.log (matL1Norm hd (matProd A τ)))

theorem part1 (hS : IsStationaryMarkov P π) (hA : ∀ i, (A i).det = 1) :
    ∃ L : ℝ, 0 ≤ L ∧
        Filter.Tendsto (fun n : ℕ => lyapExpected hd P π A (n + 1) / ((n + 1 : ℕ) : ℝ))
          Filter.atTop (nhds L) ∧
        ∀ n : ℕ, L ≤ lyapExpected hd P π A (n + 1) / ((n + 1 : ℕ) : ℝ) := by
  have hsub := lyap_sub hd P π A hS hA
  have hnn : ∀ n, 0 ≤ lyapExpected hd P π A n := fun n =>
    Finset.sum_nonneg (fun ω _ => mul_nonneg (mp_nonneg P π hS ω)
      (Real.log_nonneg (one_le_norm hd _ (det_matProd A hA ω))))
  have hbdd : BddBelow (Set.range fun n => (fun n => lyapExpected hd P π A n) n / n) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact div_nonneg (hnn n) (Nat.cast_nonneg n)⟩
  have ht := hsub.tendsto_lim hbdd
  refine ⟨hsub.lim, ?_, ?_, ?_⟩
  · exact ge_of_tendsto' ht (fun n => div_nonneg (hnn n) (Nat.cast_nonneg n))
  · exact ht.comp (Filter.tendsto_add_atTop_nat 1)
  · intro n; exact hsub.lim_le_div hbdd (Nat.succ_ne_zero n)

lemma exp_sum (hS : IsStationaryMarkov P π) (f : ι → ℝ) :
    ∀ n, ∑ ω : Fin n → ι, markovProb P π ω * ∑ k, f (ω k) = n * ∑ i, π i * f i
  | 0 => by simp
  | n+1 => by
    have e : ∀ ω : Fin (n+1) → ι, markovProb P π ω * ∑ k, f (ω k) =
        markovProb P π ω * ∑ k : Fin n, f (Fin.init ω k) +
          markovProb P π ω * f (ω (Fin.last n)) := by
      intro ω; rw [Fin.sum_univ_castSucc, mul_add]; rfl
    simp only [e, Finset.sum_add_distrib]
    rw [marg_init P π hS (fun τ : Fin n → ι => ∑ k, f (τ k)), marg_last P π hS, exp_sum hS f n]
    push_cast; ring

omit [Fintype ι] in
lemma cone_bound (C : Set (Fin d → ℝ)) (c : ι → ℝ)
    (hinv : ∀ i v, v ∈ C → Matrix.mulVec (A i) v ∈ C) (hc : ∀ i, 0 < c i)
    (hexp : ∀ i v, v ∈ C → c i * (∑ k, |v k|) ≤ ∑ k, |(Matrix.mulVec (A i) v) k|)
    (v : Fin d → ℝ) (hv : v ∈ C) :
    ∀ {n : ℕ} (ω : Fin n → ι), Matrix.mulVec (matProd A ω) v ∈ C ∧
      (∏ k, c (ω k)) * (∑ k, |v k|) ≤ ∑ k, |(Matrix.mulVec (matProd A ω) v) k|
  | 0, ω => by simp [matProd, hv]
  | n+1, ω => by
    obtain ⟨h1, h2⟩ := cone_bound C c hinv hc hexp v hv (fun j => ω j.castSucc)
    rw [matProd_succ, ← Matrix.mulVec_mulVec]
    refine ⟨hinv _ _ h1, ?_⟩
    rw [Fin.prod_univ_castSucc]
    calc (∏ k : Fin n, c (ω k.castSucc)) * c (ω (Fin.last n)) * ∑ k, |v k|
        = c (ω (Fin.last n)) * ((∏ k : Fin n, c (ω k.castSucc)) * ∑ k, |v k|) := by ring
      _ ≤ c (ω (Fin.last n)) *
            ∑ k, |(Matrix.mulVec (matProd A fun j => ω j.castSucc) v) k| :=
          mul_le_mul_of_nonneg_left h2 (hc _).le
      _ ≤ _ := hexp _ _ h1

omit [Fintype ι] in
lemma vpos (v : Fin d → ℝ) (hv0 : v ≠ 0) : 0 < ∑ k, |v k| := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hv0
  exact lt_of_lt_of_le (abs_pos.2 (by simpa using hk))
    (Finset.single_le_sum (fun k _ => abs_nonneg (v k)) (Finset.mem_univ k))

theorem part2a (hS : IsStationaryMarkov P π) (C : Set (Fin d → ℝ)) (c : ι → ℝ)
    (hne : ∃ v ∈ C, v ≠ 0) (hinv : ∀ i v, v ∈ C → Matrix.mulVec (A i) v ∈ C)
    (hc : ∀ i, 0 < c i)
    (hexp : ∀ i v, v ∈ C → c i * (∑ k, |v k|) ≤ ∑ k, |(Matrix.mulVec (A i) v) k|) (n : ℕ) :
    (∑ i, π i * Real.log (c i)) ≤ lyapExpected hd P π A (n + 1) / ((n + 1 : ℕ) : ℝ) := by
  obtain ⟨v, hvC, hv0⟩ := hne
  have hvpos := vpos v hv0
  have hlow : ∀ (ω : Fin (n+1) → ι),
      ∑ k, Real.log (c (ω k)) ≤ Real.log (matL1Norm hd (matProd A ω)) := by
    intro ω
    obtain ⟨_, h2⟩ := cone_bound A C c hinv hc hexp v hvC ω
    have h3 := mulVec_le hd (matProd A ω) v
    have hprod : 0 < ∏ k, c (ω k) := Finset.prod_pos (fun k _ => hc _)
    have h4 : ∏ k, c (ω k) ≤ matL1Norm hd (matProd A ω) :=
      le_of_mul_le_mul_right (le_trans h2 h3) hvpos
    rw [← Real.log_prod (fun k _ => (hc _).ne')]
    exact Real.log_le_log hprod h4
  have hsum : ((n+1 : ℕ) : ℝ) * ∑ i, π i * Real.log (c i) ≤ lyapExpected hd P π A (n+1) := by
    rw [← exp_sum P π hS (fun i => Real.log (c i)) (n+1)]
    apply Finset.sum_le_sum; intro ω _
    exact mul_le_mul_of_nonneg_left (hlow ω) (mp_nonneg P π hS ω)
  rw [le_div_iff₀ (by positivity)]
  linarith

noncomputable def plog (c₂ : ι → ι → ℝ) : ∀ (m : ℕ), (Fin (2*m) → ι) → ℝ
  | 0, _ => 0
  | m+1, ω => plog c₂ m (fun j : Fin (2*m) => ω (Fin.castSucc (Fin.castSucc j))) +
      Real.log (c₂ (ω (Fin.castSucc (Fin.last (2*m)))) (ω (Fin.last (2*m+1))))

lemma plog_exp (hS : IsStationaryMarkov P π) (c₂ : ι → ι → ℝ) :
    ∀ m : ℕ, ∑ ω : Fin (2*m) → ι, markovProb P π ω * plog c₂ m ω =
      m * ∑ i, ∑ j, π i * P i j * Real.log (c₂ i j)
  | 0 => by simp [plog]
  | m+1 => by
    show ∑ ω : Fin (2*m+1+1) → ι, markovProb P π ω * plog c₂ (m+1) ω = _
    have e : ∀ ω : Fin (2*m+1+1) → ι, markovProb P π ω * plog c₂ (m+1) ω =
        markovProb P π ω * plog c₂ m (Fin.init (Fin.init ω)) +
          markovProb P π ω * Real.log (c₂ (ω (Fin.castSucc (Fin.last (2*m))))
            (ω (Fin.last (2*m+1)))) := by
      intro ω; rw [← mul_add]; rfl
    simp only [e, Finset.sum_add_distrib]
    rw [marg_init P π hS (k := 2*m+1) (fun τ => plog c₂ m (Fin.init τ)),
      marg_init P π hS (k := 2*m) (fun τ => plog c₂ m τ), plog_exp hS c₂ m,
      marg_pair P π hS (2*m) (fun i j => Real.log (c₂ i j))]
    push_cast; ring

omit [Fintype ι] in
lemma cone_bound2 (C : Set (Fin d → ℝ)) (c₂ : ι → ι → ℝ)
    (hinv : ∀ i j v, v ∈ C → Matrix.mulVec (A j * A i) v ∈ C) (hc : ∀ i j, 0 < c₂ i j)
    (hexp : ∀ i j v, v ∈ C → c₂ i j * (∑ k, |v k|) ≤ ∑ k, |(Matrix.mulVec (A j * A i) v) k|)
    (v : Fin d → ℝ) (hv : v ∈ C) :
    ∀ (m : ℕ) (ω : Fin (2*m) → ι), Matrix.mulVec (matProd A ω) v ∈ C ∧
      Real.exp (plog c₂ m ω) * (∑ k, |v k|) ≤ ∑ k, |(Matrix.mulVec (matProd A ω) v) k|
  | 0, ω => by simp [matProd, plog, hv]
  | m+1, ω => by
    obtain ⟨h1, h2⟩ := cone_bound2 C c₂ hinv hc hexp v hv m
      (fun j : Fin (2*m) => ω (Fin.castSucc (Fin.castSucc j)))
    have hM : matProd A ω = (A (ω (Fin.last (2*m+1))) * A (ω (Fin.castSucc (Fin.last (2*m))))) *
        matProd A (fun j : Fin (2*m) => ω (Fin.castSucc (Fin.castSucc j))) := by
      show A _ * (A _ * _) = _
      rw [mul_assoc]
      rfl
    have hp : plog c₂ (m+1) ω = plog c₂ m (fun j : Fin (2*m) => ω (Fin.castSucc (Fin.castSucc j)))
        + Real.log (c₂ (ω (Fin.castSucc (Fin.last (2*m)))) (ω (Fin.last (2*m+1)))) := rfl
    rw [hM, ← Matrix.mulVec_mulVec, hp, Real.exp_add, Real.exp_log (hc _ _)]
    refine ⟨hinv _ _ _ h1, ?_⟩
    calc _ = c₂ (ω (Fin.castSucc (Fin.last (2*m)))) (ω (Fin.last (2*m+1))) *
          (Real.exp (plog c₂ m (fun j : Fin (2*m) => ω (Fin.castSucc (Fin.castSucc j)))) *
            ∑ k, |v k|) := by ring
      _ ≤ c₂ (ω (Fin.castSucc (Fin.last (2*m)))) (ω (Fin.last (2*m+1))) *
          ∑ k, |(Matrix.mulVec
            (matProd A (fun j : Fin (2*m) => ω (Fin.castSucc (Fin.castSucc j)))) v) k| :=
          mul_le_mul_of_nonneg_left h2 (hc _ _).le
      _ ≤ _ := hexp _ _ _ h1

theorem part2b (hS : IsStationaryMarkov P π) (C : Set (Fin d → ℝ)) (c₂ : ι → ι → ℝ)
    (hne : ∃ v ∈ C, v ≠ 0) (hinv : ∀ i j v, v ∈ C → Matrix.mulVec (A j * A i) v ∈ C)
    (hc : ∀ i j, 0 < c₂ i j)
    (hexp : ∀ i j v, v ∈ C → c₂ i j * (∑ k, |v k|) ≤ ∑ k, |(Matrix.mulVec (A j * A i) v) k|)
    (m : ℕ) :
    (1 / 2 : ℝ) * (∑ i, ∑ j, π i * P i j * Real.log (c₂ i j)) ≤
      lyapExpected hd P π A (2 * (m + 1)) / ((2 * (m + 1) : ℕ) : ℝ) := by
  obtain ⟨v, hvC, hv0⟩ := hne
  have hvpos := vpos v hv0
  have hlow : ∀ (ω : Fin (2*(m+1)) → ι),
      plog c₂ (m+1) ω ≤ Real.log (matL1Norm hd (matProd A ω)) := by
    intro ω
    obtain ⟨_, h2⟩ := cone_bound2 A C c₂ hinv hc hexp v hvC (m+1) ω
    have h3 := mulVec_le hd (matProd A ω) v
    have h4 : Real.exp (plog c₂ (m+1) ω) ≤ matL1Norm hd (matProd A ω) :=
      le_of_mul_le_mul_right (le_trans h2 h3) hvpos
    rw [← Real.log_exp (plog c₂ (m+1) ω)]
    exact Real.log_le_log (Real.exp_pos _) h4
  have hsum : ((m+1 : ℕ) : ℝ) * ∑ i, ∑ j, π i * P i j * Real.log (c₂ i j) ≤
      lyapExpected hd P π A (2*(m+1)) := by
    rw [← plog_exp P π hS c₂ (m+1)]
    apply Finset.sum_le_sum; intro ω _
    exact mul_le_mul_of_nonneg_left (hlow ω) (mp_nonneg P π hS ω)
  rw [le_div_iff₀ (by positivity)]
  push_cast at hsum ⊢
  linarith

end parts12

section concrete

lemma sanov_det : ∀ i, (sanovMatrices i).det = 1 := by
  intro i; fin_cases i <;> simp [sanovMatrices, Matrix.det_fin_two]

lemma unif2 : IsStationaryMarkov (fun (_ _ : Fin 2) => (1 / 2 : ℝ)) (fun (_ : Fin 2) => (1 / 2 : ℝ)) := by
  refine ⟨fun _ _ => by norm_num, fun _ => ?_, fun _ => by norm_num, ?_, fun _ => ?_⟩ <;>
    simp

lemma nonneg_bound {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (hM : ∀ i j, 0 ≤ M i j) (c : ℝ)
    (hc : ∀ j, c ≤ ∑ i, M i j) (v : Fin d → ℝ) (hv : ∀ k, 0 ≤ v k) :
    (∀ k, 0 ≤ (Matrix.mulVec M v) k) ∧ c * (∑ k, |v k|) ≤ ∑ k, |(Matrix.mulVec M v) k| := by
  have hpos : ∀ k, 0 ≤ (Matrix.mulVec M v) k := by
    intro k
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_nonneg (fun j _ => mul_nonneg (hM k j) (hv j))
  refine ⟨hpos, ?_⟩
  simp only [abs_of_nonneg (hpos _), abs_of_nonneg (hv _)]
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum; intro j _
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (hc j) (hv j)

lemma sanov_ent (i j a b : Fin 2) : 0 ≤ (sanovMatrices j * sanovMatrices i) a b := by
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
    simp [sanovMatrices, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

lemma sanov_col (i j b : Fin 2) :
    (if i = j then (1:ℝ) else 3) ≤ ∑ a, (sanovMatrices j * sanovMatrices i) a b := by
  fin_cases i <;> fin_cases j <;> fin_cases b <;>
    simp [sanovMatrices, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

theorem part2c : ∃ L : ℝ, (1 / 4 : ℝ) * Real.log 3 ≤ L ∧ 0 < L ∧
      (∀ i, (sanovMatrices i).det = 1) ∧
      IsStationaryMarkov (fun (_ _ : Fin 2) => (1 / 2 : ℝ)) (fun (_ : Fin 2) => (1 / 2 : ℝ)) ∧
      Filter.Tendsto
        (fun n : ℕ => lyapExpected (by decide : 0 < 2)
          (fun (_ _ : Fin 2) => (1 / 2 : ℝ)) (fun (_ : Fin 2) => (1 / 2 : ℝ))
          sanovMatrices (n + 1) / ((n + 1 : ℕ) : ℝ))
        Filter.atTop (nhds L) := by
  have hd : 0 < 2 := by decide
  obtain ⟨L, _, hLt, _⟩ := part1 hd _ _ sanovMatrices unif2 sanov_det
  have hlow : ∀ m : ℕ, (1/4 : ℝ) * Real.log 3 ≤
      lyapExpected hd (fun (_ _ : Fin 2) => (1 / 2 : ℝ)) (fun (_ : Fin 2) => (1 / 2 : ℝ))
        sanovMatrices (2*(m+1)) / ((2*(m+1) : ℕ) : ℝ) := by
    intro m
    have h := part2b hd _ _ sanovMatrices unif2 {v | ∀ k, 0 ≤ v k}
      (fun i j => if i = j then (1:ℝ) else 3)
      ⟨fun _ => 1, fun _ => zero_le_one, fun h => by simpa using congrFun h 0⟩
      (fun i j v hv => (nonneg_bound _ (sanov_ent i j) _ (sanov_col i j) v hv).1)
      (fun i j => by split_ifs <;> norm_num)
      (fun i j v hv => (nonneg_bound _ (sanov_ent i j) _ (sanov_col i j) v hv).2) m
    have hK : (1 / 2 : ℝ) * (∑ i : Fin 2, ∑ j : Fin 2, (1/2 : ℝ) * (1/2) *
        Real.log (if i = j then (1:ℝ) else 3)) = 1/4 * Real.log 3 := by
      simp [Fin.sum_univ_two]; ring
    rw [hK] at h
    exact h
  refine ⟨L, ?_, ?_, sanov_det, unif2, hLt⟩
  · have hsub : Filter.Tendsto (fun m : ℕ => 2*m+1) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.2 (fun b => ⟨b, fun a ha => by omega⟩)
    have ht2 := hLt.comp hsub
    refine ge_of_tendsto' ht2 (fun m => ?_)
    have e : 2*m+1+1 = 2*(m+1) := by ring
    simp only [Function.comp, e]
    exact hlow m
  · have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have := ge_of_tendsto' ((hLt.comp (Filter.tendsto_atTop_atTop.2
      (fun b => ⟨b, fun a (ha : b ≤ a) => by omega⟩ : ∀ b : ℕ, ∃ a, ∀ c, a ≤ c → b ≤ 2*c+1))))
      (fun m => by
        have e : 2*m+1+1 = 2*(m+1) := by ring
        simp only [Function.comp, e]
        exact hlow m)
    linarith


lemma rot_det : ∀ i, (rotMatrices i).det = 1 := by
  intro i; fin_cases i <;> simp [rotMatrices, Matrix.det_fin_two]

lemma unif4 : IsStationaryMarkov (fun (_ _ : Fin 4) => (1 / 4 : ℝ)) (fun (_ : Fin 4) => (1 / 4 : ℝ)) := by
  refine ⟨fun _ _ => by norm_num, fun _ => ?_, fun _ => by norm_num, ?_, fun _ => ?_⟩ <;>
    simp

lemma unif3 : IsStationaryMarkov (fun (_ _ : Fin 3) => (1 / 3 : ℝ)) (fun (_ : Fin 3) => (1 / 3 : ℝ)) := by
  refine ⟨fun _ _ => by norm_num, fun _ => ?_, fun _ => by norm_num, ?_, fun _ => ?_⟩ <;>
    simp

lemma rot_norm_le (k : Fin 4) : matL1Norm (by decide : 0 < 2) (rotMatrices k) ≤ 1 := by
  apply norm_le_of
  intro j
  fin_cases k <;> fin_cases j <;> simp [rotMatrices, Fin.sum_univ_two]

lemma lyap_zero_of {ι : Type} [Fintype ι] {d : ℕ} (hd : 0 < d) (P : ι → ι → ℝ) (π : ι → ℝ)
    (A : ι → Matrix (Fin d) (Fin d) ℝ) (hA : ∀ i, (A i).det = 1)
    (h1 : ∀ {n : ℕ} (ω : Fin n → ι), matL1Norm hd (matProd A ω) ≤ 1) (n : ℕ) :
    lyapExpected hd P π A n = 0 := by
  simp only [lyapExpected]
  apply Finset.sum_eq_zero; intro ω _
  have := le_antisymm (h1 ω) (one_le_norm hd _ (det_matProd A hA ω))
  rw [this, Real.log_one, mul_zero]

theorem part3a : (∀ i, (rotMatrices i).det = 1) ∧
      IsStationaryMarkov (fun (_ _ : Fin 4) => (1 / 4 : ℝ)) (fun (_ : Fin 4) => (1 / 4 : ℝ)) ∧
      Filter.Tendsto
        (fun n : ℕ => lyapExpected (by decide : 0 < 2)
          (fun (_ _ : Fin 4) => (1 / 4 : ℝ)) (fun (_ : Fin 4) => (1 / 4 : ℝ))
          rotMatrices (n + 1) / ((n + 1 : ℕ) : ℝ))
        Filter.atTop (nhds 0) := by
  refine ⟨rot_det, unif4, ?_⟩
  have hd : 0 < 2 := by decide
  have h1 : ∀ {n : ℕ} (ω : Fin n → Fin 4), matL1Norm hd (matProd rotMatrices ω) ≤ 1 := by
    intro n
    induction n with
    | zero => intro ω; exact rot_norm_le 0
    | succ n ih =>
      intro ω
      rw [matProd_succ]
      calc _ ≤ matL1Norm hd (rotMatrices (ω (Fin.last n))) *
            matL1Norm hd (matProd rotMatrices (fun j => ω j.castSucc)) := norm_mul_le hd _ _
        _ ≤ 1 * 1 := mul_le_mul (rot_norm_le _) (ih _) (norm_nonneg' hd _) zero_le_one
        _ = 1 := one_mul 1
  have h0 : (fun n : ℕ => lyapExpected hd (fun (_ _ : Fin 4) => (1 / 4 : ℝ))
      (fun (_ : Fin 4) => (1 / 4 : ℝ)) rotMatrices (n + 1) / ((n + 1 : ℕ) : ℝ)) = fun _ => 0 := by
    funext n
    rw [lyap_zero_of hd _ _ rotMatrices rot_det h1, zero_div]
  rw [h0]
  exact tendsto_const_nhds


noncomputable def DE (e : ℤ) : Matrix (Fin 2) (Fin 2) ℝ := !![(2:ℝ)^e, 0; 0, (2:ℝ)^(-e)]

def estep : Fin 3 → ℤ → ℤ
  | 0, e => e + 1
  | 1, e => e - 1
  | 2, e => -e

def Eexp : ∀ {n : ℕ}, (Fin n → Fin 3) → ℤ
  | 0, _ => 0
  | n+1, ω => estep (ω (Fin.last n)) (Eexp (fun j => ω j.castSucc))

lemma Eexp_snoc {n : ℕ} (ω : Fin n → Fin 3) (x : Fin 3) :
    Eexp (Fin.snoc ω x : Fin (n+1) → Fin 3) = estep x (Eexp ω) := by
  show estep _ (Eexp _) = _
  simp

lemma DE_zero : DE 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [DE]

lemma DE_step0 (e : ℤ) : diagRotMatrices 0 * DE e = DE (e+1) := by
  have h1 : (2:ℝ)^(e+1) = 2 * 2^e := by rw [zpow_add_one₀ two_ne_zero]; ring
  have h2 : (2:ℝ)^(-1 + -e) = 2⁻¹ * (2^e)⁻¹ := by
    rw [zpow_add₀ two_ne_zero, zpow_neg, zpow_neg, zpow_one]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [DE, diagRotMatrices, Matrix.mul_apply, Fin.sum_univ_two, h1, h2]

lemma DE_step1 (e : ℤ) : diagRotMatrices 1 * DE e = DE (e-1) := by
  have h1 : (2:ℝ)^(e-1) = 2⁻¹ * 2^e := by rw [zpow_sub_one₀ two_ne_zero]; ring
  have h2 : (2:ℝ)^(1 - e) = 2 * (2^e)⁻¹ := by
    rw [zpow_sub₀ two_ne_zero, zpow_one, div_eq_mul_inv]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [DE, diagRotMatrices, Matrix.mul_apply, Fin.sum_univ_two, h1, h2]

lemma DE_step2 (e : ℤ) : diagRotMatrices 2 * DE e = DE (-e) * rotMatrices 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [DE, diagRotMatrices, rotMatrices, Matrix.mul_apply, Fin.sum_univ_two]

lemma rot1_mul (s : Fin 4) : ∃ s', rotMatrices 1 * rotMatrices s = rotMatrices s' := by
  fin_cases s
  · exact ⟨1, by ext i j; fin_cases i <;> fin_cases j <;>
      simp [rotMatrices, Matrix.mul_apply, Fin.sum_univ_two]⟩
  · exact ⟨2, by ext i j; fin_cases i <;> fin_cases j <;>
      simp [rotMatrices, Matrix.mul_apply, Fin.sum_univ_two]⟩
  · exact ⟨3, by ext i j; fin_cases i <;> fin_cases j <;>
      simp [rotMatrices, Matrix.mul_apply, Fin.sum_univ_two]⟩
  · exact ⟨0, by ext i j; fin_cases i <;> fin_cases j <;>
      simp [rotMatrices, Matrix.mul_apply, Fin.sum_univ_two]⟩

lemma rot0 : rotMatrices 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rotMatrices]

lemma diag_rep : ∀ {n : ℕ} (ω : Fin n → Fin 3),
    ∃ s, matProd diagRotMatrices ω = DE (Eexp ω) * rotMatrices s
  | 0, ω => ⟨0, by rw [rot0, mul_one]; exact DE_zero.symm⟩
  | n+1, ω => by
    obtain ⟨s, hs⟩ := diag_rep (fun j => ω j.castSucc)
    rw [matProd_succ, hs]
    show ∃ s', _ = DE (estep (ω (Fin.last n)) (Eexp _)) * _
    rcases (show ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 by decide) (ω (Fin.last n)) with h | h | h <;>
      rw [h]
    · exact ⟨s, by rw [← mul_assoc, DE_step0]; rfl⟩
    · exact ⟨s, by rw [← mul_assoc, DE_step1]; rfl⟩
    · obtain ⟨s', hs'⟩ := rot1_mul s
      exact ⟨s', by rw [← mul_assoc, DE_step2, mul_assoc, hs']; rfl⟩

lemma DE_norm (e : ℤ) : matL1Norm (by decide : 0 < 2) (DE e) ≤ (2:ℝ)^|e| := by
  apply norm_le_of
  intro j
  fin_cases j
  · have h : ∑ i, |DE e i 0| = (2:ℝ)^e := by simp [DE, Fin.sum_univ_two]
    exact le_trans (le_of_eq h) (zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 2) (le_abs_self e))
  · have h : ∑ i, |DE e i 1| = (2:ℝ)^(-e) := by simp [DE, Fin.sum_univ_two]
    exact le_trans (le_of_eq h) (zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 2) (neg_le_abs e))

lemma diag_det : ∀ i, (diagRotMatrices i).det = 1 := by
  intro i; fin_cases i <;> simp [diagRotMatrices, Matrix.det_fin_two]

lemma diag_log {n : ℕ} (ω : Fin n → Fin 3) :
    Real.log (matL1Norm (by decide : 0 < 2) (matProd diagRotMatrices ω)) ≤
      |(Eexp ω : ℝ)| * Real.log 2 := by
  have hd : 0 < 2 := by decide
  obtain ⟨s, hs⟩ := diag_rep ω
  have h1 := one_le_norm hd _ (det_matProd diagRotMatrices diag_det ω)
  have h2 : matL1Norm hd (matProd diagRotMatrices ω) ≤ (2:ℝ)^|Eexp ω| := by
    rw [hs]
    calc _ ≤ matL1Norm hd (DE (Eexp ω)) * matL1Norm hd (rotMatrices s) := norm_mul_le hd _ _
      _ ≤ (2:ℝ)^|Eexp ω| * 1 :=
          mul_le_mul (DE_norm _) (rot_norm_le s) (norm_nonneg' hd _) (by positivity)
      _ = _ := mul_one _
  calc _ ≤ Real.log ((2:ℝ)^|Eexp ω|) := Real.log_le_log (by linarith) h2
    _ = _ := by rw [Real.log_zpow, Int.cast_abs]

lemma mu3_snoc : ∀ {n : ℕ} (ω : Fin n → Fin 3) (x : Fin 3),
    markovProb (fun (_ _ : Fin 3) => (1 / 3 : ℝ)) (fun (_ : Fin 3) => (1 / 3 : ℝ))
      (Fin.snoc ω x : Fin (n+1) → Fin 3) =
    markovProb (fun (_ _ : Fin 3) => (1 / 3 : ℝ)) (fun (_ : Fin 3) => (1 / 3 : ℝ)) ω * (1/3)
  | 0, ω, x => by rw [mp_snoc0]; simp [markovProb]
  | n+1, ω, x => by rw [mp_snoc]

lemma Qmom : ∀ n : ℕ, ∑ ω : Fin n → Fin 3,
    markovProb (fun (_ _ : Fin 3) => (1 / 3 : ℝ)) (fun (_ : Fin 3) => (1 / 3 : ℝ)) ω *
      (Eexp ω : ℝ)^2 = (2/3) * n
  | 0 => by simp [markovProb, Eexp]
  | n+1 => by
    have key : ∀ ω : Fin n → Fin 3, ∑ x : Fin 3,
        markovProb (fun (_ _ : Fin 3) => (1 / 3 : ℝ)) (fun (_ : Fin 3) => (1 / 3 : ℝ))
          (Fin.snoc ω x : Fin (n+1) → Fin 3) * (Eexp (Fin.snoc ω x : Fin (n+1) → Fin 3) : ℝ)^2 =
        markovProb (fun (_ _ : Fin 3) => (1 / 3 : ℝ)) (fun (_ : Fin 3) => (1 / 3 : ℝ)) ω *
          (Eexp ω : ℝ)^2 +
        (2/3) * markovProb (fun (_ _ : Fin 3) => (1 / 3 : ℝ)) (fun (_ : Fin 3) => (1 / 3 : ℝ)) ω := by
      intro ω
      simp only [mu3_snoc, Eexp_snoc, Fin.sum_univ_three]
      simp [estep]
      ring
    rw [sum_snoc]
    simp only [key, Finset.sum_add_distrib, ← Finset.mul_sum, Qmom n, mp_total _ _ unif3 n]
    push_cast; ring

lemma M1 (n : ℕ) : (∑ ω : Fin n → Fin 3,
    markovProb (fun (_ _ : Fin 3) => (1 / 3 : ℝ)) (fun (_ : Fin 3) => (1 / 3 : ℝ)) ω *
      |(Eexp ω : ℝ)|)^2 ≤ (2/3) * n := by
  set μ := fun ω : Fin n → Fin 3 =>
    markovProb (fun (_ _ : Fin 3) => (1 / 3 : ℝ)) (fun (_ : Fin 3) => (1 / 3 : ℝ)) ω with hμ
  set m := ∑ ω : Fin n → Fin 3, μ ω * |(Eexp ω : ℝ)| with hm
  have h0 : 0 ≤ ∑ ω : Fin n → Fin 3, μ ω * (|(Eexp ω : ℝ)| - m)^2 :=
    Finset.sum_nonneg (fun ω _ => mul_nonneg (mp_nonneg _ _ unif3 ω) (sq_nonneg _))
  have hpt : ∀ ω : Fin n → Fin 3, μ ω * (|(Eexp ω : ℝ)| - m)^2 =
      μ ω * (Eexp ω : ℝ)^2 - 2 * m * (μ ω * |(Eexp ω : ℝ)|) + m^2 * μ ω := by
    intro ω
    have hx := sq_abs (Eexp ω : ℝ)
    linear_combination μ ω * hx
  simp only [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at h0
  have hQ := Qmom n
  have hT := mp_total _ _ unif3 n
  simp only [hμ] at h0 hm
  rw [hQ, hT, ← hm] at h0
  nlinarith

theorem part3b : (∀ i, (diagRotMatrices i).det = 1) ∧
      IsStationaryMarkov (fun (_ _ : Fin 3) => (1 / 3 : ℝ)) (fun (_ : Fin 3) => (1 / 3 : ℝ)) ∧
      (∀ B : ℝ, ∃ (n : ℕ) (ω : Fin n → Fin 3),
        B < matL1Norm (by decide : 0 < 2) (matProd diagRotMatrices ω)) ∧
      (¬ ∃ v : Fin 2 → ℝ, v ≠ 0 ∧ ∀ i : Fin 3, ∃ c : ℝ,
        Matrix.mulVec (diagRotMatrices i) v = c • v) ∧
      Filter.Tendsto
        (fun n : ℕ => lyapExpected (by decide : 0 < 2)
          (fun (_ _ : Fin 3) => (1 / 3 : ℝ)) (fun (_ : Fin 3) => (1 / 3 : ℝ))
          diagRotMatrices (n + 1) / ((n + 1 : ℕ) : ℝ))
        Filter.atTop (nhds 0) := by
  have hd : 0 < 2 := by decide
  refine ⟨diag_det, unif3, ?_, ?_, ?_⟩
  · intro B
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt B (by norm_num : (1:ℝ) < 2)
    refine ⟨n, fun _ => 0, ?_⟩
    have hc : ∀ k : ℕ, matProd diagRotMatrices (fun _ : Fin k => (0 : Fin 3)) = DE k := by
      intro k
      induction k with
      | zero => exact DE_zero.symm
      | succ k ih =>
        rw [matProd_succ]
        rw [show (fun j : Fin k => (fun _ : Fin (k+1) => (0 : Fin 3)) j.castSucc) =
          fun _ : Fin k => (0 : Fin 3) from rfl, ih, DE_step0]
        push_cast; rfl
    rw [hc n]
    have h1 := col_le hd (DE n) 0
    have h2 : ∑ i, |DE (n:ℤ) i 0| = (2:ℝ)^n := by simp [DE, Fin.sum_univ_two]
    rw [h2] at h1
    linarith
  · rintro ⟨v, hv0, hv⟩
    obtain ⟨c, hc⟩ := hv 2
    have e0 := congrFun hc 0
    have e1 := congrFun hc 1
    simp [diagRotMatrices, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at e0 e1
    have h0 : v 0 * (1 + c^2) = 0 := by linear_combination e1 - c * e0
    have hc2 : (1 + c^2) ≠ 0 := by positivity
    have hv00 : v 0 = 0 := by
      rcases mul_eq_zero.1 h0 with h | h
      · exact h
      · exact absurd h hc2
    have hv11 : v 1 = 0 := by rw [hv00] at e0; linarith
    exact hv0 (funext fun k => by fin_cases k <;> simp [hv00, hv11])
  · have hnn : ∀ n, 0 ≤ lyapExpected hd (fun (_ _ : Fin 3) => (1 / 3 : ℝ))
        (fun (_ : Fin 3) => (1 / 3 : ℝ)) diagRotMatrices n := fun n =>
      Finset.sum_nonneg (fun ω _ => mul_nonneg (mp_nonneg _ _ unif3 ω)
        (Real.log_nonneg (one_le_norm hd _ (det_matProd diagRotMatrices diag_det ω))))
    have hup : ∀ n : ℕ, lyapExpected hd (fun (_ _ : Fin 3) => (1 / 3 : ℝ))
        (fun (_ : Fin 3) => (1 / 3 : ℝ)) diagRotMatrices (n+1) / ((n + 1 : ℕ) : ℝ) ≤
        Real.log 2 * Real.sqrt ((2/3) / ((n + 1 : ℕ) : ℝ)) := by
      intro n
      set N : ℝ := ((n + 1 : ℕ) : ℝ) with hN
      have hNpos : 0 < N := by positivity
      set m := ∑ ω : Fin (n+1) → Fin 3,
        markovProb (fun (_ _ : Fin 3) => (1 / 3 : ℝ)) (fun (_ : Fin 3) => (1 / 3 : ℝ)) ω *
          |(Eexp ω : ℝ)| with hm
      have hL : lyapExpected hd (fun (_ _ : Fin 3) => (1 / 3 : ℝ))
          (fun (_ : Fin 3) => (1 / 3 : ℝ)) diagRotMatrices (n+1) ≤ Real.log 2 * m := by
        simp only [lyapExpected, hm, Finset.mul_sum]
        apply Finset.sum_le_sum; intro ω _
        have := mul_le_mul_of_nonneg_left (diag_log ω) (mp_nonneg _ _ unif3 ω)
        linarith
      have hm2 : m^2 ≤ (2/3) * N := by
        have := M1 (n+1); rw [hN]; exact this
      have hm0 : 0 ≤ m := Finset.sum_nonneg (fun ω _ =>
        mul_nonneg (mp_nonneg _ _ unif3 ω) (abs_nonneg _))
      have hsq : m / N ≤ Real.sqrt ((2/3) / N) := by
        apply le_trans (le_abs_self _)
        apply Real.abs_le_sqrt
        rw [div_pow, div_le_div_iff₀ (by positivity) hNpos]
        nlinarith
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      calc _ ≤ Real.log 2 * m / N := div_le_div_of_nonneg_right hL hNpos.le
        _ = Real.log 2 * (m / N) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hsq hlog2.le
    have hg : Filter.Tendsto (fun n : ℕ => Real.log 2 * Real.sqrt ((2/3) / ((n + 1 : ℕ) : ℝ)))
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun n : ℕ => (2/3 : ℝ) / ((n + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) :=
        (tendsto_const_div_atTop_nhds_zero_nat (2/3 : ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
      have h2 := (Real.continuous_sqrt.tendsto 0).comp h1
      rw [Real.sqrt_zero] at h2
      have h3 := h2.const_mul (Real.log 2)
      rw [mul_zero] at h3
      exact h3
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg
      (fun n => div_nonneg (hnn _) (Nat.cast_nonneg _)) hup

end concrete

end OMA.W3014b

theorem OMA.solution : type_of% @OMA.S_mo_178876.main := by
  refine ⟨?_, ?_, ?_, OMA.W3014b.part2c, OMA.W3014b.part3a, OMA.W3014b.part3b⟩
  · intro ι _ d hd P π A hS hA
    exact OMA.W3014b.part1 hd P π A hS hA
  · intro ι _ d hd P π A C c hS _ hne hinv hc hexp n
    exact OMA.W3014b.part2a hd P π A hS C c hne hinv hc hexp n
  · intro ι _ d hd P π A C c₂ hS _ hne hinv hc hexp m
    exact OMA.W3014b.part2b hd P π A hS C c₂ hne hinv hc hexp m
