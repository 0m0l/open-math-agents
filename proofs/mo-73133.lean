import OMAStatements.S_mo_73133

open OMA.S_mo_73133

namespace OMA.P_mo_73133

lemma swap3 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → γ → ℝ) :
    (∑ a, ∑ b, ∑ c, f a b c) = ∑ c, ∑ a, ∑ b, f a b c := by
  calc
    _ = ∑ a, ∑ c, ∑ b, f a b c := by
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

lemma square_sum {α : Type*} [Fintype α] (f : α → ℝ) :
    (∑ x, ∑ y, f x * f y) = (∑ x, f x)^2 := by
  rw [pow_two, Fintype.sum_mul_sum]

lemma prod_sum {α β : Type*} [Fintype α] [Fintype β] (f : α → ℝ) (g : β → ℝ) :
    (∑ p : α × β, f p.1 * g p.2) = (∑ a, f a) * (∑ b, g b) := by
  rw [Fintype.sum_prod_type, Fintype.sum_mul_sum]

lemma rank_trace {n : ℕ} (u : Fin n → ℝ)
    (h : frobInner (rankOne u) (rankOne u) = 1) :
    Matrix.trace (rankOne u) = 1 := by
  have h' : (∑ a, u a * u a)^2 = 1 := by
    rw [← square_sum]
    convert h using 1
    unfold frobInner rankOne
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    simp only [Matrix.of_apply]
    ring
  have hn : 0 ≤ ∑ a, u a * u a := Finset.sum_nonneg fun a _ => mul_self_nonneg _
  change (∑ a, u a * u a) = 1
  nlinarith

lemma kron_trace {n : ℕ} (E F : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.trace (kron E F) = Matrix.trace E * Matrix.trace F := by
  exact prod_sum (fun a => E a a) (fun b => F b b)

lemma kron_inner {n : ℕ} (E F G H : Matrix (Fin n) (Fin n) ℝ) :
    frobInner (kron E F) (kron G H) = frobInner E G * frobInner F H := by
  unfold frobInner
  calc
    _ = ∑ x : Fin n × Fin n, ∑ y : Fin n × Fin n,
        (E x.1 y.1 * G x.1 y.1) * (F x.2 y.2 * H x.2 y.2) := by
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      simp only [kron, Matrix.of_apply]
      ring
    _ = ∑ x : Fin n × Fin n, (∑ a, E x.1 a * G x.1 a) * (∑ b, F x.2 b * H x.2 b) := by
      apply Finset.sum_congr rfl
      intro x _
      exact prod_sum (fun a : Fin n => E x.1 a * G x.1 a) (fun b : Fin n => F x.2 b * H x.2 b)
    _ = _ := prod_sum (fun a : Fin n => ∑ b, E a b * G a b) (fun a : Fin n => ∑ b, F a b * H a b)

lemma inner_sum_left {α β : Type*} [Fintype α] [Fintype β]
    (A : β → Matrix α α ℝ) (B : Matrix α α ℝ) :
    frobInner (∑ i, A i) B = ∑ i, frobInner (A i) B := by
  simp only [frobInner, Matrix.sum_apply, Finset.sum_mul]
  exact swap3 _

lemma inner_sum_right {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α α ℝ) (B : β → Matrix α α ℝ) :
    frobInner A (∑ i, B i) = ∑ i, frobInner A (B i) := by
  simp only [frobInner, Matrix.sum_apply, Finset.mul_sum]
  exact swap3 _

lemma inner_smul {α : Type*} [Fintype α] (A B : Matrix α α ℝ) (r s : ℝ) :
    frobInner (r • A) (s • B) = r * s * frobInner A B := by
  simp only [frobInner, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

lemma quad {α : Type*} [Fintype α] (w z : α → ℝ) (r : ℝ) :
    (∑ x, ∑ y, w x * (r * (z x * z y)) * w y) = r * (∑ x, w x * z x)^2 := by
  rw [← square_sum]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

lemma sep_props {n : ℕ} (M : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ)
    (h : IsOrthSeparable M) :
    M.transpose = M ∧ partialTranspose M = M ∧
    (∀ w : Fin n × Fin n → ℝ, 0 ≤ ∑ x, ∑ y, w x * M x y * w y) ∧
    (∀ w : Fin n × Fin n → ℝ, 0 ≤ ∑ x, ∑ y, w x * partialTranspose M x y * w y) := by
  obtain ⟨k, ⟨D⟩⟩ := h
  have ht : M.transpose = M := by
    rw [D.eq_sum]
    ext x y
    simp only [Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      kron, rankOne, Matrix.of_apply]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hp : partialTranspose M = M := by
    rw [D.eq_sum]
    ext x y
    simp only [partialTranspose, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, kron, rankOne]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hq (w : Fin n × Fin n → ℝ) : 0 ≤ ∑ x, ∑ y, w x * M x y * w y := by
    rw [D.eq_sum]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    rw [swap3]
    apply Finset.sum_nonneg
    intro i _
    calc
      0 ≤ D.lam i * (∑ x, w x * (D.u i x.1 * D.v i x.2))^2 := mul_nonneg (D.lam_pos i).le (sq_nonneg _)
      _ = _ := by
        symm
        rw [← quad]
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro y _
        simp only [kron, rankOne, Matrix.of_apply]
        ring
  exact ⟨ht, hp, hq, by rw [hp]; exact hq⟩

end OMA.P_mo_73133

open OMA.P_mo_73133

theorem OMA.solution : type_of% @OMA.S_mo_73133.main := by
  refine ⟨fun M h => sep_props M h, ?_, ?_⟩
  · intro n k M D
    constructor
    · conv_lhs => rw [D.eq_sum]
      simp only [Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, kron_trace]
      apply Finset.sum_congr rfl
      intro i _
      rw [rank_trace _ (by simpa using D.orth_E i i),
        rank_trace _ (by simpa using D.orth_F i i)]
      ring
    · classical
      conv_lhs => rw [D.eq_sum]
      rw [inner_sum_left]
      simp_rw [inner_sum_right, inner_smul, kron_inner, D.orth_E, D.orth_F]
      apply Finset.sum_congr rfl
      intro i _
      simp [Finset.sum_ite_eq', mul_ite, pow_two]
  · refine ⟨?_, ?_, ?_⟩
    · ext x y
      simp only [Matrix.transpose_apply, bellMatrix, Matrix.of_apply]
      ring
    · intro w
      let z : Fin 2 × Fin 2 → ℝ := fun x => if x.1 = x.2 then 1 else 0
      have h := quad w z 1
      have hn : 0 ≤ 1 * (∑ x, w x * z x)^2 := mul_nonneg (by norm_num) (sq_nonneg _)
      simpa [z, bellMatrix] using hn.trans h.ge
    · intro h
      have he := (sep_props bellMatrix h).2.1
      have hv := congrArg (fun A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ =>
        A (0, 1) (1, 0)) he
      norm_num [partialTranspose, bellMatrix, Matrix.of_apply] at hv
