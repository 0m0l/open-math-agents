import OMAStatements.S_mo_360383

namespace OMA.S_mo_360383
open Matrix Circuit Strassen

theorem card_index : ∀ k, Fintype.card (Index k) = 2^k
  | 0 => rfl
  | k+1 => by
    rw [Fintype.card_eq_nat_card]
    show Nat.card (Index k ⊕ Index k) = _
    rw [Nat.card_sum, ← Fintype.card_eq_nat_card, card_index k, pow_succ]; ring

theorem strassen_value : ∀ (k : ℕ) (A B : Square k), (countedMultiply k A B).value = A * B
  | 0, A, B => by ext i j; simp [countedMultiply, Matrix.mul_apply]
  | k+1, A, B => by
    simp only [countedMultiply, countedBlock, strassen_value k]
    conv_rhs => rw [← fromBlocks_toBlocks A, ← fromBlocks_toBlocks B]
    rw [fromBlocks_multiply]
    congr 1 <;> noncomm_ring

def opsK : ℕ → ℕ
  | 0 => 1
  | k+1 => 7 * opsK k + 18 * (2^k)^2

theorem strassen_ops : ∀ (k : ℕ) (A B : Square k), (countedMultiply k A B).ops = opsK k
  | 0, A, B => by simp [countedMultiply, opsK]
  | k+1, A, B => by
    simp only [countedMultiply, countedBlock, strassen_ops k, card_index, opsK]; ring

theorem opsK_eq : ∀ k, opsK k + 6 * (2^k)^2 = 7^(k+1)
  | 0 => by simp [opsK]
  | k+1 => by
    have := opsK_eq k
    simp only [opsK]; rw [pow_succ 7 (k+1), ← this]; ring

theorem opsK_le (k : ℕ) : opsK k ≤ 7^(k+1) := by have := opsK_eq k; omega

section

open Classical in
noncomputable def embMat {ι I : Type} (e : ι ↪ I) : Mat I ι := fun x i => if x = e i then 1 else 0

theorem embMat_apply {ι I : Type} [DecidableEq I] (e : ι ↪ I) (x : I) (i : ι) :
    embMat e x i = if x = e i then 1 else 0 := by
  unfold embMat; split_ifs <;> rfl

theorem embMat_tt {ι I : Type} [Fintype ι] [Fintype I] [DecidableEq ι] (e : ι ↪ I) :
    (embMat e)ᵀ * embMat e = 1 := by
  classical
  ext i j
  simp [embMat_apply, Matrix.mul_apply, Matrix.one_apply, eq_comm]

theorem pad_eq {ι κ I K : Type} [Fintype ι] [Fintype κ] (e : ι ↪ I) (f : κ ↪ K) (X : Mat ι κ) :
    pad e f X = embMat e * X * (embMat f)ᵀ := by
  classical
  ext x y
  by_cases hx : x ∈ Set.range e
  · by_cases hy : y ∈ Set.range f
    · obtain ⟨i, rfl⟩ := hx
      obtain ⟨j, rfl⟩ := hy
      have h1 : pad e f X (e i) (f j) = X i j := by
        simp only [pad]
        rw [dif_pos ⟨i, rfl⟩, dif_pos ⟨j, rfl⟩]
        congr 1
        · exact e.injective (Exists.choose_spec (⟨i, rfl⟩ : e i ∈ Set.range e))
        · exact f.injective (Exists.choose_spec (⟨j, rfl⟩ : f j ∈ Set.range f))
      rw [h1]
      simp [embMat_apply, Matrix.mul_apply]
    · have h1 : pad e f X x y = 0 := by
        simp only [pad]; rw [dif_pos hx, dif_neg hy]
      rw [h1]
      simp only [Set.mem_range, not_exists] at hy
      simp [embMat_apply, Matrix.mul_apply, fun j => Ne.symm (hy j)]
  · have h1 : pad e f X x y = 0 := by
      simp only [pad]; rw [dif_neg hx]
    rw [h1]
    simp only [Set.mem_range, not_exists] at hx
    simp [embMat_apply, Matrix.mul_apply, fun j => Ne.symm (hx j)]

end

theorem objective_conj {ι κ ν I K L : Type} [Fintype ι] [Fintype κ] [Fintype ν] [Fintype I]
    [Fintype K] [Fintype L] [DecidableEq ι] [DecidableEq κ] [DecidableEq ν]
    (P : Mat I ι) (Q : Mat K κ) (R : Mat L ν) (hP : Pᵀ * P = 1) (hQ : Qᵀ * Q = 1)
    (hR : Rᵀ * R = 1) (U V : Mat ι κ) (F : Mat ι ν) :
    objective (P*U*Qᵀ) (P*V*Qᵀ) (P*F*Rᵀ) = objective U V F := by
  unfold objective
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Qᵀ Q, hQ, Matrix.one_mul, ← Matrix.mul_assoc Pᵀ P, hP, Matrix.one_mul,
    ← Matrix.mul_assoc Rᵀ R, hR, Matrix.one_mul, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc, hP, Matrix.mul_one]

theorem objective_pairing {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
    (U V : Mat ι κ) (F : Mat ι ν) : objective U V F = pairing (Fᵀ * U) (Fᵀ * V) := by
  unfold objective
  rw [Matrix.trace_mul_comm]
  have : Fᵀ * (U * Vᵀ * F) = (Fᵀ * U) * (Fᵀ * V)ᵀ := by
    simp [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [this]
  simp [Matrix.trace, Matrix.mul_apply, pairing, mul_comm]

section
variable {β ι : Type} [Fintype β] [Fintype ι]

theorem gram_value (mm : Mat ι ι → Mat ι ι → Tally (Mat ι ι)) (hmm : ∀ X Y, (mm X Y).value = X * Y)
    (F U : Mat (β × ι) ι) : (gramBlocks mm F U).value = Fᵀ * U := by
  ext p q
  simp [gramBlocks, blockDot, hmm, rows, Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]

theorem panel_value (mm : Mat ι ι → Mat ι ι → Tally (Mat ι ι)) (hmm : ∀ X Y, (mm X Y).value = X * Y)
    (M : Mat (β × ι) (β × ι)) (U : Mat (β × ι) ι) (a : β) :
    (panel mm M U a).value = fun p q => (Mᵀ * U) (a, p) q := by
  ext p q
  simp [panel, blockDot, hmm, rows, block, Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]

theorem tall_value (mm : Mat ι ι → Mat ι ι → Tally (Mat ι ι)) (hmm : ∀ X Y, (mm X Y).value = X * Y)
    (U V F : Mat (β × ι) ι) : (tallAlgorithm mm U V F).value = objective U V F := by
  simp [tallAlgorithm, pairTally, gram_value mm hmm, objective_pairing]

theorem tri_value (mm : Mat ι ι → Mat ι ι → Tally (Mat ι ι)) (hmm : ∀ X Y, (mm X Y).value = X * Y)
    (U V : Mat (β × ι) ι) (M : Mat (β × ι) (β × ι)) :
    (triangularAlgorithm mm U V M).value = objective U V M := by
  simp [triangularAlgorithm, pairTally, panel_value mm hmm, objective_pairing, pairing,
    Fintype.sum_prod_type]

theorem gram_ops (mm : Mat ι ι → Mat ι ι → Tally (Mat ι ι)) (C : ℕ) (hmm : ∀ X Y, (mm X Y).ops ≤ C)
    (F U : Mat (β × ι) ι) : (gramBlocks mm F U).ops ≤ Fintype.card β * (C + Fintype.card ι ^ 2) := by
  simp only [gramBlocks, blockDot]
  calc _ ≤ ∑ _b : β, (C + Fintype.card ι ^ 2) := Finset.sum_le_sum fun b _ => by
          have := hmm (rows F b)ᵀ (rows U b); omega
    _ = _ := by simp

theorem panel_ops (mm : Mat ι ι → Mat ι ι → Tally (Mat ι ι)) (C : ℕ) (hmm : ∀ X Y, (mm X Y).ops ≤ C)
    (M : Mat (β × ι) (β × ι)) (U : Mat (β × ι) ι) (a : β) :
    (panel mm M U a).ops ≤ Fintype.card β * (C + Fintype.card ι ^ 2) := by
  simp only [panel, blockDot]
  calc _ ≤ ∑ _b : β, (C + Fintype.card ι ^ 2) := Finset.sum_le_sum fun b _ => by
          have := hmm (block M b a)ᵀ (rows U b); omega
    _ = _ := by simp

theorem tall_ops (mm : Mat ι ι → Mat ι ι → Tally (Mat ι ι)) (C : ℕ) (hmm : ∀ X Y, (mm X Y).ops ≤ C)
    (U V F : Mat (β × ι) ι) : (tallAlgorithm mm U V F).ops ≤
      2 * Fintype.card β * (C + Fintype.card ι ^ 2) + 2 * Fintype.card ι ^ 2 := by
  have h1 := gram_ops mm C hmm F U
  have h2 := gram_ops mm C hmm F V
  simp only [tallAlgorithm, pairTally]
  nlinarith

theorem tri_ops (mm : Mat ι ι → Mat ι ι → Tally (Mat ι ι)) (C : ℕ) (hmm : ∀ X Y, (mm X Y).ops ≤ C)
    (U V : Mat (β × ι) ι) (M : Mat (β × ι) (β × ι)) : (triangularAlgorithm mm U V M).ops ≤
      Fintype.card β * (2 * Fintype.card β * (C + Fintype.card ι ^ 2) + 2 * Fintype.card ι ^ 2 + 1) := by
  simp only [triangularAlgorithm, pairTally]
  calc _ ≤ ∑ _a : β, (2 * Fintype.card β * (C + Fintype.card ι ^ 2) + 2 * Fintype.card ι ^ 2 + 1) :=
        Finset.sum_le_sum fun a _ => by
          have h1 := panel_ops mm C hmm M U a
          have h2 := panel_ops mm C hmm M V a
          nlinarith
    _ = _ := by simp
end

theorem part1 : ∀ (d r b k : ℕ) (_hd : d ≤ b*2^k) (_hr : r ≤ 2^k),
∃ (e : Fin d ↪ Fin b × Index k) (f : Fin r ↪ Index k),
    (∀ U V F : Mat (Fin d) (Fin r),
      (thinRun k e f U V F).value = objective U V F ∧
      (thinRun k e f U V F).ops ≤ 2*b*(7^(k+1)+(2^k)^2)+2*(2^k)^2) ∧
    (∀ (U V : Mat (Fin d) (Fin r)) (M : Mat (Fin d) (Fin d)),
      (squareRun k e f U V M).value = objective U V M ∧
      (squareRun k e f U V M).ops ≤ b*(2*b*(7^(k+1)+(2^k)^2)+2*(2^k)^2+1)) := by
  intro d r b k hd hr
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin d) (β := Fin b × Index k)
    (by simp [card_index]; exact hd)
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := Fin r) (β := Index k)
    (by simp [card_index]; exact hr)
  have hmm : ∀ X Y, (countedSquare k X Y).value = X * Y := strassen_value k
  have hops : ∀ X Y, (countedSquare k X Y).ops ≤ 7^(k+1) := fun X Y => by
    rw [countedSquare, strassen_ops]; exact opsK_le k
  refine ⟨e, f, fun U V F => ⟨?_, ?_⟩, fun U V M => ⟨?_, ?_⟩⟩
  · rw [thinRun, tall_value _ hmm, pad_eq, pad_eq, pad_eq]
    exact objective_conj _ _ _ (embMat_tt e) (embMat_tt f) (embMat_tt f) U V F
  · have := tall_ops _ _ hops (β := Fin b) (pad e f U) (pad e f V) (pad e f F)
    simpa [thinRun, card_index] using this
  · rw [squareRun, tri_value _ hmm, pad_eq, pad_eq, pad_eq]
    exact objective_conj _ _ _ (embMat_tt e) (embMat_tt f) (embMat_tt e) U V M
  · have := tri_ops _ _ hops (β := Fin b) (pad e f U) (pad e f V) (pad e e M)
    simpa [squareRun, card_index] using this

end OMA.S_mo_360383

namespace OMA.S_mo_360383.Circuit

theorem runForward_value {n : ℕ} (g : Gate n) (x : Reg n) : (g.runForward x).value = g.eval x := by
  cases g <;> rfl

def Gate.deriv {n : ℕ} (g : Gate n) (x v : Reg n) : ℝ :=
  match g with
  | .constant _ => 0 | .copy i => v i | .add i j => v i + v j | .sub i j => v i - v j
  | .mul i j => v i * x j + x i * v j

theorem gate_hasDerivAt {n : ℕ} (g : Gate n) (γ : ℝ → Reg n) (γ' : Reg n) (t : ℝ)
    (hi : ∀ i, HasDerivAt (fun s => γ s i) (γ' i) t) :
    HasDerivAt (fun s => g.eval (γ s)) (g.deriv (γ t) γ') t := by
  cases g with
  | constant c => exact hasDerivAt_const t c
  | copy i => exact hi i
  | add i j => exact (hi i).add (hi j)
  | sub i j => exact (hi i).sub (hi j)
  | mul i j => exact (hi i).mul (hi j)

theorem acc_value {n : ℕ} (w : Reg n) (i : Fin n) (c : ℝ) :
    (Tally.accumulate w i c).value = Function.update w i (w i + c) := rfl

theorem acc_ops {n : ℕ} (w : Reg n) (i : Fin n) (c : ℝ) :
    (Tally.accumulate w i c).ops = 1 := rfl

theorem update_sum {n : ℕ} (w v : Reg n) (i : Fin n) (c : ℝ) :
    ∑ l, Function.update w i (w i + c) l * v l = ∑ l, w l * v l + c * v i := by
  have : ∀ l, Function.update w i (w i + c) l * v l = w l * v l + (if l = i then c * v l else 0) := by
    intro l
    by_cases h : l = i
    · subst h; simp; ring
    · simp [h]
  simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem reverse_sum {n : ℕ} (g : Gate n) (x : Reg n) (u : Reg (n+1)) (v : Reg n) :
    ∑ i, (g.runReverse x u).value i * v i = u 0 * g.deriv x v + ∑ i, u i.succ * v i := by
  cases g <;>
    simp only [Gate.runReverse, Gate.deriv, Tally.bind, Tally.pure, Tally.neg, Tally.mul,
      acc_value, update_sum] <;> ring

theorem reverse_ops {n : ℕ} (g : Gate n) (x : Reg n) (u : Reg (n+1)) :
    (g.runReverse x u).ops ≤ 4 := by
  cases g <;> simp [Gate.runReverse, Tally.bind, Tally.pure, Tally.neg, Tally.mul, acc_ops]

theorem forward_ops {n : ℕ} (g : Gate n) (x : Reg n) : (g.runForward x).ops ≤ 1 := by
  cases g <;> simp [Gate.runForward, Tally.pure, Tally.add, Tally.sub, Tally.mul]

theorem run_ops : ∀ {n : ℕ} (p : Program n) (x : Reg n), (p.run x).ops ≤ 5 * p.nodes
  | _, .output i, x => by simp [Program.run, Tally.pure]
  | _, .step g rest, x => by
    have h1 := forward_ops g x
    have h2 := run_ops rest (Fin.cons (g.runForward x).value x)
    have h3 := reverse_ops g x (rest.run (Fin.cons (g.runForward x).value x)).value.2
    simp only [Program.run, Tally.bind, Tally.pure, Program.nodes]
    omega

theorem run_deriv : ∀ {n : ℕ} (p : Program n) (γ : ℝ → Reg n) (γ' : Reg n) (t : ℝ),
    (∀ i, HasDerivAt (fun s => γ s i) (γ' i) t) →
    HasDerivAt (fun s => p.eval (γ s)) (∑ i, (p.run (γ t)).value.2 i * γ' i) t
  | _, .output i, γ, γ', t, h => by
    simp only [Program.run, Program.eval, Tally.pure, Pi.single_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact h i
  | _, .step g rest, γ, γ', t, h => by
    have hd : ∀ i, HasDerivAt (fun s => (Fin.cons (g.eval (γ s)) (γ s) : Reg _) i)
        ((Fin.cons (g.deriv (γ t) γ') γ' : Reg _) i) t := by
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using gate_hasDerivAt g γ γ' t h
      · simpa using h j
    have := run_deriv rest _ _ t hd
    simp only [Program.eval]
    convert this using 1
    simp only [Program.run, Tally.bind, Tally.pure, runForward_value, reverse_sum,
      Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

end OMA.S_mo_360383.Circuit

namespace OMA.S_mo_360383
open Matrix Circuit

@[simp] theorem stack_inl {ι κ ν : Type} (X : Mat ι ν) (Y : Mat κ ν) (a : ι) (b : ν) :
    stack X Y (.inl a) b = X a b := rfl
@[simp] theorem stack_inr {ι κ ν : Type} (X : Mat ι ν) (Y : Mat κ ν) (a : κ) (b : ν) :
    stack X Y (.inr a) b = Y a b := rfl

theorem line_deriv {N : ℕ} (x0 : Reg N) (k : Fin N) (l : Fin N) :
    HasDerivAt (fun s : ℝ => (x0 + s • (Pi.single k 1 : Reg N)) l) ((Pi.single k 1 : Reg N) l) 0 := by
  have := ((hasDerivAt_id (0:ℝ)).mul_const ((Pi.single k 1 : Reg N) l)).const_add (x0 l)
  simpa using this

theorem part2 : ∀ (d r N : ℕ) (e : Inputs (Fin d ⊕ Fin r) (Fin r) (Fin r) ≃ Fin N)
    (p : Program N) (_hp : ComputesTall e p) (X Y : Mat (Fin d) (Fin r)),
    (p.run (tallBase e X Y)).ops ≤ 5*p.nodes ∧
    ∀ i j, (p.run (tallBase e X Y)).value.2 (e (.inr (.inl (.inr i,j)))) =
      (Y.transpose * X) i j := by
  intro d r N e p hp X Y
  refine ⟨run_ops _ _, fun i j => ?_⟩
  set k := e (.inr (.inl (.inr i, j))) with hk
  let E : ℝ → Mat (Fin d ⊕ Fin r) (Fin r) := fun s => Matrix.of fun a b =>
    if a = .inr i ∧ b = j then s else 0
  have hγ : ∀ s : ℝ, tallBase e X Y + s • (Pi.single k 1 : Reg N) = pack e (stack X 0) (E s) (stack Y 1) := by
    intro s; funext l
    obtain ⟨m, rfl⟩ := e.surjective l
    rcases m with ⟨a,b⟩ | ⟨⟨a,b⟩ | ⟨a,b⟩⟩ <;>
      simp [tallBase, pack, E, k, Pi.single_apply]
  have hobj : ∀ s, objective (stack X 0) (E s) (stack Y (1 : Mat (Fin r) (Fin r))) =
      s * (Yᵀ * X) i j := by
    intro s
    rw [objective_pairing]
    simp [pairing, E, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.of_apply, ite_and,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mul_sum, mul_ite]
    simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have h1 := run_deriv p (fun s : ℝ => tallBase e X Y + s • (Pi.single k 1 : Reg N))
    (Pi.single k 1) 0 (line_deriv _ k)
  have h2 : HasDerivAt (fun s : ℝ => p.eval (tallBase e X Y + s • (Pi.single k 1 : Reg N)))
      ((Yᵀ*X) i j) 0 := by
    simp only [hγ, hp _ _ _, hobj]
    simpa using (hasDerivAt_id (0:ℝ)).mul_const ((Yᵀ * X) i j)
  have := h1.unique h2
  simpa [Pi.single_apply] using this

theorem part3 : ∀ (d r N : ℕ) (e : Inputs (Fin d ⊕ Fin d) (Fin r) (Fin d ⊕ Fin d) ≃ Fin N)
    (p : Program N) (_hp : ComputesTriangular e p)
    (A : Mat (Fin d) (Fin d)) (V : Mat (Fin d) (Fin r)),
    (p.run (triangularBase e A V)).ops ≤ 5*p.nodes ∧
    ∀ i j, (p.run (triangularBase e A V)).value.2 (e (.inl (.inr i,j))) =
      (A * V) i j := by
  intro d r N e p hp A V
  refine ⟨run_ops _ _, fun i j => ?_⟩
  set k := e (.inl (.inr i, j)) with hk
  let E : ℝ → Mat (Fin d ⊕ Fin d) (Fin r) := fun s => Matrix.of fun a b =>
    if a = .inr i ∧ b = j then s else 0
  have hγ : ∀ s : ℝ, triangularBase e A V + s • (Pi.single k 1 : Reg N) =
      pack e (E s) (stack V 0) (shear A) := by
    intro s; funext l
    obtain ⟨m, rfl⟩ := e.surjective l
    rcases m with ⟨a,b⟩ | ⟨⟨a,b⟩ | ⟨a,b⟩⟩ <;>
      simp [triangularBase, pack, E, k, Pi.single_apply]
  have hlow : ∀ a b, rowBefore a b → shear A a b = 0 := by
    intro a b h
    rcases a with a | a <;> rcases b with b | b <;>
      simp_all [rowBefore, shear, ne_of_lt]
  have hdiag : ∀ a, 0 < shear A a a := by
    intro a; rcases a with a | a <;> simp [shear]
  have hobj : ∀ s, objective (E s) (stack V 0) (shear A) = s * (A * V) i j := by
    intro s
    rw [objective_pairing]
    simp [pairing, E, shear, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.of_apply, ite_and,
      Finset.sum_ite_eq', Finset.mul_sum, mul_ite, Matrix.one_apply]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have h1 := run_deriv p (fun s : ℝ => triangularBase e A V + s • (Pi.single k 1 : Reg N))
    (Pi.single k 1) 0 (line_deriv _ k)
  have h2 : HasDerivAt (fun s : ℝ => p.eval (triangularBase e A V + s • (Pi.single k 1 : Reg N)))
      ((A * V) i j) 0 := by
    simp only [hγ, hp _ _ _ hlow hdiag, hobj]
    simpa using (hasDerivAt_id (0:ℝ)).mul_const ((A * V) i j)
  have := h1.unique h2
  simpa [Pi.single_apply] using this

end OMA.S_mo_360383

theorem OMA.solution : type_of% @OMA.S_mo_360383.main :=
  ⟨OMA.S_mo_360383.part1, OMA.S_mo_360383.part2, OMA.S_mo_360383.part3⟩
