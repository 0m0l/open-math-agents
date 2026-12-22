import OMAStatements.S_mo_131914
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

namespace OMA.Sol_mo_131914

open OMA.S_mo_131914
open scoped BigOperators

private lemma finSum_eq {n : ℕ} (f : Fin n → ℚ) :
    finSumQ n f = ∑ i, f i := by
  induction n with
  | zero => simp [finSumQ]
  | succ n ih => rw [finSumQ, Fin.sum_univ_succ, ih]

private lemma sum_rotate {n : ℕ} (F : Fin n → Fin n → Fin n → ℚ) :
    (∑ a, ∑ b, ∑ c, F a b c) = ∑ c, ∑ a, ∑ b, F a b c := by
  calc
    _ = ∑ a, ∑ c, ∑ b, F a b c := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = _ := Finset.sum_comm

private lemma sum_rotate_four {n : ℕ} (F : Fin n → Fin n → Fin n → Fin n → ℚ) :
    (∑ a, ∑ b, ∑ c, ∑ d, F a b c d) = ∑ d, ∑ a, ∑ b, ∑ c, F a b c d := by
  calc
    _ = ∑ a, ∑ d, ∑ b, ∑ c, F a b c d :=
      Finset.sum_congr rfl (fun a _ => sum_rotate (F a))
    _ = _ := Finset.sum_comm

private lemma contract_trace {n : ℕ} {P Q : Fin n → Fin n → ℚ}
    (hPQ : ∀ a b, (∑ m, P a m * Q m b) = kronecker a b)
    (F : Fin n → Fin n → ℚ) :
    (∑ m, ∑ a, ∑ b, F a b * (P a m * Q m b)) = ∑ a, F a a := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  simp [← Finset.mul_sum, hPQ, kronecker, mul_ite]

private lemma contract {n : ℕ} {P Q : Fin n → Fin n → ℚ}
    (hPQ : ∀ a b, (∑ m, P a m * Q m b) = kronecker a b)
    (F G : Fin n → ℚ) :
    (∑ m, (∑ a, F a * P a m) * (∑ b, Q m b * G b)) = ∑ a, F a * G a := by
  calc
    _ = ∑ m, ∑ a, ∑ b, (F a * G b) * (P a m * Q m b) := by
      apply Finset.sum_congr rfl
      intro m _
      rw [Finset.sum_mul]
      simp only [Finset.mul_sum]
      repeat' (apply Finset.sum_congr rfl; intro _ _)
      ring
    _ = _ := contract_trace hPQ _

private lemma inverse_pull {n : ℕ} {P Q g ginv : Fin n → Fin n → ℚ}
    (hPQ : ∀ a b, (∑ m, P a m * Q m b) = kronecker a b)
    (hQP : ∀ a b, (∑ m, Q a m * P m b) = kronecker a b)
    (hg : ∀ a b, (∑ m, g a m * ginv m b) = kronecker a b)
    (i j : Fin n) :
    matMul (pullTensor02 P g) (pullTensor20 Q ginv) i j = kronecker i j := by
  have hp (m : Fin n) : pullTensor02 P g i m =
      ∑ b, (∑ a, P a i * g a b) * P b m := by
    simp only [pullTensor02, finSum_eq]
    rw [Finset.sum_comm]
    simp only [Finset.sum_mul]
    repeat' (apply Finset.sum_congr rfl; intro _ _)
    ring
  have hq (m : Fin n) : pullTensor20 Q ginv m j =
      ∑ b, Q m b * (∑ d, Q j d * ginv b d) := by
    simp only [pullTensor20, finSum_eq, Finset.mul_sum, mul_assoc]
  calc
    _ = ∑ b, (∑ a, P a i * g a b) * (∑ d, Q j d * ginv b d) := by
      simp only [matMul, finSum_eq, hp, hq]
      exact contract hPQ _ _
    _ = ∑ b, ∑ a, ∑ d, (P a i * Q j d) * (g a b * ginv b d) := by
      simp only [Finset.sum_mul]
      simp only [Finset.mul_sum]
      repeat' (apply Finset.sum_congr rfl; intro _ _)
      ring
    _ = ∑ a, ∑ d, ∑ b, (P a i * Q j d) * (g a b * ginv b d) :=
      (sum_rotate (fun a d b => (P a i * Q j d) * (g a b * ginv b d))).symm
    _ = ∑ a, P a i * Q j a := by
      simp [← Finset.mul_sum, hg, kronecker, mul_ite]
    _ = kronecker i j := by
      rw [show kronecker i j = kronecker j i by simp [kronecker, eq_comm], ← hQP j i]
      exact Finset.sum_congr rfl (fun a _ => mul_comm (P a i) (Q j a))

private lemma dg_last {n : ℕ} (P : Fin n → Fin n → ℚ)
    (dg : Fin n → Fin n → Fin n → ℚ) (i j m : Fin n) :
    pullDG P dg i j m = ∑ s, (∑ a, ∑ b, P a i * P b j * dg a b s) * P s m := by
  simp only [pullDG, finSum_eq]
  rw [sum_rotate]
  simp only [Finset.sum_mul]
  repeat' (apply Finset.sum_congr rfl; intro _ _)
  ring

private lemma christoffel_pull {n : ℕ} {P Q : Fin n → Fin n → ℚ}
    (hPQ : ∀ a b, (∑ m, P a m * Q m b) = kronecker a b)
    (ginv : Fin n → Fin n → ℚ) (dg : Fin n → Fin n → Fin n → ℚ)
    (k i j : Fin n) :
    christoffel (pullTensor20 Q ginv) (pullDG P dg) k i j =
      pullTensor12 P Q (christoffel ginv dg) k i j := by
  let D := fun s a b => dg a b s + dg b a s - dg s a b
  let F := fun s => ∑ a, ∑ b, P a i * P b j * D s a b
  let G := fun s => ∑ r, Q k r * ginv r s
  have hswap (m : Fin n) : pullDG P dg j i m =
      ∑ s, (∑ a, ∑ b, P a i * P b j * dg b a s) * P s m := by
    rw [dg_last]
    apply Finset.sum_congr rfl
    intro s _
    congr 1
    rw [Finset.sum_comm]
    repeat' (apply Finset.sum_congr rfl; intro _ _)
    ring
  have hfirst (m : Fin n) : pullDG P dg m i j =
      ∑ s, (∑ a, ∑ b, P a i * P b j * dg s a b) * P s m := by
    simp only [pullDG, finSum_eq, Finset.sum_mul]
    repeat' (apply Finset.sum_congr rfl; intro _ _)
    ring
  have hd (m : Fin n) :
      pullDG P dg i j m + pullDG P dg j i m - pullDG P dg m i j =
        ∑ s, F s * P s m := by
    rw [dg_last P dg i j m, hswap m, hfirst m]
    simp only [F, D, Finset.sum_mul, mul_sub, mul_add, sub_mul, add_mul,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hq (m : Fin n) : pullTensor20 Q ginv k m = ∑ s, Q m s * G s := by
    simp only [pullTensor20, finSum_eq, G]
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
    repeat' (apply Finset.sum_congr rfl; intro _ _)
    ring
  have hcontract :
      (∑ m, pullTensor20 Q ginv k m *
        (pullDG P dg i j m + pullDG P dg j i m - pullDG P dg m i j)) =
        ∑ s, F s * G s := by
    rw [← contract hPQ F G]
    exact Finset.sum_congr rfl (fun m _ => by rw [hd m, hq m, mul_comm])
  calc
    _ = (1 / 2 : ℚ) * (∑ s, F s * G s) := by
      simpa only [christoffel, finSum_eq] using congrArg ((1 / 2 : ℚ) * ·) hcontract
    _ = ∑ s, ∑ a, ∑ b, ∑ r,
          (Q k r * P a i * P b j) * ((1 / 2 : ℚ) * (ginv r s * D s a b)) := by
      simp only [F, G, Finset.sum_mul]
      simp only [Finset.mul_sum]
      repeat' (apply Finset.sum_congr rfl; intro _ _)
      ring
    _ = ∑ r, ∑ a, ∑ b, ∑ s,
          (Q k r * P a i * P b j) * ((1 / 2 : ℚ) * (ginv r s * D s a b)) := by
      rw [sum_rotate_four]
      apply Finset.sum_congr rfl
      intro r _
      exact (sum_rotate (fun a b s =>
        (Q k r * P a i * P b j) * ((1 / 2 : ℚ) * (ginv r s * D s a b)))).symm
    _ = _ := by simp only [pullTensor12, christoffel, finSum_eq, D, Finset.mul_sum]

private lemma gamma_product {n : ℕ} {P Q : Fin n → Fin n → ℚ}
    (hPQ : ∀ a b, (∑ m, P a m * Q m b) = kronecker a b)
    (G : Fin n → Fin n → Fin n → ℚ) (l i j k : Fin n) :
    (∑ m, pullTensor12 P Q G l j m * pullTensor12 P Q G m i k) =
    pullTensor13 P Q (fun r a b c => ∑ s, G r b s * G s a c) l i j k := by
  let F₁ := fun s => ∑ r, ∑ b, Q l r * P b j * G r b s
  let F₂ := fun s => ∑ a, ∑ c, P a i * P c k * G s a c
  have h₁ (m : Fin n) : pullTensor12 P Q G l j m = ∑ s, F₁ s * P s m := by
    simp only [pullTensor12, finSum_eq, F₁]
    rw [sum_rotate]
    simp only [Finset.sum_mul]
    repeat' (apply Finset.sum_congr rfl; intro _ _)
    ring
  have h₂ (m : Fin n) : pullTensor12 P Q G m i k = ∑ s, Q m s * F₂ s := by
    simp only [pullTensor12, finSum_eq, F₂, Finset.mul_sum]
    repeat' (apply Finset.sum_congr rfl; intro _ _)
    ring
  let W := fun s r b a c => Q l r * P a i * P b j * P c k * (G r b s * G s a c)
  calc
    _ = ∑ s, F₁ s * F₂ s := by simpa only [h₁, h₂] using contract hPQ F₁ F₂
    _ = ∑ s, ∑ r, ∑ b, ∑ a, ∑ c, W s r b a c := by
      simp only [F₁, F₂, Finset.sum_mul]
      simp only [Finset.mul_sum]
      repeat' (apply Finset.sum_congr rfl; intro _ _)
      dsimp only [W]
      ring
    _ = ∑ s, ∑ r, ∑ a, ∑ b, ∑ c, W s r b a c :=
      Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_comm))
    _ = ∑ r, ∑ a, ∑ b, ∑ c, ∑ s, W s r b a c := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r _
      exact (sum_rotate_four (fun a b c s => W s r b a c)).symm
    _ = _ := by simp only [pullTensor13, finSum_eq, W, Finset.mul_sum]

private lemma pull_swap {n : ℕ} (P Q : Fin n → Fin n → ℚ)
    (T : Fin n → Fin n → Fin n → Fin n → ℚ) (l i j k : Fin n) :
    pullTensor13 P Q T l i k j =
    pullTensor13 P Q (fun r a b c => T r a c b) l i j k := by
  simp only [pullTensor13, finSum_eq]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  repeat' (apply Finset.sum_congr rfl; intro _ _)
  ring

private lemma riemann_pull {n : ℕ} {P Q : Fin n → Fin n → ℚ}
    (hPQ : ∀ a b, (∑ m, P a m * Q m b) = kronecker a b)
    (G : Fin n → Fin n → Fin n → ℚ)
    (dgamma : Fin n → Fin n → Fin n → Fin n → ℚ)
    (l i j k : Fin n) :
    riemannTensor (pullTensor12 P Q G)
      (fun d r a b => pullTensor13 P Q (fun r' a' b' c' => dgamma b' r' a' c') r a d b)
      l i j k =
    pullTensor13 P Q (riemannTensor G dgamma) l i j k := by
  simp only [riemannTensor, finSum_eq, Finset.sum_sub_distrib]
  rw [gamma_product hPQ G l i j k, gamma_product hPQ G l i k j,
    pull_swap P Q (fun r a b c => dgamma b r a c) l i j k,
    pull_swap P Q (fun r a b c => ∑ s, G r b s * G s a c) l i j k]
  simp only [pullTensor13, finSum_eq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    mul_add, mul_sub, riemannTensor]

private lemma ricci_pull {n : ℕ} {P Q : Fin n → Fin n → ℚ}
    (hPQ : ∀ a b, (∑ m, P a m * Q m b) = kronecker a b)
    (G : Fin n → Fin n → Fin n → ℚ)
    (dgamma : Fin n → Fin n → Fin n → Fin n → ℚ) (i k : Fin n) :
    ricciTensor (pullTensor12 P Q G)
      (fun d r a b => pullTensor13 P Q (fun r' a' b' c' => dgamma b' r' a' c') r a d b)
      i k =
    pullTensor02 P (ricciTensor G dgamma) i k := by
  let F := fun l r a b c => Q l r * P a i * P b l * P c k * riemannTensor G dgamma r a b c
  let H := fun a c b r => P a i * P c k * riemannTensor G dgamma r a b c
  calc
    _ = ∑ l, ∑ r, ∑ a, ∑ b, ∑ c, F l r a b c := by
      simp only [ricciTensor, finSum_eq]
      apply Finset.sum_congr rfl
      intro l _
      simpa only [pullTensor13, finSum_eq, F] using riemann_pull hPQ G dgamma l i l k
    _ = ∑ a, ∑ l, ∑ r, ∑ b, ∑ c, F l r a b c :=
      sum_rotate (fun l r a => ∑ b, ∑ c, F l r a b c)
    _ = ∑ a, ∑ c, ∑ l, ∑ r, ∑ b, F l r a b c :=
      Finset.sum_congr rfl (fun a _ => sum_rotate_four (fun l r b c => F l r a b c))
    _ = ∑ a, ∑ c, ∑ l, ∑ b, ∑ r, H a c b r * (P b l * Q l r) := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro c _
      apply Finset.sum_congr rfl
      intro l _
      rw [Finset.sum_comm]
      repeat' (apply Finset.sum_congr rfl; intro _ _)
      dsimp only [F, H]
      ring
    _ = ∑ a, ∑ c, ∑ b, H a c b b :=
      Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun c _ => contract_trace hPQ (H a c)))
    _ = _ := by simp only [pullTensor02, ricciTensor, finSum_eq, H, Finset.mul_sum]

private lemma christoffel_scale {n : ℕ} {c : ℚ} (hc : c ≠ 0)
    (ginv : Fin n → Fin n → ℚ) (dg : Fin n → Fin n → Fin n → ℚ) :
    christoffel (fun a b => c⁻¹ * ginv a b) (fun r a b => c * dg r a b) =
      christoffel ginv dg := by
  funext k i j
  simp only [christoffel, finSum_eq]
  apply congrArg ((1 / 2 : ℚ) * ·)
  apply Finset.sum_congr rfl
  intro m _
  calc
    _ = (c⁻¹ * c) * (ginv k m * (dg i j m + dg j i m - dg m i j)) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hc, one_mul]

end OMA.Sol_mo_131914

open OMA.S_mo_131914 OMA.Sol_mo_131914 in
theorem OMA.solution : type_of% @OMA.S_mo_131914.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n c ginv dg dgamma hc
    have hg := christoffel_scale hc ginv dg
    rw [hg]
    refine ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ => rfl, ?_⟩
    simp only [scalarCurv, finSum_eq, Finset.mul_sum]
    repeat' (apply Finset.sum_congr rfl; intro _ _)
    ring
  · intro n c a gDot ric hc hflow
    refine ⟨?_, ?_⟩
    · intro i j
      rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul, hflow]
    · rintro ⟨i, j, hr⟩ hs
      have hne : (-2 : ℚ) * ric i j ≠ 0 := mul_ne_zero (by norm_num) hr
      have ha : c * a = 1 := mul_right_cancel₀ hne (by
        simpa only [one_mul, mul_assoc, hflow i j] using hs i j)
      calc
        a = c⁻¹ * (c * a) := by rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
        _ = c⁻¹ := by rw [ha, mul_one]
  · intro n P Q g ginv dg dgamma hPQ hQP
    simp only [matMul, finSum_eq] at hPQ hQP
    refine ⟨?_, christoffel_pull hPQ ginv dg,
      riemann_pull hPQ (christoffel ginv dg) dgamma,
      ricci_pull hPQ (christoffel ginv dg) dgamma⟩
    intro hg
    simp only [matMul, finSum_eq] at hg
    exact inverse_pull hPQ hQP hg
  · intro n c lam g0
    dsimp only
    intro i j k
    cases k with
    | zero =>
      norm_num [dtPoly]
      ring
    | succ k => simp [dtPoly]
