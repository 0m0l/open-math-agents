import OMAStatements.S_mo_131914
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp

open OMA.S_mo_131914

namespace OMA.P_mo_131914

variable {n : ℕ}

def S (f : Fin n → ℚ) : ℚ := ∑ i, f i
def W (p f : Fin n → ℚ) : ℚ := S (fun i => p i * f i)

theorem fin_sum (f : Fin n → ℚ) : finSumQ n f = S f := by
  induction n with
  | zero => simp [finSumQ, S]
  | succ n ih => rw [finSumQ, ih]; exact (Fin.sum_univ_succ f).symm

theorem mat_entry (A B : Fin n → Fin n → ℚ) (i j : Fin n) :
    matMul A B i j = S (fun k => A i k * B k j) := fin_sum _

theorem sumSub (f g : Fin n → ℚ) :
    S (fun i => f i - g i) = S f - S g := Finset.sum_sub_distrib f g

theorem swapW (p q : Fin n → ℚ) (f : Fin n → Fin n → ℚ) :
    W p (fun i => W q (f i)) = W q (fun j => W p (fun i => f i j)) := by
  simp only [W, S, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_left_comm]

theorem mulWS (p f : Fin n → ℚ) (a : ℚ) :
    W p f * a = W p (fun i => f i * a) := by
  simp only [W, S, Finset.sum_mul, mul_assoc]

theorem mulSW (p f : Fin n → ℚ) (a : ℚ) :
    a * W p f = W p (fun i => a * f i) := by
  simp only [W, S, Finset.mul_sum, mul_left_comm]

theorem swapSW (p : Fin n → ℚ) (f : Fin n → Fin n → ℚ) :
    S (fun i => W p (f i)) = W p (fun j => S (fun i => f i j)) := by
  simp only [W, S, Finset.mul_sum]
  exact Finset.sum_comm

theorem outL (p : Fin n → ℚ) (f : Fin n → Fin n → ℚ) (g : Fin n → ℚ) :
    S (fun m => W p (f m) * g m) = W p (fun a => S (fun m => f m a * g m)) := by
  simp_rw [mulWS, swapSW]

theorem outR (p : Fin n → ℚ) (f : Fin n → Fin n → ℚ) (g : Fin n → ℚ) :
    S (fun m => g m * W p (f m)) = W p (fun a => S (fun m => g m * f m a)) := by
  simp_rw [mulSW, swapSW]

theorem delta (i : Fin n) (f : Fin n → ℚ) : W (kronecker i) f = f i := by
  simp [W, S, kronecker, ite_mul]

theorem deltaR (i : Fin n) (f : Fin n → ℚ) : W f (kronecker i) = f i := by
  simpa only [W, mul_comm] using delta i f

theorem tracePair (P Q : Fin n → Fin n → ℚ)
    (h : ∀ a b, matMul P Q a b = kronecker a b) (F : Fin n → Fin n → ℚ) :
    S (fun m => W (fun a => P a m) (fun a => W (Q m) (F a))) =
      S (fun a => F a a) := by
  simp only [W, S, Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  funext a
  rw [Finset.sum_comm]
  simp_rw [← mul_assoc, ← Finset.sum_mul]
  change W (fun b => S (fun m => P a m * Q m b)) (F a) = F a a
  simp_rw [← mat_entry P Q, h]
  exact delta a (F a)

theorem pair (P Q : Fin n → Fin n → ℚ)
    (h : ∀ a b, matMul P Q a b = kronecker a b) (f g : Fin n → ℚ) :
    S (fun m => W (fun a => P a m) f * W (Q m) g) = S (fun a => f a * g a) := by
  simp_rw [mulWS, mulSW]
  exact tracePair P Q h (fun a b => f a * g b)

theorem pair_rev (P Q : Fin n → Fin n → ℚ)
    (h : ∀ a b, matMul P Q a b = kronecker a b) (f g : Fin n → ℚ) :
    S (fun m => W (Q m) f * W (fun a => P a m) g) = S (fun a => f a * g a) := by
  simpa only [mul_comm] using pair P Q h g f

theorem w02 (P T : Fin n → Fin n → ℚ) (i j : Fin n) :
    pullTensor02 P T i j = W (fun a => P a i) (fun a => W (fun b => P b j) (T a)) := by
  simp only [pullTensor02, fin_sum, W, S, Finset.mul_sum, mul_assoc]

theorem w20 (Q T : Fin n → Fin n → ℚ) (i j : Fin n) :
    pullTensor20 Q T i j = W (Q i) (fun a => W (Q j) (T a)) := by
  simp only [pullTensor20, fin_sum, W, S, Finset.mul_sum, mul_assoc]

theorem wDG (P : Fin n → Fin n → ℚ) (D : Fin n → Fin n → Fin n → ℚ) (k i j : Fin n) :
    pullDG P D k i j =
      W (fun c => P c k) (fun c => W (fun a => P a i) (fun a => W (fun b => P b j) (D c a))) := by
  simp only [pullDG, fin_sum, W, S, Finset.mul_sum, mul_assoc]

theorem w12 (P Q : Fin n → Fin n → ℚ) (T : Fin n → Fin n → Fin n → ℚ) (k i j : Fin n) :
    pullTensor12 P Q T k i j =
      W (Q k) (fun r => W (fun a => P a i) (fun a => W (fun b => P b j) (T r a))) := by
  simp only [pullTensor12, fin_sum, W, S, Finset.mul_sum, mul_assoc]

theorem w13 (P Q : Fin n → Fin n → ℚ) (T : Fin n → Fin n → Fin n → Fin n → ℚ)
    (l i j k : Fin n) :
    pullTensor13 P Q T l i j k =
      W (Q l) (fun r => W (fun a => P a i) (fun a => W (fun b => P b j)
        (fun b => W (fun c => P c k) (T r a b)))) := by
  simp only [pullTensor13, fin_sum, W, S, Finset.mul_sum, mul_assoc]

theorem wAdd (p f g : Fin n → ℚ) :
    W p (fun a => f a + g a) = W p f + W p g := by
  simp only [W, S, mul_add, Finset.sum_add_distrib]

theorem wSub (p f g : Fin n → ℚ) :
    W p (fun a => f a - g a) = W p f - W p g := by
  simp only [W, S, mul_sub, Finset.sum_sub_distrib]

theorem inversePull (P Q g G : Fin n → Fin n → ℚ)
    (h : ∀ a b, matMul P Q a b = kronecker a b)
    (hq : ∀ a b, matMul Q P a b = kronecker a b)
    (h' : ∀ a b, matMul g G a b = kronecker a b) (i j : Fin n) :
    matMul (pullTensor02 P g) (pullTensor20 Q G) i j = kronecker i j := by
  simp only [matMul, fin_sum, w02, w20]
  simp_rw [swapW (Q _) (Q j), outL, outR, pair P Q h]
  simp_rw [← mat_entry g G, h', deltaR]
  simpa only [W, mat_entry, mul_comm, kronecker, eq_comm] using hq j i

theorem gammaPull (P Q G : Fin n → Fin n → ℚ) (D : Fin n → Fin n → Fin n → ℚ)
    (h : ∀ a b, matMul P Q a b = kronecker a b) (k i j : Fin n) :
    christoffel (pullTensor20 Q G) (pullDG P D) k i j = pullTensor12 P Q (christoffel G D) k i j := by
  simp only [christoffel, fin_sum, w20, wDG, w12]
  simp_rw [swapW (fun a => P a j) (fun a => P a i),
    swapW (fun a => P a _) (fun a => P a i),
    swapW (fun a => P a _) (fun a => P a j)]
  simp_rw [← wAdd, ← wSub, outL, outR, pair_rev P Q h, mulSW]
  simp_rw [christoffel, fin_sum]

theorem prodPull (P Q : Fin n → Fin n → ℚ) (G : Fin n → Fin n → Fin n → ℚ)
    (h : ∀ a b, matMul P Q a b = kronecker a b) (l i j k : Fin n) :
    S (fun m => pullTensor12 P Q G l j m * pullTensor12 P Q G m i k) =
      pullTensor13 P Q (fun r a b c => S (fun m => G r b m * G m a c)) l i j k := by
  simp only [w12, w13]
  simp_rw [swapW (Q _) (fun a => P a i), swapW (Q _) (fun a => P a k),
    outL, outR, pair P Q h]
  simp_rw [swapW (fun b => P b j) (fun a => P a i), swapW (fun a => P a i) (Q l)]

theorem riemannPull (P Q : Fin n → Fin n → ℚ) (G : Fin n → Fin n → Fin n → ℚ)
    (D : Fin n → Fin n → Fin n → Fin n → ℚ)
    (h : ∀ a b, matMul P Q a b = kronecker a b) (l i j k : Fin n) :
    riemannTensor (pullTensor12 P Q G)
      (fun d r a b => pullTensor13 P Q (fun r' a' b' c' => D b' r' a' c') r a d b) l i j k =
      pullTensor13 P Q (riemannTensor G D) l i j k := by
  have hr : riemannTensor G D = fun r a b c =>
      D b r a c - D c r a b +
        (S (fun m => G r b m * G m a c) - S (fun m => G r c m * G m a b)) := by
    funext r a b c
    simp only [riemannTensor, fin_sum, sumSub]
  conv => lhs; simp only [riemannTensor, fin_sum, sumSub, prodPull P Q G h]
  rw [hr]
  simp_rw [w13, wAdd, wSub, swapW (fun a => P a k) (fun a => P a j)]

theorem ricciPull (P Q : Fin n → Fin n → ℚ) (G : Fin n → Fin n → Fin n → ℚ)
    (D : Fin n → Fin n → Fin n → Fin n → ℚ)
    (h : ∀ a b, matMul P Q a b = kronecker a b) (i k : Fin n) :
    ricciTensor (pullTensor12 P Q G)
      (fun d r a b => pullTensor13 P Q (fun r' a' b' c' => D b' r' a' c') r a d b) i k =
      pullTensor02 P (ricciTensor G D) i k := by
  simp_rw [ricciTensor, fin_sum, riemannPull P Q G D h, w02, w13]
  simp_rw [swapW (Q _) (fun a => P a i), swapW (fun a => P a _) (fun a => P a k),
    swapW (Q _) (fun a => P a k), swapW (Q _) (fun a => P a _),
    swapSW, tracePair P Q h]
  simp_rw [swapW (fun a => P a k) (fun a => P a i), ricciTensor, fin_sum]

end OMA.P_mo_131914

open OMA.P_mo_131914

theorem OMA.solution : type_of% @OMA.S_mo_131914.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n c G D H hc
    have he : christoffel (fun a b => c⁻¹ * G a b) (fun r a b => c * D r a b) =
        christoffel G D := by
      ext k i j
      simp only [christoffel]
      congr 2
      funext m
      field_simp
    rw [he]
    refine ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ => rfl, ?_⟩
    simp only [scalarCurv, fin_sum, S, mul_assoc, Finset.mul_sum]
  · intro n c a g R hc he
    constructor
    · intro i j
      rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul, he]
    · rintro ⟨i, j, hj⟩ ha
      have hh := ha i j
      rw [he] at hh
      have hz : -2 * R i j ≠ 0 := mul_ne_zero (by decide) hj
      have hca : c * a = 1 := by
        apply mul_right_cancel₀ hz
        simpa only [mul_assoc, one_mul] using hh
      calc
        a = c⁻¹ * (c * a) := by rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
        _ = c⁻¹ := by rw [hca, mul_one]
  · intro n P Q g G D H hp hq
    exact ⟨fun hg => inversePull P Q g G hp hq hg, gammaPull P Q G D hp,
      riemannPull P Q (christoffel G D) H hp, ricciPull P Q (christoffel G D) H hp⟩
  · intro n c lam g
    dsimp only
    intro i j k
    cases k with
    | zero => simp [dtPoly, mul_assoc]
    | succ k => simp [dtPoly, Nat.succ_ne_zero, Nat.succ_inj]
