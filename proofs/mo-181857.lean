import OMAStatements.S_mo_181857
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

open OMA.S_mo_181857
open scoped BigOperators

namespace OMA.P_mo_181857

variable {R : Type} [CommRing R] {n : ℕ}

def w (s : R) (x : ℕ) (k : Fin n) : R :=
  if x % n = k.val then s ^ (x / n) else 0

theorem mul_w (s : R) (f g : Fin n → R) (k : Fin n) :
    mulCyclic n s f g k = ∑ a : Fin n, ∑ b : Fin n, w s (a.val + b.val) k * (f a * g b) := by
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  have ha := a.isLt
  have hb := b.isLt
  have hk := k.isLt
  by_cases hl : a.val + b.val < n
  · simp [w, Nat.mod_eq_of_lt hl, Nat.div_eq_of_lt hl, show a.val + b.val ≠ k.val + n by omega]
  · have he : a.val + b.val = (a.val + b.val - n) + n * 1 := by omega
    have hr : a.val + b.val - n < n := by omega
    have hm : (a.val + b.val) % n = a.val + b.val - n := by
      exact (congrArg (· % n) he).trans (by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr])
    have hd : (a.val + b.val) / n = 1 := by
      rw [he, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hr, zero_add]
    simp [w, hm, hd, show a.val + b.val ≠ k.val by omega,
      show a.val + b.val - n = k.val ↔ a.val + b.val = k.val + n by omega]

theorem collapse (hn : 0 < n) (s : R) (x : ℕ) (F : Fin n → R) :
    ∑ i : Fin n, w s x i * F i = s ^ (x / n) * F ⟨x % n, Nat.mod_lt _ hn⟩ := by
  rw [Finset.sum_eq_single (⟨x % n, Nat.mod_lt _ hn⟩ : Fin n)]
  · simp [w]
  · intro b _ hb
    have h : x % n ≠ b.val := fun e => hb (Fin.ext e.symm)
    simp [w, h]
  · simp

theorem carry (hn : 0 < n) (s : R) (x y : ℕ) (k : Fin n) :
    s ^ (x / n) * w s (x % n + y) k = w s (x + y) k := by
  have e : x + y = (x % n + y) + n * (x / n) := by
    have h := Nat.mod_add_div x n
    omega
  have hm : (x + y) % n = (x % n + y) % n := by rw [e, Nat.add_mul_mod_self_left]
  have hd : (x + y) / n = (x % n + y) / n + x / n := by rw [e, Nat.add_mul_div_left _ _ hn]
  unfold w
  rw [hm, hd]
  split_ifs <;> simp only [pow_add, mul_zero] <;> ring

theorem comm (s : R) (f g : Fin n → R) : mulCyclic n s f g = mulCyclic n s g f := by
  funext k
  rw [mul_w, mul_w, Finset.sum_comm]
  simp only [add_comm, mul_comm (f _) (g _)]

theorem assoc (hn : 0 < n) (s : R) (f g h : Fin n → R) :
    mulCyclic n s (mulCyclic n s f g) h = mulCyclic n s f (mulCyclic n s g h) := by
  funext k
  simp only [mul_w, Finset.mul_sum, Finset.sum_mul]
  calc
    _ = ∑ c : Fin n, ∑ a : Fin n, ∑ b : Fin n,
        ∑ i : Fin n, w s (a.val + b.val) i *
          (w s (i.val + c.val) k * (f a * g b * h c)) := by
      rw [Finset.sum_comm]
      congr 1
      funext c
      rw [Finset.sum_comm]
      congr 1
      funext a
      rw [Finset.sum_comm]
      congr 1
      funext b
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = ∑ c : Fin n, ∑ a : Fin n, ∑ b : Fin n,
        w s (a.val + b.val + c.val) k * (f a * g b * h c) := by
      simp only [collapse hn, Fin.val_mk]
      simp only [← mul_assoc, carry hn]
    _ = ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        w s (b.val + c.val + a.val) k * (f a * g b * h c) := by
      rw [Finset.sum_comm]
      congr 1
      funext a
      rw [Finset.sum_comm]
      simp only [add_assoc, add_comm, add_left_comm]
    _ = ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        ∑ j : Fin n, w s (b.val + c.val) j *
          (w s (j.val + a.val) k * (f a * g b * h c)) := by
      simp only [collapse hn, Fin.val_mk]
      simp only [← mul_assoc, carry hn]
    _ = _ := by
      symm
      congr 1
      funext a
      rw [Finset.sum_comm]
      congr 1
      funext b
      rw [Finset.sum_comm]
      congr 1
      funext c
      apply Finset.sum_congr rfl
      intro j _
      rw [add_comm j.val a.val]
      ring

theorem w_low (s : R) {x : ℕ} (hx : x < n) (k : Fin n) :
    w s x k = if x = k.val then 1 else 0 := by
  simp [w, Nat.mod_eq_of_lt hx, Nat.div_eq_of_lt hx]

theorem w_one (hn : 0 < n) (s : R) : w s 0 = oneCyclic n := by
  funext k
  rw [w_low s hn]
  simp [oneCyclic, eq_comm]

theorem w_gen (hn : 1 < n) (s : R) : w s 1 = genCyclic n := by
  funext k
  rw [w_low s hn]
  simp [genCyclic, eq_comm]

theorem w_top (hn : 0 < n) (s : R) : w s n = smulCyclic s (oneCyclic n) := by
  funext k
  simp [w, hn, smulCyclic, oneCyclic, eq_comm, mul_ite]

theorem w_mul (hn : 0 < n) (s : R) (x y : ℕ) :
    mulCyclic n s (w s x) (w s y) = w s (x + y) := by
  funext k
  rw [mul_w]
  calc
    _ = ∑ a : Fin n, ∑ b : Fin n, w s y b * (w s (b.val + a.val) k * w s x a) := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      rw [add_comm b.val]
      ring
    _ = ∑ a : Fin n, w s x a * w s (y + a.val) k := by
      conv_lhs => simp only [collapse hn, Fin.val_mk]
      apply Finset.sum_congr rfl
      intro a _
      rw [← mul_assoc, carry hn, mul_comm]
    _ = _ := by
      rw [collapse hn]
      change s ^ (x / n) * w s (y + x % n) k = _
      rw [add_comm y, carry hn]

theorem unit (hn : 0 < n) (s : R) (f : Fin n → R) : mulCyclic n s (oneCyclic n) f = f := by
  funext k
  rw [← w_one hn s, mul_w, Finset.sum_comm]
  have hsum : (∑ b : Fin n, ∑ a : Fin n, w s (a.val + b.val) k * (w s 0 a * f b)) =
      ∑ b : Fin n, ∑ a : Fin n, w s 0 a * (w s (a.val + b.val) k * f b) := by
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [hsum]
  simp only [collapse hn, Nat.zero_div, Nat.zero_mod, pow_zero, one_mul, Fin.val_mk, zero_add]
  rw [Finset.sum_eq_single k]
  · simp [w_low s k.isLt]
  · intro b _ hb
    simp [w_low s b.isLt, show b.val ≠ k.val from fun e => hb (Fin.ext e)]
  · simp

theorem gen_pow (hn : 1 < n) (s : R) (m : ℕ) :
    powCyclic n s (genCyclic n) m = w s m := by
  induction m with
  | zero => exact (w_one (by omega) s).symm
  | succ m ih =>
    rw [powCyclic, ih, ← w_gen hn s, w_mul (by omega)]

theorem scale_hom (s t μ : R) (he : s = μ ^ n * t) :
    IsCyclicAlgHom n s t (scaleCyclic μ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext k
    by_cases h : k.val = 0 <;> simp [scaleCyclic, oneCyclic, h]
  · intros
    funext k
    simp [scaleCyclic, addCyclic, mul_add]
  · intros
    funext k
    simp [scaleCyclic, smulCyclic, mul_left_comm]
  · intro f g
    funext k
    simp only [scaleCyclic, mulCyclic, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    split_ifs with h h'
    · rw [← h, pow_add]
      ring
    · have ep : μ ^ k.val * μ ^ n = μ ^ a.val * μ ^ b.val := by
        rw [← pow_add, ← h', pow_add]
      rw [he]
      calc
        _ = (μ ^ k.val * μ ^ n) * (t * (f a * g b)) := by ring
        _ = _ := by rw [ep]; ring
    · ring

theorem scale_comp (u v : R) (f : Fin n → R) :
    scaleCyclic v (scaleCyclic u f) = scaleCyclic (u * v) f := by
  funext k
  simp only [scaleCyclic, mul_pow]
  ring

theorem scale_inv (u v : R) (h : u * v = 1) (f : Fin n → R) :
    scaleCyclic v (scaleCyclic u f) = f := by
  rw [scale_comp, h]
  funext k
  simp [scaleCyclic]

theorem scale_low (s μ : R) {x : ℕ} (hx : x < n) :
    scaleCyclic μ (w (n := n) s x) = smulCyclic (μ ^ x) (w s x) := by
  funext k
  simp only [scaleCyclic, smulCyclic, w_low s hx]
  split_ifs with h
  · rw [h]
  · simp

theorem mul_smul (s u v : R) (f g : Fin n → R) :
    mulCyclic n s (smulCyclic u f) (smulCyclic v g) =
      smulCyclic (u * v) (mulCyclic n s f g) := by
  funext k
  simp only [mul_w, smulCyclic, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem root_criterion (hn : 2 ≤ n) (s lam μ : R)
    (reg : ∀ x : R, x * s = 0 → x = 0)
    (pres : ∀ f g, scaleCyclic μ (mulCyclic n (lam * s) f g) =
      mulCyclic n s (scaleCyclic μ f) (scaleCyclic μ g)) : μ ^ n = lam := by
  have hp : 0 < n := by omega
  have ha : n - 1 < n := by omega
  have hb : 1 < n := by omega
  have e : n - 1 + 1 = n := by omega
  have hf : w (n := n) (lam * s) (n - 1) = w s (n - 1) := by ext k; simp [w_low, ha]
  have hg : w (n := n) (lam * s) 1 = w s 1 := by ext k; simp [w_low, hb]
  have h := pres (w (lam * s) (n - 1)) (w (lam * s) 1)
  rw [w_mul hp, e, w_top hp, scale_low _ _ ha, scale_low _ _ hb, hf, hg,
    mul_smul, ← pow_add, e, w_mul hp, e, w_top hp] at h
  have hk := congrFun h (⟨0, hp⟩ : Fin n)
  simp [smulCyclic, scaleCyclic, oneCyclic] at hk
  exact sub_eq_zero.mp (reg _ (by rw [sub_mul, ← hk, sub_self]))

theorem int_case : ¬ ∃ Φ : (Fin 2 → ℤ) → (Fin 2 → ℤ), IsCyclicAlgHom 2 (-1) 1 Φ := by
  rintro ⟨Φ, ho, _, hs, hm⟩
  have h := hm (genCyclic 2) (genCyclic 2)
  rw [← w_gen (by decide : 1 < 2) (-1 : ℤ), w_mul (by decide), show 1 + 1 = 2 by decide,
    w_top (by decide), hs, ho, w_gen (by decide)] at h
  have h0 := congrFun h (0 : Fin 2)
  simp [mulCyclic, Fin.sum_univ_two, smulCyclic, oneCyclic] at h0
  nlinarith [sq_nonneg (Φ (genCyclic 2) 0), sq_nonneg (Φ (genCyclic 2) 1)]

end OMA.P_mo_181857

open OMA.P_mo_181857

theorem OMA.solution : type_of% @OMA.S_mo_181857.main := by
  refine ⟨?_, ?_, ?_, ?_, int_case, ?_⟩
  · intro R _ n hn s
    exact ⟨comm s, unit (by omega) s, assoc (by omega) s,
      (gen_pow (by omega) s n).trans (w_top (by omega) s)⟩
  · intro R _ n s₁ s₂ s₃ u v hu hv
    exact ⟨scale_hom _ _ _ hu, scale_hom _ _ _ hv, scale_hom _ _ _ (by rw [hu, hv, mul_pow, mul_assoc]),
      scale_comp u v⟩
  · intro R _ n s lam u v huv hu
    have hv : v * u = 1 := by rw [mul_comm, huv]
    have hn : (v * u) ^ n = 1 := by rw [hv, one_pow]
    rw [mul_pow, hu] at hn
    refine ⟨scale_hom _ _ _ (by rw [hu]), scale_hom _ _ _ (by rw [← mul_assoc, hn, one_mul]),
      scale_inv _ _ huv, scale_inv _ _ hv, ?_, ?_⟩
    · intro g f
      rw [scale_comp, scale_comp, mul_comm u g]
    · intro a b hab ha
      refine ⟨scale_comp u b, ?_⟩
      rw [mul_pow, hu, ← ha, ← mul_pow, hab, one_pow]
  · intro R _ n hn s lam μ
    exact root_criterion hn s lam μ
  · intro R _ s i hi
    have h : i * -i = 1 := by rw [mul_neg, hi, neg_neg]
    have h' : -i * i = 1 := by rw [mul_comm, h]
    refine ⟨scale_hom _ _ _ ?_, scale_hom _ _ _ ?_, scale_inv _ _ h, scale_inv _ _ h'⟩
    · rw [pow_two, hi, neg_one_mul]
    · rw [pow_two, neg_mul_neg, hi, neg_one_mul, neg_neg]
