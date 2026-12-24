import FormalConjectures.ErdosProblems.«395»

section
open Erdos395 Finset
open scoped Classical

private lemma cp (j : ℕ) : (2 * (j : ℝ) + 1) * ((Nat.centralBinom j : ℝ) / 4 ^ j) ^ 2 ≤ 1 := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    have hrec : ((j : ℝ) + 1) * (Nat.centralBinom (j + 1) : ℝ) = 2 * (2 * (j : ℝ) + 1) * (Nat.centralBinom j : ℝ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ j
    have hstep : (Nat.centralBinom (j + 1) : ℝ) / 4 ^ (j + 1) = ((2 * (j : ℝ) + 1) / (2 * ((j : ℝ) + 1))) * ((Nat.centralBinom j : ℝ) / 4 ^ j) := by
      rw [pow_succ]
      have : (0 : ℝ) < 4 ^ j := by positivity
      have : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      field_simp; linarith only [hrec]
    have hfac : (2 * ((j : ℝ) + 1) + 1) * ((2 * (j : ℝ) + 1) / (2 * ((j : ℝ) + 1))) ^ 2 ≤ 2 * (j : ℝ) + 1 := by
      rw [div_pow, ← mul_div_assoc]; exact (div_le_iff₀ (by positivity)).2 (by nlinarith only [show (0 : ℝ) ≤ 2 * (j : ℝ) + 1 by positivity])
    change (2 * ((j + 1 : ℕ) : ℝ) + 1) * ((Nat.centralBinom (j + 1) : ℝ) / 4 ^ (j + 1)) ^ 2 ≤ 1
    rw [hstep, Nat.cast_add, Nat.cast_one, mul_pow, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hfac (sq_nonneg _)).trans ih

private lemma chp (m k : ℕ) : ((m : ℝ) + 1) * ((m.choose k : ℝ) / 2 ^ m) ^ 2 ≤ 4 := by
  let j := (m + 1) / 2; let p : ℝ := (Nat.centralBinom j : ℝ) / 4 ^ j
  have hlo : m ≤ 2 * j := by dsimp [j]; omega
  have hhi : 2 * j ≤ m + 1 := by dsimp [j]; omega
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hpow : (4 : ℝ) ^ j ≤ 2 * 2 ^ m := by rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, ← pow_mul, ← pow_succ']; exact pow_le_pow_right₀ (by norm_num) hhi
  have hpr : (m.choose k : ℝ) / 2 ^ m ≤ 2 * p := (div_le_iff₀ (by positivity)).2 <|
    ((by exact_mod_cast (Nat.choose_le_choose k hlo).trans (Nat.choose_le_centralBinom k j) : (m.choose k : ℝ) ≤ Nat.centralBinom j).trans_eq (by dsimp [p]; field_simp)).trans
      ((mul_le_mul_of_nonneg_left hpow hp).trans_eq (by ring))
  have hsize : (m : ℝ) + 1 ≤ 2 * (j : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hlo 1
  nlinarith only [mul_le_mul hsize (pow_le_pow_left₀ (by positivity) hpr 2) (by positivity) (by positivity), cp j]

private def pp (m : ℕ) (ε : Fin m → ℤ) : Finset (Fin m) := univ.filter (ε · = 1)
private def ms (m : ℕ) : Finset (Finset (Fin m)) := univ.powersetCard (m / 2) ∪ univ.powersetCard (m / 2 + 1)

private lemma pm (m : ℕ) (ε : Fin m → ℤ) (hε : ∀ i, ε i = -1 ∨ ε i = 1) (hlo : -1 ≤ ∑ i, ε i) (hhi : (∑ i, ε i) ≤ 1) : pp m ε ∈ ms m := by
  have hs : (∑ i, ε i) = 2 * (#(pp m ε) : ℤ) - m := by
    calc (∑ i, ε i) = ∑ i, (2 * (if ε i = 1 then 1 else 0) - 1 : ℤ) := sum_congr rfl fun i _ => by rcases hε i with h | h <;> simp [h]
      _ = _ := by rw [sum_sub_distrib, ← mul_sum, sum_boole]; simp [pp]
  rw [hs] at hlo hhi; simpa [ms, mem_powersetCard] using (by omega : #(pp m ε) = m / 2 ∨ #(pp m ε) = m / 2 + 1)

private lemma msp (m : ℕ) : ((m : ℝ) + 1) * ((#(ms m) : ℝ) / 2 ^ m) ^ 2 ≤ 16 := by
  have hmc : #(ms m) ≤ 2 * m.choose (m / 2) := (card_union_le _ _).trans (by simp only [card_powersetCard, card_univ, Fintype.card_fin]; have := Nat.choose_le_middle (m / 2 + 1) m; omega)
  have hpr : (#(ms m) : ℝ) / 2 ^ m ≤ 2 * ((m.choose (m / 2) : ℝ) / 2 ^ m) := by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by exact_mod_cast hmc) (by positivity)
  calc _ ≤ ((m : ℝ) + 1) * (2 * ((m.choose (m / 2) : ℝ) / 2 ^ m)) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hpr 2) (by positivity)
    _ = 4 * (((m : ℝ) + 1) * ((m.choose (m / 2) : ℝ) / 2 ^ m) ^ 2) := by ring
    _ ≤ 16 := by linarith only [chp m (m / 2)]

private lemma ias (x : ℤ) (hx : |(x : ℝ)| ≤ √(2 : ℝ)) : -1 ≤ x ∧ x ≤ 1 := by
  obtain ⟨hlo, hhi⟩ := abs_lt.1 (hx.trans_lt (by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg (2 : ℝ)] : √(2 : ℝ) < 2))
  norm_cast at hlo hhi; omega

private lemma ppi {m : ℕ} {ε δ : Fin m → ℤ} (hε : ∀ i, ε i = -1 ∨ ε i = 1) (hδ : ∀ i, δ i = -1 ∨ δ i = 1) (h : pp m ε = pp m δ) : ε = δ := funext fun i => by
  have heq : (ε i = 1) ↔ (δ i = 1) := by simpa only [pp, mem_filter, mem_univ, true_and] using Iff.of_eq (congrArg (fun Q : Finset (Fin m) => i ∈ Q) h)
  have := hε i; have := hδ i; omega

private lemma csb (m k n : ℕ) (h : m + k = n) : ∃ z : Fin n → ℂ, (∀ i, ‖z i‖ = 1) ∧ signedSumCount z √(2 : ℝ) ≤ #(ms m) * #(ms k) := by
  let e : Fin m ⊕ Fin k ≃ Fin n := finSumFinEquiv.trans (finCongr h)
  let z (i : Fin n) : ℂ := Sum.elim (fun _ => 1) (fun _ => Complex.I) (e.symm i)
  have hzL (i : Fin m) : z (e (.inl i)) = 1 := by simp [z]
  have hzR (i : Fin k) : z (e (.inr i)) = Complex.I := by simp [z]
  refine ⟨z, fun i => by obtain ⟨j, rfl⟩ := e.surjective i; cases j <;> simp [hzL, hzR], ?_⟩
  let S : Set (Fin n → ℤ) := {ε | (∀ i, ε i = -1 ∨ ε i = 1) ∧ ‖∑ i, (ε i : ℂ) * z i‖ ≤ √(2 : ℝ)}
  let T := ((ms m : Finset (Finset (Fin m))) : Set (Finset (Fin m))) ×ˢ ((ms k : Finset (Finset (Fin k))) : Set (Finset (Fin k)))
  let f (ε : Fin n → ℤ) := (pp m (fun i => ε (e (.inl i))), pp k (fun i => ε (e (.inr i))))
  have hsum (ε : Fin n → ℤ) : (∑ i, (ε i : ℂ) * z i) = (∑ i : Fin m, (ε (e (.inl i)) : ℂ)) + ∑ i : Fin k, (ε (e (.inr i)) : ℂ) * Complex.I :=
    (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm.trans (by simp [Fintype.sum_sum_type, hzL, hzR])
  have hf (ε : Fin n → ℤ) (hε : ε ∈ S) : f ε ∈ T := by
    let u : ℤ := ∑ i : Fin m, ε (e (.inl i)); let v : ℤ := ∑ i : Fin k, ε (e (.inr i))
    have hu : |(u : ℝ)| ≤ √(2 : ℝ) := by rw [← show (∑ i, (ε i : ℂ) * z i).re = (u : ℝ) by rw [hsum]; simp [u, Complex.add_re, Complex.re_sum, Complex.mul_re]]; exact (Complex.abs_re_le_norm _).trans hε.2
    have hv : |(v : ℝ)| ≤ √(2 : ℝ) := by rw [← show (∑ i, (ε i : ℂ) * z i).im = (v : ℝ) by rw [hsum]; simp [v, Complex.add_im, Complex.im_sum, Complex.mul_im]]; exact (Complex.abs_im_le_norm _).trans hε.2
    obtain ⟨hl, hr⟩ := ias u hu; obtain ⟨hl', hr'⟩ := ias v hv
    exact Set.mk_mem_prod (pm m _ (fun i => hε.1 _) hl hr) (pm k _ (fun i => hε.1 _) hl' hr')
  have hinj : Set.InjOn f S := fun ε hε δ hδ heq => by
    have hL := ppi (fun i : Fin m => hε.1 (e (.inl i))) (fun i : Fin m => hδ.1 (e (.inl i))) (congrArg Prod.fst heq)
    have hR := ppi (fun i : Fin k => hε.1 (e (.inr i))) (fun i : Fin k => hδ.1 (e (.inr i))) (congrArg Prod.snd heq)
    funext i; obtain ⟨j, rfl⟩ := e.surjective i; cases j with | inl j => exact congrFun hL j | inr j => exact congrFun hR j
  exact (Set.ncard_le_ncard_of_injOn f hf hinj ((ms m).finite_toSet.prod (ms k).finite_toSet)).trans_eq (by simp [T, Set.ncard_prod])

theorem OMA.solution : type_of% @Erdos395.erdos_395.variants.sharp := ⟨32, fun n hn => by
  let m := n / 2; let k := n - m; have hmk : m + k = n := by dsimp [m, k]; omega
  obtain ⟨z, hz, hc⟩ := csb m k n hmk; refine ⟨z, hz, ?_⟩
  let a := (#(ms m) : ℝ) / (2 : ℝ) ^ m; let b := (#(ms k) : ℝ) / (2 : ℝ) ^ k
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hc' : (signedSumCount z √(2 : ℝ) : ℝ) ≤ (#(ms m) : ℝ) * #(ms k) := by exact_mod_cast hc
  have hcount : (signedSumCount z √(2 : ℝ) : ℝ) / 2 ^ n ≤ a * b := by dsimp [a, b]; rw [div_mul_div_comm, ← pow_add, hmk]; exact div_le_div_of_nonneg_right hc' (by positivity)
  have hprod : ((m : ℝ) + 1) * ((k : ℝ) + 1) * (a * b) ^ 2 ≤ 16 * 16 := by nlinarith only [mul_le_mul (msp m) (msp k) (mul_nonneg (by positivity) (sq_nonneg b)) (by norm_num)]
  have hm : (n : ℝ) ≤ 2 * ((m : ℝ) + 1) := by exact_mod_cast (show n ≤ 2 * (m + 1) by dsimp [m]; omega)
  have hk : (n : ℝ) ≤ 2 * ((k : ℝ) + 1) := by exact_mod_cast (show n ≤ 2 * (k + 1) by dsimp [m, k]; omega)
  have hnℝ : (0 : ℝ) < n := by exact_mod_cast hn
  have hn2 : (n : ℝ) ^ 2 ≤ 4 * (((m : ℝ) + 1) * ((k : ℝ) + 1)) := by nlinarith only [mul_le_mul hm hk hnℝ.le (by positivity)]
  have hp : (n : ℝ) * (a * b) ≤ 32 := (sq_le_sq₀ (mul_nonneg hnℝ.le (mul_nonneg ha hb)) (by norm_num)).1 (by nlinarith only [mul_le_mul_of_nonneg_right hn2 (sq_nonneg (a * b)), hprod])
  exact hcount.trans ((le_div_iff₀ hnℝ).2 (by simpa only [mul_comm (a * b)] using hp))⟩

end
