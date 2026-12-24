import OMAStatements.S_mo_201815
import Mathlib

namespace OMA_H_S

theorem scale {N : ℕ} (u : (Fin N → ℝ) → ℝ) (c r : ℝ) (x₀ y : Fin N → ℝ) :
    (∑ i, deriv (deriv (fun s => c * u (x₀ + r • Function.update y i s))) (y i))
      = c * r^2 * ∑ i, deriv (deriv (fun s => u (Function.update (x₀ + r • y) i s))) ((x₀ + r • y) i) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  set g : ℝ → ℝ := fun t => u (Function.update (x₀ + r • y) i t) with hg
  have h1 : (fun s => c * u (x₀ + r • Function.update y i s)) = fun s => c * g (x₀ i + r * s) := by
    funext s
    simp only [hg]
    congr 2
    funext j
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  have key : ∀ (h : ℝ → ℝ) (d : ℝ), deriv (fun s => d * h (x₀ i + r * s)) = fun s => d * r * deriv h (x₀ i + r * s) := by
    intro h d
    funext s
    rw [deriv_const_mul_field]
    have := deriv_comp_mul_left r (fun z => h (x₀ i + z)) s
    rw [this, deriv_comp_const_add, smul_eq_mul, mul_assoc]
  rw [h1, key g c, key (deriv g) (c * r)]
  have : (x₀ + r • y) i = x₀ i + r * y i := by simp
  rw [this]
  ring

theorem radial {N : ℕ} (α : ℝ) (x : Fin N → ℝ) (hx : x ≠ 0) :
    (∑ i, deriv (deriv (fun s => (Real.sqrt (∑ j, (Function.update x i s j)^2)) ^ (-α))) (x i))
      = -(α * ((N:ℝ) - 2 - α) * (Real.sqrt (∑ j, (x j)^2)) ^ (-α) / ∑ j, (x j)^2) := by
  set Q := ∑ j, (x j)^2 with hQ
  have hQ0 : 0 < Q := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hx
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨j, Finset.mem_univ _, by
      have : x j ≠ 0 := by simpa using hj
      positivity⟩
  set β : ℝ := -α/2 with hβ
  have sq : ∀ a : ℝ, 0 ≤ a → (Real.sqrt a) ^ (-α) = a ^ β := by
    intro a ha
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ha]
    congr 1; rw [hβ]; ring
  have each : ∀ i, deriv (deriv (fun s => (Real.sqrt (∑ j, (Function.update x i s j)^2)) ^ (-α))) (x i)
      = 4 * β * (β-1) * Q^(β-2) * (x i)^2 + 2 * β * Q^(β-1) := by
    intro i
    set K := Q - (x i)^2 with hK
    have hs : ∀ s, (∑ j, (Function.update x i s j)^2) = s^2 + K := by
      intro s
      have h1 := Finset.add_sum_erase Finset.univ (fun j => (Function.update x i s j)^2) (Finset.mem_univ i)
      have h2 := Finset.add_sum_erase Finset.univ (fun j => (x j)^2) (Finset.mem_univ i)
      have h3 : ∑ j ∈ Finset.univ.erase i, (Function.update x i s j)^2 = ∑ j ∈ Finset.univ.erase i, (x j)^2 :=
        Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      simp only [Function.update_self] at h1
      rw [hK, hQ, ← h1, ← h2, h3]; ring
    have hf : (fun s => (Real.sqrt (∑ j, (Function.update x i s j)^2)) ^ (-α)) = fun s => (s^2+K)^β := by
      funext s
      rw [sq _ (Finset.sum_nonneg fun _ _ => sq_nonneg _), hs]
    have hx2 : (x i)^2 + K = Q := by rw [hK]; ring
    have hin : ∀ s : ℝ, HasDerivAt (fun s : ℝ => s^2+K) (2*s) s := by
      intro s
      simpa using (hasDerivAt_pow 2 s).add_const K
    have hev : ∀ᶠ s in nhds (x i), 0 < s^2+K := by
      have : ContinuousAt (fun s : ℝ => s^2+K) (x i) := (hin _).continuousAt
      exact this.eventually (lt_mem_nhds (show (0:ℝ) < (x i)^2+K by rw [hx2]; exact hQ0))
    have hd : deriv (fun s => (s^2+K)^β) =ᶠ[nhds (x i)] fun s => (2*s) * β * (s^2+K)^(β-1) := by
      filter_upwards [hev] with s h
      exact ((hin s).rpow_const (Or.inl h.ne')).deriv
    rw [hf, hd.deriv_eq]
    have h2 : HasDerivAt (fun s => (2*s) * β * (s^2+K)^(β-1))
        (2 * β * ((x i)^2+K)^(β-1) + (2*x i) * β * ((2*x i) * (β-1) * ((x i)^2+K)^(β-1-1))) (x i) := by
      have a : HasDerivAt (fun s : ℝ => (2*s) * β) (2*β) (x i) := by
        simpa using ((hasDerivAt_id (x i)).const_mul 2).mul_const β
      exact a.mul ((hin (x i)).rpow_const (Or.inl (by rw [hx2]; exact hQ0.ne')))
    rw [h2.deriv, hx2, show β-1-1 = β-2 by ring]
    ring
  simp only [each]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← hQ, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, sq Q hQ0.le]
  have e1 : Q^(β-2) = Q^β / Q^2 := by
    rw [Real.rpow_sub hQ0, Real.rpow_two]
  have e2 : Q^(β-1) = Q^β / Q := by
    rw [Real.rpow_sub hQ0, Real.rpow_one]
  rw [e1, e2, hβ]
  field_simp
  ring

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_201815.main := by
  intro N normSq lap
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p u x₀ y _ _ r v h
    have e : lap v y = r^2 * lap u (x₀ + r • y) := by
      have := OMA_H_S.scale u 1 r x₀ y
      simp only [one_mul] at this
      exact this
    rw [e, show v y = u (x₀ + r • y) from rfl, ← mul_neg, h]
    ring
  · intro x₀ y hx hy r
    have hX : 0 < normSq x₀ := by
      obtain ⟨j, hj⟩ := Function.ne_iff.1 hx
      exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨j, Finset.mem_univ _, by
        have : x₀ j ≠ 0 := by simpa using hj
        positivity⟩
    have hr : 0 < r := by
      have := Real.sqrt_pos.2 hX
      simp only [r]; positivity
    have h4 : normSq x₀ = 4 * r^2 := by
      simp only [r, div_pow, Real.sq_sqrt hX.le]; ring
    set S := ∑ i, x₀ i * y i with hS
    have hq : normSq (x₀ + r • y) = normSq x₀ + 2 * r * S + r^2 * normSq y := by
      simp only [normSq, hS, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hcs : S^2 ≤ normSq x₀ * normSq y := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    have hY : 0 ≤ normSq y := Finset.sum_nonneg fun _ _ => sq_nonneg _
    set t := Real.sqrt (normSq y) with ht
    have ht2 : t^2 = normSq y := Real.sq_sqrt hY
    have ht0 : 0 ≤ t := Real.sqrt_nonneg _
    have ht1 : t < 1 := by nlinarith
    have hS2 : |S| ≤ 2 * r * t := by
      refine abs_le_of_sq_le_sq ?_ (by positivity)
      rw [h4, ← ht2] at hcs
      nlinarith
    obtain ⟨a, b⟩ := abs_le.1 hS2
    have r2 : 0 < r^2 := by positivity
    have l : r^2 < normSq (x₀ + r • y) := by
      rw [hq, h4, ← ht2]
      have : 1 < (2-t)^2 := by nlinarith
      nlinarith [mul_lt_mul_of_pos_left this r2, mul_le_mul_of_nonneg_left a hr.le]
    have u : normSq (x₀ + r • y) < 9 * r^2 := by
      rw [hq, h4, ← ht2]
      have : (2+t)^2 < 9 := by nlinarith
      nlinarith [mul_lt_mul_of_pos_left this r2, mul_le_mul_of_nonneg_left b hr.le]
    have q0 := r2.trans l
    constructor
    · rw [lt_div_iff₀ q0]; linarith
    · rw [div_lt_one q0]; exact l
  · intro p r u y hr _ w h
    have e : lap w y = r^2 * lap u (r • y) := by
      have := OMA_H_S.scale u 1 r 0 y
      simp only [one_mul, zero_add] at this
      exact this
    have n : normSq (r • y) = r^2 * normSq y := by
      simp only [normSq, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, mul_pow]
    rw [e, show w y = u (r • y) from rfl, ← mul_neg, h, n, ← mul_div_assoc,
      mul_div_mul_left _ _ (pow_ne_zero 2 hr.ne')]
  · intro p r u y hp hr hu _ w h
    have e : lap w y = r ^ (2 / (p - 1)) * r^2 * lap u (r • y) := by
      have := OMA_H_S.scale u (r ^ (2 / (p - 1))) r 0 y
      simp only [zero_add] at this
      exact this
    rw [e, show w y = r ^ (2 / (p - 1)) * u (r • y) from rfl, ← mul_neg, h,
      Real.mul_rpow (Real.rpow_nonneg hr.le _) hu, ← Real.rpow_mul hr.le,
      ← Real.rpow_two, ← Real.rpow_add hr]
    have : p - 1 ≠ 0 := by linarith
    congr 2
    field_simp
    ring
  · intro α hN
    refine ⟨?_, ?_, ?_⟩
    · intro x hx U
      have := OMA_H_S.radial α x hx
      show -(lap U x) = _
      rw [show lap U x = _ from this, neg_neg]
    · nlinarith [sq_nonneg (α - ((N:ℝ)-2)/2)]
    · constructor
      · intro h
        have : (α - ((N:ℝ)-2)/2)^2 = 0 := by nlinarith
        have := pow_eq_zero_iff (n := 2) two_ne_zero |>.1 this
        linarith
      · intro h; rw [h]; ring
  · intro p hN hp α C U
    have hN3 : (3:ℝ) ≤ N := by exact_mod_cast hN
    have hN2 : (0:ℝ) < N - 2 := by linarith
    rw [div_lt_iff₀ hN2] at hp
    have hp1 : 0 < p - 1 := by
      by_contra hc
      nlinarith
    have hα : 0 < α := div_pos two_pos hp1
    have hα2 : α < N - 2 := by
      simp only [α]; rw [div_lt_iff₀ hp1]; nlinarith
    have hk : 0 < α * ((N:ℝ) - 2 - α) := mul_pos hα (by linarith)
    have hC : 0 < C := Real.rpow_pos_of_pos hk _
    refine ⟨hC, fun x hx => ?_⟩
    have hQ : 0 < normSq x := by
      obtain ⟨j, hj⟩ := Function.ne_iff.1 hx
      exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨j, Finset.mem_univ _, by
        have : x j ≠ 0 := by simpa using hj
        positivity⟩
    have hs := Real.sqrt_pos.2 hQ
    refine ⟨mul_pos hC (Real.rpow_pos_of_pos hs _), ?_⟩
    have e : lap U x = C * lap (fun z => (Real.sqrt (normSq z)) ^ (-α)) x := by
      have := OMA_H_S.scale (fun z => (Real.sqrt (normSq z)) ^ (-α)) C 1 0 x
      simp only [zero_add, one_smul, one_pow, mul_one] at this
      exact this
    have r := OMA_H_S.radial α x hx
    have Cp : C^p = C * (α * ((N:ℝ) - 2 - α)) := by
      have h1 : C^(p-1) = α * ((N:ℝ) - 2 - α) := by
        simp only [C]
        rw [← Real.rpow_mul hk.le, one_div_mul_cancel hp1.ne', Real.rpow_one]
      rw [← h1]
      conv_rhs => lhs; rw [← Real.rpow_one C]
      rw [← Real.rpow_add hC]; congr 1; ring
    have Up : ((Real.sqrt (normSq x)) ^ (-α))^p = (Real.sqrt (normSq x)) ^ (-α) / normSq x := by
      have : -α * p = -α - 2 := by
        simp only [α]; field_simp; ring
      rw [← Real.rpow_mul hs.le, this, Real.rpow_sub hs, Real.rpow_two, Real.sq_sqrt hQ.le]
    rw [e, show lap (fun z => (Real.sqrt (normSq z)) ^ (-α)) x = _ from r,
      show U x = C * (Real.sqrt (normSq x)) ^ (-α) from rfl,
      Real.mul_rpow hC.le (Real.rpow_nonneg hs.le _), Cp, Up]
    ring
  · intro p hN hp α
    have hN3 : (3:ℝ) ≤ N := by exact_mod_cast hN
    have hN2 : (0:ℝ) < N - 2 := by linarith
    have hp1 : 0 < p - 1 := by linarith
    have e : 2 * α + 2 = (2*p+2)/(p-1) := by
      simp only [α]; field_simp; ring
    rw [e, lt_div_iff₀ hN2, lt_div_iff₀ hp1, div_lt_iff₀ hN2, div_lt_iff₀ hp1]
    constructor <;> constructor <;> intro h <;> nlinarith
