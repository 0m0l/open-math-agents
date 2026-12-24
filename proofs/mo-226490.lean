import OMAStatements.S_mo_226490
import Mathlib

namespace OMA_H_S
open OMA.S_mo_226490

lemma root {m : ℕ} (c e : Fin m → ℝ) (he : ∀ i, 0 < e i) (hc : ∀ i, 0 ≤ c i) (j : Fin m) (hj : 0 < c j) :
    ∃! t : ℝ, 0 < t ∧ ∑ i, (t ^ (e i))^2 * c i = 1 := by
  set f : ℝ → ℝ := fun t => ∑ i, (t ^ (e i))^2 * c i with hf
  have mono : StrictMonoOn f (Set.Ici 0) := by
    intro x hx y hy hxy
    have hx0 : (0:ℝ) ≤ x := hx
    apply Finset.sum_lt_sum
    · intro i _
      have := Real.rpow_le_rpow hx0 hxy.le (he i).le
      have h0 := Real.rpow_nonneg hx0 (e i)
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 this 2) (hc i)
    · refine ⟨j, Finset.mem_univ _, ?_⟩
      have := Real.rpow_lt_rpow hx0 hxy (he j)
      have h0 := Real.rpow_nonneg hx0 (e j)
      exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ this h0 two_ne_zero) hj
  have cont : Continuous f := by
    apply continuous_finset_sum
    intro i _
    exact ((Real.continuous_rpow_const (he i).le).pow 2).mul continuous_const
  have f0 : f 0 = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [Real.zero_rpow (he i).ne']
    ring
  set T : ℝ := (Real.sqrt (c j)⁻¹) ^ (e j)⁻¹ with hT
  have T0 : 0 ≤ T := Real.rpow_nonneg (Real.sqrt_nonneg _) _
  have fT : 1 ≤ f T := by
    have h1 : (T ^ (e j))^2 * c j = 1 := by
      rw [hT, Real.rpow_inv_rpow (Real.sqrt_nonneg _) (he j).ne', Real.sq_sqrt (inv_nonneg.2 hj.le),
        inv_mul_cancel₀ hj.ne']
    rw [← h1]
    exact Finset.single_le_sum (f := fun i => (T ^ (e i))^2 * c i)
      (fun i _ => mul_nonneg (sq_nonneg _) (hc i)) (Finset.mem_univ j)
  obtain ⟨t, ht, ht1⟩ := intermediate_value_Icc T0 cont.continuousOn
    (show (1:ℝ) ∈ Set.Icc (f 0) (f T) from ⟨by rw [f0]; exact zero_le_one, fT⟩)
  have tpos : 0 < t := by
    rcases ht.1.lt_or_eq with h | h
    · exact h
    · rw [← h, f0] at ht1
      exact absurd ht1 zero_ne_one
  refine ⟨t, ⟨tpos, ht1⟩, ?_⟩
  rintro s ⟨spos, hs⟩
  exact mono.injOn (Set.mem_Ici.2 spos.le) (Set.mem_Ici.2 tpos.le) (hs.trans ht1.symm)

lemma nsq (t x : ℝ) (ht : 0 ≤ t) (w : ℂ) : ‖((t ^ x : ℝ) : ℂ) * w‖^2 = (t^x)^2 * ‖w‖^2 := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht _), mul_pow]

lemma part1 {n : ℕ} (a : Fin (n+1) → ℕ) (ha : ∀ i, 0 < a i) (z : Fin (n+1) → ℂ) (hz : inLink a z) :
    tail z ≠ 0 ∧ ∃! w : Fin n → ℂ, onUnitSphere w ∧ isWeightedProj a z w := by
  have h1 : tail z ≠ 0 := by
    intro h
    have h' : ∀ i : Fin n, z i.succ = 0 := fun i => congrFun h i
    obtain ⟨hb, hs⟩ := hz
    unfold brieskornZero at hb
    unfold onUnitSphere at hs
    rw [Fin.sum_univ_succ] at hb hs
    simp [h', fun i : Fin n => zero_pow (M₀ := ℂ) (ha i.succ).ne'] at hb hs
    rw [hb.1] at hs
    simp at hs
  refine ⟨h1, ?_⟩
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h1
  have hj' : 0 < ‖z j.succ‖^2 := pow_pos (norm_pos_iff.2 hj) 2
  obtain ⟨s, ⟨spos, hs⟩, uniq⟩ := root (fun i : Fin n => ‖z i.succ‖^2) (fun i => (a i.succ : ℝ)⁻¹)
    (fun i => inv_pos.2 (Nat.cast_pos.2 (ha _))) (fun i => sq_nonneg _) j hj'
  have key : ∀ (t : ℝ), 0 < t → ∀ x : ℝ, (((t⁻¹) ^ x : ℝ) : ℂ) * ((t ^ x : ℝ) : ℂ) = 1 := by
    intro t ht x
    rw [← Complex.ofReal_mul, Real.inv_rpow ht.le, inv_mul_cancel₀ (Real.rpow_pos_of_pos ht _).ne',
      Complex.ofReal_one]
  refine ⟨fun i => ((s ^ (a i.succ : ℝ)⁻¹ : ℝ) : ℂ) * z i.succ, ⟨?_, s⁻¹, inv_pos.2 spos, ?_⟩, ?_⟩
  · unfold onUnitSphere
    simp only [nsq _ _ spos.le]
    exact hs
  · intro i
    simp only
    rw [← mul_assoc, key s spos, one_mul]
  · rintro w ⟨hw, t, tpos, ht⟩
    have e : ∀ i : Fin n, w i = (((t⁻¹) ^ (a i.succ : ℝ)⁻¹ : ℝ) : ℂ) * z i.succ := by
      intro i
      rw [ht i, ← mul_assoc, key t tpos, one_mul]
    have : t⁻¹ = s := by
      apply uniq
      refine ⟨inv_pos.2 tpos, ?_⟩
      unfold onUnitSphere at hw
      simp only [e, nsq _ _ (inv_pos.2 tpos).le] at hw
      exact hw
    funext i
    rw [e i, this]

lemma part3 {n : ℕ} (a : Fin (n+1) → ℕ) (hn : 1 ≤ n) (ha : ∀ i, 0 < a i) (w : Fin n → ℂ) (hw : onUnitSphere w) :
    (∃ z : Fin (n + 1) → ℂ, inLink a z ∧ isWeightedProj a z w) ∧ (brieskornZero (tailExp a) w → ∀ z1 z2 : Fin (n + 1) → ℂ, inLink a z1 → isWeightedProj a z1 w → inLink a z2 → isWeightedProj a z2 w → z1 = z2) ∧ (¬brieskornZero (tailExp a) w → ∃ z0 : Fin (n + 1) → ℂ, inLink a z0 ∧ isWeightedProj a z0 w ∧ z0 0 ≠ 0 ∧ ∀ z : Fin (n + 1) → ℂ, inLink a z → isWeightedProj a z w → ∃ ζ : ℂ, ζ ^ a 0 = 1 ∧ z = deckAct ζ z0) := by
  set C : ℂ := ∑ i : Fin n, w i ^ a i.succ with hC
  have a0 := ha 0
  have pw : ∀ t : ℝ, 0 < t → ∀ i : Fin n, (((t ^ (a i.succ : ℝ)⁻¹ : ℝ) : ℂ) * w i) ^ a i.succ = (t:ℂ) * w i ^ a i.succ := by
    intro t ht i
    rw [mul_pow, ← Complex.ofReal_pow, Real.rpow_inv_natCast_pow ht.le (ha _).ne']
  obtain ⟨j, hj⟩ : ∃ j, w j ≠ 0 := by
    by_contra h
    push Not at h
    unfold onUnitSphere at hw
    simp [h] at hw
  set c : Fin (n+1) → ℝ := Fin.cons ((‖C‖ ^ (a 0 : ℝ)⁻¹)^2) (fun i => ‖w i‖^2) with hc
  obtain ⟨t, ⟨tpos, ht⟩, uniq⟩ := root c (fun i => (a i : ℝ)⁻¹)
    (fun i => inv_pos.2 (Nat.cast_pos.2 (ha _))) (fun i => by
      refine Fin.cases ?_ (fun k => ?_) i
      · simp only [hc, Fin.cons_zero]; positivity
      · simp only [hc, Fin.cons_succ]; positivity) j.succ (by
      simp only [hc, Fin.cons_succ]; exact pow_pos (norm_pos_iff.2 hj) 2)
  have sph : ∀ (s : ℝ), 0 < s → ∀ z : Fin (n+1) → ℂ, z 0 ^ a 0 = -(s:ℂ) * C →
      (∀ i : Fin n, z i.succ = ((s ^ ((a i.succ : ℝ)⁻¹) : ℝ) : ℂ) * w i) →
      ∑ i, ‖z i‖^2 = ∑ i, (s ^ ((a i : ℝ)⁻¹))^2 * c i := by
    intro s spos z h0 hs
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    congr 1
    · have : ‖z 0‖ ^ a 0 = s * ‖C‖ := by
        rw [← norm_pow, h0, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg spos.le]
      have : ‖z 0‖ = (s * ‖C‖) ^ (a 0 : ℝ)⁻¹ := by
        rw [← this, Real.pow_rpow_inv_natCast (norm_nonneg _) a0.ne']
      rw [this, Real.mul_rpow spos.le (norm_nonneg _), mul_pow]
      simp only [hc, Fin.cons_zero]
    · apply Finset.sum_congr rfl
      intro i _
      rw [hs i, nsq _ _ spos.le]
      simp only [hc, Fin.cons_succ]
  have bz : ∀ (s : ℝ), 0 < s → ∀ z : Fin (n+1) → ℂ,
      (∀ i : Fin n, z i.succ = ((s ^ ((a i.succ : ℝ)⁻¹) : ℝ) : ℂ) * w i) →
      (brieskornZero a z ↔ z 0 ^ a 0 = -(s:ℂ) * C) := by
    intro s spos z hs
    unfold brieskornZero
    rw [Fin.sum_univ_succ]
    have : ∑ i : Fin n, z i.succ ^ a i.succ = (s:ℂ) * C := by
      rw [hC, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => by rw [hs i, pw s spos])
    rw [this, neg_mul]
    exact add_eq_zero_iff_eq_neg
  have fib : ∀ z, inLink a z → isWeightedProj a z w → z 0 ^ a 0 = -(t:ℂ) * C ∧
      (∀ i : Fin n, z i.succ = ((t ^ ((a i.succ : ℝ)⁻¹) : ℝ) : ℂ) * w i) := by
    rintro z ⟨hb, hs⟩ ⟨s, spos, h⟩
    have h0 := (bz s spos z h).1 hb
    have : s = t := uniq s ⟨spos, (sph s spos z h0 h).symm.trans hs⟩
    subst this
    exact ⟨h0, h⟩
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (-(t:ℂ) * C) a0
  set z0 : Fin (n+1) → ℂ := Fin.cons x (fun i => ((t ^ ((a i.succ : ℝ)⁻¹) : ℝ) : ℂ) * w i) with hz0
  have z00 : z0 0 = x := by simp [hz0]
  have z0s : ∀ i : Fin n, z0 i.succ = ((t ^ ((a i.succ : ℝ)⁻¹) : ℝ) : ℂ) * w i := by
    intro i; simp [hz0]
  have L : inLink a z0 := by
    refine ⟨(bz t tpos z0 z0s).2 (by rw [z00]; exact hx), ?_⟩
    unfold onUnitSphere
    rw [sph t tpos z0 (by rw [z00]; exact hx) z0s]
    exact ht
  have P : isWeightedProj a z0 w := ⟨t, tpos, z0s⟩
  refine ⟨⟨z0, L, P⟩, ?_, ?_⟩
  · intro hb z1 z2 l1 p1 l2 p2
    have hC0 : C = 0 := hb
    obtain ⟨h1, s1⟩ := fib z1 l1 p1
    obtain ⟨h2, s2⟩ := fib z2 l2 p2
    rw [hC0, mul_zero] at h1 h2
    funext i
    refine Fin.cases ?_ (fun k => ?_) i
    · rw [eq_zero_of_pow_eq_zero h1, eq_zero_of_pow_eq_zero h2]
    · rw [s1, s2]
  · intro hb
    have hC0 : C ≠ 0 := hb
    have x0 : x ≠ 0 := by
      intro h
      rw [h, zero_pow a0.ne'] at hx
      exact mul_ne_zero (neg_ne_zero.2 (Complex.ofReal_ne_zero.2 tpos.ne')) hC0 hx.symm
    refine ⟨z0, L, P, by rw [z00]; exact x0, ?_⟩
    intro z l p
    obtain ⟨h1, s1⟩ := fib z l p
    refine ⟨z 0 / x, ?_, ?_⟩
    · rw [div_pow, h1, ← hx, div_self (pow_ne_zero _ x0)]
    · funext i
      refine Fin.cases ?_ (fun k => ?_) i
      · simp only [deckAct, Fin.cons_zero, z00]
        rw [div_mul_cancel₀ _ x0]
      · simp only [deckAct, Fin.cons_succ, tail]
        rw [s1, z0s]

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_226490.main := by
  open OMA.S_mo_226490 OMA_H_S in
  refine ⟨fun n a hn ha => ⟨fun z hz => part1 a ha z hz, ?_, fun w hw => part3 a hn ha w hw, ?_, ?_⟩, ?_⟩
  · intro ζ z w hζ hn1
    constructor
    · rintro ⟨hb, hs⟩
      constructor
      · unfold brieskornZero at hb ⊢
        rw [Fin.sum_univ_succ] at hb ⊢
        simpa [deckAct, tail, mul_pow, hζ] using hb
      · unfold onUnitSphere at hs ⊢
        rw [Fin.sum_univ_succ] at hs ⊢
        simpa [deckAct, tail, hn1] using hs
    · rintro ⟨t, tpos, h⟩
      exact ⟨t, tpos, fun i => by simpa [deckAct, tail] using h i⟩
  · intro z hz
    have key : ∀ i, (Complex.I * ((a i : ℝ)⁻¹ : ℂ) * z i * star (z i)).im = (a i : ℝ)⁻¹ * ‖z i‖^2 := by
      intro i
      rw [mul_assoc, Complex.star_def, Complex.mul_conj, Complex.sq_norm]
      simp [Complex.mul_im, Complex.mul_re, ← Complex.ofReal_natCast, ← Complex.ofReal_inv]
    unfold contactForm
    simp only [key]
    obtain ⟨j, hj⟩ : ∃ j, z j ≠ 0 := by
      by_contra h
      push Not at h
      unfold onUnitSphere at hz
      simp [h] at hz
    refine Finset.sum_pos' (fun i _ => by positivity) ⟨j, Finset.mem_univ _, ?_⟩
    exact mul_pos (inv_pos.2 (Nat.cast_pos.2 (ha j))) (pow_pos (norm_pos_iff.2 hj) 2)
  · intro ζ hζ z v
    unfold contactForm
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    congr 1
    have : ζ * star ζ = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ]; simp
    simp only [deckAct, Fin.cons_zero, star_mul']
    rw [mul_mul_mul_comm, this, one_mul]
  · intro q r hq hr w hw
    have ha : ∀ i : Fin 3, 0 < (![2, q, r] : Fin 3 → ℕ) i := by
      intro i; fin_cases i <;> simp [hq, hr]
    have te : tailExp ![2, q, r] = ![q, r] := by
      funext i; fin_cases i <;> rfl
    obtain ⟨_, h2, h3⟩ := part3 ![2, q, r] (by norm_num) ha w hw
    rw [te] at h2 h3
    refine ⟨h2, fun hb => ?_⟩
    obtain ⟨z0, l, p, ne, all⟩ := h3 hb
    refine ⟨z0, l, p, ?_, ?_⟩
    · intro h
      have := congrFun h 0
      simp only [deckAct, Fin.cons_zero, neg_one_mul] at this
      exact ne (CharZero.neg_eq_self_iff.1 this)
    · intro z lz pz
      obtain ⟨ζ, hζ, e⟩ := all z lz pz
      have : ζ^2 = 1 := by simpa using hζ
      rcases sq_eq_one_iff.1 this with h | h
      · left
        rw [e, h]
        funext i
        refine Fin.cases ?_ (fun k => ?_) i
        · simp [deckAct]
        · simp [deckAct, tail]
      · right; rw [e, h]
