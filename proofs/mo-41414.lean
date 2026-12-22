import OMAStatements.S_mo_41414
import Mathlib

namespace OMA.P_mo_41414
open OMA.S_mo_41414

theorem binom_one (n : Nat) : binomNat n 1 = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [binomNat, ih]; omega

theorem fwd_binom (c d : Nat) : ∀ j b t, d ≤ t →
    S_mo_41414.fwdDiff j (fun s => (binomNat (s - d + c) (b + j) : Int)) t = binomNat (t - d + c) b := by
  intro j
  induction j with
  | zero => intro b t _; rfl
  | succ j ih =>
    intro b t ht
    show S_mo_41414.fwdDiff j _ (t + 1) - S_mo_41414.fwdDiff j _ t = _
    have e : b + (j + 1) = (b + 1) + j := by omega
    rw [e, ih (b + 1) (t + 1) (by omega), ih (b + 1) t ht]
    have : t + 1 - d + c = (t - d + c) + 1 := by omega
    rw [this]
    simp [binomNat]

theorem fwd_sub (k : Nat) : ∀ (f g : Nat → Int) t,
    S_mo_41414.fwdDiff k (fun s => f s - g s) t = S_mo_41414.fwdDiff k f t - S_mo_41414.fwdDiff k g t := by
  induction k with
  | zero => intro f g t; rfl
  | succ k ih =>
    intro f g t
    show S_mo_41414.fwdDiff k _ (t + 1) - S_mo_41414.fwdDiff k _ t = (S_mo_41414.fwdDiff k f (t + 1) - S_mo_41414.fwdDiff k f t) -
      (S_mo_41414.fwdDiff k g (t + 1) - S_mo_41414.fwdDiff k g t)
    rw [ih, ih]; ring

theorem part1a (k d t : Nat) (h : d ≤ t) : S_mo_41414.fwdDiff k (hilbHyp (k + 1) d) t = (d : Int) := by
  have hf : hilbHyp (k + 1) d = fun s => (binomNat (s - 0 + (k + 1)) (1 + k) : Int) -
      (binomNat (s - d + (k + 1)) (1 + k) : Int) := by
    funext s
    simp only [hilbHyp, hilbPn, Nat.sub_zero]
    rw [Nat.add_comm 1 k]
  rw [hf, fwd_sub, fwd_binom (k + 1) 0 k 1 t (by omega), fwd_binom (k + 1) d k 1 t h,
    binom_one, binom_one]
  push_cast
  omega

end OMA.P_mo_41414

open OMA.S_mo_41414 OMA.P_mo_41414 in
/-- Forward differences of binomials, pigeonhole, and Hodge/adjunction inequalities via nlinarith. -/
theorem OMA.solution : type_of% @OMA.S_mo_41414.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k
    have hinj : ∀ d1 d2 : Nat, hilbHyp (k + 1) d1 = hilbHyp (k + 1) d2 → d1 = d2 := by
      intro d1 d2 h
      have h1 := part1a k d1 (d1 + d2) (by omega)
      have h2 := part1a k d2 (d1 + d2) (by omega)
      rw [h] at h1
      exact_mod_cast h1.symm.trans h2
    refine ⟨fun d t h => part1a k d t h, fun d1 d2 => ⟨hinj d1 d2, fun h => h ▸ rfl⟩, ?_⟩
    rintro N ⟨f, hf, hfi⟩
    have : Function.Injective (fun i : Nat => (⟨f i, Nat.lt_succ_of_le (hf i)⟩ : Fin (N + 1))) := by
      intro i j h
      simp only [Fin.mk.injEq] at h
      exact hfi i j (by rw [h])
    exact not_injective_infinite_finite _ this
  · intro NS inter H K IsCurve m N hH hodge hK
    have key : ∀ (Y : NS) (pa : Int),
          IsCurve Y → 1 ≤ inter H Y → inter H Y ≤ (N : Int) → 0 ≤ pa →
          2 * pa - 2 = inter Y Y + inter K Y →
          2 * inter H H * pa ≤
            2 * inter H H + (N : Int) * (N : Int) + (m : Int) * (N : Int) * inter H H := by
      intro Y pa hY h1 h2 _ hadj
      have hd := hodge Y
      have hk := hK Y hY
      have a1 : inter H H * inter K Y ≤ inter H H * ((m : Int) * inter H Y) :=
        mul_le_mul_of_nonneg_left hk hH.le
      have a2 : inter H H * ((m : Int) * inter H Y) ≤ inter H H * ((m : Int) * N) := by
        apply mul_le_mul_of_nonneg_left _ hH.le
        exact mul_le_mul_of_nonneg_left h2 (by positivity)
      have a3 : inter H Y * inter H Y ≤ (N : Int) * N := by nlinarith
      have : 2 * inter H H * pa = 2 * inter H H + inter H H * inter Y Y + inter H H * inter K Y := by
        have : 2 * pa = inter Y Y + inter K Y + 2 := by linarith
        calc 2 * inter H H * pa = inter H H * (2 * pa) := by ring
          _ = _ := by rw [this]; ring
      nlinarith
    refine ⟨key, ?_⟩
    rintro ⟨Y, pa, hc, hd, hp, hadj, hinj⟩
    set M := 2 * inter H H + (N : Int) * (N : Int) + (m : Int) * (N : Int) * inter H H
    have hbd : ∀ i, pa i ≤ M := by
      intro i
      have := key (Y i) (pa i) (hc i) (hd i).1 (hd i).2 (hp i) (hadj i)
      nlinarith [hp i]
    have hfin : (Set.range (fun i => (inter H (Y i), pa i))).Finite := by
      apply (Set.finite_Icc (1 : Int) N |>.prod (Set.finite_Icc (0 : Int) M)).subset
      rintro _ ⟨i, rfl⟩
      exact ⟨⟨(hd i).1, (hd i).2⟩, ⟨hp i, hbd i⟩⟩
    apply Set.infinite_range_of_injective _ hfin
    intro i j h
    simp only [Prod.mk.injEq] at h
    apply hinj
    rw [h.1, h.2]
  · refine ⟨?_, ?_⟩
    · intro p q hp hq
      refine ⟨?_, ?_, ?_⟩
      · simp only [quadInter]; positivity
      · intro D
        simp only [quadInter]
        nlinarith [sq_nonneg (p * D.2 - q * D.1)]
      · intro D h1 h2
        simp only [quadInter, quadCanonical]
        linarith
    · refine ⟨fun k => ((k : Int) + 1, -(k : Int)), fun k => -((k : Int) * ((k : Int) + 1)), ?_, ?_, ?_⟩
      · intro k; simp only [quadInter]; ring
      · intro k; simp only [quadInter, quadCanonical]; ring
      · intro i j h
        have h0 := congrFun h 0
        simp only [surfHilb, quadInter] at h0
        have : (i : Int) * (i + 1) = j * (j + 1) := by linarith
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with hl | hl
        · have : (i : Int) < j := by exact_mod_cast hl
          nlinarith
        · have : (j : Int) < i := by exact_mod_cast hl
          nlinarith
