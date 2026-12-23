import OMAStatements.S_mo_292055
import Mathlib

-- Problem: mo-292055
-- Upstream: https://mathoverflow.net/questions/292055
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_292055
open OMA.S_mo_292055

lemma sf (n : ℕ) (f : Fin n → ℤ) : sumFin n f = ∑ i, f i := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih => rw [sumFin, ih, Fin.sum_univ_castSucc f]

variable {m r : ℕ}

lemma comm (x y : NSVec m) : inter x y = inter y x := by
  simp only [inter, mul_comm]

lemma orth (H D : NSVec m) (hp : selfInter H > 0) (hz : inter H D = 0) :
    selfInter D ≤ 0 ∧ (selfInter D = 0 ↔ ∀ j, D j = 0) := by
  simp only [selfInter, inter, sf, ← pow_two] at *
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i : Fin m => H i.succ) (fun i => D i.succ)
  rw [← sub_eq_zero.mp hz, mul_pow] at cs
  have hn : ∀ i : Fin m, i ∈ Finset.univ → 0 ≤ D i.succ ^ 2 := fun _ _ => sq_nonneg _
  rcases (Finset.sum_nonneg hn).eq_or_lt with he|hl
  · rw [← he, mul_zero] at cs
    have h0 : D 0 = 0 := by
      by_contra h
      exact (not_lt_of_ge cs) (mul_pos (by
        have := Finset.sum_nonneg (s := Finset.univ)
          (fun i (_ : i ∈ (Finset.univ : Finset (Fin m))) => sq_nonneg (H i.succ))
        linarith) (sq_pos_of_ne_zero h))
    have hd : ∀ j, D j = 0 := by
      intro j
      refine Fin.cases h0 (fun i => ?_) j
      simpa using (Finset.sum_eq_zero_iff_of_nonneg hn).mp he.symm i (Finset.mem_univ _)
    simp [hd]
  · have hs := mul_lt_mul_of_pos_right (sub_pos.mp hp) hl
    have lt := lt_of_le_of_lt cs hs
    have h := lt_of_mul_lt_mul_left lt (sq_nonneg (H 0))
    refine ⟨(sub_neg.mpr h).le, ⟨fun e => False.elim ((sub_neg.mpr h).ne e), ?_⟩⟩
    intro hd
    simp [hd]

lemma lin (x y z : NSVec m) (a b : ℤ) :
    inter x (fun j => a * y j - b * z j) = a * inter x y - b * inter x z := by
  simp only [inter, sf, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum,
    mul_left_comm (x _)]
  ring

lemma indexBound (H D : NSVec m) (hp : selfInter H > 0) :
    inter H D * inter H D ≥ selfInter H * selfInter D := by
  let V : NSVec m := fun j => selfInter H * D j - inter H D * H j
  have hv : inter H V = 0 := by
    unfold V
    rw [lin, selfInter]
    ring
  have h := (orth H V hp hv).1
  change inter V V ≤ 0 at h
  rw [show inter V V = selfInter H * inter V D - inter H D * inter V H from
    lin V D H _ _, comm V H, hv, comm V D] at h
  unfold V at h
  rw [lin, comm D H] at h
  unfold selfInter at *
  exact sub_nonpos.mp (le_of_mul_le_mul_left (by simpa using h) hp)

lemma combo (x : NSVec m) (a : Fin r → ℤ) (C : Fin r → NSVec m) :
    inter x (linComb a C) = ∑ i, a i * inter x (C i) := by
  simp only [inter, linComb, sf, Finset.mul_sum, mul_sub, Finset.sum_sub_distrib,
    mul_left_comm (x _)]
  rw [Finset.sum_comm (s := Finset.univ (α := Fin m))]

lemma bound (S : GenTypeSurface m) (C : Fin r → NSVec m) (hc : IsNegTwoConfig S C) :
    IsZLinIndep C ∧ r ≤ m := by
  have hp : selfInter S.K > 0 := by
    rw [S.K_sq]
    have := S.m_le_eight
    omega
  have hk (a : Fin r → ℤ) : inter S.K (linComb a C) = 0 := by
    rw [combo]
    apply Finset.sum_eq_zero
    intro i _
    have h := (hc.1 i).1.1
    rw [(hc.1 i).2] at h
    rw [show inter S.K (C i) = 0 by omega, mul_zero]
  have nonpos (a : Fin r → ℤ) (ha : ∀ j : Fin m, linComb a C j.succ = 0) :
      ∀ i, a i ≤ 0 := by
    have hz : ∀ j, linComb a C j = 0 := by
      have ho := orth S.K _ hp (hk a)
      apply ho.2.mp
      exact le_antisymm ho.1 (by simp [selfInter, inter, sf, ha, mul_self_nonneg])
    let p := fun i => max (a i) 0
    let n := fun i => max (-a i) 0
    have he : linComb p C = linComb n C := by
      funext j
      have h := hz j
      have e : a = fun i => p i - n i := by
        funext i
        unfold p n
        omega
      rw [e] at h
      simpa only [linComb, sf, sub_mul, Finset.sum_sub_distrib, sub_eq_zero] using h
    have hnn : 0 ≤ selfInter (linComb p C) := by
      unfold selfInter
      conv_rhs => rhs; rw [he]
      rw [combo]
      apply Finset.sum_nonneg
      intro i _
      rw [comm, combo, Finset.mul_sum]
      apply Finset.sum_nonneg
      intro j _
      by_cases h : i = j
      · subst j
        rcases le_total (a i) 0 with h|h
        · simp [p, max_eq_right h]
        · simp [n, max_eq_right (neg_nonpos.mpr h)]
      exact mul_nonneg (le_max_right _ _)
        (mul_nonneg (le_max_right _ _) (hc.2 i j h))
    have ho := orth S.K _ hp (hk p)
    have hzero := ho.2.mp (le_antisymm ho.1 hnn)
    have hh : inter S.H (linComb p C) = 0 := by simp [inter, hzero, sf]
    rw [combo] at hh
    intro i
    by_contra! hi
    exact (Finset.sum_pos' (fun j _ => mul_nonneg (le_max_right (a j) 0)
      (hc.1 j).1.2.2.le) ⟨i, Finset.mem_univ _, mul_pos (lt_max_of_lt_left hi)
        (hc.1 i).1.2.2⟩).ne' hh
  have tail (a : Fin r → ℤ) (ha : ∀ j : Fin m, linComb a C j.succ = 0) :
      ∀ i, a i = 0 := by
    have hn := nonpos (fun i => -a i) (by
      intro j
      simpa [linComb, sf, Finset.sum_neg_distrib] using ha j)
    intro i
    exact le_antisymm (nonpos a ha i) (neg_nonpos.mp (hn i))
  refine ⟨fun a ha => tail a (fun j => ha _), ?_⟩
  have li : LinearIndependent ℤ (fun i (j : Fin m) => C i j.succ) := by
    apply Fintype.linearIndependent_iff.mpr
    intro a ha
    apply tail
    intro j
    simpa [linComb, sf, Finset.sum_apply] using congrFun ha j
  simpa [Module.finrank_pi] using li.fintype_card_le_finrank

def can (d : ℕ) : NSVec d := Fin.cons 3 (fun _ => 1)

lemma parity (x : ℤ) : Even (x * x - x) := by
  convert Int.even_mul_succ_self (x - 1) using 1
  ring

lemma characteristic (v : NSVec m) :
    ∃ t : ℤ, selfInter v - inter (can m) v = 2 * t := by
  have ht (d : ℕ) (f : Fin d → ℤ) :
      Even (sumFin d (fun i => f i * f i) - sumFin d f) := by
    induction d with
    | zero => simp [sumFin]
    | succ d ih =>
      rw [sumFin, sumFin, add_sub_add_comm]
      exact (ih (fun i => f i.castSucc)).add (parity _)
  have he : Even (v 0 * v 0 - 3 * v 0) := by
    rw [show v 0 * v 0 - 3 * v 0 = v 0 * v 0 - v 0 - (v 0 + v 0) by ring]
    exact (parity _).sub ⟨_, rfl⟩
  obtain ⟨t, h⟩ := he.sub (ht m (fun i => v i.succ))
  refine ⟨t, ?_⟩
  simp only [selfInter, inter, can, Fin.cons_zero, Fin.cons_succ, one_mul]
  linarith

def surface (d : ℕ) (hd : d ≤ 8) (H : NSVec d)
    (hs : selfInter H > 0) (hk : inter H (can d) > 0) : GenTypeSurface d where
  m_le_eight := hd
  K := can d
  H := H
  K_sq := by simp [selfInter, inter, can, sf]
  K_char := characteristic
  H_sq_pos := hs
  HK_pos := hk

def ample : NSVec 8 := ![100,8,7,6,5,4,3,2,1]

def eight := surface 8 (by decide) ample (by decide) (by decide)

def roots : Fin 8 → NSVec 8 :=
  ![![1,1,1,1,0,0,0,0,0],
    ![0,-1,1,0,0,0,0,0,0],
    ![0,0,-1,1,0,0,0,0,0],
    ![0,0,0,-1,1,0,0,0,0],
    ![0,0,0,0,-1,1,0,0,0],
    ![0,0,0,0,0,-1,1,0,0],
    ![0,0,0,0,0,0,-1,1,0],
    ![0,0,0,0,0,0,0,-1,1]]

lemma config : IsNegTwoConfig eight roots := by
  unfold IsNegTwoConfig IsSmoothRatCurve
  constructor
  · decide
  · decide

end OMA.Aux_mo_292055

open OMA.S_mo_292055 OMA.Aux_mo_292055

theorem OMA.solution : type_of% @OMA.S_mo_292055.main := by
  refine ⟨fun _ H D hp => ⟨indexBound H D hp, orth H D hp⟩, ?_, ⟨?_, ?_⟩,
    fun _ _ S C => bound S C, ?_, ?_⟩
  · intro m S C h
    obtain ⟨ha, hn, _⟩ := h
    omega
  · exact ⟨surface 0 (by decide) (can 0) (by decide) (by decide)⟩
  · intro S C
    have hn : selfInter C ≥ 0 := by
      simpa [selfInter, inter, sumFin] using mul_self_nonneg (C 0)
    refine ⟨?_, hn⟩
    rintro ⟨ha, hk, _⟩
    omega
  · intro k hk
    refine ⟨8, eight, fun i => roots (Fin.castLE hk i), fun i => config.1 _, ?_⟩
    intro i j hij
    apply config.2
    exact fun h => hij (Fin.ext (congrArg (@Fin.val 8) h))
  · refine ⟨surface 1 (by decide) (can 1) (by decide) (by decide),
      fun t => ![(t : ℤ), -((t : ℤ) + 2)], ?_⟩
    intro t
    simp [IsSmoothRatCurve, surface, selfInter, inter, sumFin, can, Fin.last]
    all_goals repeat' apply And.intro
    all_goals nlinarith
