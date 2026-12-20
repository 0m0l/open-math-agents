import OMAStatements.S_mo_476732
import Mathlib

-- Problem: mo-476732
-- Upstream: https://mathoverflow.net/questions/476732
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

noncomputable section


namespace OMA.Aux_mo_476732
open OMA.S_mo_476732

lemma vanishes (p x : ℝ) (h : ∀ n : ℤ, 0 ≤ p + n • x) : x = 0 := by
  by_contra hx
  obtain ⟨n, hn⟩ := exists_nat_gt (p / |x|)
  have ht := (div_lt_iff₀ (abs_pos.mpr hx)).mp hn
  rcases lt_or_gt_of_ne hx with hl | hl
  · rw [abs_of_neg hl] at ht
    have hh := h n
    simp only [zsmul_eq_mul, Int.cast_natCast] at hh
    linarith
  · rw [abs_of_pos hl] at ht
    have hh := h (-↑n)
    simp only [zsmul_eq_mul, Int.cast_neg, Int.cast_natCast] at hh
    linarith

lemma detect (x : ℝ) (h : ∀ t : ℝ, ((x*t : ℝ) : UnitAddCircle) = 0) : x = 0 := by
  by_contra hx
  have hh := h (1/2/x)
  rw [mul_div_cancel₀ _ hx] at hh
  have he := (AddCircle.coe_eq_zero_iff_of_mem_Ico (p := (1:ℝ))
    (a := (1:ℝ)/2) (by constructor <;> norm_num)).mp hh
  norm_num at he

def line (a : ℝ) : AddSubgroup Phase where
  carrier := {w | w.1 = 0 ∧ w.2.2.2 = a * w.2.2.1}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨hx, ex⟩ ⟨hy, ey⟩
    simp [hx, hy, ex, ey, mul_add]
  neg_mem' := by
    rintro x ⟨hx, ex⟩
    simp [hx, ex]

lemma lag (a : ℝ) : lagrangian (line a) := by
  intro p
  constructor
  · intro h
    have hp := h (0,1,0,0) ⟨rfl, by simp⟩
    simp [omega] at hp
    have he : p.2.2.1 * a - p.2.2.2 = 0 := by
      apply detect
      intro t
      have ht := h (0,0,t,a*t) ⟨rfl,rfl⟩
      simp [omega] at ht
      rw [sub_mul, mul_assoc]
      exact ht
    exact ⟨hp, by linarith⟩
  · rintro ⟨hp,ep⟩ q ⟨hq,eq⟩
    have hz : p.2.2.1 * q.2.2.2 - p.2.2.2 * q.2.2.1 = 0 := by
      rw [ep,eq]
      ring
    simp [omega,hp,hq,hz]

end OMA.Aux_mo_476732

open OMA.S_mo_476732 OMA.Aux_mo_476732

theorem OMA.solution : type_of% @OMA.S_mo_476732.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro L hl p h
    have hz (w : Phase) (hw : w ∈ L) : w.2.2.2 = 0 :=
      vanishes p.2.2.2 _ (fun n => (h _ (L.zsmul_mem hw n)).2)
    have hm : (0,0,-p.2.2.1-1,0) ∈ L := by
      apply (hl _).mp
      intro q hq
      simp [omega, hz q hq]
    have ht := (h _ hm).1
    simp only [Prod.snd_add, Prod.fst_add] at ht
    linarith
  · intro a
    refine ⟨line a, lag a, fun _ => Iff.rfl, fun b => ⟨?_, ?_⟩⟩
    · intro h
      have ht := h (0,0,1,a) ⟨rfl, by simp⟩
      simpa using ht.symm
    · rintro rfl w hw
      exact hw.2
  · intro μ _
    constructor
    · rintro ⟨p,q,hc,hn,hq,hf⟩
      have h00 : q 0 0 = 0 := by
        have h := hq 0 0 0 0
        simp only [add_zero, sub_zero] at h
        linarith
      have h0 (z : UnitAddCircle) : q 0 z = 0 := by
        obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
          (hc 0).continuousOn
        have h := hq 0 0 x z
        rw [add_zero, sub_zero] at h
        have bound (t) : q 0 t ≤ q 0 x := hx (Set.mem_univ t)
        linarith [bound (x+z), bound (x-z), hn 0 z]
      have hcst (n : ℤ) (z : UnitAddCircle) : q n z = q n 0 := by
        obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
          (hc n).continuousOn
        have he (y : UnitAddCircle) : q n y = q n x := by
          have h := hq n 0 x (y-x)
          rw [add_zero, sub_zero, add_sub_cancel, h0] at h
          have bound (t) : q n t ≤ q n x := hx (Set.mem_univ t)
          linarith [bound y, bound (x-(y-x))]
        exact (he z).trans (he 0).symm
      refine ⟨p,q 1 0,hn 1 0,?_⟩
      intro n z
      have recu (k : ℤ) : q (k+1) 0 + q (k-1) 0 = 2*q k 0 + 2*q 1 0 := by
        simpa using hq k 1 0 0
      let P (k : ℤ) := q k 0 = q 1 0 * (k:ℝ)^2
      have hp : P n ∧ P (n+1) := by
        induction n using Int.induction_on with
        | zero => simp [P,h00]
        | succ k ih =>
          refine ⟨ih.2, ?_⟩
          have h := recu (↑k+1)
          rw [add_sub_cancel_right] at h
          unfold P at *
          push_cast at *
          linarith [ih.1, ih.2]
        | pred k ih =>
          rw [sub_add_cancel]
          refine ⟨?_, ih.1⟩
          have h := recu (-↑k)
          unfold P at *
          push_cast at *
          linarith [ih.1, ih.2]
      rw [hf, hcst, show q n 0 = _ from hp.1]
    · rintro ⟨p,a,ha,hf⟩
      refine ⟨p,fun n _ => a * (n:ℝ)^2, fun _ => continuous_const,
        fun _ _ => mul_nonneg ha (sq_nonneg _), ?_, hf⟩
      intro n m z w
      push_cast
      ring
