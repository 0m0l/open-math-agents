import OMAStatements.S_mo_165567
import Mathlib

-- Problem: mo-165567
-- Upstream: https://mathoverflow.net/questions/165567
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_165567
namespace OMA.Aux_mo_165567

lemma sums {r : ℕ} (f : Fin r → ℤ) : sumFin f = ∑ i, f i := by
  induction r with
  | zero => simp [sumFin]
  | succ r ih => rw [sumFin, Fin.sum_univ_succ, ih]; rfl

lemma vanish {r : ℕ} (f : Fin r → ℤ) (h : ∑ i, f i * f i = 0) (i : Fin r) :
    f i = 0 := by
  have e := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (f j))).mp h i
    (Finset.mem_univ _)
  exact mul_self_eq_zero.mp e

lemma nz {r : ℕ} (v : VecLorentz r) (hv : v ≠ lZero r)
    (h : v.1 * v.1 = ∑ i, v.2 i * v.2 i) : v.1 ≠ 0 := by
  intro e
  rw [e, zero_mul] at h
  exact hv (Prod.ext e (funext (vanish v.2 h.symm)))

lemma mult (l : List ℕ) (h : ValidMults l) :
    0 < prodList l ∧ 0 ≤ multContrib l ∧ (0 < multContrib l ↔ l ≠ []) := by
  induction l with
  | nil => simp [prodList, multContrib]
  | cons a l ih =>
    rw [ValidMults] at h
    obtain ⟨hp, hc, _⟩ := ih h.2
    have ha : 0 < (a : ℤ) - 1 := by omega
    have hb : 0 < (a : ℤ) := by omega
    have ht := add_pos_of_pos_of_nonneg (mul_pos ha hp) (mul_nonneg hb.le hc)
    simp [prodList, multContrib, mul_pos hb hp, ht, ht.le]

end OMA.Aux_mo_165567
open OMA.Aux_mo_165567

theorem OMA.solution : type_of% @OMA.S_mo_165567.main := by
  refine ⟨?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ⟨rfl, rfl, ?_, rfl, ?_⟩, ?_, ?_, ?_⟩
  · intro r k f g m n hm hn eq hf hg ff gg kg
    simp only [lorentzDot, sums, sub_eq_zero] at ff gg kg ⊢
    have e : m * k.1 = n * f.1 := congrArg Prod.fst eq
    have d (i : Fin r) : m * k.2 i = n * f.2 i :=
      congrArg (fun v : VecLorentz r => v.2 i) eq
    have fg : f.1 * g.1 = ∑ i, f.2 i * g.2 i := by
      apply mul_left_cancel₀ hn.ne'
      rw [← mul_assoc, ← e, mul_assoc, kg, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [← mul_assoc, d, mul_assoc]
    have nf := nz f hf ff
    refine ⟨fg, ?_, nf, nz g hg gg, Prod.ext (mul_comm _ _) ?_⟩
    · have hp : 0 < m * (k.1 * f.1) := by
        rw [← mul_assoc, e, mul_assoc, ← sq]
        exact mul_pos hn (sq_pos_of_ne_zero nf)
      exact pos_of_mul_pos_right hp hm.le
    · let t := fun i => g.1 * f.2 i - f.1 * g.2 i
      have ht : ∑ i, t i * t i = 0 := by
        calc
          _ = ∑ i, (g.1 ^ 2 * (f.2 i * f.2 i) -
              (2 * g.1 * f.1) * (f.2 i * g.2 i) + f.1 ^ 2 * (g.2 i * g.2 i)) :=
            Finset.sum_congr rfl fun i _ => by unfold t; ring
          _ = 0 := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
              ← Finset.mul_sum, ← Finset.mul_sum, ← ff, ← fg, ← gg]
            ring
      exact funext fun i => sub_eq_zero.mp (vanish t ht i)
  · intro f
    cases f <;> simp [isSemistable, isAdditive]
  · intro f h
    cases f <;> simp_all [fiberEuler]
    omega
  · intro g c l h hg
    exact add_pos_of_pos_of_nonneg (mul_pos (by omega) (mult l h).1) (mult l h).2.1
  · intro c l h
    obtain ⟨hp, hc, he⟩ := mult l h
    cases c with
    | zero => simpa [kodairaCanonNum] using he
    | succ c =>
      exact iff_of_true (add_pos_of_pos_of_nonneg (mul_pos (by omega) hp) hc) (Or.inl (by omega))
  · intro c l h hc
    exact add_pos_of_pos_of_nonneg (mul_pos (by omega) (mult l h).1) (mult l h).2.1
  · intro l h
    simpa [kodairaCanonNum] using (mult l h).2.2
  · intro a b ha hb
    norm_num [kodairaCanonNum, prodList, multContrib]
    constructor
    · rintro hp rfl rfl
      norm_num at hp
    · intro h
      have hs : 4 < (a : ℤ) + b := by omega
      nlinarith [mul_nonneg (show 0 ≤ (a : ℤ) - 2 by omega) (show 0 ≤ (b : ℤ) - 2 by omega)]
  · exact ⟨(1, ![1, 0]), (1, ![0, 1]), by decide⟩
  · simp [isSemistable]
  · simp [isAdditive]
  · rintro u v ⟨_, _, h⟩
    have hp : 0 < k3PolyDvv u v := by
      unfold k3PolyDvv
      ring_nf
      positivity
    exact hp.ne' h
  · intro v
    unfold k3InfFiber k3InfFiberDv
    ring
  · decide
