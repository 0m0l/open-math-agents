import OMAStatements.S_mo_369136
import Mathlib

-- Problem: mo-369136
-- Upstream: https://mathoverflow.net/questions/369136
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_369136
namespace OMA.Aux_mo_369136

lemma monoFact {a b : ℕ} (h : a ≤ b) : natFact a ∣ natFact b := by
  induction h with
  | refl => exact dvd_refl _
  | step _ ih => rw [natFact]; exact dvd_mul_of_dvd_right ih _

lemma blocks (p q : ℕ) (hp : 2 ≤ p) :
    p ^ q * natFact q ∣ natFact (p * q) := by
  induction q with
  | zero => simp [natFact]
  | succ q ih =>
    rw [pow_succ, natFact, show p ^ q * p * ((q+1) * natFact q) =
      p * (q+1) * (p ^ q * natFact q) by ring]
    have e : p * (q+1) = p*q + (p-1) + 1 := by rw [Nat.mul_succ]; omega
    conv => rhs; rw [e, natFact]
    rw [← e]
    exact mul_dvd_mul_left _ (ih.trans (monoFact (by omega)))

lemma core (p k : ℕ) (hp : 2 ≤ p) :
    (p - 1) * legVal p k + digitSum p k = k ∧
    p ^ legVal p k ∣ natFact k ∧ (0 < k → 1 ≤ digitSum p k) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : 0 < k
    · obtain ⟨he, hd, hs⟩ := ih (k/p) (Nat.div_lt_self hk (by omega))
      rw [legVal, digitSum, if_pos ⟨hp,hk⟩, if_pos ⟨hp,hk⟩]
      have hm := Nat.mod_add_div k p
      refine ⟨?_, ?_, ?_⟩
      · rw [mul_add, Nat.sub_mul, one_mul]
        have := Nat.mul_le_mul_right (k/p) hp
        omega
      · rw [pow_add]
        exact (mul_dvd_mul_left _ hd).trans
          ((blocks p (k/p) hp).trans (monoFact (Nat.mul_div_le k p)))
      · by_cases hz : k/p = 0
        · rw [hz, mul_zero] at hm
          omega
        · omega
    · have : k = 0 := by omega
      subst k
      rw [legVal, digitSum]
      simp

lemma power (r : ℕ) : legVal 2 (2 ^ r) = 2 ^ r - 1 := by
  induction r with
  | zero => rw [pow_zero, legVal]; norm_num; rw [legVal]; simp
  | succ r ih =>
    rw [legVal, if_pos ⟨by decide, by positivity⟩, pow_succ,
      Nat.mul_div_cancel _ (by decide : 0 < 2), ih]
    have := Nat.lt_two_pow_self (n := r)
    omega

lemma entries {m k n : ℕ} (A : Fin m → Fin k → ℤ) (B : Fin k → Fin n → ℤ)
    (i : Fin m) (j : Fin n) : matMul A B i j = ∑ t, A i t * B t j := by
  let f := fun t : ℕ => if h : t < k then A i ⟨t,h⟩ * B ⟨t,h⟩ j else 0
  have e : ∀ s, matMul.go A B i j s = ∑ t ∈ Finset.range s, f t := by
    intro s
    induction s with
    | zero => simp [matMul.go]
    | succ s ih =>
      rw [matMul.go, Finset.sum_range_succ, ih]
      by_cases h : s < k <;> simp [f,h]
  unfold matMul
  rw [e, ← Fin.sum_univ_eq_sum_range]
  simp [f]

lemma prodIdeal {m k n : ℕ} {M a : ℤ} {A : Fin m → Fin k → ℤ}
    {B : Fin k → Fin n → ℤ} (h : M ∣ a*a) (ha : matInIdeal a A)
    (hb : matInIdeal a B) (i : Fin m) (j : Fin n) : M ∣ matMul A B i j := by
  rw [entries]
  exact Finset.dvd_sum fun t _ => h.trans (mul_dvd_mul (ha i t) (hb t j))

lemma vec {m k : ℕ} (A : Fin m → Fin k → ℤ) (u : Fin k → ℤ) (i : Fin m) :
    matVec A u i = ∑ t, A i t * u t := by
  unfold matVec
  rw [entries]

end OMA.Aux_mo_369136
open OMA.Aux_mo_369136

theorem OMA.solution : type_of% @OMA.S_mo_369136.main := by
  refine ⟨core, ?_, ⟨power, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro p n h
    have bound (m k : ℕ) (hk : 2*m ≤ k) : m + legVal p k ≤ n*k := by
      have he := (core p k (by omega)).1
      rcases h with ⟨hp,hn⟩ | ⟨rfl,hn⟩
      · have := Nat.mul_le_mul_right (legVal p k) (show 2 ≤ p-1 by omega)
        have := Nat.mul_le_mul_right k hn
        nlinarith [Nat.mul_le_mul_right (legVal p k) (show 2 ≤ p-1 by omega)]
      · have := Nat.mul_le_mul_right k hn
        omega
    exact ⟨fun k => by simpa using bound 0 k (by omega), fun m => ⟨2*m, bound m⟩⟩
  · rintro m hm ⟨K,h⟩
    specialize h (2^K) Nat.lt_two_pow_self.le
    rw [power] at h
    omega
  · rintro d c M a E h ⟨hx,hy,ha,hz⟩
    have xx := prodIdeal h hx hx
    have ya := prodIdeal h hy ha
    have ay := prodIdeal h ha hy
    have zz := prodIdeal h hz hz
    unfold BlockLift.isIdempotentMod matModEq
    simp only [sub_zero, show ∀ x y z : ℤ, 2*x+y+z-x = x+y+z by intros; ring,
      show ∀ x y z : ℤ, x+y+z-x = y+z by intros; ring,
      show ∀ x y z : ℤ, x+y-z = -z+x+y by intros; ring,
      dvd_add_left (ya _ _), dvd_add_left (xx _ _), dvd_add_left (zz _ _),
      dvd_add_left (ay _ _), dvd_neg]
    exact ⟨fun e => ⟨e.1,e.2.2.2⟩, fun e => ⟨e.1,
      fun i j => dvd_add (prodIdeal h hx hy i j) (prodIdeal h hy hz i j),
      fun i j => dvd_add (prodIdeal h ha hx i j) (prodIdeal h hz ha i j), e.2⟩⟩
  · intro d c M a A B Y h ha hy
    constructor
    · intro u v i
      rw [vec, vec, ← Finset.sum_sub_distrib]
      apply Finset.dvd_sum
      intro t _
      rw [mul_add, sub_add_cancel_left, dvd_neg]
      apply h.trans
      apply mul_dvd_mul (ha i t)
      rw [vec]
      exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_left (hy t j) _
    · constructor
      · intro he i j
        simpa [vec] using he (fun t => if t = j then 1 else 0) i
      · intro he u i
        rw [vec, vec, ← Finset.sum_sub_distrib]
        apply Finset.dvd_sum
        intro t _
        rw [← sub_mul]
        exact dvd_mul_of_dvd_left (he i t) _
  · intros; exact Subsingleton.elim _ _
  · intros; exact Subsingleton.elim _ _
