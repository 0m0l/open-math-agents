import OMAStatements.S_mo_397898
import Mathlib
open Polynomial
namespace OMA.S_mo_397898

noncomputable def hp {K : Type*} [Field K] : List K → K[X]
  | [] => 1
  | b :: bs => X * hp bs + C b

theorem hp_monic {K : Type*} [Field K] (L : List K) :
    (hp L).Monic ∧ (hp L).natDegree = L.length := by
  induction L with
  | nil => simp [hp]
  | cons b bs ih =>
    obtain ⟨h1, h2⟩ := ih
    have hm : (X * hp bs).Monic := monic_X.mul h1
    have hd : (X * hp bs).natDegree = bs.length + 1 := by
      rw [natDegree_X_mul h1.ne_zero, h2]
    have hlt : (C b).degree < (X * hp bs).degree := by
      rw [degree_eq_natDegree hm.ne_zero, hd]
      exact lt_of_le_of_lt degree_C_le (by exact_mod_cast Nat.succ_pos _)
    refine ⟨hm.add_of_left hlt, ?_⟩
    simp only [hp, List.length_cons]
    rw [natDegree_add_eq_left_of_degree_lt hlt, hd]

theorem tri1 {K : Type*} [Field K] (t x w : K) :
    triple on (Pt.aff (0:K) 0) (Pt.aff 1 t) (Pt.aff x w) ↔ w = t * x := by
  constructor
  · rintro ⟨l, h1, h2, h3⟩
    cases l with
    | graph m b =>
      simp only [on] at h1 h2 h3
      have hb : b = 0 := by linear_combination -h1
      subst hb
      rw [h3, h2]; ring
    | vert c =>
      simp only [on] at h1 h2
      exact absurd (h1.trans h2.symm) zero_ne_one
    | infinity => simp [on] at h1
  · intro h
    exact ⟨Ln.graph t 0, by simp [on], by simp [on], by simp [on, h]⟩

theorem tri2 {K : Type*} [Field K] (b w v : K) :
    triple on (Pt.dir (1:K)) (Pt.aff 0 b) (Pt.aff w v) ↔ v = w + b := by
  constructor
  · rintro ⟨l, h1, h2, h3⟩
    cases l with
    | graph m c =>
      simp only [on] at h1 h2 h3
      subst h1
      rw [h3, h2]; ring
    | vert c => simp [on] at h1
    | infinity => simp [on] at h2
  · intro h
    exact ⟨Ln.graph 1 b, by simp [on], by simp [on], by simp [on, h]⟩

theorem steps_iff {K : Type*} [Field K] (x : K) (bs : List K) (v : K) :
    steps on Pt.aff (Pt.dir 1) (0:K) 1 x bs v ↔ v = (hp bs).eval x := by
  induction bs generalizing v with
  | nil => simp [steps, hp]
  | cons b bs ih =>
    simp only [steps, tri1, tri2, ih, hp, eval_add, eval_mul, eval_X, eval_C]
    constructor
    · rintro ⟨t, w, rfl, rfl, rfl⟩; ring
    · intro h; exact ⟨_, _, rfl, rfl, by rw [h]; ring⟩

theorem exists_hp {K : Type*} [Field K] (n : ℕ) :
    ∀ p : K[X], p.Monic → p.natDegree = n → ∃ L : List K, hp L = p := by
  induction n with
  | zero =>
    intro p hm hd
    exact ⟨[], by rw [eq_one_of_monic_natDegree_zero hm hd]; rfl⟩
  | succ n ih =>
    intro p hm hd
    have hdx : p.divX.natDegree = n := by
      rw [natDegree_divX_eq_natDegree_tsub_one, hd]; simp
    have hmx : p.divX.Monic := by
      unfold Monic leadingCoeff
      rw [hdx, coeff_divX, ← hd]
      exact hm
    obtain ⟨L, hL⟩ := ih _ hmx hdx
    refine ⟨p.coeff 0 :: L, ?_⟩
    simp only [hp, hL]
    exact X_mul_divX_add p

end OMA.S_mo_397898

open OMA.S_mo_397898 in
theorem OMA.solution : type_of% @OMA.S_mo_397898.main := by
  intro K _
  constructor
  · intro hK b bs
    have hd : (hp (b :: bs)).degree ≠ 0 := by
      obtain ⟨h1, h2⟩ := hp_monic (b :: bs)
      rw [degree_eq_natDegree h1.ne_zero, h2, List.length_cons]
      exact_mod_cast Nat.succ_ne_zero bs.length
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_root _ hd
    exact ⟨x, (steps_iff x _ _).2 hx.symm⟩
  · intro h
    apply IsAlgClosed.of_exists_root
    intro p hm hirr
    obtain ⟨L, hL⟩ := exists_hp _ p hm rfl
    cases L with
    | nil =>
      exact absurd (hL ▸ isUnit_one : IsUnit p) hirr.not_isUnit
    | cons b bs =>
      obtain ⟨x, hx⟩ := h b bs
      exact ⟨x, by rw [← hL]; exact ((steps_iff x _ _).1 hx).symm⟩
