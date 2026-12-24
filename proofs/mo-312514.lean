import OMAStatements.S_mo_312514

open Polynomial OMA.S_mo_312514

namespace OMA_Helpers

variable {K : Type} [Field K] [CharZero K] {n : ℕ}

omit [CharZero K] in
lemma simple (P : K[X]) (r : K) (h : P.eval r = 0)
    (hd : P.derivative.eval r ≠ 0) :
    ∃ U, P = (X-C r)*U ∧ eval r U ≠ 0 := by
  obtain ⟨U, e⟩ := dvd_iff_isRoot.mpr (show P.IsRoot r from h)
  refine ⟨U, e, ?_⟩
  rw [e, derivative_mul] at hd
  simpa using hd

lemma basic (hn : 0 < n) (r : K) (hr : r ≠ 0) :
    ∃ U, X^n - C (r^n) = (X-C r)*U ∧ eval r U ≠ 0 := by
  apply simple
  · simp
  · simp [derivative_pow, hn.ne', pow_ne_zero _ hr]

lemma choices [IsAlgClosed K] (hn : 5 ≤ n) :
    ∃ a d c b : K, a^n = 1 ∧ d^n = 1 ∧ c^n = 1 ∧
      a ≠ 1 ∧ d ≠ 1 ∧ c ≠ 1 ∧ d ≠ a ∧ c ≠ a ∧ c ≠ d ∧ b^n = coord a d := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K n
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq (coord (z^1) (z^2)) (show 0 < n by omega)
  have p (i : ℕ) : (z^i)^n = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul, hz.pow_eq_one, one_pow]
  have q (i j : ℕ) (hi : i < n) (hj : j < n) (h : i ≠ j) : z^i ≠ z^j :=
    fun e => h (hz.pow_inj hi hj e)
  refine ⟨z^1,z^2,z^3,b,p 1,p 2,p 3,?_,?_,?_,?_,?_,?_,hb⟩
  all_goals first | apply q <;> omega | rw [← pow_zero z]; apply q <;> omega

omit [CharZero K] in
lemma coord_eq {a d : K} (hd : d ≠ 1) : coord a d * (d-1) = d-a :=
  div_mul_cancel₀ _ (sub_ne_zero.mpr hd)

omit [CharZero K] in
lemma unique {a d x : K} (ha : a ≠ 1) (hd : d ≠ 1)
    (h : coord a d * (x-1) = x-a) : x = d := by
  have e := coord_eq (a := a) hd
  have u : coord a d ≠ 1 := by
    intro he
    rw [he] at e
    apply ha
    linear_combination e
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (coord a d - 1)*(x-d) = 0 by
    linear_combination h - e)).resolve_left (sub_ne_zero.mpr u)

lemma regular {b r : K} (hp : 0 < n) (hr : r ≠ 0) (hu : r^n+b ≠ 0) :
    (branchPoly n b).derivative.eval r ≠ 0 := by
  simp [branchPoly, derivative_pow, hp.ne', pow_ne_zero _ hr, pow_ne_zero _ hu]

lemma orders (b r : K) (hb : b ≠ 0) (hp : 0 < n) :
    orderAt (branchPoly n b) r 1 ∨
    (orderAt (branchPoly n b) r n ∧
      ((branchPoly n b).eval r = 0 ∨ (branchPoly n b).eval r = b^n)) := by
  by_cases hr : r = 0
  · subst r
    right
    have e : (branchPoly n b).eval 0 = b^n := by simp [branchPoly, hp.ne']
    refine ⟨?_, Or.inr e⟩
    rw [orderAt, e, map_zero, sub_zero, map_pow, branchPoly]
    obtain ⟨U,h,v⟩ := basic hp b hb
    have e' := congrArg (fun P : K[X] => P.comp (X^n+C b)) h
    refine ⟨U.comp (X^n+C b), ?_, ?_⟩
    · simpa [sub_comp, pow_comp, mul_comp] using e'
    · simpa [eval_comp, hp.ne'] using v
  by_cases hu : r^n+b = 0
  · have e : (branchPoly n b).eval r = 0 := by simp [branchPoly, hu, hp.ne']
    obtain ⟨U,hU,v⟩ := basic hp r hr
    rw [eq_neg_of_add_eq_zero_left hu, map_neg, sub_neg_eq_add] at hU
    exact Or.inr ⟨⟨U^n, by rw [e, map_zero, sub_zero, branchPoly, hU, mul_pow],
      by rw [eval_pow]; exact pow_ne_zero _ v⟩, Or.inl e⟩
  left
  unfold orderAt
  rw [pow_one]
  apply simple
  · simp
  · simpa using regular hp hr hu

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_312514.main := by
  intro K _ _ _ _ n hn
  have hp : 0 < n := by omega
  refine ⟨?_, choices hn, ?_⟩
  · intro η h
    obtain ⟨Q,e,u⟩ := basic hp η (by rintro rfl; simp [hp.ne'] at h)
    exact ⟨Q, by simpa [h] using e.symm, u⟩
  intro a d c b ha hd hc ha1 hd1 hc1 hda hca hcd hb
  unfold parshin
  dsimp only
  refine ⟨?_, ?_, by simp [hp.ne'], ?_, ?_⟩
  · intro r
    have bn : b ≠ 0 := by
      intro e
      rw [e, zero_pow hp.ne'] at hb
      exact div_ne_zero (sub_ne_zero.mpr hda) (sub_ne_zero.mpr hd1) hb.symm
    rcases orders b r bn hp with h | ⟨h,he⟩
    · exact ⟨1,h,Or.inl rfl,by simp⟩
    rw [hb] at he
    refine ⟨n,h,Or.inr ⟨rfl,he⟩,?_⟩
    intro x y hxy hx
    have e : x^n = 1 := by
      rcases he with e | e <;> rw [e] at hx
      · rw [show x = a by linear_combination -hx, ha]
      · rw [unique ha1 hd1 hx, hd]
    rw [e] at hxy
    have hy : y = 0 := eq_zero_of_pow_eq_zero (show y^n = 0 by linear_combination hxy)
    simp [hy, Nat.div_self hp]
  · intro s t h
    have hN (ht : t = 0) : (s^n+b*t^n)^n ≠ 0 := by
      simp [ht, hp.ne', pow_ne_zero _ (pow_ne_zero n (h.resolve_right (not_not.mpr ht)))]
    refine ⟨or_iff_not_imp_left.mpr (fun e => pow_ne_zero _ (fun ht => e (hN ht))), ?_⟩
    intro x y hxy hx
    constructor
    · intro ht
      rw [ht, zero_pow (Nat.mul_pos hp hp).ne', zero_mul] at hx
      have ex := sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left (ht ▸ hN ht))
      subst x
      simp at hxy
      exact ⟨rfl, hxy.1⟩
    · rintro ⟨rfl,_⟩
      rw [sub_self, mul_zero] at hx
      exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hx.symm).resolve_right (sub_ne_zero.mpr ha1.symm))
  · rw [Nat.gcd_eq_right (dvd_mul_right n n), Nat.mul_div_cancel _ hp]
  · obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq (coord a c) hp
    obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (u-b) hp
    have er : r^n+b = u := by rw [hr, sub_add_cancel]
    have rn : r ≠ 0 := by
      intro e
      rw [e, zero_pow hp.ne', zero_add] at er
      rw [← er, hb] at hu
      apply hcd
      apply unique ha1 hd1
      rw [hu, coord_eq hc1]
    have un : u ≠ 0 := by
      intro e
      rw [e, zero_pow hp.ne'] at hu
      exact div_ne_zero (sub_ne_zero.mpr hca) (sub_ne_zero.mpr hc1) hu.symm
    let H := branchPoly n b
    have hdH : H.derivative.eval r ≠ 0 := regular hp rn (er ▸ un)
    have ev : H.eval r = coord a c := by simp [H, branchPoly, er, hu]
    have rel : H.eval r - a = c * (H.eval r - 1) := by
      rw [ev]
      linear_combination -(coord_eq (a := a) hc1)
    have ne : H.eval r - 1 ≠ 0 := by
      intro e
      rw [e, mul_zero] at rel
      exact ha1 ((sub_eq_zero.mp rel).symm.trans (sub_eq_zero.mp e))
    have cn : c^(n-1) ≠ 1 := by
      intro e
      rw [← Nat.sub_add_cancel hp, pow_succ, e, one_mul] at hc
      exact hc1 hc
    refine ⟨r, simple ((H-1)^n - (H-C a)^n) r ?_ ?_⟩
    · simp [rel, mul_pow, hc]
    · simp only [derivative_sub, derivative_pow, derivative_one, derivative_C, sub_zero,
        eval_sub, eval_mul, eval_pow, eval_C, eval_one, rel, mul_pow]
      rw [← sub_mul, ← mul_sub, ← one_sub_mul]
      exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hp.ne')
        (mul_ne_zero (sub_ne_zero.mpr cn.symm) (pow_ne_zero _ ne))) hdH
