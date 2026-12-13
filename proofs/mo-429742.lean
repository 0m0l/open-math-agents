import OMAStatements.S_mo_429742

open OMA.S_mo_429742

namespace OMA.X_mo_429742

lemma rep_iff {X : Type} [CommGroup X] (f : X → X) (n : ℕ) :
    IsRep f n ↔ ∃ b : X, ∀ x, f x = b * x ^ n := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a 0 * ∏ i : Fin n, a i.succ, fun x => ?_⟩
    rw [ha x, List.prod_ofFn, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    ac_rfl
  · rintro ⟨b, hb⟩
    refine ⟨fun i => if i = 0 then b else 1, fun x => ?_⟩
    rw [hb x, List.prod_ofFn]
    simp

end OMA.X_mo_429742

open OMA.X_mo_429742

theorem OMA.solution : type_of% @OMA.S_mo_429742.main := by
  intro X _ _
  let e := Monoid.exponent X
  have he : 0 < e := Monoid.ExponentExists.of_finite.exponent_pos
  constructor
  · rintro f ⟨n, hn, hrep⟩
    obtain ⟨b, hb⟩ := (rep_iff f n).1 hrep
    let r := n % e
    have hr : r < e := Nat.mod_lt _ he
    by_cases hzero : r = 0
    · have hfx (x : X) : f x = b * x ^ e := by
        rw [hb, Monoid.pow_eq_mod_exponent, show n % e = 0 from hzero, pow_zero,
          Monoid.pow_exponent_eq_one]
      exact Nat.sInf_le (show e ∈ {n | 1 ≤ n ∧ IsRep f n} from
        ⟨he, (rep_iff f e).2 ⟨b, hfx⟩⟩)
    · have hfx (x : X) : f x = b * x ^ r := by rw [hb, Monoid.pow_eq_mod_exponent]
      have hmem : r ∈ {n | 1 ≤ n ∧ IsRep f n} :=
        ⟨Nat.pos_of_ne_zero hzero, (rep_iff f r).2 ⟨b, hfx⟩⟩
      exact (Nat.sInf_le hmem).trans hr.le
  · let f : X → X := fun _ => 1
    change deg f = e
    have hmem : e ∈ {n | 1 ≤ n ∧ IsRep f n} :=
      ⟨he, (rep_iff f e).2 ⟨1, by simp [f, e, Monoid.pow_exponent_eq_one]⟩⟩
    refine le_antisymm (Nat.sInf_le hmem) ?_
    have hmin := Nat.sInf_mem (Set.nonempty_of_mem hmem)
    change 1 ≤ deg f ∧ IsRep f (deg f) at hmin
    obtain ⟨b, hb⟩ := (rep_iff f (deg f)).1 hmin.2
    have hbe : 1 = b := by simpa [f] using hb 1
    have hpow (x : X) : x ^ deg f = 1 := by simpa [f, ← hbe] using (hb x).symm
    exact Nat.le_of_dvd hmin.1 (Monoid.exponent_dvd_of_forall_pow_eq_one hpow)
