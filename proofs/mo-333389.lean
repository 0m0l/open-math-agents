import OMAStatements.S_mo_333389
import Mathlib

-- Problem: mo-333389
-- Upstream: https://mathoverflow.net/questions/333389
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


open OMA.S_mo_333389

namespace OMA.Aux_mo_333389

variable {D : IntDomain}

lemma single (f : Nat → D.carrier) (j n : Nat)
    (h : ∀ i, i < n → i ≠ j → f i = D.zero) :
    finSum D f n = if j < n then f j else D.zero := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    rw [finSum, ih (fun i hi => h i (by omega))]
    by_cases e : n = j
    · subst n
      simp [D.zero_add]
    · rw [h n (by omega) e, D.add_zero]
      split_ifs <;> first | rfl | omega

lemma topCoeff (p : Poly D) (hp : p.coeff 0 ≠ D.zero) :
    ∃ m, p.coeff m ≠ D.zero ∧ ∀ i, m < i → p.coeff i = D.zero := by
  classical
  let s := (Finset.range (p.bound + 1)).filter (fun i => p.coeff i ≠ D.zero)
  have hs : s.Nonempty := ⟨0, by simp [s, hp]⟩
  refine ⟨s.max' hs, (Finset.mem_filter.mp (s.max'_mem hs)).2, ?_⟩
  intro i hi
  by_contra hn
  have hb : i ≤ p.bound := le_of_not_gt (fun e => hn (p.coeff_gt i e))
  exact hi.not_ge (Finset.le_max' s i (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), hn⟩))

lemma unitConst (u : Poly D) (hu : IsPolyUnit D u) :
    u.coeff 0 ≠ D.zero ∧ ∀ i, 0 < i → u.coeff i = D.zero := by
  obtain ⟨v, h⟩ := hu
  have h0 := h 0
  change D.add D.zero (D.mul (u.coeff 0) (v.coeff 0)) = D.one at h0
  rw [D.zero_add] at h0
  have a : u.coeff 0 ≠ D.zero := by
    intro e
    rw [e, D.zero_mul] at h0
    exact D.one_ne_zero h0.symm
  have b : v.coeff 0 ≠ D.zero := by
    intro e
    rw [e, D.mul_zero] at h0
    exact D.one_ne_zero h0.symm
  obtain ⟨m, hm, um⟩ := topCoeff u a
  obtain ⟨n, hn, vn⟩ := topCoeff v b
  refine ⟨a, fun i hi => um i ?_⟩
  by_contra! hle
  have e := h (m+n)
  rw [(polyConst D D.one).coeff_gt _ (show 0 < m+n by omega)] at e
  change finSum D (fun k => D.mul (u.coeff k) (v.coeff (m+n-k))) (m+n+1) = D.zero at e
  rw [single _ m, if_pos (by omega), Nat.add_sub_cancel_left] at e
  · exact (D.mul_eq_zero _ _ e).elim hm hn
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with l | g
    · rw [vn _ (by omega), D.mul_zero]
    · rw [um _ g, D.zero_mul]

lemma constMul (c : D.carrier) (p : Poly D) (k : Nat) :
    (polyMul D (polyConst D c) p).coeff k = D.mul c (p.coeff k) := by
  change finSum D (fun i => D.mul ((polyConst D c).coeff i) (p.coeff (k-i))) (k+1) = _
  rw [single _ 0, if_pos (by omega)]
  · rfl
  · intro i _ hi
    rw [(polyConst D c).coeff_gt i (show 0 < i by omega), D.zero_mul]

lemma constPow (c : D.carrier) (n : Nat) :
    PolyEq (polyPow D (polyConst D c) n) (polyConst D (domPow D c n)) := by
  induction n with
  | zero => intro i; rfl
  | succ n ih =>
    intro i
    rw [polyPow, constMul, ih i]
    cases i with
    | zero => rfl
    | succ i => exact D.mul_zero c

end OMA.Aux_mo_333389

open OMA.Aux_mo_333389

theorem OMA.solution : type_of% @OMA.S_mo_333389.main := by
  refine ⟨?_, ?_, fun _ => unitConst, ?_, ?_⟩
  · intro G H Q X P f
    constructor
    · constructor
      · rintro ⟨g, hg⟩
        exact ⟨fun x => ⟨g x, hg x⟩⟩
      · rintro ⟨g⟩
        exact ⟨fun x => (g x).val, fun x => (g x).property⟩
    · intro a b ha hb x
      obtain ⟨h, e⟩ := (P.pi_eq_iff _ _).mp ((ha x).trans (hb x).symm)
      refine ⟨h, e, ?_⟩
      intro k ek
      apply P.incl_inj
      have t := congrArg (G.mul (G.inv (a x))) (ek.trans e.symm)
      rwa [← G.mul_assoc, ← G.mul_assoc, G.inv_mul_cancel, G.one_mul, G.one_mul] at t
  · intro A B C E ha hc b
    obtain ⟨a, rfl⟩ := E.exact b (hc _)
    rw [ha a, E.iota_pt]
  · intro D n inv root u hu
    obtain ⟨a, z⟩ := unitConst u hu
    have rootNZ : ∃ r, domPow D r n = u.coeff 0 ∧ r ≠ D.zero := by
      obtain ⟨r, hr⟩ := root _ a
      cases n with
      | zero => exact ⟨D.one, hr, D.one_ne_zero⟩
      | succ n =>
        refine ⟨r, hr, ?_⟩
        intro e
        rw [domPow, e, D.zero_mul] at hr
        exact a hr.symm
    obtain ⟨r, hr, nr⟩ := rootNZ
    obtain ⟨s, hs⟩ := inv _ nr
    refine ⟨polyConst D r, ⟨polyConst D s, ?_⟩, ?_⟩
    · intro i
      rw [constMul]
      cases i with
      | zero => exact hs
      | succ i => exact D.mul_zero r
    · intro i
      rw [constPow r n i, hr]
      cases i with
      | zero => rfl
      | succ i => exact (z _ (by omega)).symm
  · intro L d t ht n hn
    rintro ⟨v, hv⟩
    have h : ∀ k, d.deg (grpPow L v k) = (k : Int) * d.deg v := by
      intro k
      induction k with
      | zero => simp [grpPow, d.deg_one]
      | succ k ih =>
        rw [grpPow, d.deg_mul, ih, Nat.cast_succ]
        ring
    have e := h n
    rw [hv, ht] at e
    have hn' : (2 : Int) ≤ n := by omega
    by_cases hpos : 0 < d.deg v
    · nlinarith
    · nlinarith
