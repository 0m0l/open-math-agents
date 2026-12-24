import OMAStatements.S_mo_210007

-- Problem: Customers and Anti-Customer Queueing Problem: What is the Customer delete probability
-- Upstream: formal-conjectures statements/mo-210007.lean:0 (declaration OMA.S_mo_210007.main)
-- Credit: @UlteriorAI (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.S_mo_210007
open AntiStationary AntiPath AntiStream

-- Balance at state 1 makes the flux across the first busy edge zero.
-- Interior balance propagates this equality to every busy edge.
private theorem balance_edge {r : Rates} (p : ℕ → ℝ)
    (h : Balance r.lam r.mu r.a r.v p) (k : ℕ) :
    p (k+2) * (r.mu+r.a) = p (k+1) * r.lam := by
  induction k with
  | zero => linarith [h.at_zero, h.at_one]
  | succ k ih =>
    have hh := h.interior k
    linarith

private theorem stationary_iff (r : Rates) (hr : Positive r) (p : ℕ → ℝ) :
    Stationary r.lam r.mu r.a r.v p ↔
      r.lam < r.mu+r.a ∧ p = law r.lam r.mu r.a r.v := by
  have hm : 0 < r.mu+r.a := by linarith [hr.mu, hr.a]
  have hv : 0 < r.v+r.lam := by linarith [hr.v, hr.lam]
  have hρ : 0 < rho r.lam r.mu r.a := div_pos hr.lam hm
  have ht : 0 < theta r.lam r.a r.v := div_pos hr.a hv
  have htl : theta r.lam r.a r.v * (r.v+r.lam) = r.a :=
    div_mul_cancel₀ _ hv.ne'
  have hrl : rho r.lam r.mu r.a * (r.mu+r.a) = r.lam :=
    div_mul_cancel₀ _ hm.ne'
  constructor
  · intro hs
    have hp0 : p 0 = theta r.lam r.a r.v * p 1 := by
      apply (mul_right_inj' hv.ne').mp
      linear_combination hs.balance.at_zero - p 1 * htl
    have hp (k : ℕ) : p (k+1) = rho r.lam r.mu r.a ^ k * p 1 := by
      induction k with
      | zero => simp
      | succ k ih =>
        apply (mul_right_inj' hm.ne').mp
        rw [pow_succ]
        linear_combination balance_edge p hs.balance k + r.lam * ih -
          rho r.lam r.mu r.a ^ k * p 1 * hrl
    have hp1 : 0 < p 1 := by
      by_contra! hn
      have hz := le_antisymm hn (hs.nonneg 1)
      have hzall : p = 0 := by
        funext k
        cases k with
        | zero => simp [hp0, hz]
        | succ k => rw [hp k, hz, mul_zero]; rfl
      have := hs.mass
      rw [hzall] at this
      change HasSum (fun _ : ℕ => (0 : ℝ)) 1 at this
      exact one_ne_zero (this.unique hasSum_zero)
    have htend := ((summable_nat_add_iff 1).2 hs.mass.summable).tendsto_atTop_zero
    have hd : rho r.lam r.mu r.a < 1 := by
      by_contra! hn
      exact hp1.not_ge (le_of_tendsto_of_tendsto' tendsto_const_nhds htend
        (fun k => by
          rw [hp k]
          exact le_mul_of_one_le_left hp1.le (one_le_pow₀ hn)))
    refine ⟨(div_lt_one hm).mp hd, ?_⟩
    have hsum : HasSum (fun k : ℕ => p (k+1))
        ((1-rho r.lam r.mu r.a)⁻¹ * p 1) := by
      rw [show (fun k : ℕ => p (k+1)) = _ from funext hp]
      exact (hasSum_geometric_of_lt_one hρ.le hd).mul_right (p 1)
    have hmass : Z r.lam r.mu r.a r.v * p 1 = 1 := by
      have hh := hsum.unique ((hasSum_nat_add_iff' 1).mpr hs.mass)
      simp only [Finset.sum_range_one, hp0] at hh
      unfold Z
      rw [one_div, add_mul]
      linarith
    have hZ : 0 < Z r.lam r.mu r.a r.v :=
      add_pos ht (one_div_pos.mpr (sub_pos.mpr hd))
    have hnorm : p 1 = 1 / Z r.lam r.mu r.a r.v := by
      apply (eq_div_iff hZ.ne').2
      simpa [mul_comm] using hmass
    funext k
    cases k with
    | zero => rw [hp0, hnorm, law, mul_one_div]
    | succ k => rw [hp, hnorm, law, mul_one_div]
  · rintro ⟨hl, rfl⟩
    have hd : rho r.lam r.mu r.a < 1 := (div_lt_one hm).2 hl
    have hZ : 0 < Z r.lam r.mu r.a r.v :=
      add_pos ht (one_div_pos.mpr (sub_pos.mpr hd))
    have hp0 : law r.lam r.mu r.a r.v 0 * (r.v+r.lam) =
        law r.lam r.mu r.a r.v 1 * r.a := by
      simp only [law, pow_zero]
      rw [div_mul_eq_mul_div, htl, div_mul_eq_mul_div, one_mul]
    have hp (k : ℕ) : law r.lam r.mu r.a r.v (k+2) * (r.mu+r.a) =
        law r.lam r.mu r.a r.v (k+1) * r.lam := by
      simp only [law, div_mul_eq_mul_div, pow_succ, mul_assoc, hrl]
    refine ⟨?_, ?_, ⟨hp0, ?_, ?_⟩⟩
    · intro k
      cases k with
      | zero => exact div_nonneg ht.le hZ.le
      | succ k => exact div_nonneg (pow_nonneg hρ.le _) hZ.le
    · apply (hasSum_nat_add_iff' 1).mp
      simp only [Finset.sum_range_one, law]
      have he : 1 - theta r.lam r.a r.v / Z r.lam r.mu r.a r.v =
          (1-rho r.lam r.mu r.a)⁻¹ / Z r.lam r.mu r.a r.v := by
        rw [← one_div, sub_eq_iff_eq_add, ← add_div, add_comm, ← Z, div_self hZ.ne']
      rw [he]
      exact (hasSum_geometric_of_lt_one hρ.le hd).div_const _
    · linarith [hp 0]
    · intro k
      linarith [hp k, hp (k+1)]

private theorem stationary_flux (r : Rates) (hr : Positive r) (p : ℕ → ℝ)
    (hs : Stationary r.lam r.mu r.a r.v p) :
    AntiFlux.removed r.lam r.a p + AntiFlux.completed r.mu p = r.lam ∧
    AntiFlux.removed r.lam r.a p / (AntiFlux.removed r.lam r.a p + AntiFlux.completed r.mu p)
      = AntiFlux.deletionFraction r.lam r.mu r.a r.v := by
  have hm : 0 < r.mu+r.a := by linarith [hr.mu, hr.a]
  have hv : 0 < r.v+r.lam := by linarith [hr.v, hr.lam]
  have hden : 0 < (r.mu+r.a)*(r.v+r.a)+r.mu*r.lam :=
    add_pos (mul_pos hm (add_pos hr.v hr.a)) (mul_pos hr.mu hr.lam)
  have hpSum : Summable (fun k : ℕ => p (k+2)) :=
    (summable_nat_add_iff 2).2 hs.mass.summable
  have hpSum' : Summable (fun k : ℕ => p (k+1)) :=
    (summable_nat_add_iff 1).2 hs.mass.summable
  have hmass : AntiFlux.busy p + p 1 + p 0 = 1 := by
    have hh := Summable.sum_add_tsum_nat_add' (f := p) (k := 2) hpSum
    rw [hs.mass.tsum_eq, Finset.sum_range_succ, Finset.sum_range_one] at hh
    unfold AntiFlux.busy
    linarith
  have htail : (∑' k : ℕ, p (k+1)) = AntiFlux.busy p + p 1 := by
    have hh := Summable.sum_add_tsum_nat_add' (f := fun k : ℕ => p (k+1)) (k := 1) hpSum
    simpa only [AntiFlux.busy, Finset.sum_range_one, Nat.zero_add, add_comm (p 1),
      Nat.add_assoc] using hh.symm
  have hflux : AntiFlux.busy p * (r.mu+r.a) = (AntiFlux.busy p + p 1) * r.lam := by
    rw [← htail]
    unfold AntiFlux.busy
    rw [← tsum_mul_right, ← tsum_mul_right]
    exact tsum_congr (balance_edge p hs.balance)
  have hremove : AntiFlux.removed r.lam r.a p + AntiFlux.completed r.mu p = r.lam := by
    unfold AntiFlux.removed AntiFlux.completed
    linear_combination hflux + r.lam * hmass
  refine ⟨hremove, ?_⟩
  have hzero := hs.balance.at_zero
  have hbusy : AntiFlux.busy p * ((r.mu+r.a)*(r.v+r.a)+r.mu*r.lam) =
      r.lam * (r.v+r.lam) := by
    linear_combination (r.v+r.lam+r.a)*hflux - r.lam*hzero +
      r.lam*(r.v+r.lam)*hmass
  rw [hremove]
  unfold AntiFlux.deletionFraction
  apply (div_eq_div_iff hr.lam.ne' hden.ne').2
  unfold AntiFlux.completed at hremove
  linear_combination ((r.mu+r.a)*(r.v+r.a)+r.mu*r.lam)*hremove - r.mu*hbusy

end OMA.S_mo_210007
namespace OMA.S_mo_210007
open Finset AntiPath AntiDynamics AntiStream
open Event

private theorem sum_event (f : Event → ℝ) :
    ∑ e, f e = f arrival + f service + f anti + f leave := by
  change (∑ e ∈ ({arrival,service,anti,leave} : Finset Event), f e) = _
  simp [add_assoc]

private theorem scale_pos (r : Rates) (hr : Positive r) :
    0 < scale r.lam r.mu r.a r.v := by
  unfold scale
  linarith [hr.lam, hr.mu, hr.a, hr.v]

private theorem probability_nonneg (r : Rates) (hr : Positive r) (e : Event) :
    0 ≤ probability r e := by
  cases e <;> unfold probability <;> apply div_nonneg _ (scale_pos r hr).le
  exacts [hr.lam.le, hr.mu.le, hr.a.le, hr.v.le]

private theorem probability_sum (r : Rates) (hr : Positive r) :
    ∑ e, probability r e = 1 := by
  rw [sum_event]
  unfold probability
  rw [← add_div, ← add_div, ← add_div, ← scale, div_self (scale_pos r hr).ne']

private theorem weight_nonneg (r : Rates) (hr : Positive r) {N : ℕ} (w : Word N) :
    0 ≤ weight r w := prod_nonneg fun j _ => probability_nonneg r hr (w j)

private theorem tail_snoc_word {N : ℕ} (w : Word (N+1)) (e : Event) :
    Fin.tail (Fin.snoc (α := fun _ => Event) w e) = Fin.snoc (Fin.tail w) e := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change Fin.snoc (α := fun _ => Event) w e (Fin.last (N+1)) = _
    simp
  · simp only [Fin.tail, Fin.snoc_castSucc, Fin.succ_castSucc]

private theorem endpoint_snoc (N : ℕ) (s : ℕ) (w : Word N) (e : Event) :
    endpoint (N+1) s (Fin.snoc w e) = move (endpoint N s w) e := by
  induction N generalizing s with
  | zero => simp [endpoint, Fin.snoc_zero]
  | succ N ih =>
    rw [endpoint, Fin.snoc_apply_zero, tail_snoc_word, ih, endpoint]

private theorem count_snoc (c : ℕ → Event → ℝ) (N : ℕ) (s : ℕ)
    (w : Word N) (e : Event) :
    count c (N+1) s (Fin.snoc w e) =
      count c N s w + c (endpoint N s w) e := by
  induction N generalizing s with
  | zero => simp [count, endpoint, Fin.snoc_zero]
  | succ N ih =>
    conv_lhs => rw [count, Fin.snoc_apply_zero, tail_snoc_word, ih]
    rw [count, endpoint]
    ring

private theorem expectation_snoc (r : Rates) (N : ℕ) (f : Word (N+1) → ℝ) :
    expectation r (N+1) f = expectation r N (fun w =>
      ∑ e, probability r e * f (Fin.snoc w e)) := by
  unfold expectation
  let equiv := (Equiv.prodComm (Word N) Event).trans (Fin.snocEquiv (fun _ => Event))
  rw [← Fintype.sum_equiv equiv (fun we => weight r (equiv we) * f (equiv we))
    (fun w => weight r w * f w) (fun _ => rfl), Fintype.sum_prod_type]
  apply sum_congr rfl
  intro w _
  rw [mul_sum]
  apply sum_congr rfl
  intro e _
  change weight r (Fin.snoc w e) * _ = _
  rw [weight, Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  exact mul_assoc _ _ _

private theorem expectation_mono (r : Rates) (hr : Positive r) (N : ℕ)
    {f g : Word N → ℝ} (h : ∀ w, f w ≤ g w) :
    expectation r N f ≤ expectation r N g :=
  sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (h w) (weight_nonneg r hr w)

private theorem expectation_const (r : Rates) (hr : Positive r) (N : ℕ) (c : ℝ) :
    expectation r N (fun _ => c) = c := by
  induction N with
  | zero => simp [expectation, weight]
  | succ N ih => simp only [expectation_snoc, ← sum_mul, probability_sum r hr, one_mul, ih]

private theorem expectation_add (r : Rates) (N : ℕ) (f g : Word N → ℝ) :
    expectation r N (fun w => f w + g w) =
      expectation r N f + expectation r N g := by
  simp [expectation, mul_add, sum_add_distrib]

private theorem expectation_mul (r : Rates) (N : ℕ) (a : ℝ) (f : Word N → ℝ) :
    expectation r N (fun w => a * f w) = a * expectation r N f := by
  rw [expectation, expectation, mul_sum]
  exact sum_congr rfl fun w _ => by ring

-- Appending one mark kills the cross term by the conditional mean-zero identity.
private theorem count_square_bound (r : Rates) (hr : Positive r) (c : ℕ → Event → ℝ)
    (center : ∀ s, ∑ e, probability r e * c s e = 0)
    (bound : ∀ s e, (c s e)^2 ≤ B) (N s : ℕ) :
    expectation r N (fun w => (count c N s w)^2) ≤ B*N := by
  induction N with
  | zero => simp [count, expectation]
  | succ N ih =>
    rw [expectation_snoc]
    have single (w : Word N) :
        (∑ e, probability r e * (count c (N+1) s (Fin.snoc w e))^2) ≤
          (count c N s w)^2 + B := by
      simp only [count_snoc, add_sq, mul_add, sum_add_distrib]
      rw [← sum_mul, probability_sum r hr, one_mul]
      have hcross :
          (∑ e, probability r e * (2 * count c N s w * c (endpoint N s w) e)) = 0 := by
        trans (2 * count c N s w) * (∑ e, probability r e * c (endpoint N s w) e)
        · rw [mul_sum]
          exact sum_congr rfl fun e _ => by ring
        · rw [center, mul_zero]
      rw [hcross, add_zero]
      have hb := sum_le_sum (fun (e : Event) (_ : e ∈ univ) =>
        mul_le_mul_of_nonneg_left (bound (endpoint N s w) e) (probability_nonneg r hr e))
      rw [← sum_mul, probability_sum r hr, one_mul] at hb
      exact add_le_add_right hb _
    refine (expectation_mono r hr _ single).trans ?_
    rw [expectation_add, expectation_const r hr, Nat.cast_succ]
    linarith

private theorem endpoint_square_bound (r : Rates) (hr : Positive r)
    (stable : r.lam ≤ r.mu+r.a) (N s : ℕ) :
    expectation r N (fun w => (endpoint N s w : ℝ)^2) ≤ (s:ℝ)^2+3*N := by
  have hscale := scale_pos r hr
  have hle : ∀ t : ℕ, (∑ e, probability r e * (move t e : ℝ)^2) ≤ (t:ℝ)^2 + 3 := by
    intro t
    rw [sum_event]
    rcases t with _ | _ | t
    all_goals
      simp only [probability, move, serviceMove, waitMove, Nat.cast_zero,
        Nat.cast_succ, Nat.succ_sub_one, Nat.zero_sub, zero_pow (by decide : 2 ≠ 0)]
      simp only [div_mul_eq_mul_div, ← add_div]
      apply (div_le_iff₀ hscale).2
      unfold scale
    · nlinarith [hr.lam, hr.mu, hr.a, hr.v]
    · nlinarith [hr.lam, hr.mu, hr.a, hr.v]
    · nlinarith [mul_nonneg (show 0 ≤ (t:ℝ)+2 by positivity) (sub_nonneg.mpr stable),
        hr.lam, hr.mu, hr.a, hr.v]
  induction N with
  | zero => simpa [endpoint] using (expectation_const r hr 0 ((s:ℝ)^2)).le
  | succ N ih =>
    rw [expectation_snoc]
    simp only [endpoint_snoc]
    refine (expectation_mono r hr N (fun w => hle (endpoint N s w))).trans ?_
    rw [expectation_add, expectation_const r hr, Nat.cast_succ]
    linarith


open scoped BigOperators

private noncomputable def fluxDen (r : Rates) : ℝ := (r.mu+r.a)*(r.v+r.a)+r.mu*r.lam

private theorem fluxDen_pos (r : Rates) (hr : Positive r) : 0 < fluxDen r :=
  add_pos (mul_pos (add_pos hr.mu hr.a) (add_pos hr.v hr.a)) (mul_pos hr.mu hr.lam)

private noncomputable def arrivalProbability (r : Rates) : ℝ := probability r arrival

private noncomputable def deletionRate (r : Rates) : ℝ := AntiFlux.deletionFraction r.lam r.mu r.a r.v

-- Choose the slope on the busy states and the offset at state 1 so the
-- potential increment has the same mean as the centered deletion reward in every state.
private noncomputable def deletionPotential (r : Rates) : ℕ → ℝ
  | 0 => 0
  | k+1 => r.mu*r.lam / fluxDen r + r.a*r.mu / fluxDen r * k

private noncomputable def removalPotential (s : ℕ) : ℝ := -((s-1 : ℕ) : ℝ)

private noncomputable def removalError (r : Rates) (s : ℕ) (e : Event) : ℝ :=
  removed s e - arrivalProbability r

private noncomputable def deletionError (r : Rates) (s : ℕ) (e : Event) : ℝ :=
  deleted s e - deletionRate r * removed s e

private noncomputable def corrected (h : ℕ → ℝ) (f : ℕ → Event → ℝ) (s : ℕ) (e : Event) : ℝ :=
  f s e - (h (move s e) - h s)

private theorem deletion_coeff_bounds (r : Rates) (hr : Positive r) :
    0 ≤ r.mu*r.lam / fluxDen r ∧ r.mu*r.lam / fluxDen r ≤ 1 ∧
    0 ≤ r.a*r.mu / fluxDen r ∧ r.a*r.mu / fluxDen r ≤ 1 ∧
    0 ≤ deletionRate r ∧ deletionRate r ≤ 1 := by
  have hd := fluxDen_pos r hr
  have hm := mul_pos hr.mu hr.lam
  have ha := mul_pos hr.a hr.mu
  have hb := mul_pos (add_pos hr.mu hr.a) (add_pos hr.v hr.a)
  have h₁ := mul_pos (add_pos hr.mu hr.a) hr.v
  have h₂ := sq_nonneg r.a
  have h₃ := mul_pos hr.mu hr.v
  have hc := mul_pos hr.a (add_pos (add_pos hr.mu hr.a) hr.v)
  unfold deletionRate AntiFlux.deletionFraction
  change _ ∧ _ ∧ _ ∧ _ ∧ 0 ≤ r.a*(r.mu+r.a+r.v)/fluxDen r ∧
    r.a*(r.mu+r.a+r.v)/fluxDen r ≤ 1
  refine ⟨div_nonneg hm.le hd.le, (div_le_one hd).2 ?_,
    div_nonneg ha.le hd.le, (div_le_one hd).2 ?_,
    div_nonneg hc.le hd.le, (div_le_one hd).2 ?_⟩ <;> unfold fluxDen <;> nlinarith

private theorem potential_le (r : Rates) (hr : Positive r) (s : ℕ) :
    |deletionPotential r s| ≤ s := by
  obtain ⟨hb, hb', hc, hc', _, _⟩ := deletion_coeff_bounds r hr
  cases s with
  | zero => simp [deletionPotential]
  | succ k =>
    simp only [deletionPotential, Nat.cast_succ]
    rw [abs_of_nonneg (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hc') (Nat.cast_nonneg (α := ℝ) k)]

private theorem removal_potential_le (s : ℕ) : |removalPotential s| ≤ s := by
  simp only [removalPotential, abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
  exact_mod_cast Nat.sub_le s 1

private theorem deletion_corrected_center (r : Rates) (hr : Positive r) (s : ℕ) :
    ∑ e, probability r e * corrected (deletionPotential r) (deletionError r) s e = 0 := by
  have hd := fluxDen_pos r hr
  have hT := scale_pos r hr
  have hrate : deletionRate r = r.a*(r.mu+r.a+r.v)/fluxDen r := rfl
  rw [sum_event]
  rcases s with _ | _ | k
  all_goals
    simp [probability, corrected, deletionError, deletionPotential, hrate, removed,
      deleted, move, serviceMove, waitMove, Nat.cast_succ]
    field_simp [hd.ne', hT.ne']
    unfold fluxDen
    ring

private theorem deletion_corrected_bound (r : Rates) (hr : Positive r) (s : ℕ) (e : Event) :
    (corrected (deletionPotential r) (deletionError r) s e)^2 ≤ 4 := by
  obtain ⟨hb, hb', hc, hc', hδ, hδ'⟩ := deletion_coeff_bounds r hr
  have aux (x : ℝ) (hl : -2 ≤ x) (hu : x ≤ 2) : x^2 ≤ 4 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 2+x by linarith)]
  apply aux
  all_goals
    rcases s with _ | _ | k <;> cases e <;>
    simp [corrected, deletionError, deletionPotential, removed, deleted, move,
      serviceMove, waitMove, Nat.cast_succ] <;> linarith

private theorem removal_corrected_eq (r : Rates) (s : ℕ) (e : Event) :
    corrected removalPotential (removalError r) s e =
      (if e = arrival then 1 else 0) - arrivalProbability r := by
  rcases s with _ | _ | k <;> cases e <;>
  simp [corrected, removalPotential, removalError, removed, deleted, move,
    serviceMove, waitMove, Nat.cast_succ] <;> ring

private theorem arrivalProbability_bounds (r : Rates) (hr : Positive r) :
    0 < arrivalProbability r ∧ arrivalProbability r ≤ 1 := by
  have hs := scale_pos r hr
  change 0 < r.lam/scale r.lam r.mu r.a r.v ∧ r.lam/scale r.lam r.mu r.a r.v ≤ 1
  exact ⟨div_pos hr.lam hs, (div_le_one hs).2 (by unfold scale; linarith [hr.mu, hr.a, hr.v])⟩

private theorem removal_corrected_center (r : Rates) (hr : Positive r) (s : ℕ) :
    ∑ e, probability r e * corrected removalPotential (removalError r) s e = 0 := by
  simp_rw [removal_corrected_eq, mul_sub, sum_sub_distrib]
  rw [← sum_mul, probability_sum r hr, one_mul, sum_event]
  simp [arrivalProbability]

private theorem removal_corrected_bound (r : Rates) (hr : Positive r) (s : ℕ) (e : Event) :
    (corrected removalPotential (removalError r) s e)^2 ≤ 4 := by
  obtain ⟨hp, hp'⟩ := arrivalProbability_bounds r hr
  rw [removal_corrected_eq]
  split <;> nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hp')]

private theorem count_corrected (h : ℕ → ℝ) (f : ℕ → Event → ℝ) (N s : ℕ)
    (w : Word N) :
    count f N s w = count (corrected h f) N s w + h (endpoint N s w) - h s := by
  induction N generalizing s with
  | zero => simp [count, endpoint]
  | succ N ih =>
    simp only [count, endpoint, corrected]
    rw [ih (move s (w 0)) (Fin.tail w)]
    ring

private theorem count_square_with_potential (r : Rates) (hr : Positive r)
    (stable : r.lam ≤ r.mu+r.a) (h : ℕ → ℝ) (f : ℕ → Event → ℝ)
    (hsize : ∀ s : ℕ, |h s| ≤ s)
    (center : ∀ s, ∑ e, probability r e * corrected h f s e = 0)
    (bound : ∀ s e, (corrected h f s e)^2 ≤ 4) (N s : ℕ) :
    expectation r N (fun w => (count f N s w)^2) ≤ 21*N+6*(s:ℝ)^2 := by
  have hsquare (t : ℕ) : (h t)^2 ≤ (t:ℝ)^2 := sq_le_sq'
    (abs_le.mp (hsize t)).1 (abs_le.mp (hsize t)).2
  refine (expectation_mono r hr N (g := fun w => 3 *
    ((count (corrected h f) N s w)^2 + (endpoint N s w : ℝ)^2 + (s:ℝ)^2)) ?_).trans ?_
  · intro w
    rw [count_corrected]
    have ha := hsquare (endpoint N s w)
    have hb := hsquare s
    nlinarith [sq_nonneg (count (corrected h f) N s w - h (endpoint N s w)),
      sq_nonneg (count (corrected h f) N s w + h s),
      sq_nonneg (h (endpoint N s w) + h s)]
  · rw [expectation_mul, expectation_add, expectation_add, expectation_const r hr]
    linarith [count_square_bound r hr (corrected h f) center bound N s,
      endpoint_square_bound r hr stable N s]

private theorem count_removalError (r : Rates) (N s : ℕ) (w : Word N) :
    count (removalError r) N s w = removals N s w - N * arrivalProbability r := by
  induction N generalizing s with
  | zero => simp [count]
  | succ N ih =>
    simp only [removals, count, removalError, Nat.cast_succ]
    rw [ih]
    ring

private theorem count_deletionError (r : Rates) (N s : ℕ) (w : Word N) :
    count (deletionError r) N s w = deletions N s w - deletionRate r * removals N s w := by
  induction N generalizing s with
  | zero => simp [count]
  | succ N ih =>
    simp only [deletions, removals, count, deletionError]
    rw [ih]
    ring

private theorem stable_second_moments (r : Rates) (hr : Positive r)
    (stable : r.lam ≤ r.mu+r.a) (N s : ℕ) :
    expectation r N (fun w => (deletions N s w - deletionRate r * removals N s w)^2) ≤
      21*N+6*(s:ℝ)^2 ∧
    expectation r N (fun w => (removals N s w - (N:ℝ)*arrivalProbability r)^2) ≤
      21*N+6*(s:ℝ)^2 := by
  constructor
  · simpa only [count_deletionError] using count_square_with_potential r hr stable
      (deletionPotential r) (deletionError r) (potential_le r hr)
      (deletion_corrected_center r hr) (deletion_corrected_bound r hr) N s
  · simpa only [count_removalError] using count_square_with_potential r hr stable
      removalPotential (removalError r) removal_potential_le
      (removal_corrected_center r hr) (removal_corrected_bound r hr) N s

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

private theorem atomMeasure_single (r : Rates) (e : Event) :
    atomMeasure r {e} = ENNReal.ofReal (probability r e) := by
  simp [atomMeasure, Measure.finsetSum_apply, Measure.dirac_apply', Pi.single_apply,
    mul_ite, eq_comm]

private theorem atomMeasure_probability (r : Rates) (hr : Positive r) :
    IsProbabilityMeasure (atomMeasure r) := by
  refine ⟨?_⟩
  simp only [atomMeasure, Measure.finsetSum_apply,
    Measure.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_of_mem (Set.mem_univ _) (fun _ => _), smul_eq_mul, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun e _ => probability_nonneg r hr e,
    probability_sum r hr, ENNReal.ofReal_one]

private theorem firstEvents_measurable (N : ℕ) : Measurable (firstEvents N) :=
  measurable_pi_lambda _ fun i => measurable_pi_apply i.val

private theorem cylinder_weight (r : Rates) (hr : Positive r) (N : ℕ) (w : Word N) :
    streamLaw r (firstEvents N ⁻¹' ({w} : Set (Word N))) = ENNReal.ofReal (weight r w) := by
  let := atomMeasure_probability r hr
  let t (i : ℕ) : Set Event := if h : i < N then {w ⟨i,h⟩} else Set.univ
  have he : firstEvents N ⁻¹' ({w} : Set (Word N)) = Set.pi (↑(range N)) t := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Finset.mem_coe,
      mem_range, t]
    constructor
    · intro h i hi
      simpa [hi, firstEvents] using congrFun h ⟨i, hi⟩
    · intro h
      funext i
      simpa [i.isLt, firstEvents] using h i i.isLt
  rw [he, streamLaw, Measure.infinitePi_pi _ (fun _ _ => DiscreteMeasurableSpace.forall_measurableSet _)]
  rw [← Fin.prod_univ_eq_prod_range, weight, ENNReal.ofReal_prod_of_nonneg]
  · exact prod_congr rfl fun i _ => by simp [t, i.isLt, atomMeasure_single]
  · exact fun i _ => probability_nonneg r hr (w i)

private theorem stream_chebyshev (r : Rates) (hr : Positive r) (N : ℕ)
    (f : Word N → ℝ) {u : ℝ} (hu : 0 < u) :
    streamLaw r {ω | u ≤ |f (firstEvents N ω)|} ≤
      ENNReal.ofReal (expectation r N (fun w => (f w)^2) / u^2) := by
  classical
  let good := univ.filter (fun w : Word N => u ≤ |f w|)
  have he : {ω | u ≤ |f (firstEvents N ω)|} = firstEvents N ⁻¹' (↑good : Set (Word N)) := by
    ext ω
    simp [good]
  rw [he, ← sum_measure_preimage_singleton good (fun w _ =>
    (measurableSet_singleton w).preimage (firstEvents_measurable N))]
  simp_rw [cylinder_weight r hr]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun w _ => weight_nonneg r hr w)]
  apply ENNReal.ofReal_le_ofReal
  rw [le_div_iff₀ (sq_pos_of_pos hu), sum_mul]
  refine le_trans (b := ∑ w ∈ good, weight r w * (f w)^2)
    (sum_le_sum (fun w hw => ?_)) ?_
  · have hh : u ≤ |f w| := (mem_filter.mp hw).2
    have hsq : u^2 ≤ (f w)^2 := by
      calc
        u^2 ≤ |f w|^2 := sq_le_sq' (by linarith [abs_nonneg (f w)]) hh
        _ = _ := sq_abs _
    exact mul_le_mul_of_nonneg_left hsq (weight_nonneg r hr w)
  · exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun w _ _ =>
      mul_nonneg (weight_nonneg r hr w) (sq_nonneg (f w))

private theorem firstEvents_snoc (n : ℕ) (ω : ℕ → Event) :
    firstEvents (n+1) ω = Fin.snoc (firstEvents n ω) (ω n) := by
  funext i
  refine Fin.lastCases (by simp [firstEvents]) (fun j => by simp [firstEvents]) i

private theorem count_step (c : ℕ → Event → ℝ) (s n : ℕ) (ω : ℕ → Event) :
    count c (n+1) s (firstEvents (n+1) ω) =
      count c n s (firstEvents n ω) + c (endpoint n s (firstEvents n ω)) (ω n) := by
  rw [firstEvents_snoc, count_snoc]

private theorem bounded_step_difference {x : ℕ → ℝ} {B : ℝ}
    (h : ∀ n, |x (n+1) - x n| ≤ B) (m n : ℕ) (hmn : m ≤ n) :
    |x n - x m| ≤ B * ((n:ℝ)-m) := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    rw [show x (n+1)-x m = (x (n+1)-x n)+(x n-x m) by ring]
    have := abs_add_le (x (n+1)-x n) (x n-x m)
    rw [Nat.cast_succ]
    linarith [h n]

-- Chebyshev and Borel–Cantelli give convergence on square times.
-- Bounded increments control the gaps between consecutive squares.
private theorem stream_vanish (r : Rates) (hr : Positive r)
    (f : (n : ℕ) → Word n → ℝ) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (mom : ∀ n, expectation r n (fun w => (f n w)^2) ≤ A*(n+1))
    (step : ∀ ω n, |f (n+1) (firstEvents (n+1) ω)-f n (firstEvents n ω)| ≤ B) :
    ∀ᵐ ω ∂streamLaw r, Tendsto (fun n : ℕ => f n (firstEvents n ω)/n) atTop (𝓝 0) := by
  have sublimit (ε : ℝ) (hε : 0 < ε) : ∀ᵐ ω ∂streamLaw r, ∀ᶠ k : ℕ in atTop,
      |f ((k+1)^2) (firstEvents ((k+1)^2) ω)| < ε*((k+1:ℕ):ℝ)^2 := by
    let bad (k : ℕ) := {ω | ε*((k+1:ℕ):ℝ)^2 ≤ |f ((k+1)^2) (firstEvents ((k+1)^2) ω)|}
    let g (k : ℕ) : ℝ := (2*A/ε^2) * (((k+1:ℕ):ℝ)^2)⁻¹
    have hg : Summable g := by
      exact (((summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.mpr
        (by decide : 1 < 2))).mul_left (2*A/ε^2))
    have hg0 (k : ℕ) : 0 ≤ g k := by unfold g; positivity
    have hmajor (k : ℕ) : streamLaw r (bad k) ≤ ENNReal.ofReal (g k) := by
      have hK : 0 < ((k+1:ℕ):ℝ)^2 := by positivity
      refine (stream_chebyshev r hr _ (f ((k+1)^2)) (mul_pos hε hK)).trans ?_
      apply ENNReal.ofReal_le_ofReal
      refine (div_le_div_of_nonneg_right (mom _) (sq_nonneg _)).trans ?_
      simp only [Nat.cast_pow]
      unfold g
      field_simp [hε.ne', hK.ne']
      nlinarith [mul_nonneg hA (show 0 ≤ ((k+1:ℕ):ℝ)^2 - 1 by
        have h : (1 : ℝ) ≤ ((k+1:ℕ):ℝ)^2 := by
          exact_mod_cast (Nat.one_le_pow 2 (k+1) (Nat.succ_pos k))
        linarith)]
    have hsum : (∑' k, streamLaw r (bad k)) ≠ ∞ := by
      apply ne_of_lt
      apply lt_of_le_of_lt (ENNReal.tsum_le_tsum hmajor)
      rw [← ENNReal.ofReal_tsum_of_nonneg hg0 hg]
      exact ENNReal.ofReal_lt_top
    simpa only [bad, Set.mem_ofPred_eq, not_le] using ae_eventually_notMem hsum
  have hall := ae_all_iff.2 (fun j : ℕ => sublimit (1/(j+1)) (by positivity))
  filter_upwards [hall] with ω hω
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt (show 0 < ε/2 by positivity)
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hω j)
  obtain ⟨J, hJ⟩ := exists_nat_gt (4*B/ε)
  refine ⟨(max (K+1) (J+1))^2, fun n hn => ?_⟩
  let k := n.sqrt
  have hkn : k^2 ≤ n := Nat.sqrt_le' n
  have hkL : max (K+1) (J+1) ≤ k := Nat.le_sqrt'.2 hn
  have hkK : K+1 ≤ k := (le_max_left _ _).trans hkL
  have hkJ : J+1 ≤ k := (le_max_right _ _).trans hkL
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hn0 : 0 < (n:ℝ) := by
    have := sq_pos_of_pos hk0
    have hk' : (k:ℝ)^2 ≤ n := by exact_mod_cast hkn
    linarith
  have hf := hK (k-1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at hf
  have h₁ : |f (k^2) (firstEvents (k^2) ω)| < (ε/2)*(n:ℝ) := by
    apply hf.trans_le
    exact mul_le_mul hj.le (by exact_mod_cast hkn) (sq_nonneg _) (by positivity)
  have hgap : (n:ℝ) - (k:ℝ)^2 ≤ 2*k := by
    have hg := Nat.sqrt_le_add n
    have hh : (n:ℝ) ≤ (k:ℝ)^2 + 2*k := by
      exact_mod_cast (show n ≤ k^2 + 2*k by simpa [k, pow_two, two_mul, add_assoc] using hg)
    linarith
  have hjk : 4*B/ε < k := hJ.trans_le (by exact_mod_cast (show J ≤ k by omega))
  have h₂ : B*((n:ℝ)-(k:ℝ)^2) ≤ (ε/2)*n := by
    refine (mul_le_mul_of_nonneg_left hgap hB).trans ?_
    have hεk := (div_lt_iff₀ hε).mp hjk
    have hproduct := mul_le_mul_of_nonneg_left hεk.le hk0.le
    have hkn' : (k:ℝ)^2 ≤ n := by exact_mod_cast hkn
    nlinarith [mul_le_mul_of_nonneg_left hkn' hε.le]
  have hh := bounded_step_difference (x := fun n => f n (firstEvents n ω)) (step ω) (k^2) n hkn
  rw [Nat.cast_pow] at hh
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hn0, div_lt_iff₀ hn0]
  have ht := abs_add_le (f n (firstEvents n ω)-f (k^2) (firstEvents (k^2) ω))
    (f (k^2) (firstEvents (k^2) ω))
  rw [sub_add_cancel] at ht
  linarith

private theorem bounded_count_vanish (r : Rates) (hr : Positive r) (s : ℕ)
    (c : ℕ → Event → ℝ) (center : ∀ t, ∑ e, probability r e * c t e = 0)
    (bound : ∀ t e, |c t e| ≤ 2) :
    ∀ᵐ ω ∂streamLaw r,
      Tendsto (fun n : ℕ => count c n s (firstEvents n ω)/n) atTop (𝓝 0) := by
  have hb t e : (c t e)^2 ≤ 4 := by
    have hh := abs_le.mp (bound t e)
    have ht := sq_le_sq' hh.1 hh.2
    norm_num at ht
    exact ht
  apply stream_vanish r hr (fun n w => count c n s w) (A := 4) (B := 2) (by norm_num)
    (by norm_num)
  · intro n
    have := count_square_bound r hr c center hb n s
    linarith
  · intro ω n
    rw [count_step, add_sub_cancel_left]
    exact bound _ _

private theorem removed_bounds (s : ℕ) (e : Event) : 0 ≤ removed s e ∧ removed s e ≤ 1 := by
  rcases s with _ | _ | k <;> cases e <;> simp [removed, deleted]

private theorem deleted_bounds (s : ℕ) (e : Event) : 0 ≤ deleted s e ∧ deleted s e ≤ 1 := by
  rcases s with _ | _ | k <;> cases e <;> norm_num [deleted]

private theorem normalized_const (a : ℝ) :
    Tendsto (fun n : ℕ => (n:ℝ)*a/n) atTop (𝓝 a) := by
  refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨1, fun n hn => ?_⟩)
  have hn' : (n:ℝ) ≠ 0 := by positivity
  field_simp

private theorem normalized_ratio {f g : ℕ → ℝ} {a b : ℝ}
    (hf : Tendsto (fun n : ℕ => f n/n) atTop (𝓝 a))
    (hg : Tendsto (fun n : ℕ => g n/n) atTop (𝓝 b)) (hb : b ≠ 0) :
    Tendsto (fun n : ℕ => f n/g n) atTop (𝓝 (a/b)) := by
  refine (hf.div hg hb).congr' (eventually_atTop.2 ⟨1, fun n hn => ?_⟩)
  have hn' : (n:ℝ) ≠ 0 := by positivity
  simp [div_div_div_cancel_right₀, hn']

private theorem stable_limit (r : Rates) (hr : Positive r) (s : ℕ)
    (stable : r.lam ≤ r.mu+r.a) :
    ∀ᵐ ω ∂streamLaw r,
      Tendsto (fun n : ℕ => deletions n s (firstEvents n ω) / removals n s (firstEvents n ω))
        atTop (𝓝 (deletionRate r)) := by
  have hrp := arrivalProbability_bounds r hr
  obtain ⟨_, _, _, _, hd, hd'⟩ := deletion_coeff_bounds r hr
  have hD : ∀ᵐ ω ∂streamLaw r,
      Tendsto (fun n : ℕ => count (deletionError r) n s (firstEvents n ω)/n) atTop (𝓝 0) := by
    apply stream_vanish r hr (fun n w => count (deletionError r) n s w)
      (A := 21+6*(s:ℝ)^2) (B := 2) (by positivity) (by norm_num)
    · intro n
      simp only [count_deletionError]
      nlinarith [(stable_second_moments r hr stable n s).1,
        mul_nonneg (sq_nonneg (s:ℝ)) (Nat.cast_nonneg (α := ℝ) n)]
    · intro ω n
      rw [count_step, add_sub_cancel_left]
      let k := endpoint n s (firstEvents n ω)
      have h₁ := removed_bounds k (ω n)
      have h₂ := deleted_bounds k (ω n)
      unfold deletionError
      rw [abs_le]
      constructor <;> nlinarith [mul_nonneg hd h₁.1, mul_nonneg hd (sub_nonneg.mpr h₁.2)]
  have hR : ∀ᵐ ω ∂streamLaw r,
      Tendsto (fun n : ℕ => count (removalError r) n s (firstEvents n ω)/n) atTop (𝓝 0) := by
    apply stream_vanish r hr (fun n w => count (removalError r) n s w)
      (A := 21+6*(s:ℝ)^2) (B := 2) (by positivity) (by norm_num)
    · intro n
      simp only [count_removalError]
      nlinarith [(stable_second_moments r hr stable n s).2,
        mul_nonneg (sq_nonneg (s:ℝ)) (Nat.cast_nonneg (α := ℝ) n)]
    · intro ω n
      rw [count_step, add_sub_cancel_left]
      have hh := removed_bounds (endpoint n s (firstEvents n ω)) (ω n)
      unfold removalError
      rw [abs_le]
      constructor <;> linarith [hrp.1, hrp.2, hh.1, hh.2]
  filter_upwards [hD, hR] with ω hωD hωR
  simp only [count_deletionError] at hωD
  simp only [count_removalError] at hωR
  have hRn : Tendsto (fun n : ℕ => removals n s (firstEvents n ω)/n) atTop
      (𝓝 (arrivalProbability r)) := by
    simpa only [sub_div, sub_add_cancel, zero_add] using hωR.add (normalized_const (arrivalProbability r))
  have hDn : Tendsto (fun n : ℕ => deletions n s (firstEvents n ω)/n) atTop
      (𝓝 (deletionRate r * arrivalProbability r)) := by
    simpa only [sub_div, mul_div_assoc, sub_add_cancel, zero_add] using
      hωD.add (tendsto_const_nhds.mul hRn : Tendsto
        (fun n : ℕ => deletionRate r * (removals n s (firstEvents n ω)/n))
        atTop (𝓝 (deletionRate r * arrivalProbability r)))
  simpa only [mul_div_cancel_right₀ _ hrp.1.ne'] using normalized_ratio hDn hRn hrp.1.ne'

private theorem count_center_const (c : Event → ℝ) (m : ℝ) (n s : ℕ) (w : Word n) :
    count (fun _ e => c e - m) n s w = count (fun _ e => c e) n s w - (n:ℝ)*m := by
  induction n generalizing s with
  | zero => simp [count]
  | succ n ih => simp only [count, ih, Nat.cast_succ]; ring

private theorem fixed_count_limit (r : Rates) (hr : Positive r) (s : ℕ)
    (f : Event → ℝ) (hf : ∀ e, |f e| ≤ 1) :
    ∀ᵐ ω ∂streamLaw r, Tendsto (fun n : ℕ => count (fun _ e => f e) n s (firstEvents n ω)/n)
      atTop (𝓝 (∑ e, probability r e * f e)) := by
  let m := ∑ e, probability r e * f e
  have hm : |m| ≤ 1 := calc
    |m| ≤ ∑ e, |probability r e * f e| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ e, probability r e := sum_le_sum fun e _ => by
      rw [abs_mul, abs_of_nonneg (probability_nonneg r hr e)]
      simpa using mul_le_mul_of_nonneg_left (hf e) (probability_nonneg r hr e)
    _ = 1 := probability_sum r hr
  have h := bounded_count_vanish r hr s (fun _ e => f e - m) (by
    intro t
    simp_rw [mul_sub, sum_sub_distrib]
    rw [← sum_mul, probability_sum r hr, one_mul, sub_self])
    (fun t e => (abs_sub _ _).trans (by linarith [hf e, hm]))
  filter_upwards [h] with ω hω
  simp only [count_center_const] at hω
  simpa only [sub_div, sub_add_cancel, zero_add] using hω.add (normalized_const m)

private def drift : Event → ℝ
  | arrival => 1 | service => -1 | anti => -1 | leave => 0

private def busyDeletion : Event → ℝ
  | anti => 1 | _ => 0

private def busyRemoval : Event → ℝ
  | anti | service => 1 | _ => 0

private theorem drift_bound (s : ℕ) (e : Event) : (s:ℝ)+drift e ≤ (move s e : ℝ) := by
  rcases s with _ | _ | k <;> cases e <;>
    simp [drift, move, serviceMove, waitMove, Nat.cast_succ]
  norm_num

-- The state dominates the walk that counts every service and anti-customer mark
-- as a decrement, including marks that occur at empty states.
private theorem endpoint_ge_drift (s n : ℕ) (ω : ℕ → Event) :
    (s:ℝ)+count (fun _ e => drift e) n s (firstEvents n ω) ≤
      (endpoint n s (firstEvents n ω):ℝ) := by
  induction n with
  | zero => simp [endpoint, count]
  | succ n ih =>
    rw [count_step, firstEvents_snoc, endpoint_snoc]
    linarith [drift_bound (endpoint n s (firstEvents n ω)) (ω n)]

private theorem eventually_busy (r : Rates) (hr : Positive r) (s : ℕ)
    (supercritical : r.mu+r.a < r.lam) :
    ∀ᵐ ω ∂streamLaw r, ∀ᶠ n : ℕ in atTop, 2 ≤ endpoint n s (firstEvents n ω) := by
  have h := fixed_count_limit r hr s drift (fun e => by cases e <;> norm_num [drift])
  let m := (r.lam-r.mu-r.a)/scale r.lam r.mu r.a r.v
  have hm : 0 < m := div_pos (by linarith) (scale_pos r hr)
  have he : (∑ e, probability r e * drift e) = m := by
    rw [sum_event]
    norm_num [probability, drift, m, sub_div]
    ring
  filter_upwards [h] with ω hω
  rw [he] at hω
  have hpos := hω.eventually (eventually_gt_nhds (show m/2 < m by linarith))
  have hlarge := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (4/m)
  filter_upwards [hpos, hlarge] with n hn hlarge
  have hn0 : 0 < (n:ℝ) := (div_pos (by norm_num) hm).trans_le hlarge
  have hc := (lt_div_iff₀ hn0).1 hn
  have hnc := (div_le_iff₀ hm).1 hlarge
  have htwo : (2:ℝ) ≤ (endpoint n s (firstEvents n ω):ℝ) := by
    nlinarith [endpoint_ge_drift s n ω, Nat.cast_nonneg (α := ℝ) s]
  exact_mod_cast htwo

private theorem count_agrees_after (s : ℕ) (ω : ℕ → Event) (f g : ℕ → Event → ℝ)
    (ha : ∀ᶠ n : ℕ in atTop,
      f (endpoint n s (firstEvents n ω)) (ω n) = g (endpoint n s (firstEvents n ω)) (ω n))
    {L : ℝ} (h : Tendsto (fun n : ℕ => count g n s (firstEvents n ω)/n) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => count f n s (firstEvents n ω)/n) atTop (𝓝 L) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 ha
  let c := count f N s (firstEvents N ω) - count g N s (firstEvents N ω)
  have hc : ∀ n ≥ N, count f n s (firstEvents n ω) =
      count g n s (firstEvents n ω) + c := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => dsimp [c]; ring
    | succ n hn ih =>
      simp only [count_step, ih, hN n hn]
      ring
  have hsmall : Tendsto (fun n : ℕ => c/(n:ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, Function.comp_def] using tendsto_const_nhds.mul
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  simpa only [add_zero] using (h.add hsmall).congr' (eventually_atTop.2
    ⟨N, fun n hn => by rw [hc n hn, add_div]⟩)

private theorem supercritical_limit (r : Rates) (hr : Positive r) (s : ℕ)
    (overload : r.mu+r.a < r.lam) :
    ∀ᵐ ω ∂streamLaw r,
      Tendsto (fun n : ℕ => deletions n s (firstEvents n ω) / removals n s (firstEvents n ω))
        atTop (𝓝 (r.a/(r.mu+r.a))) := by
  have hD := fixed_count_limit r hr s busyDeletion (fun e => by cases e <;> norm_num [busyDeletion])
  have hR := fixed_count_limit r hr s busyRemoval (fun e => by cases e <;> norm_num [busyRemoval])
  filter_upwards [hD, hR, eventually_busy r hr s overload] with ω hωD hωR hbusy
  have heD : (∑ e, probability r e * busyDeletion e) = r.a/scale r.lam r.mu r.a r.v := by
    rw [sum_event]
    simp [probability, busyDeletion]
  have heR : (∑ e, probability r e * busyRemoval e) = (r.mu+r.a)/scale r.lam r.mu r.a r.v := by
    rw [sum_event]
    simp [probability, busyRemoval, add_div]
  rw [heD] at hωD
  rw [heR] at hωR
  have hD' := count_agrees_after s ω deleted (fun _ => busyDeletion) (hbusy.mono (fun n hn => by
    cases h : endpoint n s (firstEvents n ω) with
    | zero => omega
    | succ k =>
      cases k with
      | zero => omega
      | succ k => cases ω n <;> simp [deleted, busyDeletion])) hωD
  have hR' := count_agrees_after s ω removed (fun _ => busyRemoval) (hbusy.mono (fun n hn => by
    cases h : endpoint n s (firstEvents n ω) with
    | zero => omega
    | succ k =>
      cases k with
      | zero => omega
      | succ k => cases ω n <;> simp [removed, deleted, busyRemoval])) hωR
  have hμa := add_pos hr.mu hr.a
  have hT := scale_pos r hr
  have hratio := normalized_ratio hD' hR' (div_pos hμa hT).ne'
  rwa [div_div_div_cancel_right₀ hT.ne'] at hratio

end OMA.S_mo_210007

open OMA.S_mo_210007

theorem OMA.solution : type_of% @OMA.S_mo_210007.main := by
  intro r hr
  refine ⟨stationary_iff r hr, stationary_flux r hr, ?_, stable_second_moments r hr⟩
  intro s
  by_cases h : r.mu+r.a < r.lam
  · simpa only [if_pos h] using supercritical_limit r hr s h
  · rw [if_neg h]
    exact stable_limit r hr s (le_of_not_gt h)
