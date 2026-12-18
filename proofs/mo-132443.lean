import OMAStatements.S_mo_132443

open OMA.S_mo_132443 Finset
open scoped BigOperators

namespace AverageReward

variable {S A : Type} [Fintype S] [Fintype A]

private theorem integrate_incoming (P : S → A → S → ℝ) (m : S → A → ℝ) (h : S → ℝ) :
    (∑ y, incoming P m y*h y) = ∑ x, ∑ a, m x a*(∑ y, P x a y*h y) := by
  unfold incoming
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  ring

private theorem reference_mass (P : S → A → S → ℝ) (m : S → A → ℝ) (v : ℝ)
    (hP : ∀ x a, (∑ y, P x a y) = 1) (hm : mass m = 1)
    (hv : ∀ y, v*(∑ a, m y a) = incoming P m y) : v = 1 := by
  have hin : (∑ y, incoming P m y) = mass m := by
    simpa [mass,hP] using (integrate_incoming P m (fun _ => 1))
  calc
    v = v*mass m := by rw [hm, mul_one]
    _ = ∑ y, v*(∑ a, m y a) := by unfold mass; rw [mul_sum]
    _ = ∑ y, incoming P m y := sum_congr rfl (fun y _ => hv y)
    _ = 1 := hin.trans hm

private theorem reward_certificate (P : S → A → S → ℝ) (m r : S → A → ℝ)
    (h : S → ℝ) (hm : occupation P m) :
    reward m r = reward m (residual P r h) ∧
    (∀ lo hi : ℝ,
      (∀ x a, 0 < m x a → lo ≤ residual P r h x a) →
      (∀ x a, 0 < m x a → residual P r h x a ≤ hi) →
      lo ≤ reward m r ∧ reward m r ≤ hi) := by
  have hcancel : (∑ x, ∑ a, m x a*h x) =
      ∑ x, ∑ a, m x a*(∑ y, P x a y*h y) := by
    rw [← integrate_incoming]
    apply sum_congr rfl
    intro x _
    rw [← sum_mul, hm.2.2 x]
  have hrew : reward m r = reward m (residual P r h) := by
    have he (x : S) (a : A) :
        m x a*residual P r h x a =
        m x a*r x a + m x a*(∑ y, P x a y*h y) - m x a*h x := by
      unfold residual returnWithBias
      ring
    simp only [reward,he,sum_sub_distrib,sum_add_distrib]
    rw [hcancel]
    ring
  refine ⟨hrew, fun lo hi hlo hhi => ?_⟩
  have hconst (c : ℝ) : reward m (fun _ _ => c) = c := by
    unfold reward
    have ha (x : S) : (∑ a, m x a*c) = (∑ a, m x a)*c := (sum_mul ..).symm
    simp only [ha,← sum_mul]
    change mass m*c=c
    rw [hm.2.1, one_mul]
  rw [hrew,← hconst lo,← hconst hi]
  unfold reward
  constructor <;> apply sum_le_sum <;> intro x _ <;> apply sum_le_sum <;> intro a _
  · by_cases hpos : 0 < m x a
    · exact mul_le_mul_of_nonneg_left (hlo x a hpos) hpos.le
    · have hz : m x a=0 := le_antisymm (le_of_not_gt hpos) (hm.1 x a)
      simp [hz]
  · by_cases hpos : 0 < m x a
    · exact mul_le_mul_of_nonneg_left (hhi x a hpos) hpos.le
    · have hz : m x a=0 := le_antisymm (le_of_not_gt hpos) (hm.1 x a)
      simp [hz]

private theorem controlled_rows [Nonempty A] (P : S → A → S → ℝ) (r : S → A → ℝ)
    (ν : S → ℝ) (ε l u : ℝ) (h g : S → ℝ) (hP : ∀ x a, (∑ y, P x a y) = 1)
    (hν : (∑ y, ν y) = 1) (hminor : ∀ x a y, ε*ν y ≤ P x a y)
    (hd : ∀ y, l ≤ h y-g y ∧ h y-g y ≤ u) :
    ∀ x x', (bellman P r h x-bellman P r g x) -
      (bellman P r h x'-bellman P r g x') ≤ (1-ε)*(u-l) := by
  let d : S → ℝ := fun y => h y-g y
  let R : S → A → S → ℝ := fun x a y => P x a y-ε*ν y
  let c : ℝ := ε*(∑ y, ν y*d y)
  have hRn (x : S) (a : A) (y : S) : 0 ≤ R x a y := sub_nonneg.2 (hminor x a y)
  have hRmass (x : S) (a : A) : (∑ y, R x a y) = 1-ε := by
    dsimp [R]
    rw [sum_sub_distrib,← mul_sum,hν,hP x a,mul_one]
  have hsplit (x : S) (a : A) :
      returnWithBias P r h x a-returnWithBias P r g x a =
        c+∑ y, R x a y*d y := by
    calc
      _ = ∑ y, P x a y*d y := by
        unfold returnWithBias
        simp only [d,mul_sub,sum_sub_distrib]
        ring
      _ = _ := by
        dsimp [c]
        rw [mul_sum,← sum_add_distrib]
        apply sum_congr rfl
        intro y _
        dsimp [R]
        ring
  have hq (x : S) (a : A) :
      c+(1-ε)*l ≤ returnWithBias P r h x a-returnWithBias P r g x a ∧
      returnWithBias P r h x a-returnWithBias P r g x a ≤ c+(1-ε)*u := by
    rw [hsplit]
    constructor
    · rw [add_le_add_iff_left]
      rw [← hRmass x a,sum_mul]
      exact sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (hd y).1 (hRn x a y))
    · rw [add_le_add_iff_left]
      rw [← hRmass x a,sum_mul]
      exact sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (hd y).2 (hRn x a y))
  have hgmax (x : S) (a : A) : returnWithBias P r g x a ≤ bellman P r g x :=
    le_sup' _ (mem_univ a)
  have hhmax (x : S) (a : A) : returnWithBias P r h x a ≤ bellman P r h x :=
    le_sup' _ (mem_univ a)
  have hb (x : S) :
      c+(1-ε)*l ≤ bellman P r h x-bellman P r g x ∧
      bellman P r h x-bellman P r g x ≤ c+(1-ε)*u := by
    constructor
    · have hh : bellman P r g x ≤ bellman P r h x-(c+(1-ε)*l) := by
        apply sup'_le _ _
        intro a _
        linarith only [(hq x a).1,hhmax x a]
      linarith
    · have hh : bellman P r h x ≤ bellman P r g x+(c+(1-ε)*u) := by
        apply sup'_le _ _
        intro a _
        linarith only [(hq x a).2,hgmax x a]
      linarith
  intro x x'
  linarith only [(hb x).2,(hb x').1,show (1-ε)*(u-l) = (1-ε)*u-(1-ε)*l by ring]

private theorem total_variation (p q h : S → ℝ) (l u : ℝ)
    (hm : (∑ y, p y) = (∑ y, q y)) (hh : ∀ y, l ≤ h y ∧ h y ≤ u) :
    |(∑ y, p y*h y)-(∑ y, q y*h y)| ≤ tv p q*(u-l) := by
  let c := (l+u)/2
  have hshift : (∑ y, p y*h y)-(∑ y, q y*h y) = ∑ y, (p y-q y)*(h y-c) := by
    symm
    calc
      _ = (∑ y, (p y-q y)*h y)-(∑ y, (p y-q y)*c) := by
        rw [← sum_sub_distrib]
        apply sum_congr rfl
        intro y _
        ring
      _ = _ := by
        rw [← sum_mul]
        simp only [sub_mul,sum_sub_distrib,hm,sub_self,zero_mul,sub_zero]
  rw [hshift]
  calc
    _ ≤ ∑ y, |(p y-q y)*(h y-c)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ y, |p y-q y| * ((u-l)/2) := by
      apply sum_le_sum
      intro y _
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_,?_⟩) (abs_nonneg _)
      · dsimp [c]; linarith only [(hh y).1]
      · dsimp [c]; linarith only [(hh y).2]
    _ = tv p q*(u-l) := by unfold tv; rw [← sum_mul]; ring

private theorem aggregate_test {C : Type} [Fintype C] [DecidableEq C]
    (tag : S → C) (p : S → ℝ) (h : C → ℝ) :
    (∑ j, aggregate tag p j*h j) = ∑ y, p y*h (tag y) := by
  rw [← Finset.sum_fiberwise univ tag (fun y => p y*h (tag y))]
  apply sum_congr rfl
  intro j _
  unfold aggregate
  rw [sum_mul]
  apply sum_congr rfl
  intro y hy
  rw [(mem_filter.1 hy).2]

private theorem transfer_certificate {C : Type} [Fintype C] [DecidableEq C]
    (tag : S → C) (P : S → A → S → ℝ) (Q : C → A → C → ℝ)
    (m r : S → A → ℝ) (s : C → A → ℝ) (h : C → ℝ) (l u lo hi δr δp : ℝ)
    (hm : occupation P m) (hP : ∀ x a, (∑ y, P x a y) = 1)
    (hQ : ∀ i a, (∑ j, Q i a j) = 1) (hlu : l ≤ u) (hh : ∀ j, l ≤ h j ∧ h j ≤ u)
    (hr : ∀ x a, |r x a-s (tag x) a| ≤ δr)
    (hp : ∀ x a, tv (aggregate tag (P x a)) (Q (tag x) a) ≤ δp)
    (hlo : ∀ x a, 0 < m x a → lo ≤ residual Q s h (tag x) a)
    (hhi : ∀ x a, 0 < m x a → residual Q s h (tag x) a ≤ hi) :
    lo-(δr+δp*(u-l)) ≤ reward m r ∧ reward m r ≤ hi+(δr+δp*(u-l)) := by
  let b : S → ℝ := fun x => h (tag x)
  have hres (x : S) (a : A) :
      |residual P r b x a-residual Q s h (tag x) a| ≤ δr+δp*(u-l) := by
    have hmass : (∑ j, aggregate tag (P x a) j) = (∑ j, Q (tag x) a j) := by
      rw [hQ (tag x) a,← hP x a]
      simpa using aggregate_test tag (P x a) (fun _ => 1)
    have hnorm := (total_variation (aggregate tag (P x a)) (Q (tag x) a) h l u hmass hh).trans
      (mul_le_mul_of_nonneg_right (hp x a) (sub_nonneg.2 hlu))
    have hd : residual P r b x a-residual Q s h (tag x) a =
        (r x a-s (tag x) a) + ((∑ j, aggregate tag (P x a) j*h j)-(∑ j, Q (tag x) a j*h j)) := by
      unfold residual returnWithBias
      rw [aggregate_test]
      dsimp [b]
      ring
    rw [hd]
    exact (abs_add_le _ _).trans (add_le_add (hr x a) hnorm)
  apply (reward_certificate P m r b hm).2
  · intro x a hxa
    linarith only [(abs_le.mp (hres x a)).1,hlo x a hxa]
  · intro x a hxa
    linarith only [(abs_le.mp (hres x a)).2,hhi x a hxa]

end AverageReward

theorem OMA.solution : type_of% @OMA.S_mo_132443.main :=
  ⟨fun _ _ _ _ => AverageReward.reference_mass, fun _ _ _ _ => AverageReward.reward_certificate,
    fun _ _ _ _ _ => AverageReward.controlled_rows, fun _ _ => AverageReward.total_variation,
    fun _ _ _ _ _ _ _ => AverageReward.transfer_certificate⟩
