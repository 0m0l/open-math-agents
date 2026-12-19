import OMAStatements.S_arxiv_2112_01385

/-! Pair coloring from Proposition 2.4 of Bucić et al., arXiv:2112.01385. -/
open Finset OMA.S_arxiv_2112_01385
namespace Tight
noncomputable section

variable {n : ℕ}
abbrev Pair (n : ℕ) := Fin n × Fin n
abbrev Tint (n : ℕ) := Pair n → ℝ

def sorted (e : Finset (Fin n)) (v : Fin n × Fin n × Fin n) :=
  v.1 < v.2.1 ∧ v.2.1 < v.2.2 ∧ e = {v.1, v.2.1, v.2.2}

lemma sortedExists {e : Finset (Fin n)} (he : e.card = 3) : ∃ v, sorted e v := by
  obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := card_eq_three.mp he
  rcases lt_or_gt_of_ne hxy with h|h <;> rcases lt_or_gt_of_ne hxz with j|j <;>
    rcases lt_or_gt_of_ne hyz with k|k
  · exact ⟨(x,y,z),h,k,rfl⟩
  · exact ⟨(x,z,y),j,k,by ext; simp; tauto⟩
  · exact (lt_asymm j (h.trans k)).elim
  · exact ⟨(z,x,y),j,h,by ext; simp; tauto⟩
  · exact ⟨(y,x,z),h,j,by ext; simp; tauto⟩
  · exact (lt_asymm k (h.trans j)).elim
  · exact ⟨(y,z,x),k,j,by ext; simp; tauto⟩
  · exact ⟨(z,y,x),k,h,by ext; simp; tauto⟩

def weight (q : Tint n) (e : Finset (Fin n)) : ℝ :=
  if h : e.card = 3 then
    let v := (sortedExists h).choose
    (1 - q (v.1, v.2.1)) * (1 - q (v.1, v.2.2)) * q (v.2.1, v.2.2)
  else 0

lemma weightSpec {e : Finset (Fin n)} (he : e.card = 3) :
    ∃ a b c, a < b ∧ b < c ∧ e = {a,b,c} ∧
      ∀ q : Tint n, weight q e = (1 - q (a,b)) * (1 - q (a,c)) * q (b,c) := by
  have h := (sortedExists he).choose_spec
  exact ⟨_,_,_,h.1,h.2.1,h.2.2,fun q => by rw [weight, dif_pos he]⟩

def graph (q : Tint n) : Edges n :=
  open scoped Classical in
  (univ.powersetCard 3).filter fun e => weight q e = 1

lemma uniform (q : Tint n) {e} (h : e ∈ graph q) : e.card = 3 :=
  (mem_powersetCard.mp (mem_filter.mp h).1).2

def binary (q : Tint n) := ∀ i, q i = 0 ∨ q i = 1

def phase (q : Tint n) (a b : Fin n) : ℕ :=
  if a < b then (if q (a,b) = 1 then 1 else 0) else (if q (b,a) = 1 then 1 else 2)

lemma edgePhase {q : Tint n} (hq : binary q) {x y z : Fin n}
    (h : ({x,y,z} : Finset _) ∈ graph q) :
    phase q y z = (phase q x y + 1) % 3 := by
  obtain ⟨a,b,c,hab,hbc,he,hw⟩ := weightSpec (uniform q h)
  have hw' := (mem_filter.mp h).2
  rw [hw] at hw'
  have hc : q (a,b) = 0 ∧ q (a,c) = 0 ∧ q (b,c) = 1 := by
    rcases hq (a,b) with h₁|h₁ <;> rcases hq (a,c) with h₂|h₂ <;>
      rcases hq (b,c) with h₃|h₃ <;> norm_num [h₁,h₂,h₃] at hw'
    simp [h₁,h₂,h₃]
  have hp : (x = a ∧ y = b ∧ z = c) ∨ (x = a ∧ y = c ∧ z = b) ∨
      (x = b ∧ y = a ∧ z = c) ∨ (x = b ∧ y = c ∧ z = a) ∨
      (x = c ∧ y = a ∧ z = b) ∨ (x = c ∧ y = b ∧ z = a) := by
    have ha := he.ge (show a ∈ ({a,b,c} : Finset _) by simp)
    have hb := he.ge (show b ∈ ({a,b,c} : Finset _) by simp)
    have hd := he.ge (show c ∈ ({a,b,c} : Finset _) by simp)
    simp only [mem_insert, mem_singleton] at ha hb hd
    grind
  have hac := hab.trans hbc
  rcases hp with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
      ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    norm_num [phase, hab, hbc, hac, hab.not_gt, hbc.not_gt, hac.not_gt, hc.1, hc.2.1, hc.2.2]

lemma noCycle {q : Tint n} (hq : binary q) {l : ℕ} (hl : 0 < l) (hd : ¬ 3 ∣ l) :
    ¬ ContainsTightCycle (graph q) l := by
  rintro ⟨v,hv⟩
  let f (k : ℕ) := v ⟨k % l, Nat.mod_lt k hl⟩
  let g (k : ℕ) := phase q (f k) (f (k+1))
  have step (k : ℕ) : g (k+1) = (g k + 1) % 3 := by
    have H := edgePhase hq (hv ⟨k % l, Nat.mod_lt k hl⟩)
    simpa only [g, f, cyclicShift, Nat.mod_add_mod] using H
  have period (k : ℕ) : g k % 3 = (g 0 + k) % 3 := by
    induction k with
    | zero => simp
    | succ k ih => rw [step, Nat.mod_mod, ← Nat.mod_add_mod, ih, Nat.mod_add_mod, Nat.add_assoc]
  have wrap : g l = g 0 := by simp [g, f, Nat.add_mod]
  have H := period l
  rw [wrap] at H
  exact hd (by omega)

end
end Tight

/-! Finite exponential bound for rounding a family of multilinear functions. -/
namespace Tight
open Finset Real
noncomputable section

lemma expSmall {x t : ℝ} (hx : |x| ≤ t) (ht : t ≤ 1) :
    exp x ≤ 1 + x + t^2 := by
  have H := (le_abs_self _).trans (abs_exp_sub_one_sub_id_le (hx.trans ht))
  have H' := pow_le_pow_left₀ (abs_nonneg x) hx 2
  rw [sq_abs] at H'
  linarith

lemma expStep {x y z t : ℝ} (h : 2*y + z = 3*x)
    (hy : |y - x| ≤ t) (hz : |z - x| ≤ t) (ht : t ≤ 1) :
    2 * exp y + exp z ≤ 3 * exp x * exp (t^2) := by
  have h' : 2 * exp (y-x) + exp (z-x) ≤ 3 * exp (t^2) := by
    linarith [expSmall hy ht, expSmall hz ht, add_one_le_exp (t^2)]
  rw [exp_sub, exp_sub, ← mul_div_assoc, ← add_div] at h'
  linarith [(div_le_iff₀ (exp_pos x)).mp h']

variable {I A : Type} [DecidableEq I] [Fintype A]
def cube (q : I → ℝ) := ∀ i, q i ∈ Set.Icc (0 : ℝ) 1

lemma roundPotential (F : (I → ℝ) → A → ℝ) {t : ℝ} (ht : t ≤ 1)
    (step : ∀ q, cube q → ∀ i, q i = 1/3 → ∀ a,
      2 * F (Function.update q i 0) a + F (Function.update q i 1) a = 3 * F q a ∧
      |F (Function.update q i 0) a - F q a| ≤ t ∧
      |F (Function.update q i 1) a - F q a| ≤ t)
    (h0 : ∀ a, F (fun _ => 1/3) a = 0) (s : Finset I) :
    ∃ q, cube q ∧ (∀ i ∈ s, q i = 0 ∨ q i = 1) ∧ (∀ i ∉ s, q i = 1/3) ∧
      ∑ a, exp (F q a) ≤ Fintype.card A * exp (s.card * t^2) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 1/3, fun _ => by norm_num [Set.mem_Icc], ?_, ?_, ?_⟩
    · simp
    · simp
    · simp only [h0]; simp
  | @insert i s hi ih =>
    obtain ⟨q,hq,hb,hu,hpot⟩ := ih
    let P (b : ℝ) := ∑ a, exp (F (Function.update q i b) a)
    let K := (Fintype.card A : ℝ) * exp (((insert i s).card : ℝ) * t^2)
    have total : 2 * P 0 + P 1 ≤ 3 * K := by
      unfold P
      rw [mul_sum, ← sum_add_distrib]
      refine (sum_le_sum (g := fun a => 3 * exp (F q a) * exp (t^2)) (fun a _ => ?_)).trans ?_
      · obtain ⟨h,hy,hz⟩ := step q hq i (hu i hi) a
        exact expStep h hy hz ht
      · rw [← sum_mul, ← mul_sum]
        unfold K
        rw [card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_mul, one_mul, exp_add]
        linarith [mul_le_mul_of_nonneg_right hpot (exp_pos (t^2)).le]
    obtain ⟨b, hbit, hP⟩ : ∃ b, (b = 0 ∨ b = 1) ∧ P b ≤ K := by
      by_cases H : P 0 ≤ K
      · exact ⟨0, Or.inl rfl, H⟩
      · exact ⟨1, Or.inr rfl, by linarith⟩
    refine ⟨Function.update q i b, ?_, ?_, ?_, hP⟩
    · intro j
      by_cases hj : j = i
      · subst j
        rcases hbit with rfl|rfl <;> simp
      · rw [Function.update_of_ne hj]
        exact hq j
    · intro j hj
      by_cases H : j = i
      · subst j; simpa using hbit
      · simp only [Function.update_of_ne H]
        exact hb j ((mem_insert.mp hj).resolve_left H)
    · intro j hj
      simp only [mem_insert, not_or] at hj
      rw [Function.update_of_ne hj.1, hu j hj.2]

end
end Tight

/-! Induced counts under partial exposure of the pair coloring. -/
namespace Tight
noncomputable section
open Finset Function OMA.S_arxiv_2112_01385
variable {n : ℕ}

def score (q : Tint n) (U : Finset (Fin n)) := ∑ e ∈ U.powersetCard 3, weight q e

lemma scoreInit (U : Finset (Fin n)) :
    score (fun _ => 1/3) U = 4/27 * (U.card.choose 3 : ℝ) := by
  unfold score
  calc
    _ = ∑ _e ∈ U.powersetCard 3, (4/27 : ℝ) := by
      apply sum_congr rfl
      intro e he
      obtain ⟨_,_,_,_,_,_,h⟩ := weightSpec (mem_powersetCard.mp he).2
      rw [h]
      norm_num
    _ = _ := by simp [card_powersetCard, mul_comm]

lemma scoreEnd {q : Tint n} (hq : binary q) (U : Finset (Fin n)) :
    score q U = inducedEdgeCount (graph q) U := by
  classical
  have H : ((graph q).filter fun e => e ⊆ U) =
      (U.powersetCard 3).filter fun e => weight q e = 1 := by
    ext e
    simp [graph,mem_powersetCard,and_comm,and_assoc]
  unfold inducedEdgeCount score
  rw [H, ← sum_boole]
  apply sum_congr rfl
  intro e he
  obtain ⟨a,b,c,_,_,_,h⟩ := weightSpec (mem_powersetCard.mp he).2
  rw [h]
  rcases hq (a,b) with ha|ha <;> rcases hq (a,c) with hb|hb <;>
    rcases hq (b,c) with hc|hc <;> norm_num [ha,hb,hc]

lemma scoreLinear (q : Tint n) (i : Pair n) (hi : q i = 1/3) (U : Finset (Fin n)) :
    2 * score (update q i 0) U + score (update q i 1) U = 3 * score q U := by
  unfold score
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro e he
  obtain ⟨a,b,c,hab,hbc,_,h⟩ := weightSpec (mem_powersetCard.mp he).2
  rw [h,h,h]
  by_cases h₁ : (a,b) = i
  · subst i
    simp [update,hbc.ne',hab.ne',hi]
    ring
  by_cases h₂ : (a,c) = i
  · subst i
    simp [update,hbc.ne,hab.ne',hi]
    ring
  by_cases h₃ : (b,c) = i
  · subst i
    simp [update,hab.ne,hbc.ne,hi]
    ring
  simp only [update_of_ne h₁,update_of_ne h₂,update_of_ne h₃]
  ring

lemma weightBounds {q : Tint n} (hq : cube q) {e : Finset (Fin n)} (he : e.card = 3) :
    weight q e ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨a,b,c,_,_,_,h⟩ := weightSpec he
  rw [h]
  have f (i) : 1 - q i ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (hq i).2, sub_le_self _ (hq i).1⟩
  have g {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
      x*y ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg hx.1 hy.1, mul_le_one₀ hx.2 hy.1 hy.2⟩
  exact g (g (f _) (f _)) (hq _)

lemma scoreDiff {q : Tint n} (hq : cube q) (i : Pair n) {r : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (U : Finset (Fin n)) :
    |score q U - score (update q i r) U| ≤ n := by
  let s := univ.image fun d : Fin n => ({i.1,i.2,d} : Finset _)
  have hu : cube (update q i r) := by
    intro j
    by_cases H : j = i
    · subst j; simpa using hr
    · rw [update_of_ne H]; exact hq j
  unfold score
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ e ∈ U.powersetCard 3, if e ∈ s then (1:ℝ) else 0 := by
      apply sum_le_sum
      intro e he
      have hc := (mem_powersetCard.mp he).2
      split_ifs with hs
      · obtain ⟨ha,hb⟩ := weightBounds hq hc
        obtain ⟨ha',hb'⟩ := weightBounds hu hc
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      obtain ⟨a,b,c,_,_,he',h⟩ := weightSpec hc
      have H (x y z : Fin n) (H' : e = {x,y,z}) : (x,y) ≠ i := by
        rintro rfl
        exact hs (mem_image.mpr ⟨z,mem_univ _,H'.symm⟩)
      have h₁ := H a b c he'
      have h₂ := H a c b (by rw [he']; ext; simp; tauto)
      have h₃ := H b c a (by rw [he']; ext; simp; tauto)
      simp only [h,update_of_ne h₁,update_of_ne h₂,update_of_ne h₃,sub_self,abs_zero,le_refl]
    _ ≤ n := by
      rw [sum_boole]
      have H : ((U.powersetCard 3).filter fun e => e ∈ s) ⊆ s :=
        fun _ he => (mem_filter.mp he).2
      have hs : s.card ≤ n := card_image_le.trans (by simp)
      exact_mod_cast (card_le_card H).trans hs

end
end Tight

/-! Lower bound for the uniform density of tight cycles, arXiv:2112.01385. -/
open Finset OMA.S_arxiv_2112_01385
namespace Tight
noncomputable section

lemma simultaneous {n : ℕ} (hn : 0 < (n : ℝ)) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    ∃ q : Tint n, binary q ∧ ∀ U : Finset (Fin n),
      t / n * (4/27 * (U.card.choose 3 : ℝ) - score q U) ≤ n + (n : ℝ)^2*t^2 := by
  let F (q : Tint n) (U : Finset (Fin n)) :=
    t / n * (4/27 * (U.card.choose 3 : ℝ) - score q U)
  have h0 (U) : F (fun _ => 1/3) U = 0 := by simp only [F, scoreInit, sub_self, mul_zero]
  have step (q : Tint n) (hq : cube q) (i : Pair n) (hi : q i = 1/3) (U) :
      2 * F (Function.update q i 0) U + F (Function.update q i 1) U = 3 * F q U ∧
      |F (Function.update q i 0) U - F q U| ≤ t ∧
      |F (Function.update q i 1) U - F q U| ≤ t := by
    have H (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
        |F (Function.update q i r) U - F q U| ≤ t := by
      unfold F
      rw [← mul_sub, sub_sub_sub_cancel_left, abs_mul, abs_of_pos (div_pos ht hn)]
      exact (mul_le_mul_of_nonneg_left (scoreDiff hq i hr U) (div_pos ht hn).le).trans
        (div_mul_cancel₀ t hn.ne').le
    refine ⟨?_, H 0 (by simp), H 1 (by simp)⟩
    unfold F
    linear_combination -(t / (n:ℝ)) * scoreLinear q i hi U
  obtain ⟨q,_,hb,_,h⟩ := roundPotential F ht' step h0 univ
  refine ⟨q, fun i => hb i (mem_univ _), fun U => ?_⟩
  apply Real.exp_le_exp.mp
  have HH := (single_le_sum (f := fun a => Real.exp (F q a))
    (fun _ _ => (Real.exp_pos _).le) (mem_univ U)).trans h
  refine HH.trans ?_
  rw [Real.exp_add, Fintype.card_finset, Fintype.card_fin, card_univ, Fintype.card_prod,
    Fintype.card_fin]
  push_cast
  rw [sq (n : ℝ)]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  simpa only [← Real.exp_nat_mul, mul_one] using
    pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) Real.exp_one_gt_two.le n

lemma chooseCubic {m : ℕ} {x : ℝ} (hx : 4 ≤ x) (hm : x ≤ m) :
    x^3 / 48 ≤ (m.choose 3 : ℝ) := by
  have h : 2 ≤ m := by exact_mod_cast (show (2:ℝ) ≤ m by linarith)
  have h' : x / 2 ≤ ((m + 1 - 3 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 3 ≤ m + 1)]
    push_cast
    linarith
  have H := Nat.pow_le_choose (α := ℝ) 3 m
  norm_num [Nat.factorial] at H
  linarith [pow_le_pow_left₀ (by linarith : 0 ≤ x/2) h' 3]

lemma attainZero {l : ℕ} (hl : 0 < l) : AttainableDensity l 0 := by
  refine ⟨le_rfl, zero_le_one, fun _ _ N => ⟨N,∅,le_rfl,by simp,?_,by simp⟩⟩
  rintro ⟨v,hv⟩
  exact notMem_empty _ (hv ⟨0,hl⟩)

lemma attainBelow {l : ℕ} (hl : 0 < l) (hd : ¬ 3 ∣ l) {p : ℝ}
    (hp : 0 ≤ p) (hp' : p < 4/27) : AttainableDensity l p := by
  refine ⟨hp, by linarith, ?_⟩
  intro ε hε N
  let t := min 1 ((4/27-p) * ε^3 / 96)
  have ht : 0 < t := lt_min zero_lt_one (by have := sub_pos.mpr hp'; positivity)
  obtain ⟨n,hn⟩ := exists_nat_gt (max (N:ℝ) (max (4 / ε) (1 / t^2)))
  obtain ⟨hnN,hn'⟩ := max_lt_iff.mp hn
  have hn0 : 0 < (n:ℝ) := lt_of_le_of_lt (by positivity) hnN
  obtain ⟨he,htn⟩ := max_lt_iff.mp hn'
  rw [div_lt_iff₀ hε, mul_comm] at he
  rw [div_lt_iff₀ (sq_pos_of_pos ht)] at htn
  obtain ⟨q,hq,h⟩ := simultaneous hn0 ht (min_le_left _ _)
  refine ⟨n,graph q,by exact_mod_cast hnN.le,fun _ => uniform q,noCycle hq hl hd,?_⟩
  intro U hU
  rw [← scoreEnd hq]
  have h1 : 2*t*(n:ℝ)^3 ≤ (4/27-p) * (U.card.choose 3 : ℝ) := by
    have ht' : t ≤ (4/27-p) * ε^3 / 96 := min_le_right _ _
    linarith [mul_le_mul_of_nonneg_right ht' (by positivity : 0 ≤ (n:ℝ)^3),
      mul_le_mul_of_nonneg_left (chooseCubic he.le hU) (sub_pos.mpr hp').le]
  have h2 : 4/27 * (U.card.choose 3 : ℝ) - score q U ≤ 2*t*(n:ℝ)^3 := by
    apply le_of_mul_le_mul_left _ (div_pos ht hn0)
    apply (h U).trans
    rw [div_mul_eq_mul_div, le_div_iff₀ hn0]
    linarith [mul_le_mul_of_nonneg_right htn.le (by positivity : 0 ≤ (n:ℝ)^2)]
  linarith

lemma lower {l : ℕ} (hl : 0 < l) {b : ℝ}
    (hb : b ∈ upperBounds {p : ℝ | AttainableDensity l p}) :
    (if 3 ∣ l then 0 else (4/27 : ℝ)) ≤ b := by
  have hb0 : 0 ≤ b := hb (attainZero hl)
  split_ifs with hd
  · exact hb0
  by_contra! h
  have H : (b + 4/27)/2 ≤ b := hb (attainBelow hl hd (by linarith) (by linarith))
  linarith

end
end Tight

/-! A dense rectangle lemma for the tripartite case and for selecting common representatives. -/
namespace Tight
noncomputable section
open Finset

def shrink (d : ℝ) (k : ℕ) : ℝ := d/2 * ((d/4)^k / k.factorial)

lemma shrinkPos {d : ℝ} (hd : 0 < d) (k : ℕ) : 0 < shrink d k := by
  unfold shrink
  positivity

lemma degreeBound {n m k : ℕ} {d : ℝ} (hd : 0 < d) (hm : m ≤ n)
    (hn : (k:ℝ) ≤ d/4*n) :
    (d/4)^k / k.factorial * (n:ℝ)^k * (m - d/2*n) ≤ n * (m.choose k : ℝ) := by
  by_cases h : (m:ℝ) ≤ d/2*n
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr h)).trans
      (by positivity)
  have h' : d/4*n ≤ ((m+1-k : ℕ) : ℝ) := by
    have H : k ≤ m+1 := by exact_mod_cast (show (k:ℝ) ≤ (m:ℝ)+1 by linarith)
    rw [Nat.cast_sub H]
    push_cast
    linarith
  have H : (d/4)^k / k.factorial * (n:ℝ)^k ≤ m.choose k := by
    rw [div_mul_eq_mul_div, ← mul_pow]
    exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) h' k)
      (by positivity)).trans (Nat.pow_le_choose k m)
  rw [mul_comm (n:ℝ) (m.choose k : ℝ)]
  exact mul_le_mul H (by have : (m:ℝ) ≤ n := by exact_mod_cast hm
                         exact (sub_le_self _ (by positivity)).trans this)
    (by linarith) (by positivity)

lemma common {Y : Type} [Fintype Y] {n k : ℕ} {d : ℝ}
    (hd : 0 < d) (hn : 0 < (n:ℝ)) (hk : k ≤ n) (hk' : (k:ℝ) ≤ d/4*n)
    (B : Y → Finset (Fin n))
    (h : d * n * Fintype.card Y ≤ ∑ y, ((B y).card : ℝ)) :
    ∃ s : Finset (Fin n), s.card = k ∧
      shrink d k * Fintype.card Y ≤ ((univ.filter fun y => s ⊆ B y).card : ℝ) := by
  classical
  let T := (univ : Finset (Fin n)).powersetCard k
  let C (s : Finset (Fin n)) := (univ.filter fun y => s ⊆ B y).card
  have count : ∑ s ∈ T, (C s : ℝ) = ∑ y, ((B y).card.choose k : ℝ) := by
    unfold C
    simp only [← sum_boole]
    rw [sum_comm]
    apply sum_congr rfl
    intro y _
    rw [sum_boole]
    have H : (T.filter fun s => s ⊆ B y) = (B y).powersetCard k := by
      ext
      simp [T,mem_powersetCard,and_comm]
    rw [H,card_powersetCard]
  have lower : (n:ℝ)^k * (shrink d k * Fintype.card Y) ≤ ∑ s ∈ T, (C s : ℝ) := by
    rw [count]
    apply le_of_mul_le_mul_left _ hn
    have H := sum_le_sum (s := univ) fun y _ =>
      degreeBound hd (card_finset_fin_le (B y)) hk'
    rw [← mul_sum, ← mul_sum, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul] at H
    refine le_trans ?_ H
    unfold shrink
    linarith [mul_le_mul_of_nonneg_left h
      (by positivity : 0 ≤ (d/4)^k / k.factorial * (n:ℝ)^k)]
  have hT : T.card = n.choose k := by simp [T,card_powersetCard]
  have ht : T.Nonempty := card_pos.mp (hT.symm ▸ Nat.choose_pos hk)
  have bound : ∑ _s ∈ T, shrink d k * Fintype.card Y ≤ ∑ s ∈ T, (C s : ℝ) := by
    rw [sum_const,nsmul_eq_mul,hT]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow n k :
      (n.choose k : ℝ) ≤ (n:ℝ)^k) (mul_nonneg (shrinkPos hd k).le (by positivity))).trans lower
  obtain ⟨s,hs,H⟩ := exists_le_of_sum_le ht bound
  exact ⟨s,(mem_powersetCard.mp hs).2,H⟩

end
end Tight

/-! Positive density forces every fixed complete tripartite 3-graph. -/
open Finset OMA.S_arxiv_2112_01385
namespace Tight
noncomputable section
variable {n k : ℕ}

def links (E : Edges n) (p : Pair n) : Finset (Fin n) :=
  univ.filter fun x => x < p.1 ∧ p.1 < p.2 ∧ {x,p.1,p.2} ∈ E

lemma linkSum (E : Edges n) (hu : ∀ e ∈ E, e.card = 3) :
    (E.card : ℝ) ≤ ∑ p, ((links E p).card : ℝ) := by
  have H : E.card ≤ (univ.sigma (fun p : Pair n => links E p)).card := by
    apply card_le_card_of_surjOn (fun a => {a.2,a.1.1,a.1.2})
    intro e he
    obtain ⟨a,b,c,hab,hbc,he',_⟩ := weightSpec (hu e he)
    refine ⟨⟨(b,c),a⟩,mem_sigma.mpr ⟨mem_univ _,mem_filter.mpr
      ⟨mem_univ _,hab,hbc,?_⟩⟩,he'.symm⟩
    exact he' ▸ (show e ∈ E from he)
  rw [card_sigma] at H
  exact_mod_cast H

def box (E : Edges n) (k : ℕ) :=
  ∃ a b c : Fin k ↪ Fin n, ∀ i j r, a i < b j ∧ b j < c r ∧ {a i,b j,c r} ∈ E

lemma boxOfLinks {E : Edges n} {d : ℝ} (hd : 0 < d) (hn : 0 < (n:ℝ))
    (hk : k ≤ n) (hk₁ : (k:ℝ) ≤ d/4*n) (hk₂ : (k:ℝ) ≤ shrink d k/4*n)
    (hk₃ : (k:ℝ) ≤ shrink (shrink d k) k*n)
    (h : d * n * Fintype.card (Pair n) ≤ ∑ p, ((links E p).card : ℝ)) :
    box E k := by
  obtain ⟨s,hs,H⟩ := common hd hn hk hk₁ (links E) h
  let B (z : Fin n) := univ.filter fun y => s ⊆ links E (y,z)
  have H' : shrink d k * n * Fintype.card (Fin n) ≤ ∑ z, ((B z).card : ℝ) := by
    rw [Fintype.card_fin]
    rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,← mul_assoc] at H
    refine H.trans ?_
    unfold B
    rw [← sum_boole, Fintype.sum_prod_type, sum_comm]
    simp only [sum_boole,le_refl]
  obtain ⟨t,ht,Ht⟩ := common (shrinkPos hd k) hn hk hk₂ B H'
  rw [Fintype.card_fin] at Ht
  obtain ⟨u,hu,hu'⟩ := exists_subset_card_eq (Nat.cast_le.mp (hk₃.trans Ht))
  refine ⟨(s.orderEmbOfFin hs).toEmbedding,(t.orderEmbOfFin ht).toEmbedding,
    (u.orderEmbOfFin hu').toEmbedding,fun i j r => ?_⟩
  have h₁ := (mem_filter.mp (hu (u.orderEmbOfFin_mem hu' r))).2
  have h₂ := (mem_filter.mp (h₁ (t.orderEmbOfFin_mem ht j))).2
  exact (mem_filter.mp (h₂ (s.orderEmbOfFin_mem hs i))).2

lemma denseBox (k : ℕ) {d : ℝ} (hd : 0 < d) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ E : Edges n, (∀ e ∈ E, e.card = 3) →
      d * (n:ℝ)^3 ≤ E.card → box E k := by
  obtain ⟨N,hN⟩ := exists_nat_gt (max (k:ℝ)
    (max (k/(d/4)) (max (k/(shrink d k/4)) (k/shrink (shrink d k) k))))
  refine ⟨N, fun n hn E hu h => ?_⟩
  have H := hN.trans_le (Nat.cast_le.mpr hn)
  obtain ⟨hk,h'⟩ := max_lt_iff.mp H
  obtain ⟨h₁,h''⟩ := max_lt_iff.mp h'
  obtain ⟨h₂,h₃⟩ := max_lt_iff.mp h''
  have hd' := shrinkPos hd k
  rw [div_lt_iff₀ (by positivity), mul_comm] at h₁ h₂
  rw [div_lt_iff₀ (shrinkPos hd' k), mul_comm] at h₃
  apply boxOfLinks hd (lt_of_le_of_lt (by positivity) hk) (Nat.cast_le.mp hk.le) h₁.le h₂.le h₃.le
  refine le_trans ?_ (h.trans (linkSum E hu))
  rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
  exact le_of_eq (by ring)

lemma boxCycle {E : Edges n} (hd : 3 ∣ k) (h : box E k) :
    ContainsTightCycle E k := by
  obtain ⟨a,b,c,H⟩ := h
  let f (i : Fin k) := if i.val % 3 = 0 then a i else if i.val % 3 = 1 then b i else c i
  have inj : Function.Injective f := by
    intro i j hij
    have ab (x y) := (H x y y).1
    have bc (x y) := (H x x y).2.1
    have ac (x y) := (ab x y).trans (bc y y)
    unfold f at hij
    split_ifs at hij <;> first
      | exact a.injective hij
      | exact b.injective hij
      | exact c.injective hij
      | exact ((ab i j).ne hij).elim
      | exact ((bc i j).ne hij).elim
      | exact ((ac i j).ne hij).elim
      | exact ((ab j i).ne' hij).elim
      | exact ((bc j i).ne' hij).elim
      | exact ((ac j i).ne' hij).elim
  refine ⟨⟨f,inj⟩,fun i => ?_⟩
  let j := cyclicShift i 1
  let r := cyclicShift i 2
  change ({f i, f j, f r} : Finset _) ∈ E
  have hj : j.val % 3 = (i.val+1) % 3 := Nat.mod_mod_of_dvd _ hd
  have hr : r.val % 3 = (i.val+2) % 3 := Nat.mod_mod_of_dvd _ hd
  rcases (show i.val % 3 = 0 ∨ i.val % 3 = 1 ∨ i.val % 3 = 2 by omega) with hi|hi|hi
  · have hj' : j.val % 3 = 1 := by omega
    have hr' : r.val % 3 = 2 := by omega
    simpa [f, hi, hj', hr'] using (H i j r).2.2
  · have hj' : j.val % 3 = 2 := by omega
    have hr' : r.val % 3 = 0 := by omega
    simp only [f,hi,hj',hr']
    convert (H r i j).2.2 using 1
    ext; norm_num; tauto
  · have hj' : j.val % 3 = 0 := by omega
    have hr' : r.val % 3 = 1 := by omega
    simp only [f,hi,hj',hr']
    convert (H j r i).2.2 using 1
    ext; norm_num; tauto

theorem divisible {k : ℕ} (hk : 0 < k) (hd : 3 ∣ k) :
    IsLUB {p : ℝ | AttainableDensity k p} 0 := by
  refine ⟨?_,fun _ hb => hb (attainZero hk)⟩
  intro p hp
  by_contra! h
  obtain ⟨N,hN⟩ := denseBox k (show 0 < p/48 by positivity)
  obtain ⟨n,E,hn,hu,hc,he⟩ := hp.2.2 1 zero_lt_one (max 4 N)
  have H := he univ (by simp)
  simp [inducedEdgeCount] at H
  apply hc
  apply boxCycle hd
  apply hN n (le_of_max_le_right hn) E hu
  have hn' : 4 ≤ (n:ℝ) := by exact_mod_cast le_of_max_le_left hn
  linarith [mul_le_mul_of_nonneg_left (chooseCubic hn' le_rfl) h.le]

end
end Tight

/-! Partitioned hypergraphs as in Section 3 of Bucić et al., arXiv:2112.01385. -/
namespace Tight
open Finset Function OMA.S_arxiv_2112_01385
open scoped BigOperators
noncomputable section

section Sampling
variable {I : Type} [Fintype I] [DecidableEq I] {V : I → Type}
  [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]

lemma resample (i : I) (F : (∀ j, V j) → ℝ) :
    (𝔼 q, F q) = 𝔼 x : V i, 𝔼 q, F (update q i x) := by
  let f (p : V i × (∀ j, V j)) := (p.2 i, update p.2 i p.1)
  have hf : Involutive f := by
    intro p
    simp [f,update_eq_self]
  have H := Fintype.expect_equiv (Involutive.toPerm f hf)
    (fun p => F p.2) (fun p => F (update p.2 i p.1))
    (fun p => by change F p.2 = F (update (update p.2 i p.1) i (p.2 i)); simp [update_eq_self])
  rw [← univ_product_univ,expect_product,expect_product] at H
  change (𝔼 _ : V i, 𝔼 q, F q) = _ at H
  rw [Fintype.expect_const] at H
  exact H

lemma sampleThree {i j k : I} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (F : V i → V j → V k → ℝ) :
    (𝔼 q : (∀ a, V a), F (q i) (q j) (q k)) = 𝔼 x, 𝔼 y, 𝔼 z, F x y z := by
  rw [resample i]
  apply expect_congr rfl
  intro x _
  simp only [update_self,update_of_ne hij.symm,update_of_ne hik.symm]
  rw [resample j]
  apply expect_congr rfl
  intro y _
  simp only [update_self,update_of_ne hjk.symm]
  rw [resample k]
  simp only [update_self,Fintype.expect_const]

end Sampling

variable {n : ℕ} {V : Pair n → Type}

abbrev Triads (V : Pair n → Type) :=
  ∀ a b c : Fin n, V (a,b) → V (b,c) → V (a,c) → Prop

def realizes (R : Triads V) (q : ∀ i, V i) (e : Finset (Fin n)) : Prop :=
  if h : e.card = 3 then
    let v := (sortedExists h).choose
    R v.1 v.2.1 v.2.2 (q (v.1,v.2.1)) (q (v.2.1,v.2.2)) (q (v.1,v.2.2))
  else False

def projection (R : Triads V) (q : ∀ i, V i) : Edges n :=
  open scoped Classical in (univ.powersetCard 3).filter (realizes R q)

def embeds (R : Triads V) (l : ℕ) := ∃ q, ContainsTightCycle (projection R q) l

variable [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]

def dense (R : Triads V) (d : ℝ) : Prop :=
  open scoped Classical in
  ∀ a b c, a < b → b < c → d ≤ 𝔼 x, 𝔼 y, 𝔼 z, if R a b c x y z then (1:ℝ) else 0

lemma denseProjection {R : Triads V} {d : ℝ} (h : dense R d) :
    ∃ q, d * (n.choose 3 : ℝ) ≤ (projection R q).card := by
  classical
  have H : d * (n.choose 3 : ℝ) ≤ 𝔼 q, ((projection R q).card : ℝ) := by
    unfold projection
    simp only [← sum_boole]
    rw [expect_sum_comm]
    let T := (univ : Finset (Fin n)).powersetCard 3
    calc
      _ = ∑ _e ∈ T, d := by simp [T,card_powersetCard,mul_comm]
      _ ≤ _ := by
        apply sum_le_sum
        intro e he
        have h3 := (mem_powersetCard.mp he).2
        let v := (sortedExists h3).choose
        have hv : sorted e v := (sortedExists h3).choose_spec
        have h₁ : (v.1,v.2.1) ≠ (v.2.1,v.2.2) := fun H => hv.1.ne (congrArg Prod.fst H)
        have h₂ : (v.1,v.2.1) ≠ (v.1,v.2.2) := fun H => hv.2.1.ne (congrArg Prod.snd H)
        have h₃ : (v.2.1,v.2.2) ≠ (v.1,v.2.2) := fun H => hv.1.ne' (congrArg Prod.fst H)
        refine (h _ _ _ hv.1 hv.2.1).trans ?_
        rw [← sampleThree (V := V) h₁ h₂ h₃ (fun x y z =>
          if R v.1 v.2.1 v.2.2 x y z then (1:ℝ) else 0)]
        apply expect_le_expect
        intro q _
        simp only [realizes,dif_pos h3]
        exact le_rfl
  obtain ⟨q,_,hq⟩ := exists_le_of_le_expect univ_nonempty H
  exact ⟨q,hq⟩

theorem reducedDivisible {l : ℕ} (hl : 3 ∣ l) {d : ℝ} (hd : 0 < d) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ V : Pair n → Type, ∀ [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)],
      ∀ R : Triads V, dense R d → embeds R l := by
  classical
  obtain ⟨N,hN⟩ := denseBox l (show 0 < d/48 by positivity)
  refine ⟨max 4 N, ?_⟩
  intro m hm W _ _ R h
  obtain ⟨q,hq⟩ := denseProjection h
  refine ⟨q, boxCycle hl (hN m (le_of_max_le_right hm) _ ?_ ?_)⟩
  · intro e he
    exact (mem_powersetCard.mp (mem_filter.mp he).1).2
  · have hm' : 4 ≤ (m:ℝ) := by exact_mod_cast le_of_max_le_left hm
    linarith [mul_le_mul_of_nonneg_left (chooseCubic hm' le_rfl) hd.le]

end
end Tight

/-! Completing distance-two pairs in the constructions of Theorems 7.3 and 7.4. -/
namespace Tight
open Finset OMA.S_arxiv_2112_01385
noncomputable section
variable {n l : ℕ} {V : Pair n → Type}

def window (v : Fin l ↪ Fin n) (i : Fin l) : Finset (Fin n) :=
  {v i,v (cyclicShift i 1),v (cyclicShift i 2)}

def chord (v : Fin l ↪ Fin n) (i : Fin l) (p : Pair n) :=
  (p.1 = v i ∧ p.2 = v (cyclicShift i 2)) ∨ (p.2 = v i ∧ p.1 = v (cyclicShift i 2))

lemma chordUnique (hl : 5 ≤ l) (v : Fin l ↪ Fin n) {i j : Fin l} {p : Pair n}
    (h : chord v j p) (h₁ : p.1 ∈ window v i) (h₂ : p.2 ∈ window v i) : j = i := by
  have hh : v j ∈ window v i ∧ v (cyclicShift j 2) ∈ window v i := by
    rcases h with ⟨ha,hb⟩|⟨ha,hb⟩ <;> simp only [ha,hb] at h₁ h₂ <;> exact ⟨by assumption,by assumption⟩
  have pos (x) (hx : v x ∈ window v i) : ∃ a : ℕ, a ≤ 2 ∧ x = cyclicShift i a := by
    simp only [window,mem_insert,mem_singleton,v.injective.eq_iff] at hx
    rcases hx with hx|hx|hx
    · exact ⟨0,by decide,by rw [hx]; ext; simp [cyclicShift, Nat.mod_eq_of_lt i.isLt]⟩
    · exact ⟨1,by decide,hx⟩
    · exact ⟨2,le_rfl,hx⟩
  obtain ⟨a,ha,hj⟩ := pos j hh.1
  obtain ⟨b,hb,hb'⟩ := pos _ hh.2
  rw [hj] at hb'
  have H : i.val + (a+2) ≡ i.val + b [MOD l] := by
    simpa only [Nat.ModEq,cyclicShift,Nat.mod_add_mod,Nat.add_assoc] using
      congrArg Fin.val hb'
  have H' := (Nat.ModEq.add_left_cancel' _ H).eq_of_lt_of_lt (by omega) (by omega)
  rw [hj,show a = 0 by omega]
  ext
  simp [cyclicShift,Nat.mod_eq_of_lt i.isLt]

lemma realizesCongr (R : Triads V) {e : Finset (Fin n)} {q r : ∀ i, V i}
    (h : realizes R q e)
    (he : ∀ p : Pair n, p.1 ∈ e → p.2 ∈ e → r p = q p) : realizes R r e := by
  unfold realizes at h ⊢
  split_ifs at h ⊢ with hc
  · let v := (sortedExists hc).choose
    have H : sorted e v := (sortedExists hc).choose_spec
    have ha : v.1 ∈ e := by rw [H.2.2]; simp
    have hb : v.2.1 ∈ e := by rw [H.2.2]; simp
    have hd : v.2.2 ∈ e := by rw [H.2.2]; simp
    change R v.1 v.2.1 v.2.2 (r (v.1,v.2.1)) (r (v.2.1,v.2.2)) (r (v.1,v.2.2))
    rw [he (v.1,v.2.1) ha hb,he (v.2.1,v.2.2) hb hd,he (v.1,v.2.2) ha hd]
    exact h

def localCycle (R : Triads V) (l : ℕ) :=
  ∃ (v : Fin l ↪ Fin n) (q : ∀ i, V i), ∀ i, ∃ r : ∀ j, V j,
    (∀ p, ¬ chord v i p → r p = q p) ∧ realizes R r (window v i)

lemma completeCycle (hl : 5 ≤ l) {R : Triads V} (h : localCycle R l) : embeds R l := by
  classical
  obtain ⟨v,q,h⟩ := h
  choose r hr hw using h
  let g (p : Pair n) : V p := if H : ∃ j, chord v j p then r H.choose p else q p
  refine ⟨g,v,fun i => mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,?_⟩⟩
  · have H := hw i
    unfold realizes at H
    split_ifs at H with hc
    · exact hc
  · apply realizesCongr R (hw i)
    intro p h₁ h₂
    unfold g
    split_ifs with H
    · rw [chordUnique hl v H.choose_spec h₁ h₂]
    · exact (hr i p (fun hp => H ⟨i,hp⟩)).symm

lemma local_iff_embeds (hl : 5 ≤ l) (R : Triads V) : localCycle R l ↔ embeds R l := by
  classical
  refine ⟨completeCycle hl, ?_⟩
  rintro ⟨q,v,hv⟩
  exact ⟨v,q,fun i => ⟨q,fun _ _ => rfl,(mem_filter.mp (hv i)).2⟩⟩

end
end Tight

/-! A relative embedding lemma for a tight cycle.
The sample space consists of injections respecting the selected pair cells.
After fixing all vertices outside one triple, each admissible test is an
intersection of three pair conditions. -/
namespace Tight
open Finset OMA.S_arxiv_2112_01385
noncomputable section

variable {l n : ℕ}
abbrev Copies (l n : ℕ) := Finset (Fin l ↪ Fin n)

def positions (i : Fin l) := window (Function.Embedding.refl (Fin l)) i

def pairTest (T S : Copies l n) (i : Fin l) : Prop :=
  S ⊆ T ∧ ∀ x ∈ T, x ∉ S → ∃ k ∈ positions i,
    ∀ y ∈ S, ¬ ∀ j, j ≠ k → x j = y j

def relativeDense (T : Copies l n) (E : Edges n) (d : ℝ) (i : Fin l) : Prop :=
  ∀ S, pairTest T S i → d^l * T.card ≤ S.card →
    d * S.card ≤ ((S.filter fun x => window x i ∈ E).card : ℝ)

def candidates (T : Copies l n) (E : Edges n) (A : Finset (Fin l)) : Copies l n :=
  T.filter fun x => ∀ j ∈ A, window x j ∈ E

lemma missingPosition (hl : 5 ≤ l) {i j : Fin l} (hne : i ≠ j) :
    ∃ k ∈ positions i, k ∉ positions j := by
  by_contra! H
  have hi : i ∈ positions i := by simp [positions,window]
  have hi' : cyclicShift i 2 ∈ positions i := by simp [positions,window]
  exact hne (chordUnique hl (Function.Embedding.refl (Fin l))
    (p := (i,cyclicShift i 2)) (Or.inl ⟨rfl,rfl⟩) (H i hi) (H _ hi'))

lemma candidateTest (hl : 5 ≤ l) (T : Copies l n) (E : Edges n)
    {A : Finset (Fin l)} {i} (hi : i ∉ A) : pairTest T (candidates T E A) i := by
  refine ⟨filter_subset _ _,fun x hx h => ?_⟩
  have h' : ¬ ∀ j ∈ A, window x j ∈ E := fun H => h (mem_filter.mpr ⟨hx,H⟩)
  push Not at h'
  obtain ⟨j,hj,hbad⟩ := h'
  obtain ⟨k,hk,hk'⟩ := missingPosition hl (show i ≠ j from fun e => hi (e.symm ▸ hj))
  refine ⟨k,hk,fun y hy he => hbad ?_⟩
  have H (a) (ha : a ∈ positions j) : x a = y a :=
    he a (fun h => hk' (h ▸ ha))
  have hw : window x j = window y j := by
    unfold window
    rw [H j (by simp [positions,window]),H (cyclicShift j 1) (by simp [positions,window]),
      H (cyclicShift j 2) (by simp [positions,window])]
  rw [hw]
  exact (mem_filter.mp hy).2 j hj

lemma countCycle (hl : 5 ≤ l) {T : Copies l n} {E : Edges n} {d : ℝ}
    (hd : 0 < d) (hd' : d ≤ 1) (h : ∀ i, relativeDense T E d i)
    (A : Finset (Fin l)) :
    d^A.card * T.card ≤ (candidates T E A).card := by
  induction A using Finset.induction_on with
  | empty => simp [candidates]
  | @insert i A hi ih =>
    have hs : d^l * T.card ≤ (candidates T E A).card :=
      (mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one hd.le hd' (card_finset_fin_le A)) (by positivity)).trans ih
    have HH := h i _ (candidateTest hl T E hi) hs
    have HH' : candidates T E (insert i A) =
        (candidates T E A).filter fun x => window x i ∈ E := by
      ext x
      simp [candidates,and_comm,and_left_comm]
    rw [HH',card_insert_of_notMem hi,pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih hd.le).trans HH

lemma liftCycle (hl : 5 ≤ l) {T : Copies l n} {E : Edges n} {d : ℝ}
    (ht : T.Nonempty) (hd : 0 < d) (hd' : d ≤ 1) (h : ∀ i, relativeDense T E d i) :
    ContainsTightCycle E l := by
  have hp : 0 < (T.card : ℝ) := by exact_mod_cast card_pos.mpr ht
  have H := lt_of_lt_of_le (by positivity) (countCycle hl hd hd' h univ)
  obtain ⟨x,hx⟩ := card_pos.mp (Nat.cast_pos.mp H)
  exact ⟨x,fun i => (mem_filter.mp hx).2 i (mem_univ _)⟩

end
end Tight

/-! Finite two-color Ramsey selection for the reduction to dense triads. -/
namespace Tight
open Finset

variable {α : Type}

def monoSet (s : Finset α) (P : Finset α → Prop) (k r : ℕ) :=
  ∃ t ⊆ s, t.card = r ∧ ∀ e ⊆ t, e.card = k → P e

lemma monoEmpty (s : Finset α) (P : Finset α → Prop) (k : ℕ) :
    monoSet s P (k+1) 0 := by
  refine ⟨∅, empty_subset _, rfl, fun e he h => ?_⟩
  have := card_le_card he
  simp [h] at this

lemma monoPush [DecidableEq α] {s t : Finset α} {x : α} (hx : x ∈ s)
    (ht : t ⊆ s.erase x) {P : Finset α → Prop} {k r : ℕ}
    (h : ∀ e ⊆ t, e.card = k → P (insert x e))
    (hm : monoSet t P (k+1) r) : monoSet s P (k+1) (r+1) := by
  obtain ⟨u,hu,hr,hp⟩ := hm
  have hsub := hu.trans ht
  have hnu : x ∉ u := fun H => notMem_erase _ _ (hsub H)
  refine ⟨insert x u,insert_subset hx (hsub.trans (erase_subset _ _)),
    by rw [card_insert_of_notMem hnu,hr],fun e he hc => ?_⟩
  by_cases H : x ∈ e
  · have H' : e.erase x ⊆ u := by
      intro y hy
      exact (mem_insert.mp (he (mem_erase.mp hy).2)).resolve_left (mem_erase.mp hy).1
    simpa only [insert_erase H] using
      h _ (H'.trans hu) (by rw [card_erase_of_mem H,hc,Nat.add_sub_cancel])
  · apply hp e _ hc
    intro y hy
    exact (mem_insert.mp (he hy)).resolve_left (fun heq => H (heq ▸ hy))

lemma monoWeaken {s t : Finset α} (ht : t ⊆ s) {P : Finset α → Prop} {k r : ℕ}
    (h : monoSet t P k r) : monoSet s P k r := by
  obtain ⟨u,hu,H⟩ := h
  exact ⟨u,hu.trans ht,H⟩

def ramseyBound (k a b N : ℕ) := ∀ (α : Type) (s : Finset α), N ≤ s.card →
  ∀ P : Finset α → Prop, monoSet s P k a ∨ monoSet s (fun e => ¬ P e) k b

theorem finiteRamsey (k : ℕ) : ∀ a b, ∃ N, ramseyBound k a b N := by
  classical
  induction k with
  | zero =>
    intro a b
    refine ⟨max a b,fun α s hs P => ?_⟩
    by_cases h : P ∅
    · obtain ⟨u,hu,hc⟩ := exists_subset_card_eq (le_of_max_le_left hs)
      exact Or.inl ⟨u,hu,hc,fun e _ he => by rw [card_eq_zero.mp he]; exact h⟩
    · obtain ⟨u,hu,hc⟩ := exists_subset_card_eq (le_of_max_le_right hs)
      exact Or.inr ⟨u,hu,hc,fun e _ he => by rw [card_eq_zero.mp he]; exact h⟩
  | succ k ih =>
    intro a
    induction a with
    | zero => exact fun _ => ⟨0,fun _ s _ P => Or.inl (monoEmpty s P k)⟩
    | succ a ia =>
      intro b
      induction b with
      | zero => exact ⟨0,fun _ s _ _ => Or.inr (monoEmpty s _ k)⟩
      | succ b ib =>
        obtain ⟨A,hA⟩ := ia (b+1)
        obtain ⟨B,hB⟩ := ib
        obtain ⟨N,hN⟩ := ih A B
        refine ⟨N+1,fun α s hs P => ?_⟩
        obtain ⟨x,hx⟩ := card_pos.mp (show 0 < s.card by omega)
        have hn : N ≤ (s.erase x).card := by rw [card_erase_of_mem hx]; omega
        rcases hN α _ hn (fun e => P (insert x e)) with ⟨t,ht,hc,h⟩|⟨t,ht,hc,h⟩
        · rcases hA α t hc.ge P with ha|hb
          · exact Or.inl (monoPush hx ht h ha)
          · exact Or.inr (monoWeaken (ht.trans (erase_subset _ _)) hb)
        · rcases hB α t hc.ge P with ha|hb
          · exact Or.inl (monoWeaken (ht.trans (erase_subset _ _)) ha)
          · exact Or.inr (monoPush hx ht h hb)

end Tight

/-! Reduction of the remaining upper bound to two finite statements.
The hypotheses separate Section 7 from the regular partition required in Section 3. -/
namespace Tight
open Finset OMA.S_arxiv_2112_01385
open scoped BigOperators
noncomputable section

variable {m n : ℕ} {V : Pair m → Type} [∀ i, Fintype (V i)]

def heavy (R : Triads V) (d : ℝ) (e : Finset (Fin m)) :=
  open scoped Classical in
  ∀ a b c, a < b → b < c → e = {a,b,c} →
    d ≤ 𝔼 x, 𝔼 y, 𝔼 z, if R a b c x y z then (1:ℝ) else 0

def forcesLocal (l : ℕ) : Prop :=
  ∀ d : ℝ, 4/27 < d → ∃ a : ℕ, ∀ m (W : Pair m → Type) [∀ i, Fintype (W i)]
    [∀ i, Nonempty (W i)] (R : Triads W),
    monoSet univ (heavy R d) 3 a → localCycle R l

def supports (l : ℕ) (E : Edges n) (R : Triads V) :=
  ∀ (q : ∀ i, V i) (v : Fin l ↪ Fin m), (∀ i, window v i ∈ projection R q) →
    ∃ (T : Copies l n) (ρ : ℝ), T.Nonempty ∧ 0 < ρ ∧ ρ ≤ 1 ∧ ∀ i, relativeDense T E ρ i

def extraction (l : ℕ) : Prop :=
  ∀ p d : ℝ, 4/27 < d → d < p → p ≤ 1 →
    ∃ b : ℕ, ∀ M : ℕ, ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, ∀ n ≥ N,
      ∀ E : Edges n, (∀ e ∈ E, e.card = 3) →
        (∀ U : Finset (Fin n), ε * n ≤ U.card →
          p * (U.card.choose 3 : ℝ) ≤ inducedEdgeCount E U) →
        ∃ m ≥ M, ∃ (W : Pair m → Type) (_ : ∀ i, Fintype (W i)) (_ : ∀ i, Nonempty (W i))
          (R : Triads W), supports l E R ∧ ¬ monoSet univ (fun e => ¬ heavy R d e) 3 b

lemma upperViaReduction {l : ℕ} (hl : 5 ≤ l) (hf : forcesLocal l) (he : extraction l)
    {p : ℝ} (hp : AttainableDensity l p) : p ≤ 4/27 := by
  by_contra! h
  obtain ⟨d,hd,hd'⟩ := exists_between h
  obtain ⟨a,ha⟩ := hf d hd
  obtain ⟨b,hb⟩ := he p d hd hd' hp.2.1
  obtain ⟨M,hM⟩ := finiteRamsey 3 a b
  obtain ⟨ε,hε,N,hN⟩ := hb M
  obtain ⟨n,E,hn,hu,hc,hU⟩ := hp.2.2 ε hε N
  obtain ⟨m,hm,W,hw,hw',R,hs,hbad⟩ := hN n hn E hu hU
  let _ := hw
  let _ := hw'
  have H := (hM (Fin m) univ (by simpa using hm) (heavy R d)).resolve_right hbad
  obtain ⟨q,v,hv⟩ := completeCycle hl (ha m W R H)
  obtain ⟨T,ρ,ht,hρ,hρ',Hρ⟩ := hs q v hv
  exact hc (liftCycle hl ht hρ hρ' Hρ)

theorem conditionalResult (l : ℕ) (hl : 5 ≤ l)
    (h : ¬ 3 ∣ l → forcesLocal l ∧ extraction l) :
    IsLUB {p : ℝ | AttainableDensity l p} (if 3 ∣ l then 0 else (4/27 : ℝ)) := by
  have hl' : 0 < l := by omega
  refine ⟨?_,fun _ hb => lower hl' hb⟩
  intro p hp
  split_ifs with hd
  · exact (divisible hl' hd).1 hp
  · exact upperViaReduction hl (h hd).1 (h hd).2 hp

end
end Tight

/-! Sharp obstruction for triads contained in the product pattern of Proposition 2.4. -/
namespace Tight
open Finset
open scoped BigOperators
noncomputable section

lemma flatPairs (δ : ℝ) (hδ : 0 < δ) (r k : ℕ) :
    ∃ N : ℕ, ∀ m (s : Finset (Fin m)), N ≤ s.card → ∀ f : Pair m → ℝ,
      (∀ a ∈ s, ∀ b ∈ s, a < b → 0 ≤ f (a,b) ∧ f (a,b) ≤ k*δ) →
      ∃ t ⊆ s, t.card = r ∧ ∃ u : ℝ, 0 ≤ u ∧
        ∀ a ∈ t, ∀ b ∈ t, a < b → u ≤ f (a,b) ∧ f (a,b) ≤ u + δ := by
  induction k with
  | zero =>
    refine ⟨r,fun _ s hs f hf => ?_⟩
    obtain ⟨t,ht,hc⟩ := exists_subset_card_eq hs
    refine ⟨t,ht,hc,0,le_rfl,fun a ha b hb hab => ?_⟩
    obtain ⟨h₁,h₂⟩ := hf a (ht ha) b (ht hb) hab
    exact ⟨h₁,by norm_num at h₂; linarith⟩
  | succ k ih =>
    obtain ⟨A,hA⟩ := ih
    obtain ⟨N,hN⟩ := finiteRamsey 2 A r
    refine ⟨N,fun m s hs f hf => ?_⟩
    let P (e : Finset (Fin m)) := ∀ a b, a < b → e = {a,b} → f (a,b) ≤ k*δ
    rcases hN _ s hs P with ⟨t,ht,hc,h⟩ | ⟨t,ht,hc,h⟩
    · have hh (a) (ha : a ∈ t) (b) (hb : b ∈ t) (hab : a < b) :
          0 ≤ f (a,b) ∧ f (a,b) ≤ k*δ :=
        ⟨(hf a (ht ha) b (ht hb) hab).1,
          h {a,b} (insert_subset ha (singleton_subset_iff.mpr hb)) (by simp [hab.ne]) a b hab rfl⟩
      obtain ⟨u,hu,H⟩ := hA m t hc.ge f hh
      exact ⟨u,hu.trans ht,H⟩
    · refine ⟨t,ht,hc,k*δ,by positivity,fun a ha b hb hab => ?_⟩
      have H := h {a,b} (insert_subset ha (singleton_subset_iff.mpr hb)) (by simp [hab.ne])
      refine ⟨le_of_not_gt fun hh => H ?_,?_⟩
      · intro x y hxy he
        have hx : x = a ∨ x = b := by
          simpa using (show x ∈ ({a,b} : Finset _) by rw [he]; simp)
        have hy : y = a ∨ y = b := by
          simpa using (show y ∈ ({a,b} : Finset _) by rw [he]; simp)
        rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> first | exact hh.le | omega
      · simpa only [Nat.cast_succ,add_mul,one_mul] using (hf a (ht ha) b (ht hb) hab).2

lemma productSharp {x y z u δ : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hy : y ∈ Set.Icc (0:ℝ) 1) (hz : z ∈ Set.Icc (0:ℝ) 1)
    (hu : 0 ≤ u) (h : x ≤ u + δ) (h' : u ≤ y) (h'' : u ≤ z) (hδ : 0 ≤ δ) :
    x * (1-y) * (1-z) ≤ 4/27 + δ := by
  have h1 := h'.trans hy.2
  have H : u * (1-u)^2 ≤ 4/27 := by
    linarith [mul_nonneg (sq_nonneg (3*u-1)) (show 0 ≤ 4-3*u by linarith)]
  have H' : (1-u)^2 ≤ 1 := by nlinarith
  calc
    _ ≤ (u+δ)*(1-u)*(1-u) := by
      have h0 := hx.1
      have hy' := hy.2
      have hz' := hz.2
      gcongr
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left H' hδ]

def frac {X : Type} [Fintype X] (A : Finset X) :=
  open scoped Classical in 𝔼 x, if x ∈ A then (1:ℝ) else 0

lemma fracBounds {X : Type} [Fintype X] [Nonempty X] (A : Finset X) :
    frac A ∈ Set.Icc (0:ℝ) 1 := by
  classical
  exact ⟨expect_nonneg fun _ _ => by split <;> norm_num,
    expect_le univ_nonempty fun _ _ => by split <;> norm_num⟩

lemma productBound {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [Nonempty X] [Nonempty Y] [Nonempty Z] (A : Finset X) (B : Finset Y) (C : Finset Z)
    (R : X → Y → Z → Prop) (H : ∀ x y z, R x y z → x ∉ A ∧ y ∈ B ∧ z ∉ C) :
    open scoped Classical in
    (𝔼 x, 𝔼 y, 𝔼 z, if R x y z then (1:ℝ) else 0) ≤ frac B * (1-frac A) * (1-frac C) := by
  classical
  rw [mul_comm (frac B)]
  have aux {U : Type} [Fintype U] [Nonempty U] (D : Finset U) :
      1 - frac D = 𝔼 x, if x ∈ D then (0:ℝ) else 1 := by
    unfold frac
    conv_lhs => lhs; rw [← Fintype.expect_const (ι := U) (1:ℝ)]
    rw [← expect_sub_distrib]
    apply expect_congr rfl
    intro x _
    split <;> simp
  rw [aux A,aux C]
  unfold frac
  rw [expect_mul_expect,expect_mul]
  simp_rw [expect_mul_expect]
  apply expect_le_expect
  intro x _
  apply expect_le_expect
  intro y _
  apply expect_le_expect
  intro z _
  by_cases h : R x y z
  · obtain ⟨ha,hb,hc⟩ := H x y z h
    simp [h,ha,hb,hc]
  · simp only [if_neg h]
    split_ifs <;> norm_num

theorem escapePattern {d : ℝ} (hd : 4/27 < d) (r : ℕ) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ (V : Pair m → Type) [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
      (R : Triads V), dense R d → ∀ B : ∀ i, Finset (V i),
      ∃ t : Finset (Fin m), t.card = r ∧
        ∀ a ∈ t, ∀ b ∈ t, ∀ c ∈ t, a < b → b < c →
          ∃ x y z, R a b c x y z ∧ ¬ (x ∉ B (a,b) ∧ y ∈ B (b,c) ∧ z ∉ B (a,c)) := by
  classical
  let δ := (d-4/27)/2
  have hδ : 0 < δ := by unfold δ; linarith
  obtain ⟨k,hk⟩ := exists_nat_gt (1/δ)
  rw [div_lt_iff₀ hδ] at hk
  obtain ⟨N,hN⟩ := flatPairs δ hδ r k
  refine ⟨N,?_⟩
  intro m hm V _ _ R hR B
  obtain ⟨t,_,hc,u,hu,h⟩ := hN m univ (by simpa using hm) (fun p => frac (B p))
    (fun a _ b _ _ => ⟨(fracBounds _).1, (fracBounds _).2.trans hk.le⟩)
  refine ⟨t,hc,?_⟩
  intro a ha b hb c hc hab hbc
  by_contra! H
  have h₁ := productBound (B (a,b)) (B (b,c)) (B (a,c)) (R a b c) H
  have h₂ := productSharp (fracBounds (B (b,c))) (fracBounds (B (a,b))) (fracBounds (B (a,c)))
    hu (h b hb c hc hbc).2 (h a ha b hb hab).1 (h a ha c hc (hab.trans hbc)).1 hδ.le
  have h₃ := (hR a b c hab hbc).trans (h₁.trans h₂)
  unfold δ at h₃
  linarith

end
end Tight

/-! The link bound from Sections 6 and 7 of Bucić et al. for one palette.
A cut on the colors controls the sum of the two subsidiary degrees. -/
namespace Tight
open Finset
open scoped BigOperators
noncomputable section
namespace Links

lemma ends {u a v w c : ℝ} (hu : 0 ≤ u) (ha : u ≤ a)
    (h₀ : w ≤ c) (h₁ : a*v + w ≤ c) : u*v + w ≤ c := by
  rcases le_total 0 v with h|h
  · linarith [mul_le_mul_of_nonneg_right ha h]
  · linarith [mul_nonpos_of_nonneg_of_nonpos hu h]

def cut (a b x i j k : ℝ) :=
  i*(b-j) + j*(a-i) + i*(x-k) + k*(a-i) + j*(x-k) + k*(b-j)

lemma cutBound {a b x i j k : ℝ} (hi : 0 ≤ i) (hi' : i ≤ a)
    (hj : 0 ≤ j) (hj' : j ≤ b) (hk : 0 ≤ k) (hk' : k ≤ x)
    (ha : x ≤ a) (hb : x ≤ b) : cut a b x i j k ≤ a*b + max a b*x := by
  have hx := hk.trans hk'
  have h₁ := mul_le_mul_of_nonneg_right (le_max_left a b) hx
  have h₂ := mul_le_mul_of_nonneg_right (le_max_right a b) hx
  have h₃ := mul_le_mul_of_nonneg_left hb (hx.trans ha)
  have h₄ := mul_le_mul_of_nonneg_right ha (hx.trans hb)
  have pos := mul_nonneg (hx.trans ha) (hx.trans hb)
  have hn := mul_nonneg (hx.trans ha) hx
  have E (i : ℝ) (j : ℝ) (h : cut a b x i j 0 ≤ a*b + max a b*x)
      (h' : cut a b x i j x ≤ a*b + max a b*x) :
      cut a b x i j k ≤ a*b + max a b*x := by
    convert ends hk hk' (v := a+b-2*i-2*j) h (by unfold cut at *; linarith) using 1
    unfold cut
    ring
  have F (i : ℝ) (h : cut a b x i 0 k ≤ a*b + max a b*x)
      (h' : cut a b x i b k ≤ a*b + max a b*x) :
      cut a b x i j k ≤ a*b + max a b*x := by
    convert ends hj hj' (v := a+x-2*i-2*k) h (by unfold cut at *; linarith) using 1
    unfold cut
    ring
  have G (h : cut a b x 0 j k ≤ a*b + max a b*x)
      (h' : cut a b x a j k ≤ a*b + max a b*x) :
      cut a b x i j k ≤ a*b + max a b*x := by
    convert ends hi hi' (v := b+x-2*j-2*k) h (by unfold cut at *; linarith) using 1
    unfold cut
    ring
  apply G <;> apply F <;> apply E <;> unfold cut <;> linarith

lemma sharp {a b x t r s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x)
    (hs : a+b+x = 1) (ht : t ≤ a*b) (hr : r ≤ t) (hu : s ≤ t)
    (h : x ≤ a → x ≤ b → r+s ≤ a*b + max a b*x + x^2/2) :
    x*t + a*r + b*s ≤ 4/27 := by
  have H : x*t + a*r + b*s ≤ t := by
    nlinarith [mul_le_mul_of_nonneg_left hr ha, mul_le_mul_of_nonneg_left hu hb,
      congrArg (· * t) hs]
  by_cases hxa : x ≤ a
  · by_cases hxb : x ≤ b
    · have hh := h hxa hxb
      rcases le_total b a with hba|hba
      · rw [max_eq_left hba] at hh
        have q : b*(a+x)^2 ≤ 4/27 := by
          rw [show a+x = 1-b by linarith]
          linarith [mul_nonneg (sq_nonneg (3*b-1)) (show 0 ≤ 4-3*b by linarith)]
        linarith [mul_le_mul_of_nonneg_left hh hb,
          mul_le_mul_of_nonneg_left (hr.trans ht) (sub_nonneg.mpr hba),
          mul_le_mul_of_nonneg_left ht hx, mul_nonneg hb (sq_nonneg x)]
      · rw [max_eq_right hba] at hh
        have q : a*(b+x)^2 ≤ 4/27 := by
          rw [show b+x = 1-a by linarith]
          linarith [mul_nonneg (sq_nonneg (3*a-1)) (show 0 ≤ 4-3*a by linarith)]
        linarith [mul_le_mul_of_nonneg_left hh ha,
          mul_le_mul_of_nonneg_left (hu.trans ht) (sub_nonneg.mpr hba),
          mul_le_mul_of_nonneg_left ht hx, mul_nonneg ha (sq_nonneg x)]
    · nlinarith [sq_nonneg (4*b-1)]
  · nlinarith [sq_nonneg (4*a-1)]

variable {C : Type}
abbrev Rule (C : Type) := C → C → C → Prop
def L (P : Rule C) (z u : C) := ∃ v, P u v z
def B (P : Rule C) (z v : C) := ∃ u, P u v z
def D (P : Rule C) (u v : C) := ∃ z, P u v z

def Clean (P : Rule C) (flip : Bool) :=
  (∀ z u v, D P u v → L P z u → ¬ L P z v) ∧
  (∀ z u v, D P u v → B P z u → ¬ B P z v) ∧
  (∀ z u v, D P u v → B P z u → ¬ L P z v) ∧
  (∀ z a b u v, L P z a → B P z b → D P u v →
    L P (if flip then a else b) u → ¬ B P (if flip then b else a) v)

def bit (p : Prop) : ℝ := open scoped Classical in if p then 1 else 0

lemma on {p} (h : p) : bit p = 1 := if_pos h
lemma off {p} (h : ¬ p) : bit p = 0 := if_neg h
lemma pos (p) : 0 ≤ bit p := by unfold bit; split <;> norm_num

variable [Fintype C]
def deg (P : Rule C) (z : C) := 𝔼 u, 𝔼 v, bit (P u v z)
def mass (p : C → Prop) := 𝔼 u, bit (p u)
lemma mpos (p : C → Prop) : 0 ≤ mass p := expect_nonneg fun _ _ => pos _

lemma rect (p q : C → Prop) :
    (𝔼 u, 𝔼 v, bit (p u)*bit (q v)) = mass p * mass q :=
  (expect_mul_expect _ _ _ _).symm

lemma cover {P : Rule C} {z : C} :
    deg P z ≤ mass (L P z) * mass (B P z) := by
  rw [← rect]
  apply expect_le_expect
  intro u _
  apply expect_le_expect
  intro v _
  by_cases h : P u v z
  · rw [on h,on (show L P z u from ⟨v,h⟩),on (show B P z v from ⟨u,h⟩),one_mul]
  · rw [off h]
    exact mul_nonneg (pos _) (pos _)


variable {P : Rule C} {flip : Bool}
omit [Fintype C] in
lemma sep (h : Clean P flip) (z u : C) (hl : L P z u) : ¬ B P z u := by
  rintro ⟨y,hy⟩
  exact h.1 z y u ⟨z,hy⟩ ⟨u,hy⟩ hl

lemma slice (A U : C → Prop) :
    mass (fun u => A u ∧ U u) + mass (fun u => A u ∧ ¬ U u) = mass A := by
  unfold mass
  rw [← expect_add_distrib]
  apply expect_congr rfl
  intro u _
  by_cases ha : A u <;> by_cases hu : U u <;> simp [bit,ha,hu]

lemma bT : bit True = 1 := on trivial
lemma bF : bit False = 0 := off id

lemma splitMass (A B X U : C → Prop) (hx : ∀ u, X u ↔ ¬ A u ∧ ¬ B u)
    (hd : ∀ u, A u → ¬ B u) :
    mass (fun u => A u ∧ U u) + mass (fun u => B u ∧ U u) +
      mass (fun u => X u ∧ U u) = mass U := by
  unfold mass
  rw [← expect_add_distrib,← expect_add_distrib]
  apply expect_congr rfl
  intro u _
  by_cases ha : A u
  · simp [bF,hx,ha,hd u ha]
  · by_cases hb : B u <;> simp [bF,hx,ha,hb]

variable [Nonempty C]
lemma sectors (A B X : C → Prop) (hx : ∀ u, X u ↔ ¬ A u ∧ ¬ B u)
    (hd : ∀ u, A u → ¬ B u) : mass A + mass B + mass X = 1 := by
  simpa [mass,bT,bF] using splitMass A B X (fun _ => True) hx hd

set_option maxHeartbeats 1500000 in
omit [Nonempty C] in
lemma doubleCut (h : Clean P flip) (z : C)
    (i j : C) (hij : ∀ u v, D P u v → L P i u → ¬ B P j v)
    (hx : mass (fun u => ¬ L P z u ∧ ¬ B P z u) ≤ mass (L P z))
    (hy : mass (fun u => ¬ L P z u ∧ ¬ B P z u) ≤ mass (B P z)) :
    deg P i + deg P j ≤ mass (L P z)*mass (B P z) +
      max (mass (L P z)) (mass (B P z))*mass (fun u => ¬ L P z u ∧ ¬ B P z u) +
      mass (fun u => ¬ L P z u ∧ ¬ B P z u)^2/2 := by
  let A := L P z
  let F := B P z
  let X := fun u => ¬ A u ∧ ¬ F u
  let U := fun u => L P i u ∨ B P j u
  let V := fun u => ¬ U u
  let l (T : C → Prop) := fun u => T u ∧ U u
  let r (T : C → Prop) := fun u => T u ∧ V u
  have aux (u v : C) :
      bit (P u v i) + bit (P v u j) + bit (l A u)*bit (r A v) +
        bit (l F u)*bit (r F v) ≤ bit (U u)*bit (V v) := by
    have H (d : D P u v ∨ D P v u) : ¬ (A u ∧ A v) ∧ ¬ (F u ∧ F v) := by
      rcases d with d|d
      · exact ⟨fun e => h.1 z u v d e.1 e.2, fun e => h.2.1 z u v d e.1 e.2⟩
      · exact ⟨fun e => h.1 z v u d e.2 e.1, fun e => h.2.1 z v u d e.2 e.1⟩
    have zero (d : D P u v ∨ D P v u) :
        bit (l A u)*bit (r A v) = 0 ∧ bit (l F u)*bit (r F v) = 0 := by
      obtain ⟨da,df⟩ := H d
      constructor
      · by_cases e : A u
        · rw [off (show ¬ r A v from fun f => da ⟨e,f.1⟩), mul_zero]
        · rw [off (show ¬ l A u from fun f => e f.1),zero_mul]
      · by_cases e : F u
        · rw [off (show ¬ r F v from fun f => df ⟨e,f.1⟩), mul_zero]
        · rw [off (show ¬ l F u from fun f => e f.1),zero_mul]
    by_cases e : P u v i
    · have d : D P u v := ⟨i,e⟩
      have e' : ¬ P v u j := fun g => h.2.2.1 i v u ⟨j,g⟩ ⟨u,e⟩ ⟨v,e⟩
      have ev : V v := fun g => g.elim (h.1 i u v d ⟨v,e⟩) (hij u v d ⟨v,e⟩)
      rw [on e,off e', (zero (.inl d)).1,(zero (.inl d)).2,
        on (show U u from Or.inl ⟨v,e⟩),on ev]
      norm_num
    rw [off e]
    by_cases f : P v u j
    · have d : D P v u := ⟨j,f⟩
      have ev : V v := fun g => g.elim (fun g' => hij v u d g' ⟨v,f⟩)
        (fun g' => h.2.1 j v u d g' ⟨v,f⟩)
      rw [on f,(zero (.inr d)).1,(zero (.inr d)).2,
        on (show U u from Or.inr ⟨v,f⟩),on ev]
      norm_num
    rw [off f]
    by_cases ea : A u
    · have ef : ¬ F u := sep h z u ea
      by_cases eu : U u <;> by_cases ev : V v <;> by_cases av : A v <;>
        norm_num [bit,l,r,ea,ef,eu,ev,av]
    · by_cases eu : U u <;> by_cases ev : V v <;> by_cases fu : F u <;>
        by_cases fv : F v <;> norm_num [bit,l,r,ea,eu,ev,fu,fv]
  have hsum := expect_le_expect (s := univ) fun u _ =>
    expect_le_expect (s := univ) fun v _ => aux u v
  simp only [expect_add_distrib,rect] at hsum
  rw [expect_comm univ univ (fun u v => bit (P v u j))] at hsum
  have sl (T) : mass (r T) = mass T - mass (l T) := by
    have e : mass (l T) + mass (r T) = mass T := slice T U
    linarith
  have sm : mass U = mass (l A) + mass (l F) + mass (l X) :=
    (splitMass A F X U (fun _ => Iff.rfl) (sep h z)).symm
  have sn : mass V = mass (r A) + mass (r F) + mass (r X) :=
    (splitMass A F X V (fun _ => Iff.rfl) (sep h z)).symm
  rw [sm,sn,sl,sl,sl] at hsum
  have le (T) : mass (l T) ≤ mass T := by linarith [sl T,mpos (r T)]
  have hc := cutBound (mpos _) (le A) (mpos _) (le F) (mpos _) (le X) hx hy
  change deg P i + deg P j + _ + _ ≤ _ at hsum
  change deg P i + deg P j ≤ mass A*mass F + max (mass A) (mass F)*mass X + mass X^2/2
  unfold cut at hc
  linarith [sq_nonneg (mass X - 2*mass (l X)),sq_nonneg (mass X)]


lemma paletteBound (h : Clean P flip) :
    (𝔼 u, 𝔼 v, 𝔼 z, bit (P u v z)) ≤ 4/27 := by
  classical
  have reorder : (𝔼 u, 𝔼 v, 𝔼 z, bit (P u v z)) = 𝔼 z, deg P z := by
    unfold deg
    rw [expect_comm (f := fun z u => 𝔼 v, bit (P u v z))]
    exact expect_congr rfl fun _ _ => expect_comm _ _ _
  rw [reorder]
  obtain ⟨z,_,hz⟩ := exists_max_image univ (deg P) univ_nonempty
  have hz' (u) := hz u (mem_univ _)
  by_cases ht : deg P z ≤ 4/27
  · exact expect_le univ_nonempty fun u _ => (hz' u).trans ht
  obtain ⟨u,v,huv⟩ : ∃ u v, P u v z := by
    by_contra! H
    norm_num [deg,bit,H] at ht
  obtain ⟨a,ha,ha'⟩ := exists_max_image (univ.filter (L P z)) (deg P)
    ⟨u,mem_filter.mpr ⟨mem_univ _,v,huv⟩⟩
  obtain ⟨b,hb,hb'⟩ := exists_max_image (univ.filter (B P z)) (deg P)
    ⟨v,mem_filter.mpr ⟨mem_univ _,u,huv⟩⟩
  let X := fun w => ¬ L P z w ∧ ¬ B P z w
  have aux (w) : deg P w ≤ bit (X w)*deg P z + bit (L P z w)*deg P a +
      bit (B P z w)*deg P b := by
    by_cases e : L P z w
    · simpa [X,bT,bF,e,sep h z w e] using ha' w (mem_filter.mpr ⟨mem_univ _,e⟩)
    by_cases f : B P z w
    · simpa [X,bT,bF,e,f] using hb' w (mem_filter.mpr ⟨mem_univ _,f⟩)
    simpa [X,bT,bF,e,f] using hz' w
  have hh := expect_le_expect (s := univ) fun w _ => aux w
  rw [expect_add_distrib,expect_add_distrib,← expect_mul,← expect_mul,← expect_mul] at hh
  refine hh.trans (sharp (mpos (L P z)) (mpos (B P z)) (mpos X)
    (sectors _ _ _ (fun _ => Iff.rfl) (sep h z)) cover (hz' a) (hz' b) ?_)
  intro hx hy
  cases flip
  · rw [add_comm (deg P a)]
    exact doubleCut h z b a (fun u v => h.2.2.2 z a b u v
      (mem_filter.mp ha).2 (mem_filter.mp hb).2) hx hy
  · exact doubleCut h z a b (fun u v => h.2.2.2 z a b u v
      (mem_filter.mp ha).2 (mem_filter.mp hb).2) hx hy

end Links
end
end Tight

/-! Short walks from Theorems 7.3 and 7.4 of Bucić et al. -/
namespace Tight
open Finset OMA.S_arxiv_2112_01385
open scoped BigOperators
noncomputable section
namespace Links
variable {C : Type}
abbrev Node (C : Type) := ℕ × ℕ × C

variable {P : Rule C}
inductive Step (P : Rule C) : Node C → Node C → Prop where
  | abc {a b c x y} : a < b → b < c → D P x y → Step P (a,b,x) (b,c,y)
  | bca {a b c y z} : a < b → b < c → B P z y → Step P (b,c,y) (c,a,z)
  | cab {a b c z x} : a < b → b < c → L P z x → Step P (c,a,z) (a,b,x)
  | cba {a b c y x} : a < b → b < c → D P x y → Step P (c,b,y) (b,a,x)
  | acb {a b c z y} : a < b → b < c → B P z y → Step P (a,c,z) (c,b,y)
  | bac {a b c x z} : a < b → b < c → L P z x → Step P (b,a,x) (a,c,z)

def Walk (P : Rule C) (l : ℕ) (s t : Node C) :=
  ∃ f : ℕ → Node C, f 0 = s ∧ f l = t ∧ ∀ k < l, Step P (f k) (f (k+1))

def Loop (P : Rule C) (l : ℕ) := ∃ s, Walk P l s s

variable {s t u : Node C} {l : ℕ}
lemma nil (s : Node C) : Walk P 0 s s := ⟨fun _ => s,rfl,rfl,by simp⟩

lemma push (e : Step P s t) (w : Walk P l t u) : Walk P (l+1) s u := by
  obtain ⟨f,hf,hu,hw⟩ := w
  refine ⟨(fun n => Nat.casesOn n s f),rfl,hu,?_⟩
  rintro (_|k) hk
  · exact show Step P s (f 0) from hf.symm ▸ e
  · exact hw k (by omega)

lemma extendStep (e : Step P s t) : Walk P 3 s s := by
  cases e with
  | abc h k d =>
    obtain ⟨z,g⟩ := d
    exact push (.abc h k ⟨z,g⟩) (push (.bca h k ⟨_,g⟩) (push (.cab h k ⟨_,g⟩) (nil _)))
  | bca h k d =>
    obtain ⟨x,g⟩ := d
    exact push (.bca h k ⟨x,g⟩) (push (.cab h k ⟨_,g⟩) (push (.abc h k ⟨_,g⟩) (nil _)))
  | cab h k d =>
    obtain ⟨y,g⟩ := d
    exact push (.cab h k ⟨y,g⟩) (push (.abc h k ⟨_,g⟩) (push (.bca h k ⟨_,g⟩) (nil _)))
  | cba h k d =>
    obtain ⟨z,g⟩ := d
    exact push (.cba h k ⟨z,g⟩) (push (.bac h k ⟨_,g⟩) (push (.acb h k ⟨_,g⟩) (nil _)))
  | acb h k d =>
    obtain ⟨x,g⟩ := d
    exact push (.acb h k ⟨x,g⟩) (push (.cba h k ⟨_,g⟩) (push (.bac h k ⟨_,g⟩) (nil _)))
  | bac h k d =>
    obtain ⟨y,g⟩ := d
    exact push (.bac h k ⟨y,g⟩) (push (.acb h k ⟨_,g⟩) (push (.cba h k ⟨_,g⟩) (nil _)))

lemma extend (hl : 0 < l) (e : Loop P l) : Loop P (l+3) := by
  obtain ⟨s,f,hf,hs,hw⟩ := e
  subst s
  obtain ⟨g,hg,he,hh⟩ := extendStep (hw 0 hl)
  refine ⟨g 0,push (hh 0 (by decide)) (push (hh 1 (by decide)) (push (hh 2 (by decide)) ?_))⟩
  rw [he,hg]
  exact ⟨f,rfl,hs,hw⟩

lemma small {n : ℕ} (hn : n = 5 ∨ n = 7) (h : ¬ Clean P (n == 7)) : Loop P n := by
  unfold Clean at h
  push +distrib Not at h
  rcases hn with rfl|rfl <;> simp only [beq_iff_eq, if_true, if_false,
    show (5:ℕ) ≠ 7 by decide] at h <;>
    rcases h with ⟨z,u,v,⟨t,h2⟩,⟨y,h0⟩,⟨w,h1⟩⟩ |
      ⟨z,u,v,⟨t,h2⟩,⟨x,h0⟩,⟨y,h1⟩⟩ |
      ⟨z,u,v,⟨t,h2⟩,⟨x,h0⟩,⟨y,h1⟩⟩ |
      ⟨z,a,b,u,v,⟨c,h0⟩,⟨d,h1⟩,⟨t,h4⟩,⟨e,h2⟩,⟨f,h3⟩⟩
  · refine ⟨(1,3,u), ?_⟩
    refine push (t := (3,5,y)) (.abc (by decide) (by decide) ⟨z,h0⟩) ?_
    refine push (t := (5,2,z)) (.bca (by decide) (by decide) ⟨u,h0⟩) ?_
    refine push (t := (2,4,v)) (.cab (by decide) (by decide) ⟨w,h1⟩) ?_
    refine push (t := (4,1,t)) (.bca (by decide) (by decide) ⟨u,h2⟩) ?_
    refine push (t := (1,3,u)) (.cab (by decide) (by decide) ⟨v,h2⟩) ?_
    exact nil _
  · refine ⟨(1,3,y), ?_⟩
    refine push (t := (3,5,v)) (.abc (by decide) (by decide) ⟨z,h1⟩) ?_
    refine push (t := (5,2,t)) (.bca (by decide) (by decide) ⟨u,h2⟩) ?_
    refine push (t := (2,4,u)) (.cab (by decide) (by decide) ⟨v,h2⟩) ?_
    refine push (t := (4,1,z)) (.bca (by decide) (by decide) ⟨x,h0⟩) ?_
    refine push (t := (1,3,y)) (.cab (by decide) (by decide) ⟨v,h1⟩) ?_
    exact nil _
  · refine ⟨(1,2,x), ?_⟩
    refine push (t := (2,3,u)) (.abc (by decide) (by decide) ⟨z,h0⟩) ?_
    refine push (t := (3,4,v)) (.abc (by decide) (by decide) ⟨t,h2⟩) ?_
    refine push (t := (4,5,y)) (.abc (by decide) (by decide) ⟨z,h1⟩) ?_
    refine push (t := (5,1,z)) (.bca (by decide) (by decide) ⟨v,h1⟩) ?_
    refine push (t := (1,2,x)) (.cab (by decide) (by decide) ⟨u,h0⟩) ?_
    exact nil _
  · refine ⟨(1,4,a), ?_⟩
    refine push (t := (4,3,v)) (.acb (by decide) (by decide) ⟨f,h3⟩) ?_
    refine push (t := (3,2,u)) (.cba (by decide) (by decide) ⟨t,h4⟩) ?_
    refine push (t := (2,5,b)) (.bac (by decide) (by decide) ⟨e,h2⟩) ?_
    refine push (t := (5,1,z)) (.bca (by decide) (by decide) ⟨d,h1⟩) ?_
    refine push (t := (1,4,a)) (.cab (by decide) (by decide) ⟨c,h0⟩) ?_
    exact nil _
  · refine ⟨(1,2,u), ?_⟩
    refine push (t := (2,4,v)) (.abc (by decide) (by decide) ⟨t,h2⟩) ?_
    refine push (t := (4,6,w)) (.abc (by decide) (by decide) ⟨z,h1⟩) ?_
    refine push (t := (6,3,z)) (.bca (by decide) (by decide) ⟨v,h1⟩) ?_
    refine push (t := (3,5,u)) (.cab (by decide) (by decide) ⟨y,h0⟩) ?_
    refine push (t := (5,7,y)) (.abc (by decide) (by decide) ⟨z,h0⟩) ?_
    refine push (t := (7,1,z)) (.bca (by decide) (by decide) ⟨u,h0⟩) ?_
    refine push (t := (1,2,u)) (.cab (by decide) (by decide) ⟨y,h0⟩) ?_
    exact nil _
  · refine ⟨(1,2,x), ?_⟩
    refine push (t := (2,4,u)) (.abc (by decide) (by decide) ⟨z,h0⟩) ?_
    refine push (t := (4,6,v)) (.abc (by decide) (by decide) ⟨t,h2⟩) ?_
    refine push (t := (6,3,z)) (.bca (by decide) (by decide) ⟨y,h1⟩) ?_
    refine push (t := (3,5,x)) (.cab (by decide) (by decide) ⟨u,h0⟩) ?_
    refine push (t := (5,7,u)) (.abc (by decide) (by decide) ⟨z,h0⟩) ?_
    refine push (t := (7,1,z)) (.bca (by decide) (by decide) ⟨x,h0⟩) ?_
    refine push (t := (1,2,x)) (.cab (by decide) (by decide) ⟨u,h0⟩) ?_
    exact nil _
  · refine ⟨(1,4,x), ?_⟩
    refine push (t := (4,7,u)) (.abc (by decide) (by decide) ⟨z,h0⟩) ?_
    refine push (t := (7,3,z)) (.bca (by decide) (by decide) ⟨x,h0⟩) ?_
    refine push (t := (3,6,v)) (.cab (by decide) (by decide) ⟨y,h1⟩) ?_
    refine push (t := (6,2,t)) (.bca (by decide) (by decide) ⟨u,h2⟩) ?_
    refine push (t := (2,5,u)) (.cab (by decide) (by decide) ⟨v,h2⟩) ?_
    refine push (t := (5,1,z)) (.bca (by decide) (by decide) ⟨x,h0⟩) ?_
    refine push (t := (1,4,x)) (.cab (by decide) (by decide) ⟨u,h0⟩) ?_
    exact nil _
  · refine ⟨(1,2,d), ?_⟩
    refine push (t := (2,5,b)) (.abc (by decide) (by decide) ⟨z,h1⟩) ?_
    refine push (t := (5,4,v)) (.acb (by decide) (by decide) ⟨f,h3⟩) ?_
    refine push (t := (4,3,u)) (.cba (by decide) (by decide) ⟨t,h4⟩) ?_
    refine push (t := (3,6,a)) (.bac (by decide) (by decide) ⟨e,h2⟩) ?_
    refine push (t := (6,7,c)) (.abc (by decide) (by decide) ⟨z,h0⟩) ?_
    refine push (t := (7,1,z)) (.bca (by decide) (by decide) ⟨a,h0⟩) ?_
    refine push (t := (1,2,d)) (.cab (by decide) (by decide) ⟨b,h1⟩) ?_
    exact nil _

lemma paletteLoop [Fintype C] [Nonempty C] (hl : 5 ≤ l) (hd : ¬ 3 ∣ l)
    (h : 4/27 < 𝔼 u, 𝔼 v, 𝔼 z, bit (P u v z)) : Loop P l := by
  induction l using Nat.strong_induction_on with
  | h l ih =>
    by_cases hs : l = 5 ∨ l = 7
    · exact small hs (fun g => h.not_ge (paletteBound g))
    have h₁ : 5 ≤ l-3 := by omega
    have H := extend (by omega : 0 < l-3) (ih (l-3) (by omega) h₁ (by omega))
    rwa [Nat.sub_add_cancel (by omega : 3 ≤ l)] at H

end Links
end
end Tight

/-! Transfer a closed palette walk to an indexed family of triads. -/
namespace Tight
open Finset OMA.S_arxiv_2112_01385
open scoped BigOperators
noncomputable section
namespace Links
variable {C : Type}

variable {n l : ℕ} {V : Pair n → Type} {P : Rule C}

lemma rankBy (w : Fin l → ℕ) :
    ∃ g : Fin l ↪ Fin l, ∀ i j, w i < w j → g i < g j := by
  let key (i) := w i * l + i.val
  have lt {i j} (h : w i < w j) : key i < key j := by
    have hh := Nat.mul_le_mul_right l (show w i + 1 ≤ w j from h)
    rw [Nat.succ_mul] at hh
    unfold key
    omega
  have inj : Function.Injective key := by
    intro i j e
    rcases lt_trichotomy (w i) (w j) with h|h|h
    · exact ((lt h).ne e).elim
    · unfold key at e
      rw [h] at e
      omega
    · exact ((lt h).ne' e).elim
  let T := univ.image key
  have hc : T.card = l := by simp [T,card_image_of_injective _ inj]
  have pick (i) : ∃ j, T.orderEmbOfFin hc j = key i := by
    change key i ∈ Set.range (T.orderEmbOfFin hc)
    rw [range_orderEmbOfFin]
    exact mem_image_of_mem key (mem_univ i)
  choose g hg using pick
  refine ⟨⟨g,fun i j e => inj (by rw [← hg i,← hg j,e])⟩,fun i j h => ?_⟩
  exact (T.orderEmbOfFin hc).lt_iff_lt.mp (by
    change T.orderEmbOfFin hc (g i) < T.orderEmbOfFin hc (g j)
    rw [hg,hg]
    exact lt h)

lemma sortReal {R : Triads V} {q : ∀ p, V p} {a b c : Fin n}
    (hab : a < b) (hbc : b < c) (h : R a b c (q (a,b)) (q (b,c)) (q (a,c))) :
    realizes R q {a,b,c} := by
  have he : ({a,b,c} : Finset _).card = 3 := by simp [hab.ne,hbc.ne,(hab.trans hbc).ne]
  let v := (sortedExists he).choose
  have hv : sorted {a,b,c} v := (sortedExists he).choose_spec
  have e : v = (a,b,c) := by
    generalize v = w at hv ⊢
    rcases w with ⟨x,y,z⟩
    simp only [sorted] at hv
    have hh (u) (hu : u ∈ ({x,y,z} : Finset _)) : u = a ∨ u = b ∨ u = c := by
      simpa using (show u ∈ ({a,b,c} : Finset _) from hv.2.2.ge hu)
    have hx := hh x (by simp)
    have hy := hh y (by simp)
    have hz := hh z (by simp)
    grind
  rw [realizes,dif_pos he]
  change R v.1 v.2.1 v.2.2 (q _) (q _) (q _)
  rw [e]
  exact h

def paletteOn (R : Triads V) (s : Finset (Fin n)) (φ : ∀ p, C → V p) (P : Rule C) :=
  ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, a < b → b < c → ∀ x y z, P x y z →
    R a b c (φ (a,b) x) (φ (b,c) y) (φ (a,c) z)

variable {s : Finset (Fin n)} {φ : ∀ p, C → V p} {R : Triads V}
set_option maxHeartbeats 1200000 in
lemma realizeStep (h : paletteOn R s φ P) {a b c : Fin n}
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s)
    (q : Pair n → C) {x y : C} (hx : q (a,b) = x) (hx' : q (b,a) = x)
    (hy : q (b,c) = y) (hy' : q (c,b) = y)
    (e : Step P (a.val,b.val,x) (b.val,c.val,y)) :
    ∃ r : ∀ p, V p, (∀ p, ¬ ((p.1 = a ∧ p.2 = c) ∨ (p.2 = a ∧ p.1 = c)) →
      r p = φ p (q p)) ∧ realizes R r {a,b,c} := by
  classical
  let r (z : C) (p : Pair n) := φ p (if (p.1 = a ∧ p.2 = c) ∨
    (p.2 = a ∧ p.1 = c) then z else q p)
  have hr (z : C) (p) (hp : ¬ ((p.1 = a ∧ p.2 = c) ∨ (p.2 = a ∧ p.1 = c))) :
      r z p = φ p (q p) := by simp [r,hp]
  cases e with
  | abc h₁ h₂ d =>
    obtain ⟨z,hz⟩ := d
    have e₁ : a < b := h₁
    have e₂ : b < c := h₂
    refine ⟨r z,hr z,?_⟩
    apply sortReal e₁ e₂
    have hh := h _ ha _ hb _ hc e₁ e₂ _ _ _ hz
    dsimp only [r]
    split_ifs <;> grind
  | bca h₁ h₂ d =>
    obtain ⟨z,hz⟩ := d
    have e₁ : c < a := h₁
    have e₂ : a < b := h₂
    refine ⟨r z,hr z,?_⟩
    rw [show ({a,b,c} : Finset _) = {c,a,b} by ext; simp; tauto]
    apply sortReal e₁ e₂
    have hh := h _ hc _ ha _ hb e₁ e₂ _ _ _ hz
    dsimp only [r]
    split_ifs <;> grind
  | cab h₁ h₂ d =>
    obtain ⟨z,hz⟩ := d
    have e₁ : b < c := h₁
    have e₂ : c < a := h₂
    refine ⟨r z,hr z,?_⟩
    rw [show ({a,b,c} : Finset _) = {b,c,a} by ext; simp; tauto]
    apply sortReal e₁ e₂
    have hh := h _ hb _ hc _ ha e₁ e₂ _ _ _ hz
    dsimp only [r]
    split_ifs <;> grind
  | cba h₁ h₂ d =>
    obtain ⟨z,hz⟩ := d
    have e₁ : c < b := h₁
    have e₂ : b < a := h₂
    refine ⟨r z,hr z,?_⟩
    rw [show ({a,b,c} : Finset _) = {c,b,a} by ext; simp; tauto]
    apply sortReal e₁ e₂
    have hh := h _ hc _ hb _ ha e₁ e₂ _ _ _ hz
    dsimp only [r]
    split_ifs <;> grind
  | acb h₁ h₂ d =>
    obtain ⟨z,hz⟩ := d
    have e₁ : a < c := h₁
    have e₂ : c < b := h₂
    refine ⟨r z,hr z,?_⟩
    rw [show ({a,b,c} : Finset _) = {a,c,b} by ext; simp; tauto]
    apply sortReal e₁ e₂
    have hh := h _ ha _ hc _ hb e₁ e₂ _ _ _ hz
    dsimp only [r]
    split_ifs <;> grind
  | bac h₁ h₂ d =>
    obtain ⟨z,hz⟩ := d
    have e₁ : b < a := h₁
    have e₂ : a < c := h₂
    refine ⟨r z,hr z,?_⟩
    rw [show ({a,b,c} : Finset _) = {b,a,c} by ext; simp; tauto]
    apply sortReal e₁ e₂
    have hh := h _ hb _ ha _ hc e₁ e₂ _ _ _ hz
    dsimp only [r]
    split_ifs <;> grind
lemma shiftShift (i : Fin l) :
    cyclicShift (cyclicShift i 1) 1 = cyclicShift i 2 := by
  ext
  simp only [cyclicShift,Nat.mod_add_mod,Nat.add_assoc]

lemma shiftNe (hl : 5 ≤ l) (i : Fin l) : cyclicShift i 2 ≠ i := by
  intro e
  have h : i.val + 2 ≡ i.val + 0 [MOD l] := by
    simpa [Nat.ModEq,cyclicShift,Nat.mod_eq_of_lt i.isLt] using congrArg Fin.val e
  have := (Nat.ModEq.add_left_cancel' _ h).eq_of_lt_of_lt (by omega) (by omega)
  omega

lemma closedSteps (e : Loop P l) :
    ∃ (w : Fin l → ℕ) (c : Fin l → C), ∀ i,
      Step P (w i,w (cyclicShift i 1),c i)
        (w (cyclicShift i 1),w (cyclicShift i 2),c (cyclicShift i 1)) := by
  obtain ⟨_,f,rfl,hs,hf⟩ := e
  let g (i : Fin l) := f i
  have H (i : Fin l) : Step P (g i) (g (cyclicShift i 1)) := by
    have eq : g (cyclicShift i 1) = f (i.val+1) := by
      change f ((i.val+1)%l) = _
      rcases lt_or_eq_of_le (show i.val+1 ≤ l by omega) with h|h
      · rw [Nat.mod_eq_of_lt h]
      rw [h,Nat.mod_self,hs]
    rw [eq]
    exact hf _ i.isLt
  have glue {u v : Node C} (h : Step P u v) : u.2.1 = v.1 := by cases h <;> rfl
  refine ⟨fun i => (g i).1,fun i => (g i).2.2,fun i => ?_⟩
  have E (j : Fin l) : ((g j).1,(g (cyclicShift j 1)).1,(g j).2.2) = g j := by
    rw [← glue (H j)]
  dsimp only
  rw [← shiftShift,E i,E (cyclicShift i 1)]
  exact H i

lemma changeLevels {u v w : ℕ} {a b c : Fin n} {x y : C}
    (h : Step P (u,v,x) (v,w,y))
    (ab : u < v → a < b) (ba : v < u → b < a)
    (bc : v < w → b < c) (cb : w < v → c < b)
    (ac : u < w → a < c) (ca : w < u → c < a) :
    Step P (a.val,b.val,x) (b.val,c.val,y) := by
  cases h with
  | abc h k d => exact .abc (ab h) (bc k) d
  | bca h k d => exact .bca (ca h) (ab k) d
  | cab h k d => exact .cab (bc h) (ca k) d
  | cba h k d => exact .cba (cb h) (ba k) d
  | acb h k d => exact .acb (ac h) (cb k) d
  | bac h k d => exact .bac (ba h) (ac k) d

lemma transfer [Nonempty C] (hl : 5 ≤ l) (hs : s.card = l)
    (h : paletteOn R s φ P) (e : Loop P l) : localCycle R l := by
  classical
  obtain ⟨w,c,hc⟩ := closedSteps e
  obtain ⟨g,hg⟩ := rankBy w
  let v := g.trans (s.orderEmbOfFin hs).toEmbedding
  have mv (i) : v i ∈ s := orderEmbOfFin_mem _ hs _
  have lt (i j) (h : w i < w j) : v i < v j :=
    (s.orderEmbOfFin hs).strictMono (hg i j h)
  let side (p : Pair n) (i : Fin l) :=
    p = (v i,v (cyclicShift i 1)) ∨ p = (v (cyclicShift i 1),v i)
  have uniq (p : Pair n) (i j : Fin l) (hi : side p i) (hj : side p j) : i = j := by
    have ne := shiftNe hl i
    rw [← shiftShift] at ne
    rcases hi with rfl|rfl <;> simp only [side,Prod.mk.injEq,v.injective.eq_iff] at hj <;> grind
  let q (p : Pair n) := if E : ∃ i, side p i then c E.choose else Classical.arbitrary C
  have eq (p i) (hp : side p i) : q p = c i := by
    have hh : ∃ i, side p i := ⟨i,hp⟩
    unfold q
    rw [dif_pos hh,uniq p _ i hh.choose_spec hp]
  refine ⟨v,fun p => φ p (q p),fun i => ?_⟩
  have H := changeLevels (hc i) (lt _ _) (lt _ _) (lt _ _) (lt _ _) (lt _ _) (lt _ _)
  have e₁ := eq _ (cyclicShift i 1) (Or.inl rfl)
  have e₂ := eq _ (cyclicShift i 1) (Or.inr rfl)
  rw [shiftShift] at e₁ e₂
  exact realizeStep h (mv _) (mv _) (mv _) q (eq _ i (Or.inl rfl)) (eq _ i (Or.inr rfl))
    e₁ e₂ H

end Links
end
end Tight

/-! Ordered Ramsey selection and simultaneous sampling, after Lemma 3.2
of Lamaison, arXiv:2408.09643. -/
namespace Tight
open Finset
open scoped BigOperators
noncomputable section

def inside {k n : ℕ} (s : Finset (Fin n)) (f : Fin k → Fin n) :=
  StrictMono f ∧ ∀ i, f i ∈ s

lemma orderedRamsey {I : Type} (J : Finset I) (k r : ℕ) :
    ∃ N : ℕ, ∀ n (s : Finset (Fin n)), N ≤ s.card →
      ∀ P : I → (Fin k → Fin n) → Prop, ∃ t ⊆ s, t.card = r ∧
        ∀ i ∈ J, ∀ f g, inside t f → inside t g → (P i f ↔ P i g) := by
  classical
  induction J using Finset.induction_on generalizing r with
  | empty =>
    refine ⟨r, fun n s hs _ => ?_⟩
    obtain ⟨t,ht,hc⟩ := exists_subset_card_eq hs
    exact ⟨t,ht,hc,by simp⟩
  | @insert i J _ ih =>
    obtain ⟨A,hA⟩ := finiteRamsey k r r
    obtain ⟨N,hN⟩ := ih A
    refine ⟨N,fun n s hs P => ?_⟩
    obtain ⟨u,hu,hc,h⟩ := hN n s hs P
    let Q (e : Finset (Fin n)) := ∃ f, StrictMono f ∧ univ.image f = e ∧ P i f
    have spec (f : Fin k → Fin n) (hf : StrictMono f) : Q (univ.image f) ↔ P i f := by
      refine ⟨?_,fun g => ⟨f,hf,rfl,g⟩⟩
      rintro ⟨g,hg,he,hg'⟩
      have he' : g = f := (hg.range_inj hf).mp (by
        rw [← Set.image_univ,← Set.image_univ]
        simpa using congrArg (fun e : Finset (Fin n) => (e : Set (Fin n))) he)
      exact he' ▸ hg'
    have mono (t) (ht : t ⊆ u) (f : Fin k → Fin n) (hf : inside t f) : inside u f :=
      ⟨hf.1,fun j => ht (hf.2 j)⟩
    have sub (t) (f : Fin k → Fin n) (hf : inside t f) : univ.image f ⊆ t :=
      image_subset_iff.mpr fun j _ => hf.2 j
    have card (f : Fin k → Fin n) (hf : StrictMono f) : (univ.image f).card = k := by
      rw [card_image_of_injective _ hf.injective]; simp
    rcases hA _ u hc.ge Q with ⟨t,ht,hr,hq⟩|⟨t,ht,hr,hq⟩ <;>
      refine ⟨t,ht.trans hu,hr,fun j hj f g hf hg => ?_⟩ <;>
      rcases mem_insert.mp hj with rfl|hj
    · exact iff_of_true ((spec f hf.1).mp (hq _ (sub t f hf) (card f hf.1)))
        ((spec g hg.1).mp (hq _ (sub t g hg) (card g hg.1)))
    · exact h j hj f g (mono t ht f hf) (mono t ht g hg)
    · exact iff_of_false (mt (spec f hf.1).mpr (hq _ (sub t f hf) (card f hf.1)))
        (mt (spec g hg.1).mpr (hq _ (sub t g hg) (card g hg.1)))
    · exact h j hj f g (mono t ht f hf) (mono t ht g hg)

lemma tripleAvoid {X : Type} [Fintype X] [Nonempty X] (m : ℕ)
    (p q r : Fin (2*m) → X → Prop)
    (h : ∀ i, open scoped Classical in
      (𝔼 x, if p i x ∧ q i x ∧ r i x then (0:ℝ) else 1) ≤ 1/2) :
    ∃ (x : X) (f : Fin m → Fin (2*m)), StrictMono f ∧
      ∀ k, p (f k) x ∧ q (f k) x ∧ r (f k) x := by
  classical
  let good (i) (x) := p i x ∧ q i x ∧ r i x
  let bad (x) := univ.filter fun i => ¬ good i x
  have H : (𝔼 x, ((bad x).card : ℝ)) ≤ m := by
    unfold bad
    simp only [← sum_boole,ite_not]
    rw [expect_sum_comm]
    exact (sum_le_sum fun i _ => h i).trans (by simp; linarith)
  obtain ⟨x,_,hx⟩ := exists_le_of_expect_le univ_nonempty H
  have hx' : (bad x).card ≤ m := by exact_mod_cast hx
  have hc : m ≤ (univ.filter fun i => good i x).card := by
    have hh := card_filter_add_card_filter_not (s := univ) (fun i => good i x)
    simp only [card_univ,Fintype.card_fin] at hh
    unfold bad at hx'
    omega
  obtain ⟨t,ht,he⟩ := exists_subset_card_eq hc
  exact ⟨x,t.orderEmbOfFin he,(t.orderEmbOfFin he).strictMono,
    fun k => (mem_filter.mp (ht (orderEmbOfFin_mem _ he k))).2⟩

def lowRisk {X : Type} [Fintype X] (p : X → Prop) :=
  open scoped Classical in (𝔼 x, if p x then (0:ℝ) else 1) ≤ 1/6

lemma jointRisk {X : Type} [Fintype X] (p q r : X → Prop)
    (hp : lowRisk p) (hq : lowRisk q) (hr : lowRisk r) :
    open scoped Classical in
      (𝔼 x, if p x ∧ q x ∧ r x then (0:ℝ) else 1) ≤ 1/2 := by
  classical
  unfold lowRisk at *
  have H := add_le_add (add_le_add hp hq) hr
  rw [← expect_add_distrib,← expect_add_distrib] at H
  refine le_trans ?_ (H.trans (by norm_num))
  apply expect_le_expect
  intro x _
  split_ifs <;> first | norm_num; done | tauto

lemma pinPair {n m : ℕ} {t : Finset (Fin n)} (ht : t.card = 6*m+2)
    (i j : Fin m) (hij : i < j)
    (V : Pair n → Type) [∀ e, Fintype (V e)] [∀ e, Nonempty (V e)]
    (P : ∀ a b : Fin n, Fin n → V (a,b) → Prop)
    (h : ∀ a ∈ t, ∀ b ∈ t, a < b → ∀ c ∈ t, lowRisk (P a b c)) :
    ∃ f, inside t f ∧ ∃ x, ∀ k : Fin m, k ≠ i → k ≠ j → P (f i) (f j) (f k) x := by
  let e := t.orderEmbOfFin ht
  let a : Fin (6*m+2) := ⟨2*m,by omega⟩
  let b : Fin (6*m+2) := ⟨4*m+1,by omega⟩
  let l (k : Fin (2*m)) : Fin (6*m+2) := ⟨k,by omega⟩
  let c (k : Fin (2*m)) : Fin (6*m+2) := ⟨2*m+1+k,by omega⟩
  let r (k : Fin (2*m)) : Fin (6*m+2) := ⟨4*m+2+k,by omega⟩
  have em (x) : e x ∈ t := orderEmbOfFin_mem _ ht _
  have H (x) := h _ (em a) _ (em b) (e.strictMono (by simp only [a,b,Fin.mk_lt_mk]; omega)) _ (em x)
  obtain ⟨x,g,hg,hx⟩ := tripleAvoid m (fun k => P (e a) (e b) (e (l k)))
    (fun k => P (e a) (e b) (e (c k))) (fun k => P (e a) (e b) (e (r k)))
    (fun k => jointRisk _ _ _ (H _) (H _) (H _))
  let d (k : Fin m) := if k < i then l (g k) else if k = i then a else
    if k < j then c (g k) else if k = j then b else r (g k)
  have hm : StrictMono d := by
    intro k u hku
    have hh := hg hku
    unfold d l a c b r
    split_ifs <;> simp only [Fin.mk_lt_mk] <;> omega
  refine ⟨fun k => e (d k), ⟨e.strictMono.comp hm,fun _ => em _⟩,?_⟩
  dsimp only
  rw [show d i = a by simp [d],show d j = b by simp [d,hij.ne',hij.not_gt]]
  refine ⟨x,fun k hi hj => ?_⟩
  unfold d
  split_ifs <;> first | contradiction | exact (hx k).1 | exact (hx k).2.1 | exact (hx k).2.2

lemma selectPairs (m : ℕ) :
    ∃ N : ℕ, ∀ n (s : Finset (Fin n)), N ≤ s.card →
      ∀ (V : Pair n → Type) [∀ e, Fintype (V e)] [∀ e, Nonempty (V e)]
        (P : ∀ a b : Fin n, Fin n → V (a,b) → Prop),
        (∀ a ∈ s, ∀ b ∈ s, a < b → ∀ c ∈ s, lowRisk (P a b c)) →
        ∃ t ⊆ s, t.card = m ∧ ∃ q : ∀ e, V e,
          ∀ a ∈ t, ∀ b ∈ t, a < b → ∀ c ∈ t, c ≠ a → c ≠ b → P a b c (q (a,b)) := by
  classical
  obtain ⟨N,hN⟩ := orderedRamsey (univ : Finset (Pair m)) m (6*m+2)
  refine ⟨N,?_⟩
  intro n s hs V _ _ P h
  let Q (ij : Pair m) (f : Fin m → Fin n) :=
    ∃ x, ∀ k, k ≠ ij.1 → k ≠ ij.2 → P (f ij.1) (f ij.2) (f k) x
  obtain ⟨t,ht,he,hh⟩ := hN n s hs Q
  obtain ⟨u,hu,hc⟩ := exists_subset_card_eq (show m ≤ t.card by omega)
  let f := u.orderEmbOfFin hc
  have hf : inside t f := ⟨f.strictMono,fun k => hu (orderEmbOfFin_mem _ hc k)⟩
  have G (a b : Fin n) : ∃ x, a ∈ u → b ∈ u → a < b →
      ∀ c ∈ u, c ≠ a → c ≠ b → P a b c x := by
    by_cases H : a ∈ u ∧ b ∈ u ∧ a < b
    · have pick (w) (hw : w ∈ u) : ∃ i, f i = w := by
        change w ∈ Set.range f
        rwa [range_orderEmbOfFin]
      obtain ⟨i,rfl⟩ := pick a H.1
      obtain ⟨j,rfl⟩ := pick b H.2.1
      obtain ⟨g,hg,g'⟩ := pinPair he i j (f.lt_iff_lt.mp H.2.2) V P
        (fun a ha b hb hab c hc => h a (ht ha) b (ht hb) hab c (ht hc))
      obtain ⟨x,hx⟩ := (hh (i,j) (mem_univ _) g f hg hf).mp g'
      refine ⟨x,fun _ _ _ c hcu hi hj => ?_⟩
      obtain ⟨k,rfl⟩ := pick c hcu
      exact hx k (fun e => hi (congrArg f e)) (fun e => hj (congrArg f e))
    · exact ⟨Classical.arbitrary _,fun ha hb hab => (H ⟨ha,hb,hab⟩).elim⟩
  choose q hq using G
  exact ⟨u,hu.trans ht,hc,fun e => q e.1 e.2,fun a ha b hb hab => hq a b ha hb hab⟩

end
end Tight


/-! Finite second-moment estimate for the sampling step in Lamaison, Lemma 2.1. -/
namespace Tight
open Finset Function
open scoped BigOperators
noncomputable section

variable {X : Type} [Fintype X] [Nonempty X] {t : ℕ} [NeZero t]

def avg (f : X → ℝ) := 𝔼 x, f x
def empirical (q : Fin t → X) (f : X → ℝ) := 𝔼 i, f (q i)

lemma variance (f : X → ℝ) (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) :
    (𝔼 q : Fin t → X, (empirical q f - avg f)^2) ≤ 1/(t:ℝ) := by
  let g (x) := f x - avg f
  have h0 : (𝔼 x, g x) = 0 := by simp [g,avg,expect_sub_distrib]
  have h1 (x) : g x ^2 ≤ 1 := by
    have lo : 0 ≤ avg f := expect_nonneg fun u _ => (hf u).1
    have hi : avg f ≤ 1 := expect_le univ_nonempty fun u _ => (hf u).2
    have h := hf x
    unfold g
    nlinarith [h.1,h.2]
  have E (i j : Fin t) :
      (𝔼 q : Fin t → X, g (q i) * g (q j)) ≤ if j = i then (1:ℝ) else 0 := by
    split_ifs with e
    · subst j
      exact expect_le univ_nonempty fun q _ => by simpa only [sq] using h1 (q i)
    rw [resample (V := fun _ : Fin t => X) i]
    simp only [update_self,update_of_ne e,← mul_expect,← expect_mul,h0,zero_mul,le_refl]
  have eq (q : Fin t → X) :
      (empirical q f - avg f)^2 = 𝔼 i, 𝔼 j, g (q i)*g (q j) := by
    rw [← expect_mul_expect]
    simp [g,expect_sub_distrib,empirical,sq]
  simp_rw [eq]
  calc
    _ = 𝔼 i, 𝔼 j, 𝔼 q : Fin t → X, g (q i)*g (q j) := by
      rw [expect_comm]
      exact expect_congr rfl fun _ _ => expect_comm _ _ _
    _ ≤ 𝔼 i : Fin t, 𝔼 j : Fin t, if j = i then (1:ℝ) else 0 :=
      expect_le_expect fun i _ => expect_le_expect fun j _ => E i j
    _ = _ := by simp

def accurate {I : Type} (f : I → X → ℝ) (δ : ℝ) (q : Fin t → X) :=
  ∀ i, avg (f i) - δ ≤ empirical q (f i)

lemma sampling {I : Type} [Fintype I] {δ : ℝ} (hd : 0 < δ)
    (ht : 6 * (Fintype.card I : ℝ) ≤ (t:ℝ)*δ^2)
    (f : I → X → ℝ) (hf : ∀ i x, f i x ∈ Set.Icc (0:ℝ) 1) :
    lowRisk (accurate (t := t) f δ) := by
  classical
  let w (q : Fin t → X) (i : I) := (empirical q (f i) - avg (f i))^2
  have H (q : Fin t → X) :
      (if accurate f δ q then (0:ℝ) else 1) * δ^2 ≤ ∑ i, w q i := by
    split_ifs with e
    · rw [zero_mul]
      exact sum_nonneg fun i _ => sq_nonneg _
    unfold accurate at e
    push Not at e
    obtain ⟨i,hi⟩ := e
    refine le_trans ?_ (single_le_sum (f := w q) (fun j _ => sq_nonneg _) (mem_univ i))
    unfold w
    nlinarith
  have HH := expect_le_expect (s := univ) fun q _ => H q
  rw [← expect_mul,expect_sum_comm] at HH
  have H' := HH.trans (sum_le_sum fun i _ => variance (f i) (hf i))
  rw [sum_const,card_univ,nsmul_eq_mul,mul_one_div] at H'
  unfold lowRisk
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hd)
  exact H'.trans ((div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos t) : (0:ℝ) < t)).mpr (by linarith))

end
end Tight

/-! Down-sampling a reduced system with a number of colors independent
of the final number of indices, after Lamaison, Lemma 2.1. -/
namespace Tight
open Finset Function Links
open scoped BigOperators
noncomputable section

variable {r t n : ℕ} [NeZero t] {X Y : Type} [Fintype X] [Fintype Y]
  [Nonempty X] [Nonempty Y]

def mix (k : ℕ) (q : Fin r → Fin t → X) (i : Fin r) (f : X → ℝ) :=
  if i.val < k then empirical (q i) f else avg f

omit [Nonempty X] [Nonempty Y] [NeZero t] in
lemma swapAvg (k : ℕ) (q : Fin r → Fin t → X) (i : Fin r) (f : X → Y → ℝ) :
    mix k q i (fun x => avg (f x)) = avg (fun y => mix k q i (fun x => f x y)) := by
  unfold mix empirical avg
  split_ifs <;> exact expect_comm _ _ _

omit [Nonempty X] [Fintype Y] [Nonempty Y] [NeZero t] in
lemma swapEmp (k : ℕ) (q : Fin r → Fin t → X) (i : Fin r)
    (v : Fin t → Y) (f : X → Y → ℝ) :
    mix k q i (fun x => empirical v (f x)) =
      empirical v (fun y => mix k q i (fun x => f x y)) := by
  unfold mix empirical
  split_ifs <;> exact expect_comm _ _ _

lemma mixUnit (k : ℕ) (q : Fin r → Fin t → X) (i : Fin r) (f : X → ℝ)
    (h : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) : mix k q i f ∈ Set.Icc (0:ℝ) 1 := by
  unfold mix
  split
  · exact ⟨expect_nonneg fun j _ => (h (q i j)).1,
      expect_le univ_nonempty fun j _ => (h (q i j)).2⟩
  · exact ⟨expect_nonneg fun j _ => (h j).1,expect_le univ_nonempty fun j _ => (h j).2⟩

abbrev Batch (r t : ℕ) {n : ℕ} (V : Pair n → Type) :=
  ∀ p, Fin r → Fin t → V p

variable {V : Pair n → Type} [∀ e, Fintype (V e)] [∀ e, Nonempty (V e)]

def layer (R : Triads V) (k : ℕ) (q : Batch r t V)
    (a b c : Fin n) (i j l : Fin r) :=
  mix k (q (a,b)) i fun x => mix k (q (b,c)) j fun y =>
    mix k (q (a,c)) l fun z => bit (R a b c x y z)

def testFn (R : Triads V) (k : ℕ) (q : Batch r t V)
    (a b c : Fin n) (ij : Pair r) := fun x : V (a,b) =>
  if b < c then
    mix k (q (b,c)) ij.1 fun y => mix k (q (a,c)) ij.2 fun z => bit (R a b c x y z)
  else if c < a then
    mix k (q (c,a)) ij.1 fun y => mix k (q (c,b)) ij.2 fun z => bit (R c a b y x z)
  else
    mix k (q (a,c)) ij.1 fun y => mix k (q (c,b)) ij.2 fun z => bit (R a c b y z x)

lemma testUnit (R : Triads V) (k : ℕ) (q : Batch r t V)
    (a b c : Fin n) (ij : Pair r) (x : V (a,b)) :
    testFn R k q a b c ij x ∈ Set.Icc (0:ℝ) 1 := by
  unfold testFn
  split_ifs <;> apply mixUnit <;> intro y <;> apply mixUnit <;> intro z <;>
    unfold bit <;> split <;> norm_num

def renew (q : Batch r t V) (k : ℕ) (v : ∀ p, Fin t → V p) : Batch r t V :=
  fun p i => if i.val = k then v p else q p i

omit [∀ e, Nonempty (V e)] [NeZero t] in
lemma stay (q : Batch r t V) (k : ℕ) (v : ∀ p, Fin t → V p) (p : Pair n)
    (i : Fin r) (hi : i.val ≠ k) :
    mix (k+1) (renew q k v p) i = mix k (q p) i := by
  funext f
  simp only [mix,renew,if_neg hi,show i.val < k + 1 ↔ i.val < k by omega]

omit [∀ e, Nonempty (V e)] [NeZero t] in
lemma switch (q : Batch r t V) (k : ℕ) (v : ∀ p, Fin t → V p) (p : Pair n)
    (i : Fin r) (hi : i.val = k) :
    mix (k+1) (renew q k v p) i = empirical (v p) ∧ mix k (q p) i = avg := by
  constructor <;> funext f <;> simp [mix,renew,hi]

omit [∀ e, Nonempty (V e)] [NeZero t] in
lemma roundStep (R : Triads V) (k : ℕ) (q : Batch r t V)
    (v : ∀ p, Fin t → V p) {δ : ℝ}
    {a b c : Fin n} (hab : a < b) (hbc : b < c)
    (h₁ : accurate (testFn R k q a b c) δ (v (a,b)))
    (h₂ : accurate (testFn R k q b c a) δ (v (b,c)))
    (h₃ : accurate (testFn R k q a c b) δ (v (a,c)))
    (i j l : Fin r) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    layer R k q a b c i j l -
      ((if i.val = k then δ else 0) + (if j.val = k then δ else 0) +
        (if l.val = k then δ else 0)) ≤ layer R (k+1) (renew q k v) a b c i j l := by
  unfold layer
  by_cases hi : i.val = k
  · have hj : j.val ≠ k := by omega
    have hl : l.val ≠ k := by omega
    obtain ⟨e,f⟩ := switch q k v (a,b) i hi
    simp only [stay q k v _ j hj,stay q k v _ l hl,e,f,if_pos hi,if_neg hj,if_neg hl,add_zero]
    simpa only [avg,empirical,testFn,if_pos hbc] using h₁ (j,l)
  simp only [stay q k v _ i hi,if_neg hi,zero_add]
  by_cases hj : j.val = k
  · have hl : l.val ≠ k := by omega
    obtain ⟨e,f⟩ := switch q k v (b,c) j hj
    simp only [stay q k v _ l hl,e,f,if_pos hj,if_neg hl,add_zero]
    rw [swapAvg,swapEmp]
    simpa only [avg,empirical,testFn,if_neg (hab.trans hbc).not_gt,if_pos hab] using h₂ (i,l)
  simp only [stay q k v _ j hj,if_neg hj,zero_add]
  by_cases hl : l.val = k
  · obtain ⟨e,f⟩ := switch q k v (a,c) l hl
    simp only [e,f,if_pos hl]
    simp_rw [swapAvg,swapEmp]
    simpa only [avg,empirical,testFn,if_neg hbc.not_gt,if_neg hab.not_gt] using h₃ (i,j)
  simp only [stay q k v _ l hl,if_neg hl,sub_zero,le_refl]

def fee (δ : ℝ) (k : ℕ) (i : Fin r) := if i.val < k then δ else 0

def control (R : Triads V) (d δ : ℝ) (k : ℕ) (q : Batch r t V) (s : Finset (Fin n)) :=
  ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, a < b → b < c → ∀ i j l, i ≠ j → i ≠ l → j ≠ l →
    d - (fee δ k i + fee δ k j + fee δ k l) ≤ layer R k q a b c i j l

lemma feeNext (i : Fin r) (k : ℕ) (δ : ℝ) :
    fee δ (k+1) i = fee δ k i + if i.val = k then δ else 0 := by
  unfold fee
  split_ifs <;> first | ring1 | omega

lemma sampleRounds {δ : ℝ} (hd : 0 < δ)
    (ht : 6 * (Fintype.card (Pair r) : ℝ) ≤ (t:ℝ)*δ^2) (k m : ℕ) :
    ∃ N : ℕ, ∀ (n : ℕ) (s : Finset (Fin n)), N ≤ s.card →
      ∀ (V : Pair n → Type) [∀ e, Fintype (V e)] [∀ e, Nonempty (V e)]
      (R : Triads V) (d : ℝ),
      (∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, a < b → b < c →
        d ≤ 𝔼 x, 𝔼 y, 𝔼 z, bit (R a b c x y z)) →
      ∃ u ⊆ s, u.card = m ∧ ∃ q : Batch r t V, control R d δ k q u := by
  classical
  induction k generalizing m with
  | zero =>
    refine ⟨m,?_⟩
    intro n s hs V _ _ R d h
    obtain ⟨u,hu,hm⟩ := exists_subset_card_eq hs
    refine ⟨u,hu,hm,fun _ _ _ => Classical.arbitrary _,?_⟩
    intro a ha b hb c hc hab hbc i j l _ _ _
    simpa only [layer,mix,fee,Nat.not_lt_zero,if_false,avg,add_zero,sub_zero] using
      h a (hu ha) b (hu hb) c (hu hc) hab hbc
  | succ k ih =>
    obtain ⟨A,hA⟩ := selectPairs m
    obtain ⟨N,hN⟩ := ih A
    refine ⟨N,?_⟩
    intro n s hs V _ _ R d h
    obtain ⟨u,hu,hm,q,hq⟩ := hN n s hs V R d h
    obtain ⟨w,hw,hw',v,hv⟩ := hA n u hm.ge (fun p => Fin t → V p)
      (fun a b c => accurate (testFn R k q a b c) δ)
      (fun a _ b _ _ c _ => sampling hd ht _ (testUnit R k q a b c))
    refine ⟨w,hw.trans hu,hw',renew q k v,?_⟩
    intro a ha b hb c hc hab hbc i j l hij hil hjl
    have hac := hab.trans hbc
    have h' := roundStep R k q v hab hbc
      (hv a ha b hb hab c hc hac.ne' hbc.ne')
      (hv b hb c hc hbc a ha hab.ne hac.ne)
      (hv a ha c hc hac b hb hab.ne' hbc.ne) i j l hij hil hjl
    rw [feeNext,feeNext,feeNext]
    linarith only [h',hq a (hw ha) b (hw hb) c (hw hc) hab hbc i j l hij hil hjl]

end
end Tight

/-! A dense reduced system contains a local cycle at every required length.
The palette transfer uses Lamaison's Lemma 2.1 and the walk configurations
of Bucić et al., Theorems 7.3 and 7.4. -/
namespace Tight
open Finset Links
open scoped BigOperators
noncomputable section
variable {r t n : ℕ} [NeZero r] [NeZero t]

lemma distinctMean (f : Fin r → Fin r → Fin r → ℝ) (d : ℝ) (hd : d ≤ 1)
    (h : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → d ≤ f i j l)
    (h0 : ∀ i j l, 0 ≤ f i j l) :
    d - 3/(r:ℝ) ≤ 𝔼 i, 𝔼 j, 𝔼 l, f i j l := by
  have H (i j l : Fin r) : d - ((if j = i then (1:ℝ) else 0) +
      (if l = i then 1 else 0) + (if l = j then 1 else 0)) ≤ f i j l := by
    have hh := h0 i j l
    split_ifs <;> first | linarith | simpa using h i j l (by grind) (by grind) (by grind)
  have HH := expect_le_expect (s := univ) fun i _ =>
    expect_le_expect (s := univ) fun j _ => expect_le_expect (s := univ) fun l _ => H i j l
  refine le_trans ?_ HH
  simp [expect_sub_distrib,expect_add_distrib]
  simp only [div_eq_mul_inv]
  linarith

omit [NeZero r] [NeZero t] in
lemma groupRows (f : (Fin r × Fin t) → (Fin r × Fin t) → (Fin r × Fin t) → ℝ) :
    (𝔼 x, 𝔼 y, 𝔼 z, f x y z) =
      𝔼 i, 𝔼 j, 𝔼 l, 𝔼 a, 𝔼 b, 𝔼 c, f (i,a) (j,b) (l,c) := by
  simp only [← univ_product_univ,expect_product]
  apply expect_congr rfl
  intro i _
  rw [expect_comm]
  apply expect_congr rfl
  intro j _
  rw [expect_comm (f := fun l a => 𝔼 b, 𝔼 c, f (i,a) (j,b) (l,c))]
  exact expect_congr rfl fun _ _ => expect_comm _ _ _

variable {V : Pair n → Type} [∀ e, Fintype (V e)] [∀ e, Nonempty (V e)]
def sampled (R : Triads V) (q : Batch r t V) (a b c : Fin n) :
    Rule (Fin r × Fin t) :=
  fun x y z => R a b c (q (a,b) x.1 x.2) (q (b,c) y.1 y.2) (q (a,c) z.1 z.2)

omit [∀ e, Nonempty (V e)] [NeZero t] in
lemma sampledDense {s : Finset (Fin n)} {R : Triads V} {δ d : ℝ} (hd : d - 3*δ ≤ 1)
    (hd' : 4/27 < d - 3*δ - 3/(r:ℝ)) {q : Batch r t V} (h : control R d δ r q s)
    {a b c} (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (hab : a < b) (hbc : b < c) :
    4/27 < 𝔼 x, 𝔼 y, 𝔼 z, bit (sampled R q a b c x y z) := by
  rw [groupRows (fun x y z => bit (sampled R q a b c x y z))]
  apply hd'.trans_le
  apply distinctMean _ _ hd
  · intro i j l hij hil hjl
    have H := h a ha b hb c hc hab hbc i j l hij hil hjl
    simp only [fee,layer,mix,if_pos i.isLt,if_pos j.isLt,if_pos l.isLt] at H
    rw [show 3*δ = δ+δ+δ by ring]
    exact H
  · exact fun i j l => expect_nonneg fun _ _ => expect_nonneg fun _ _ =>
      expect_nonneg fun _ _ => pos _

lemma inThree {a b c : Fin n} {s : Finset (Fin n)}
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (hab : a < b) (hbc : b < c) :
    inside s ![a,b,c] := by
  exact ⟨StrictMono.vecCons (strictMono_vecEmpty.vecCons hbc) hab,
    fun i => by fin_cases i <;> assumption⟩

theorem forcesLocalProof {l : ℕ} (hl : 5 ≤ l) (hd : ¬ 3 ∣ l) : forcesLocal l := by
  classical
  intro d h
  let d' := min d 1
  have h' : 4/27 < d' := lt_min h (by norm_num)
  let δ := (d' - 4/27)/6
  have hδ : 0 < δ := by unfold δ; linarith
  obtain ⟨r,hr⟩ := exists_nat_gt (3/δ)
  have hr' : 0 < (r:ℝ) := lt_trans (by positivity) hr
  let _ : NeZero r := ⟨(Nat.cast_pos.mp hr').ne'⟩
  have hgap : 4/27 < d' - 3*δ - 3/(r:ℝ) := by
    have hg : 3/(r:ℝ) < δ := (div_lt_iff₀ hr').mpr (by
      rw [mul_comm]; exact (div_lt_iff₀ hδ).mp hr)
    unfold δ at *
    linarith
  obtain ⟨t,ht⟩ := exists_nat_gt (6 * (Fintype.card (Pair r) : ℝ) / δ^2)
  have ht' : 0 < (t:ℝ) := lt_of_le_of_lt (by positivity) ht
  let _ : NeZero t := ⟨(Nat.cast_pos.mp ht').ne'⟩
  let C := Fin r × Fin t
  obtain ⟨m,hm⟩ := orderedRamsey (univ : Finset (C × C × C)) 3 l
  obtain ⟨N,hN⟩ := sampleRounds (r := r) (t := t) hδ
    ((div_lt_iff₀ (sq_pos_of_pos hδ)).mp ht).le r m
  refine ⟨N,?_⟩
  intro n V _ _ R hR
  obtain ⟨s,_,hs,hS⟩ := hR
  have hD (a) (ha : a ∈ s) (b) (hb : b ∈ s) (c) (hc : c ∈ s)
      (hab : a < b) (hbc : b < c) :
      d' ≤ 𝔼 x, 𝔼 y, 𝔼 z, bit (R a b c x y z) := by
    exact (min_le_left _ _).trans (hS {a,b,c}
      (insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc)))
      (by simp [hab.ne,hbc.ne,(hab.trans hbc).ne]) a b c hab hbc rfl)
  obtain ⟨u,_,hu,q,hq⟩ := hN n s hs.ge V R d' hD
  let test (p : C × C × C) (f : Fin 3 → Fin n) :=
    sampled R q (f 0) (f 1) (f 2) p.1 p.2.1 p.2.2
  obtain ⟨w,hw,hw',hh⟩ := hm n u hu.ge test
  let e := w.orderEmbOfFin hw'
  let a : Fin l := ⟨0,by omega⟩
  let b : Fin l := ⟨1,by omega⟩
  let c : Fin l := ⟨2,by omega⟩
  have he (i) : e i ∈ w := orderEmbOfFin_mem _ hw' i
  have hab : e a < e b := e.strictMono (show a < b from Nat.zero_lt_one)
  have hbc : e b < e c := e.strictMono (show b < c from Nat.lt_succ_self 1)
  let P := sampled R q (e a) (e b) (e c)
  have hp : 4/27 < 𝔼 x, 𝔼 y, 𝔼 z, bit (P x y z) :=
    sampledDense (by linarith [show d' ≤ 1 from min_le_right d 1]) hgap hq
      (hw (he a)) (hw (he b)) (hw (he c)) hab hbc
  refine transfer (φ := fun p (x : C) => q p x.1 x.2) hl hw' ?_ (paletteLoop hl hd hp)
  intro i hi j hj k hk hij hjk x y z hxyz
  exact (hh (x,y,z) (mem_univ _) _ _ (inThree (he a) (he b) (he c) hab hbc)
    (inThree hi hj hk hij hjk)).mp hxyz

end
end Tight

/-! Finite energy increment for tests on lower-dimensional faces.
The test alphabet may depend on the current partition size. The same
argument works for coloring vertices of graphs and pairs of triples. -/
namespace Tight.Reg
open Finset
open scoped BigOperators
noncomputable section

variable {X Y : Type} [Fintype X]

def cell (p : X → Y) (y : Y) :=
  open scoped Classical in univ.filter fun x => p x = y

def mean (f : X → ℝ) (p : X → Y) (y : Y) := 𝔼 x ∈ cell p y, f x

lemma meanUnit {f : X → ℝ} (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1)
    (p : X → Y) (y : Y) : mean f p y ∈ Set.Icc (0:ℝ) 1 := by
  rcases (cell p y).eq_empty_or_nonempty with h|h
  · simp [mean,h]
  exact ⟨expect_nonneg fun x _ => (hf x).1,expect_le h fun x _ => (hf x).2⟩

lemma center (f : X → ℝ) (p : X → Y) (y : Y) :
    ∑ x ∈ cell p y, (f x - mean f p y) = 0 := by
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mean,expect_eq_sum_div_card]
  rcases (cell p y).eq_empty_or_nonempty with h|h
  · simp [h]
  have hc : ((cell p y).card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr h).ne'
  rw [mul_div_cancel₀ _ hc,sub_self]

def loss (f g : X → ℝ) := 𝔼 x, (f x - g x)^2
def fit (f : X → ℝ) (p : X → Y) (x : X) := mean f p (p x)

lemma best [Fintype Y] (f : X → ℝ) (p : X → Y) (g : Y → ℝ) :
    loss f (fit f p) ≤ loss f (fun x => g (p x)) := by
  classical
  have orth : (𝔼 x, (f x - fit f p x) * (fit f p x - g (p x))) = 0 := by
    rw [Fintype.expect_eq_sum_div_card,← Finset.sum_fiberwise univ p]
    suffices H : ∀ y, ∑ x ∈ cell p y, (f x - fit f p x) * (fit f p x - g (p x)) = 0 by
      simp only [cell] at H
      rw [sum_eq_zero (fun y _ => H y),zero_div]
    intro y
    calc
      _ = ∑ x ∈ cell p y, (f x - mean f p y)*(mean f p y - g y) := by
        apply sum_congr rfl
        intro x hx
        simp only [fit,(mem_filter.mp hx).2]
      _ = 0 := by rw [← sum_mul,center,zero_mul]
  unfold loss
  rw [← add_zero (𝔼 x, (f x - fit f p x)^2),← mul_zero (2:ℝ),← orth,mul_expect,
    ← expect_add_distrib]
  apply expect_le_expect
  intro x _
  nlinarith [sq_nonneg (fit f p x - g (p x))]

lemma descend [Nonempty X] (f g w : X → ℝ) {δ : ℝ} (hd : 0 < δ)
    (hw : ∀ x, |w x| ≤ 1) (h : δ < 𝔼 x, (f x - g x)*w x) :
    loss f (fun x => g x + δ*w x) < loss f g - δ^2 := by
  have H : loss f (fun x => g x + δ*w x) ≤
      loss f g - 2*δ*(𝔼 x, (f x - g x)*w x) + δ^2 := by
    unfold loss
    rw [mul_expect,← expect_sub_distrib]
    conv_rhs => rhs; rw [← Fintype.expect_const (ι := X) (δ^2)]
    rw [← expect_add_distrib]
    apply expect_le_expect
    intro x _
    have he := abs_le.mp (hw x)
    have hsq : (w x)^2 ≤ 1 := by nlinarith [he.1,he.2]
    linarith [mul_le_mul_of_nonneg_left hsq (sq_nonneg δ)]
  linarith [mul_lt_mul_of_pos_left h hd]

variable {Z I D : Type} {k : ℕ}

def observe (tag : X → D) (face : X → I → Z) (p : Z → Fin k) (x : X) :=
  (tag x, fun i => p (face x i))

def regular (f : X → ℝ) (tag : X → D) (face : X → I → Z)
    (B : ℕ → ℕ) (δ : ℝ) (p : Z → Fin k) :=
  ∀ (q : Z → Fin (B k)) (w : D → (I → Fin k) → (I → Fin (B k)) → ℝ),
    (∀ a b c, |w a b c| ≤ 1) →
    (𝔼 x, (f x - fit f (observe tag face p) x) *
      w (tag x) (fun i => p (face x i)) (fun i => q (face x i))) ≤ δ

def refines {j : ℕ} (p : Z → Fin k) (q : Z → Fin j) := ∃ r : Fin j → Fin k, ∀ x, r (q x) = p x

def cap (B : ℕ → ℕ) (k : ℕ) : ℕ → ℕ
  | 0 => k
  | n+1 => max k (cap B (k * B k) n)

variable [Fintype I] [Fintype D] [Nonempty X]

lemma iteration (f : X → ℝ) (tag : X → D) (face : X → I → Z)
    (B : ℕ → ℕ) {δ : ℝ} (hd : 0 < δ) (fuel : ℕ) (p : Z → Fin k)
    (hp : loss f (fit f (observe tag face p)) < fuel*δ^2) :
    ∃ j ≤ cap B k fuel, ∃ q : Z → Fin j, refines p q ∧ regular f tag face B δ q := by
  classical
  induction fuel generalizing k with
  | zero =>
    have hn : 0 ≤ loss f (fit f (observe tag face p)) := expect_nonneg fun _ _ => sq_nonneg _
    simp only [Nat.cast_zero,zero_mul] at hp
    exact (hp.not_ge hn).elim
  | succ n ih =>
    rw [cap]
    by_cases H : regular f tag face B δ p
    · exact ⟨k,le_max_left _ _,p,⟨id,fun _ => rfl⟩,H⟩
    unfold regular at H
    push Not at H
    obtain ⟨q,w,hw,h⟩ := H
    let e := finProdFinEquiv (m := k) (n := B k)
    let u (z) := e (p z,q z)
    let old := mean f (observe tag face p)
    let upd (a : D × (I → Fin (k*B k))) :=
      let b := fun i => (e.symm (a.2 i)).1
      let c := fun i => (e.symm (a.2 i)).2
      old (a.1,b) + δ * w a.1 b c
    have hu : loss f (fit f (observe tag face u)) < n*δ^2 := by
      refine (best f (observe tag face u) upd).trans_lt ?_
      have he := descend f (fit f (observe tag face p))
        (fun x => w (tag x) (fun i => p (face x i)) (fun i => q (face x i)))
        hd (fun x => hw _ _ _) h
      have he' : loss f (fit f (observe tag face p)) - δ^2 ≤ n*δ^2 := by
        rw [Nat.cast_succ] at hp
        linarith
      simpa only [upd,old,fit,observe,u,Equiv.symm_apply_apply] using he.trans_le he'
    obtain ⟨j,hj,v,⟨r,hr⟩,hv⟩ := ih u hu
    refine ⟨j,le_max_of_le_right hj,v,⟨fun a => (e.symm (r a)).1,fun x => ?_⟩,hv⟩
    simp [hr,u]

theorem energy (B : ℕ → ℕ) (k : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∃ K : ℕ, ∀ (X Z I D : Type) [Fintype X] [Nonempty X] [Fintype I] [Fintype D]
      (f : X → ℝ) (tag : X → D) (face : X → I → Z) (p : Z → Fin k),
      (∀ x, f x ∈ Set.Icc (0:ℝ) 1) →
      ∃ j ≤ K, ∃ q : Z → Fin j, refines p q ∧ regular f tag face B δ q := by
  obtain ⟨m,hm⟩ := exists_nat_gt (1/δ^2)
  refine ⟨cap B k m,?_⟩
  intro X Z I D _ _ _ _ f tag face p hf
  apply iteration f tag face B hd m p
  refine lt_of_le_of_lt (b := (1:ℝ)) ?_ ((div_lt_iff₀ (sq_pos_of_pos hd)).mp hm)
  apply expect_le univ_nonempty
  intro x _
  have h := meanUnit hf (observe tag face p) (observe tag face p x)
  unfold fit
  nlinarith [h.1,h.2,(hf x).1,(hf x).2]

end
end Tight.Reg

/-! Simultaneous cut tests on the cells of a vertex and pair partition.
For the ternary relation the tests are subtriads. For the pair coloring
they are rectangles, independently chosen for every color and block. -/
namespace Tight.Reg
open Finset
open scoped BigOperators
noncomputable section

abbrev Box (I D E : Type) (k : ℕ) := D × (I → Fin k) × (I → E)
abbrev Code (I D E : Type) (k : ℕ) := E × (Box I D E k → I → Bool)

def size (I D E : Type) [Fintype I] [Fintype D] [Fintype E] (k : ℕ) :=
  open scoped Classical in Fintype.card (Code I D E k)

variable {X Z I D E : Type} [Fintype X] [Fintype I] [Fintype D] [Fintype E]
  {k : ℕ} {δ : ℝ}

def boxOf (tag : X → D) (face : X → I → Z) (p : Z → Fin k) (v : Z → E)
    (x : X) : Box I D E k :=
  (tag x,fun i => p (face x i),fun i => v (face x i))

def cuts (f : X → ℝ) (tag : X → D) (face : X → I → Z) (p : Z → Fin k)
    (v : Z → E) (δ : ℝ) :=
  ∀ (test : Box I D E k → I → Z → Bool) (w : Box I D E k → ℝ),
    (∀ b, |w b| ≤ 1) →
    (𝔼 x, (f x - fit f (observe tag face p) x) *
      (let b := boxOf tag face p v x
       if ∀ i, test b i (face x i) then w b else 0)) ≤ δ

lemma adaptive {f : X → ℝ} {tag : X → D} {face : X → I → Z} {p : Z → Fin k}
    {B : ℕ → ℕ} (h : regular f tag face B δ p) (v : Z → E)
    (hb : B k = size I D E k) :
    cuts f tag face p v δ := by
  classical
  intro test w hw
  let e : Code I D E k ≃ Fin (B k) :=
    (Fintype.equivFin _).trans (finCongr hb.symm)
  let q (z : Z) := e (v z,fun b i => test b i z)
  let g (a : D) (b : I → Fin k) (c : I → Fin (B k)) :=
    let u : Box I D E k := (a,b,fun i => (e.symm (c i)).1)
    if ∀ i, (e.symm (c i)).2 u i then w u else 0
  have hg (a b c) : |g a b c| ≤ 1 := by
    unfold g
    dsimp only
    split
    · exact hw _
    · norm_num
  simpa only [g,q,boxOf,Equiv.symm_apply_apply] using! h q g hg

def rectangle (x : X × X × Fin k) : Fin 2 → X := ![x.1,x.2.1]
def triad (x : X × X × X) : Fin 3 → X × X :=
  ![(x.1,x.2.1),(x.2.1,x.2.2),(x.1,x.2.2)]

def paint (p : X × X → Fin k) (x : X × X × Fin k) : ℝ :=
  if p (x.1,x.2.1) = x.2.2 then 1 else 0

def pairCuts {j : ℕ} (p : X × X → Fin k) (v : X → Fin j) (η : ℝ) :=
  cuts (paint p) (fun x => x.2.2) rectangle v (fun _ => ()) η

def tripleCuts {j : ℕ} (f : X × X × X → ℝ) (p : X × X → Fin k) (v : X → Fin j) (δ : ℝ) :=
  cuts f (fun _ => ()) triad p (fun x => (v x.1,v x.2)) δ


theorem vertexLevel (b : ℕ) (η : ℕ → ℝ) (hη : ∀ k, 0 < η k) :
    ∃ J : ℕ → ℕ, ∀ (X : Type) [Fintype X] [Nonempty X]
      (k : ℕ) (p : X × X → Fin k) (v₀ : X → Fin b),
      ∃ v : X → Fin (J k), refines v₀ v ∧ pairCuts p v (η k) := by
  classical
  choose J hJ using fun k => energy (size (Fin 2) (Fin k) Unit) b (hη k)
  refine ⟨J,?_⟩
  intro X _ _ k p v₀
  let x := Classical.arbitrary X
  let _ : Nonempty (Fin k) := ⟨p (x,x)⟩
  have hu (a) : paint p a ∈ Set.Icc (0:ℝ) 1 := by
    unfold paint
    split <;> norm_num
  obtain ⟨j,hj,u,⟨r,hr⟩,hu'⟩ := hJ k _ _ _ _ (paint p) (fun x => x.2.2) rectangle v₀ hu
  let e := Fin.castLEEmb hj
  let v := fun a => e (u a)
  let _ : Nonempty (Fin j) := ⟨u x⟩
  let d := Function.invFun e
  have he (a) : d (e a) = a := Function.leftInverse_invFun e.injective a
  refine ⟨v,⟨fun a => r (d a),fun a => by simp [v,he,hr]⟩,?_⟩
  have eq : fit (paint p) (observe (fun x => x.2.2) rectangle v) =
      fit (paint p) (observe (fun x => x.2.2) rectangle u) := by
    funext a
    unfold fit mean cell
    simp only [observe,v,Prod.mk.injEq,funext_iff,e.injective.eq_iff]
  intro test w hw
  let m (a : Box (Fin 2) (Fin k) Unit j) : Box (Fin 2) (Fin k) Unit (J k) :=
    (a.1,fun i => e (a.2.1 i),a.2.2)
  rw [eq]
  exact adaptive hu' (fun _ => ()) rfl (fun a => test (m a)) (fun a => w (m a))
    (fun _ => hw _)

theorem twoLevels (b : ℕ) {δ : ℝ} (hd : 0 < δ) (η : ℕ → ℝ) (hη : ∀ k, 0 < η k) :
    ∃ K : ℕ, ∃ J : ℕ → ℕ, ∀ (X : Type) [Fintype X] [Nonempty X]
      (f : X × X × X → ℝ) (v₀ : X → Fin b),
      (∀ x, f x ∈ Set.Icc (0:ℝ) 1) →
      ∃ k ≤ K, ∃ (p : X × X → Fin k) (v : X → Fin (J k)),
        refines v₀ v ∧ pairCuts p v (η k) ∧ tripleCuts f p v δ := by
  classical
  obtain ⟨J,hJ⟩ := vertexLevel b η hη
  let B (k) := size (Fin 3) Unit (Fin (J k) × Fin (J k)) k
  obtain ⟨K,hK⟩ := energy B 1 hd
  refine ⟨K,J,?_⟩
  intro X _ _ f v₀ hf
  obtain ⟨k,hk,p,_,hp⟩ := hK _ _ _ _ f (fun _ => ()) triad (fun _ => 0) hf
  obtain ⟨v,hv,hv'⟩ := hJ X k p v₀
  exact ⟨k,hk,p,v,hv,hv',adaptive hp _ rfl⟩

end
end Tight.Reg

/-! Converting the simultaneous tests into an error bound summed over cells. -/
namespace Tight.Reg
open Finset
open scoped BigOperators
noncomputable section

variable {X Z I D E : Type} [Fintype X] [Fintype I] [Fintype D] [Fintype E]
  {k : ℕ} {δ : ℝ}
variable {f : X → ℝ} {tag : X → D} {face : X → I → Z} {p : Z → Fin k} {v : Z → E}

def discrepancy (f : X → ℝ) (tag : X → D) (face : X → I → Z)
    (p : Z → Fin k) (v : Z → E) (b : Box I D E k) (t : I → Z → Bool) :=
  open scoped Classical in
  𝔼 x, if boxOf tag face p v x = b ∧ ∀ i, t i (face x i) then
    f x - fit f (observe tag face p) x else 0

lemma budget [Fintype Z] (h : cuts f tag face p v δ) :
    open scoped Classical in
    ∃ err : Box I D E k → ℝ, (∑ b, err b) ≤ δ ∧
      ∀ b, 0 ≤ err b ∧ ∀ t, |discrepancy f tag face p v b t| ≤ err b := by
  classical
  let Δ := discrepancy f tag face p v
  have pick (b) := exists_max_image univ (fun t => |Δ b t|) univ_nonempty
  choose t _ ht using pick
  refine ⟨fun b => |Δ b (t b)|,?_,fun b => ⟨abs_nonneg _,fun u => ht b u (mem_univ _)⟩⟩
  let w (b) : ℝ := if 0 ≤ Δ b (t b) then 1 else -1
  have hw (b) : |w b| ≤ 1 := by unfold w; split <;> norm_num
  have eq (b) : |Δ b (t b)| = Δ b (t b) * w b := by
    unfold w
    split_ifs with e
    · rw [abs_of_nonneg e,mul_one]
    · rw [abs_of_neg (lt_of_not_ge e),mul_neg_one]
  rw [sum_congr rfl (fun b _ => eq b)]
  unfold Δ discrepancy
  simp_rw [expect_mul]
  rw [← expect_sum_comm]
  refine le_trans ?_ (h t w hw)
  apply expect_le_expect
  intro x _
  rw [sum_eq_single (boxOf tag face p v x)]
  · simp only [true_and,eq_self]
    split <;> simp_all only [mul_zero,zero_mul,le_refl]
  · intro b _ he
    simp [Ne.symm he]
  · simp

def volume (tag : X → D) (face : X → I → Z) (p : Z → Fin k) (v : Z → E)
    (b : Box I D E k) :=
  open scoped Classical in 𝔼 x, if boxOf tag face p v x = b then (1:ℝ) else 0

lemma discard [Fintype Z] (h : cuts f tag face p v δ) (ρ : ℝ) :
    open scoped Classical in
    ∃ bad : Finset (Box I D E k),
      ρ * ∑ b ∈ bad, volume tag face p v b ≤ δ ∧
      ∀ b ∉ bad, ∀ t, |discrepancy f tag face p v b t| ≤ ρ * volume tag face p v b := by
  classical
  obtain ⟨err,he,herr⟩ := budget h
  let bad := univ.filter fun b => ρ * volume tag face p v b < err b
  refine ⟨bad,?_,fun b hb t => (herr b).2 t |>.trans (le_of_not_gt fun h' =>
    hb (mem_filter.mpr ⟨mem_univ _,h'⟩))⟩
  rw [mul_sum]
  exact (sum_le_sum fun b hb => (mem_filter.mp hb).2.le).trans
    ((sum_le_sum_of_subset_of_nonneg (subset_univ bad) fun b _ _ => (herr b).1).trans he)

end
end Tight.Reg

/-! A coarse pair model, a regular vertex partition for its colors and
a fine approximation with arbitrarily small absolute subtriad error. -/
namespace Tight.Reg
open Finset
open scoped BigOperators
noncomputable section
variable {X Y : Type} [Fintype X]

lemma orthogonal [Fintype Y] (f : X → ℝ) (p : X → Y) (g : Y → ℝ) :
    (𝔼 x, (f x - fit f p x) * g (p x)) = 0 := by
  classical
  rw [Fintype.expect_eq_sum_div_card,← Finset.sum_fiberwise univ p]
  suffices H : ∀ y, ∑ x ∈ cell p y, (f x - fit f p x) * g (p x) = 0 by
    simp only [cell] at H
    rw [sum_eq_zero (fun y _ => H y),zero_div]
  intro y
  calc
    _ = ∑ x ∈ cell p y, (f x - mean f p y)*g y := by
      apply sum_congr rfl
      intro x hx
      simp only [fit,(mem_filter.mp hx).2]
    _ = 0 := by rw [← sum_mul,center,zero_mul]

def polarity (u : ℝ) : ℝ := if 0 ≤ u then 1 else -1
lemma pol (u : ℝ) : |polarity u| ≤ 1 := by unfold polarity; split <;> norm_num
lemma polMul (u : ℝ) : |u| = u * polarity u := by
  unfold polarity
  split
  · rename_i h
    rw [abs_of_nonneg h,mul_one]
  · rename_i h
    rw [abs_of_neg (lt_of_not_ge h),mul_neg_one]

variable {Z I D : Type} [Fintype I] [Fintype D] {k j : ℕ}

lemma closeFit [Nonempty Z] {f : X → ℝ} {tag : X → D} {face : X → I → Z}
    {p : Z → Fin k} {B : ℕ → ℕ} {δ : ℝ} (h : regular f tag face B δ p)
    {q : Z → Fin j} (hj : j ≤ B k) (hq : refines p q) :
    (𝔼 x, |fit f (observe tag face q) x - fit f (observe tag face p) x|) ≤ δ := by
  classical
  obtain ⟨r,hr⟩ := hq
  let _ : Nonempty (Fin j) := ⟨q (Classical.arbitrary Z)⟩
  let e := Fin.castLEEmb hj
  let d := Function.invFun e
  have he (a) : d (e a) = a := Function.leftInverse_invFun e.injective a
  let g (a : D × (I → Fin j)) := polarity (mean f (observe tag face q) a -
    mean f (observe tag face p) (a.1,fun i => r (a.2 i)))
  let w (a : D) (_ : I → Fin k) (c : I → Fin (B k)) := g (a,fun i => d (c i))
  have H := h (fun z => e (q z)) w (fun _ _ _ => pol _)
  have H' : (𝔼 x, (f x - fit f (observe tag face p) x) * g (observe tag face q x)) ≤ δ := by
    simpa only [w,he,observe] using H
  have hh := sub_le_sub H' (orthogonal f (observe tag face q) g).ge
  rw [sub_zero,← expect_sub_distrib] at hh
  refine le_trans ?_ hh
  apply expect_le_expect
  intro x _
  rw [polMul,← sub_mul,sub_sub_sub_cancel_left]
  simp only [g,fit,observe,hr,le_refl]

def model {k : ℕ} (f : X × X × X → ℝ) (p : X × X → Fin k) :=
  fit f (observe (fun _ => ()) triad p)

def tiny (f g : X × X × X → ℝ) (ξ : ℝ) :=
  ∀ t : Fin 3 → X × X → Bool,
    |𝔼 x, if ∀ i, t i (triad x i) then f x - g x else 0| ≤ ξ

lemma fineTests {f : X × X × X → ℝ} {q : X × X → Fin j} {ξ : ℝ}
    (h : regular f (fun _ => ()) triad
      (fun _ => Fintype.card (Fin 3 → Bool)) ξ q) :
    tiny f (model f q) ξ := by
  intro t
  let e := Fintype.equivFin (Fin 3 → Bool)
  let a := 𝔼 x, if ∀ i, t i (triad x i) then f x - model f q x else 0
  let w (_ : Unit) (_ : Fin 3 → Fin j) (c : Fin 3 → Fin (Fintype.card (Fin 3 → Bool))) :=
    if ∀ i, e.symm (c i) i then polarity a else 0
  have hw (u v c) : |w u v c| ≤ 1 := by
    unfold w
    split
    · exact pol _
    · norm_num
  change |a| ≤ ξ
  rw [polMul]
  refine le_trans ?_ (h (fun z => e (fun i => t i z)) w hw)
  change (𝔼 x, if ∀ i, t i (triad x i) then f x - model f q x else 0) * polarity a ≤ _
  rw [expect_mul]
  apply expect_le_expect
  intro x _
  simp only [w,Equiv.symm_apply_apply,model,ite_mul,mul_ite,zero_mul,mul_zero,le_refl]

theorem strongPartition (b : ℕ) {δ : ℝ} (hd : 0 < δ)
    (η : ℕ → ℝ) (hη : ∀ k, 0 < η k) (ξ : ℕ → ℕ → ℝ) (hξ : ∀ k j, 0 < ξ k j) :
    ∃ K : ℕ, ∃ J : ℕ → ℕ, ∀ (X : Type) [Fintype X] [Nonempty X]
      (f : X × X × X → ℝ) (v₀ : X → Fin b),
      (∀ x, f x ∈ Set.Icc (0:ℝ) 1) →
      ∃ k ≤ K, ∃ (p : X × X → Fin k) (v : X → Fin (J k)) (g : X × X × X → ℝ),
        refines v₀ v ∧ pairCuts p v (η k) ∧ (∀ x, g x ∈ Set.Icc (0:ℝ) 1) ∧
        (𝔼 x, |g x - model f p x|) ≤ δ ∧ tiny f g (ξ k (J k)) := by
  classical
  obtain ⟨J,hJ⟩ := vertexLevel b η hη
  choose B hB using fun k => energy (fun _ => Fintype.card (Fin 3 → Bool)) k (hξ k (J k))
  obtain ⟨K,hK⟩ := energy B 1 hd
  refine ⟨K,J,?_⟩
  intro X _ _ f v₀ hf
  obtain ⟨k,hk,p,_,hp⟩ := hK _ _ _ _ f (fun _ => ()) triad (fun _ => 0) hf
  obtain ⟨v,hv,hv'⟩ := hJ X k p v₀
  obtain ⟨j,hj,q,hq,hq'⟩ := hB k _ _ _ _ f (fun _ => ()) triad p hf
  exact ⟨k,hk,p,v,model f q,hv,hv',fun _ => meanUnit hf _ _,
    closeFit hp hj hq,fineTests hq'⟩

end
end Tight.Reg

/-! Summing the fine discrepancy bound over the choices outside a triple. -/
namespace Tight.Reg
open Finset
open scoped BigOperators
noncomputable section

variable {X A Y : Type} [Fintype X] [Nonempty X] {f g : X × X × X → ℝ} {ξ : ℝ}

def determined (s : Finset (X × X × X)) :=
  ∀ x, (∀ i, ∃ y ∈ s, triad y i = triad x i) → x ∈ s

lemma tinySum (h : tiny f g ξ) (s : Finset (X × X × X)) (hs : determined s) :
    |∑ x ∈ s, (f x - g x)| ≤ ξ * (Fintype.card X : ℝ)^3 := by
  classical
  let t (i) (u) := decide (∃ y ∈ s, triad y i = u)
  have ht (x) : (∀ i, t i (triad x i) = true) ↔ x ∈ s := by
    simp only [t,decide_eq_true_eq]
    exact ⟨hs x,fun hx i => ⟨x,hx,rfl⟩⟩
  have H := h t
  rw [Fintype.expect_eq_sum_div_card] at H
  simp only [ht,← sum_filter,filter_mem_eq_inter,univ_inter,Fintype.card_prod,
    Nat.cast_mul,abs_div,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card X))] at H
  have hp : 0 < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [show (Fintype.card X : ℝ)^3 = Fintype.card X * ((Fintype.card X : ℝ)*Fintype.card X)
    by ring]
  exact (div_le_iff₀ (by positivity)).mp H

lemma tinyFibers [Fintype Y] [DecidableEq Y] [DecidableEq X]
    (h : tiny f g ξ) (s : Finset A) (outer : A → Y) (inner : A → X × X × X)
    (hinj : ∀ a ∈ s, ∀ b ∈ s, outer a = outer b → inner a = inner b → a = b)
    (hs : ∀ y, determined ((s.filter fun a => outer a = y).image inner)) :
    |∑ a ∈ s, (f (inner a) - g (inner a))| ≤
      Fintype.card Y * (ξ * (Fintype.card X : ℝ)^3) := by
  rw [← Finset.sum_fiberwise s outer]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _y : Y, ξ * (Fintype.card X : ℝ)^3 := by
      apply sum_le_sum
      intro y _
      have hi : Set.InjOn inner ↑(s.filter fun a => outer a = y) := by
        intro a ha b hb he
        exact hinj a (mem_filter.mp ha).1 b (mem_filter.mp hb).1
          ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) he
      have H := tinySum h _ (hs y)
      rw [sum_image hi] at H
      exact H
    _ = _ := by simp

variable {l n : ℕ}

abbrev Exterior (n : ℕ) (i : Fin l) := {j // j ∉ positions i} → Fin n

def outer (i : Fin l) (x : Fin l ↪ Fin n) : Exterior n i := fun j => x j.val
def inner (a b c : Fin l) (x : Fin l ↪ Fin n) := (x a,x b,x c)

def slice (a b c i : Fin l) (T : Copies l n) (y : Exterior n i) :=
  (T.filter fun x => outer i x = y).image (inner a b c)

lemma agree {i a b c : Fin l} (he : positions i = {a,b,c}) {x y : Fin l ↪ Fin n}
    (h : outer i x = outer i y) (j : Fin l) (ha : j ≠ a) (hb : j ≠ b) (hc : j ≠ c) :
    x j = y j := congrFun h ⟨j,by simp [he,ha,hb,hc]⟩

lemma sliceTest {i a b c : Fin l} (he : positions i = {a,b,c}) {T S : Copies l n}
    (h : pairTest T S i) (y : Exterior n i)
    (ht : determined (slice a b c i T y)) : determined (slice a b c i S y) := by
  intro u hu
  have sub : slice a b c i S y ⊆ slice a b c i T y :=
    image_mono _ (filter_subset_filter _ h.1)
  have hm : u ∈ slice a b c i T y := ht u (fun r => by
    obtain ⟨v,hv,e⟩ := hu r
    exact ⟨v,sub hv,e⟩)
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
  obtain ⟨hxt,hxy⟩ := mem_filter.mp hx
  refine mem_image.mpr ⟨x,mem_filter.mpr ⟨?_,hxy⟩,rfl⟩
  by_contra hn
  obtain ⟨k,hk,hk'⟩ := h.2 x hxt hn
  have pick (r) : ∃ z ∈ S, outer i x = outer i z ∧
      triad (inner a b c z) r = triad (inner a b c x) r := by
    obtain ⟨v,hv,e⟩ := hu r
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
    exact ⟨z,(mem_filter.mp hz).1,hxy.trans (mem_filter.mp hz).2.symm,e⟩
  rw [he] at hk
  simp only [mem_insert,mem_singleton] at hk
  rcases hk with rfl|rfl|rfl
  · obtain ⟨z,hz,ho,e⟩ := pick 1
    change (z b,z c) = (x b,x c) at e
    apply hk' z hz
    intro j hj
    by_cases h₁ : j = b
    · exact h₁.symm ▸ (congrArg Prod.fst e).symm
    by_cases h₂ : j = c
    · exact h₂.symm ▸ (congrArg Prod.snd e).symm
    exact agree he ho j hj h₁ h₂
  · obtain ⟨z,hz,ho,e⟩ := pick 2
    change (z a,z c) = (x a,x c) at e
    apply hk' z hz
    intro j hj
    by_cases h₁ : j = a
    · exact h₁.symm ▸ (congrArg Prod.fst e).symm
    by_cases h₂ : j = c
    · exact h₂.symm ▸ (congrArg Prod.snd e).symm
    exact agree he ho j h₁ hj h₂
  · obtain ⟨z,hz,ho,e⟩ := pick 0
    change (z a,z b) = (x a,x b) at e
    apply hk' z hz
    intro j hj
    by_cases h₁ : j = a
    · exact h₁.symm ▸ (congrArg Prod.fst e).symm
    by_cases h₂ : j = b
    · exact h₂.symm ▸ (congrArg Prod.snd e).symm
    exact agree he ho j h₁ h₂ hj

lemma testError [NeZero n] {i a b c : Fin l} (he : positions i = {a,b,c})
    {T S : Copies l n} (h : pairTest T S i)
    (ht : ∀ y, determined (slice a b c i T y))
    {F G : Fin n × Fin n × Fin n → ℝ} (hf : tiny F G ξ) :
    |∑ x ∈ S, (F (inner a b c x) - G (inner a b c x))| ≤
      Fintype.card (Exterior n i) * (ξ * (Fintype.card (Fin n) : ℝ)^3) := by
  refine tinyFibers hf S (outer i) (inner a b c) ?_ (fun y => sliceTest he h y (ht y))
  intro x _ y _ ho hi
  simp only [inner,Prod.mk.injEq] at hi
  ext j : 1
  by_cases h₁ : j = a
  · rw [h₁,hi.1]
  by_cases h₂ : j = b
  · rw [h₂,hi.2.1]
  by_cases h₃ : j = c
  · rw [h₃,hi.2.2]
  exact agree he ho j h₁ h₂ h₃

end
end Tight.Reg

/-! Error tolerances for lifting and the remaining extraction interface. -/
namespace Tight
open Finset OMA.S_arxiv_2112_01385
noncomputable section
variable {l n : ℕ}

lemma liftErrors (E : Edges n) (T : Copies l n) (i : Fin l) (ρ : ℝ)
    (g : (Fin l ↪ Fin n) → ℝ)
    (d : ℝ) (hd : 3*ρ ≤ d)
    (hc : ∑ x ∈ T, |g x - d| ≤ ρ * (ρ^l * T.card))
    (hf : ∀ S, pairTest T S i →
      (∑ x ∈ S, g x) - ((S.filter fun x => window x i ∈ E).card : ℝ) ≤ ρ * (ρ^l * T.card))
    (hr : 0 < ρ) : relativeDense T E ρ i := by
  intro S hS h
  have H : ∑ x ∈ S, (d - g x) ≤ ρ * (ρ^l * T.card) := by
    refine le_trans ?_ hc
    refine (sum_le_sum fun x _ => ?_).trans
      (sum_le_sum_of_subset_of_nonneg hS.1 fun x _ _ => abs_nonneg (g x - d))
    rw [abs_sub_comm]
    exact le_abs_self _
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at H
  linarith only [H,hf S hS,mul_le_mul_of_nonneg_left h hr.le,
    mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α := ℝ) S.card)]


open Reg

def host (E : Edges n) (x : Fin n × Fin n × Fin n) : ℝ :=
  if {x.1,x.2.1,x.2.2} ∈ E then 1 else 0

lemma relativeOfModel [NeZero n] {E : Edges n} {G : Fin n × Fin n × Fin n → ℝ}
    {i a b c : Fin l} (he : positions i = {a,b,c}) {T : Copies l n}
    (ht : ∀ y, determined (slice a b c i T y)) {ξ ρ d : ℝ}
    (hr : 0 < ρ) (hd : 3*ρ ≤ d) (hf : tiny (host E) G ξ)
    (hc : ∑ x ∈ T, |G (Reg.inner a b c x) - d| ≤ ρ * (ρ^l * T.card))
    (hs : Fintype.card (Exterior n i) * (ξ * (Fintype.card (Fin n) : ℝ)^3) ≤
      ρ * (ρ^l * T.card)) : relativeDense T E ρ i := by
  refine liftErrors E T i ρ (fun x => G (Reg.inner a b c x)) d hd hc ?_ hr
  intro S hS
  have H := (testError he hS ht hf).trans hs
  have hw (x : Fin l ↪ Fin n) : window x i = {x a,x b,x c} := by
    have e : window x i = (positions i).image x := by simp [window,positions]
    rw [e,he]
    simp
  have hh : (∑ x ∈ S, host E (Reg.inner a b c x)) =
      ((S.filter fun x => window x i ∈ E).card : ℝ) := by
    rw [← sum_boole]
    apply sum_congr rfl
    intro x _
    rw [hw]
    rfl
  rw [sum_sub_distrib,hh] at H
  linarith only [(neg_le_abs _).trans H]

theorem viaExtraction (l : ℕ) (hl : 5 ≤ l) (he : ¬ 3 ∣ l → extraction l) :
    IsLUB {p : ℝ | AttainableDensity l p} (if 3 ∣ l then 0 else (4/27 : ℝ)) :=
  conditionalResult l hl fun hd => ⟨forcesLocalProof hl hd, he hd⟩

end
end Tight

namespace Tight.Reg
open Finset Function Links
open scoped BigOperators
noncomputable section

abbrev unitVal (x : ℝ) := x ∈ Set.Icc (0:ℝ) 1

lemma unitBit (P : Prop) : unitVal (bit P) := by
  unfold bit
  split <;> simp [unitVal]

lemma unitMul {x y : ℝ} (h : unitVal x) (g : unitVal y) : unitVal (x*y) :=
  ⟨mul_nonneg h.1 g.1,mul_le_one₀ h.2 g.1 g.2⟩

variable {X Y : Type} [Fintype X] [Fintype Y]

lemma absAvg [Nonempty X] {f : X → ℝ} {d : ℝ} (h : ∀ x, |f x| ≤ d) :
    |𝔼 x, f x| ≤ d :=
  abs_le.mpr ⟨le_expect univ_nonempty fun x _ => (abs_le.mp (h x)).1,
    expect_le univ_nonempty fun x _ => (abs_le.mp (h x)).2⟩

lemma avgProd (f : X × Y → ℝ) :
    (𝔼 x, f x) = 𝔼 x, 𝔼 y, f (x,y) := by
  rw [← univ_product_univ,expect_product]

lemma linearTest (f w : X → ℝ) (hw : ∀ x, unitVal (w x)) {d : ℝ}
    (h : ∀ u : X → Prop, |𝔼 x, f x * bit (u x)| ≤ d) :
    |𝔼 x, f x * w x| ≤ d := by
  apply abs_le.mpr
  constructor
  · refine le_trans (abs_le.mp (h fun x => f x < 0)).1 (expect_le_expect ?_)
    intro x _
    by_cases e : f x < 0
    · rw [Links.on e,mul_one]
      nlinarith [(hw x).2]
    rw [off e,mul_zero]
    exact mul_nonneg (not_lt.mp e) (hw x).1
  · refine le_trans (expect_le_expect ?_) (abs_le.mp (h fun x => 0 < f x)).2
    intro x _
    by_cases e : 0 < f x
    · rw [Links.on e,mul_one]
      nlinarith [(hw x).2]
    rw [off e,mul_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (not_lt.mp e) (hw x).1

def rect (f : X → Y → ℝ) (d : ℝ) :=
  ∀ (u : X → Prop) (v : Y → Prop), |𝔼 x, 𝔼 y, f x y * bit (u x) * bit (v y)| ≤ d

lemma rectWeights {f : X → Y → ℝ} {d : ℝ} (h : rect f d)
    (u : X → ℝ) (v : Y → ℝ) (hu : ∀ x, unitVal (u x)) (hv : ∀ y, unitVal (v y)) :
    |𝔼 x, 𝔼 y, f x y * (u x * v y)| ≤ d := by
  simp_rw [← mul_assoc]
  rw [expect_comm]
  simp_rw [← expect_mul]
  apply linearTest _ _ hv
  intro b
  simp_rw [expect_mul,mul_right_comm (f _ _) (u _)]
  rw [expect_comm]
  simp_rw [← expect_mul]
  apply linearTest _ _ hu
  intro a
  simp_rw [expect_mul,mul_right_comm (f _ _) (bit (b _))]
  exact h a b

variable {l : ℕ} {V : Fin l → Type} [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
abbrev Draw {l : ℕ} (V : Fin l → Type) := ∀ i, V i

def separate (i j : Fin l) (F : Draw V → ℝ) :=
  ∀ q : Draw V, ∃ (u : V i → ℝ) (v : V j → ℝ),
    (∀ x, unitVal (u x)) ∧ (∀ y, unitVal (v y)) ∧
    ∀ x y, F (update (update q i x) j y) = u x * v y

omit [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] in
lemma sepMul {i j : Fin l} {F G : Draw V → ℝ} (hf : separate i j F)
    (hg : separate i j G) : separate i j (fun q => F q * G q) := by
  intro q
  obtain ⟨u,v,hu,hv,h⟩ := hf q
  obtain ⟨s,t,hs,ht,g⟩ := hg q
  exact ⟨fun x => u x*s x,fun y => v y*t y,fun x => unitMul (hu x) (hs x),
    fun y => unitMul (hv y) (ht y),fun x y => by dsimp only; rw [h,g]; ring⟩

def ignores (i : Fin l) (F : Draw V → ℝ) := ∀ q x, F (update q i x) = F q

omit [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] in
lemma sepOf {i j : Fin l} {F : Draw V → ℝ} (hne : i ≠ j)
    (hf : ∀ q, unitVal (F q)) (h : ignores i F ∨ ignores j F) : separate i j F := by
  intro q
  rcases h with h|h
  · refine ⟨fun _ => 1,fun y => F (update q j y),fun _ => by simp [unitVal],
      fun _ => hf _,fun x y => ?_⟩
    rw [update_comm hne,h,one_mul]
  · exact ⟨fun x => F (update q i x),fun _ => 1,fun _ => hf _,
      fun _ => by simp [unitVal],fun x y => by rw [h,mul_one]⟩

lemma sepBound {i j : Fin l} (hne : i ≠ j) {F : Draw V → ℝ} (hF : separate i j F)
    {f : V i → V j → ℝ} {d : ℝ} (h : rect f d) :
    |𝔼 q : Draw V, f (q i) (q j) * F q| ≤ d := by
  rw [resample j]
  conv => lhs; arg 1; arg 2; ext y; rw [resample i]
  simp only [update_self,update_of_ne hne]
  rw [expect_comm]
  simp_rw [expect_comm (univ : Finset (V j)) (univ : Finset (Draw V))]
  rw [expect_comm]
  apply absAvg
  intro q
  obtain ⟨u,v,hu,hv,H⟩ := hF q
  simp_rw [H]
  exact rectWeights h u v hu hv

abbrev Kern {l : ℕ} (V : Fin l → Type) := ∀ e : Pair l, V e.1 → V e.2 → ℝ

def mask (f : Kern V) (s : Finset (Pair l)) (q : Draw V) :=
  ∏ e ∈ s, f e (q e.1) (q e.2)

omit [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] in
lemma maskSep {f : Kern V} {s : Finset (Pair l)} {i j : Fin l} (hij : i ≠ j)
    (h : ∀ e ∈ s, e ≠ (i,j) ∧ e ≠ (j,i) ∧ ∀ x y, unitVal (f e x y)) :
    separate i j (mask f s) := by
  induction s using Finset.induction_on with
  | empty =>
    exact sepOf hij (by simp [mask,unitVal]) (Or.inl (by simp [ignores,mask]))
  | @insert e s he ih =>
    obtain ⟨ha,hb,hf⟩ := h e (mem_insert_self _ _)
    have eq : mask f (insert e s) =
        fun q => f e (q e.1) (q e.2) * mask f s q := by
      funext q
      exact prod_insert he
    rw [eq]
    apply sepMul _ (ih fun a hx => h a (mem_insert_of_mem hx))
    apply sepOf hij (fun _ => hf _ _)
    have H : (e.1 ≠ i ∧ e.2 ≠ i) ∨ (e.1 ≠ j ∧ e.2 ≠ j) := by
      obtain ⟨a,b⟩ := e
      simp only [ne_eq,Prod.mk.injEq] at ha hb
      grind
    rcases H with ⟨u,v⟩|⟨u,v⟩
    · left; intro q x; simp only [update_of_ne u,update_of_ne v]
    · right; intro q x; simp only [update_of_ne u,update_of_ne v]

set_option maxHeartbeats 800000 in
theorem graphCount (f : Kern V) (m : Pair l → ℝ) (F : Draw V → ℝ)
    (s : Finset (Pair l)) {d : ℝ}
    (h : ∀ e ∈ s, e.1 ≠ e.2 ∧ (e.2,e.1) ∉ s ∧ (∀ x y, unitVal (f e x y)) ∧
      unitVal (m e) ∧ rect (fun x y => f e x y - m e) d ∧ separate e.1 e.2 F) :
    |(𝔼 q, mask f s q * F q) - (∏ e ∈ s, m e) * (𝔼 q, F q)| ≤ s.card * d := by
  induction s using Finset.induction_on with
  | empty => simp [mask]
  | @insert e s he ih =>
    obtain ⟨hne,hrev,_,hm,hr,hs⟩ := h e (mem_insert_self _ _)
    have H := ih (fun a ha => by
      obtain ⟨t,u,w⟩ := h a (mem_insert_of_mem ha)
      exact ⟨t,fun g => u (mem_insert_of_mem g),w⟩)
    have sep : separate e.1 e.2 (mask f s) := by
      refine maskSep hne fun a ha => ⟨?_,?_,(h a (mem_insert_of_mem ha)).2.2.1⟩
      · exact fun g => he ((show a = e from g) ▸ ha)
      · exact fun g => hrev (mem_insert_of_mem (g ▸ ha))
    have A := sepBound hne (sepMul sep hs) hr
    simp only [sub_mul,expect_sub_distrib,← mul_expect] at A
    have B := mul_le_mul_of_nonneg_left H hm.1
    rw [← abs_of_nonneg hm.1,← abs_mul] at B
    have C := B.trans (mul_le_of_le_one_left ((abs_nonneg _).trans H)
      (by rw [abs_of_nonneg hm.1]; exact hm.2))
    rw [prod_insert he,card_insert_of_notMem he,Nat.cast_add,Nat.cast_one,add_mul,one_mul,
      add_comm (_ * d) d]
    refine le_trans ?_ (add_le_add A C)
    refine le_trans ?_ (abs_add_le _ _)
    apply le_of_eq
    congr 1
    simp only [mask,prod_insert he,mul_assoc,mul_sub,sub_add_sub_cancel]

end
end Tight.Reg

namespace Tight.Reg
open Finset Function OMA.S_arxiv_2112_01385
open scoped BigOperators
noncomputable section

variable {n b t : ℕ}

set_option maxHeartbeats 600000 in
lemma orderedEdges {A : Type} [Fintype A] (f : A ↪ Fin n) (E : Edges n)
    (hu : ∀ e ∈ E, e.card = 3) :
    6 * (inducedEdgeCount E (univ.image f) : ℝ) ≤
      ∑ x, ∑ y, ∑ z, host E (f x,f y,f z) := by
  classical
  let T := E.filter fun e => e ⊆ univ.image f
  let S := (univ : Finset (A × A × A)).filter fun z => {f z.1,f z.2.1,f z.2.2} ∈ E
  let F (z : A × A × A) := ({f z.1,f z.2.1,f z.2.2} : Finset _)
  have H (e) (he : e ∈ T) : 6 ≤ (S.filter fun z => F z = e).card := by
    obtain ⟨hE,hf⟩ := mem_filter.mp he
    let g := (Fintype.equivFinOfCardEq (show Fintype.card ↥e = 3 by
      rw [Fintype.card_coe,hu e hE])).symm
    have ex (i : Fin 3) := mem_image.mp (hf (g i).property)
    choose a _ ha using ex
    have hi : Injective a := fun i j h => g.injective (Subtype.ext
      ((ha i).symm.trans ((congrArg f h).trans (ha j))))
    let r (p : Equiv.Perm (Fin 3)) := (a (p 0),a (p 1),a (p 2))
    have hr (p) : F (r p) = e := by
      ext x
      simp only [F,r,ha,mem_insert,mem_singleton]
      constructor
      · rintro (rfl|rfl|rfl) <;> exact Subtype.property _
      · intro hx
        obtain ⟨i,hi'⟩ := (p.trans g).surjective ⟨x,hx⟩
        have eq : (g (p i)).val = x := congrArg Subtype.val hi'
        fin_cases i <;> first | exact Or.inl eq.symm | exact Or.inr (Or.inl eq.symm) | exact Or.inr (Or.inr eq.symm)
    have inj : Injective r := by
      intro p q eq
      simp only [r,Prod.mk.injEq,hi.eq_iff] at eq
      apply Equiv.ext; intro i
      fin_cases i <;> first | exact eq.1 | exact eq.2.1 | exact eq.2.2
    have sub : univ.image r ⊆ S.filter fun z => F z = e := by
      intro z hz
      obtain ⟨p,_,rfl⟩ := mem_image.mp hz
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,show F (r p) ∈ E by rw [hr]; exact hE⟩,
        hr p⟩
    have hh := card_le_card sub
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_perm,Fintype.card_fin] at hh
    exact hh
  have hh := sum_le_sum H
  rw [sum_const,smul_eq_mul] at hh
  have hcard : T.card * 6 ≤ S.card := by
    refine hh.trans ?_
    have he : (∑ e, (S.filter fun z => F z = e).card) = S.card := by
      exact (card_eq_sum_card_fiberwise (f := F) (s := S) (t := univ) (fun _ _ => mem_univ _)).symm
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ T) (fun _ _ _ => Nat.zero_le _)).trans he.le
  have eq : (S.card : ℝ) = ∑ x, ∑ y, ∑ z, host E (f x,f y,f z) := by
    unfold S
    rw [← sum_boole,Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type,host]
  rw [← eq,mul_comm]
  exact_mod_cast hcard

lemma uniformDraw [NeZero b] [NeZero t] {E : Edges n} (hu : ∀ e ∈ E, e.card = 3)
    {p ε : ℝ} (hp : unitVal p)
    (hd : ∀ U : Finset (Fin n), ε * n ≤ U.card →
      p * (U.card.choose 3 : ℝ) ≤ inducedEdgeCount E U)
    (hb : 3 ≤ (b:ℝ)) (ht : ε * n ≤ t) (f : Fin b × Fin t ↪ Fin n) :
    p - 6/b ≤ 𝔼 i, 𝔼 j, 𝔼 k, 𝔼 x, 𝔼 y, 𝔼 z, host E (f (i,x),f (j,y),f (k,z)) := by
  let U := univ.image f
  have hc : U.card = b*t := by simp [U,card_image_of_injective _ f.injective]
  have h1 : t ≤ U.card := hc.symm ▸ Nat.le_mul_of_pos_left _ (NeZero.pos b)
  have h2 : (b:ℝ) ≤ U.card := by
    rw [hc]; exact_mod_cast Nat.le_mul_of_pos_right b (NeZero.pos t)
  have hn := hb.trans h2
  have hn' : 2 ≤ U.card := by exact_mod_cast (show (2:ℝ) ≤ U.card by linarith)
  have H := hd U (ht.trans (Nat.cast_le.mpr h1))
  have L := Nat.pow_le_choose (α := ℝ) 3 U.card
  rw [Nat.cast_sub (by omega : 3 ≤ U.card+1)] at L
  norm_num [Nat.factorial] at L
  have A := orderedEdges f E hu
  rw [← groupRows (fun x y z => host E (f x,f y,f z))]
  simp only [Fintype.expect_eq_sum_div_card,← sum_div,Fintype.card_prod,
    Fintype.card_fin,← hc]
  have h0 : 0 < (U.card:ℝ) := by linarith
  have hb' : 0 < (b:ℝ) := by linarith
  rw [le_div_iff₀ h0,le_div_iff₀ h0,le_div_iff₀ h0]
  have hh : 6 * (U.card:ℝ)^2 ≤ 6/b * (U.card:ℝ)^3 := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hb']
    nlinarith only [mul_le_mul_of_nonneg_left h2 (sq_nonneg (U.card:ℝ))]
  linarith only [A,H,hh,mul_le_mul_of_nonneg_left L hp.1,
    mul_le_mul_of_nonneg_right hp.2 (sq_nonneg (U.card:ℝ)),
    mul_nonneg hp.1 (show 0 ≤ 12*(U.card:ℝ)-8 by linarith)]

variable {V : Fin b → Type} [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]

lemma equalSamples {A : Type} [Fintype A] [Nonempty A] (h : t ≤ Fintype.card A) :
    ∃ g : A → Fin t ↪ A, ∀ i (f : A → ℝ), (𝔼 x, f (g x i)) = 𝔼 x, f x := by
  let _ : NeZero (Fintype.card A) := ⟨Fintype.card_pos.ne'⟩
  let e := Fintype.equivFin A
  refine ⟨fun x => (Fin.castLEEmb h).trans ((Equiv.addLeft (e x)).trans e.symm).toEmbedding,
    fun i f => ?_⟩
  exact Fintype.expect_equiv ((e.trans (Equiv.addRight (Fin.castLE h i))).trans e.symm)
    _ _ (fun _ => rfl)

set_option maxHeartbeats 1000000 in
theorem uniformCut [NeZero b] [NeZero t] {E : Edges n} (hu : ∀ e ∈ E, e.card = 3)
    {p ε d : ℝ} (hp : unitVal p)
    (hd : ∀ U : Finset (Fin n), ε * n ≤ U.card →
      p * (U.card.choose 3 : ℝ) ≤ inducedEdgeCount E U)
    (hb : 3 ≤ (b:ℝ)) (ht : ε * n ≤ t) (hgap : d + 9/b < p) (hd0 : 0 ≤ d)
    (f : ∀ i, V i → Fin n) (hf : ∀ i, Injective (f i))
    (hs : ∀ i j x y, f i x = f j y → i = j)
    (hc : ∀ i, t ≤ Fintype.card (V i))
    (h : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      (𝔼 x, 𝔼 y, 𝔼 z, host E (f i x,f j y,f k z)) ≤ d) : False := by
  choose g hg using fun i => equalSamples (hc i)
  let r (q : Draw V) (x : Fin b × Fin t) := f x.1 (g x.1 (q x.1) x.2)
  have hi (q) : Injective (r q) := by
    rintro ⟨i,x⟩ ⟨j,y⟩ he
    have e : i = j := hs _ _ _ _ he
    subst j
    exact Prod.ext rfl ((g i (q i)).injective (hf i he))
  let H (i j k : Fin b) := 𝔼 q, 𝔼 x, 𝔼 y, 𝔼 z,
    host E (r q (i,x),r q (j,y),r q (k,z))
  have lower : p - 6/b ≤ 𝔼 i, 𝔼 j, 𝔼 k, H i j k := by
    have L := le_expect (univ_nonempty (α := Draw V)) fun q _ =>
      uniformDraw hu hp hd hb ht ⟨r q,hi q⟩
    rw [expect_comm] at L
    refine L.trans (le_of_eq ?_)
    apply expect_congr rfl
    intro i _
    rw [expect_comm]
    exact expect_congr rfl fun _ _ => expect_comm _ _ _
  have D (i j k : Fin b) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : H i j k ≤ d := by
    unfold H
    rw [expect_comm]
    apply expect_le univ_nonempty
    intro x _
    rw [expect_comm]
    apply expect_le univ_nonempty
    intro y _
    rw [expect_comm]
    apply expect_le univ_nonempty
    intro z _
    rw [sampleThree (V := V) hij hik hjk (fun a b c =>
      host E (f i (g i a x),f j (g j b y),f k (g k c z)))]
    refine le_trans (le_of_eq ?_) (h _ _ _ hij hik hjk)
    rw [← hg i x (fun a => 𝔼 b, 𝔼 c, host E (f i a,f j b,f k c))]
    apply expect_congr rfl
    intro a _
    rw [← hg j y (fun b => 𝔼 c, host E (f i (g i a x),f j b,f k c))]
    exact expect_congr rfl fun b _ => hg k z (fun c =>
      host E (f i (g i a x),f j (g j b y),f k c))
  have L := distinctMean (fun i j k => 1-H i j k) (1-d) (by linarith)
    (fun i j k a b c => sub_le_sub_left (D i j k a b c) 1)
    (fun i j k => sub_nonneg.mpr (by
      unfold H
      iterate 4
        apply expect_le univ_nonempty
        intro _ _
      unfold host
      split <;> norm_num))
  simp only [expect_sub_distrib,Fintype.expect_const] at L
  simp only [div_eq_mul_inv] at L lower hgap
  linarith
end
end Tight.Reg

namespace Tight.Reg
open Finset Links
open scoped BigOperators
noncomputable section
variable {X : Type} [Fintype X] {j k : ℕ}

abbrev Block (v : X → Fin j) (a : Fin j) := ↥(univ.filter fun x => v x = a)

lemma label {v : X → Fin j} {a} (x : Block v a) : v x = a := (mem_filter.mp x.property).2

def prob (v : X → Fin j) (a : Fin j) := (Fintype.card (Block v a) : ℝ) / Fintype.card X

lemma probNN (v : X → Fin j) (a) : 0 ≤ prob v a := by unfold prob; positivity

lemma restrictAvg (v : X → Fin j) (a : Fin j) (f : X → ℝ) :
    (𝔼 x, if v x = a then f x else 0) = prob v a * 𝔼 x : Block v a, f x := by
  classical
  rw [Fintype.expect_eq_sum_div_card,← sum_filter,Fintype.expect_eq_sum_div_card]
  unfold prob Block
  rw [sum_coe_sort,Fintype.card_coe]
  rcases (univ.filter fun x => v x = a).eq_empty_or_nonempty with h|h
  · simp [h]
  have : (0:ℝ) < (univ.filter fun x => v x = a).card := by exact_mod_cast card_pos.mpr h
  rw [div_mul_div_comm,mul_comm (Fintype.card X : ℝ),mul_div_mul_left _ _ this.ne']

lemma byBlocks (v : X → Fin j) (f : X → ℝ) :
    (𝔼 x, f x) = ∑ a, prob v a * 𝔼 x : Block v a, f x := by
  simp_rw [← restrictAvg]
  rw [← expect_sum_comm]
  simp

lemma labelsAvg (v : X → Fin j) (f : Fin j → ℝ) :
    (𝔼 x, f (v x)) = ∑ a, prob v a * f a := by
  rw [byBlocks v]
  apply sum_congr rfl
  intro a _
  simp only [label]
  cases isEmpty_or_nonempty (Block v a) with
  | inl h => simp [prob]
  | inr h => rw [Fintype.expect_const]

def matchColor (p : X × X → Fin k) (v : X → Fin j) (a b : Fin j) (c : Fin k)
    (x : Block v a) (y : Block v b) := bit (p (x,y) = c)

def freq (p : X × X → Fin k) (v : X → Fin j) (a b : Fin j) (c : Fin k) :=
  𝔼 x, 𝔼 y, matchColor p v a b c x y

def clean (p : X × X → Fin k) (v : X → Fin j) (r : ℝ) (a b : Fin j) :=
  ∀ c, rect (fun x y => matchColor p v a b c x y - freq p v a b c) r

lemma recenter {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (f : A → B → ℝ) (m r : ℝ) (h : rect (fun x y => f x y - m) r) :
    rect (fun x y => f x y - (𝔼 a, 𝔼 b, f a b)) (2*r) := by
  have hm := h (fun _ => True) (fun _ => True)
  simp only [bT,mul_one,expect_sub_distrib,Fintype.expect_const] at hm
  intro u w
  have hh := absAvg (X := A) (f := fun x => 𝔼 y : B,
    ((𝔼 a, 𝔼 b, f a b) - m)*bit (u x)*bit (w y)) (d := r) fun x =>
      absAvg fun y => by
        rw [mul_assoc,abs_mul]
        have H := unitMul (unitBit (u x)) (unitBit (w y))
        rw [abs_of_nonneg H.1]
        exact (mul_le_of_le_one_right (abs_nonneg _) H.2).trans hm
  refine le_trans ?_ ((abs_sub _ _).trans ((add_le_add (h u w) hh).trans (by linarith)))
  rw [← expect_sub_distrib]
  apply le_of_eq
  congr 1
  apply expect_congr rfl
  intro x _
  rw [← expect_sub_distrib]
  exact expect_congr rfl fun y _ => by ring

def pairBox (a b : Fin j) (c : Fin k) : Box (Fin 2) (Fin k) Unit j :=
  (c,![a,b],fun _ => ())

def estimate (p : X × X → Fin k) (v : X → Fin j) (a b : Fin j) (c : Fin k) :=
  mean (paint p) (observe (fun x => x.2.2) rectangle v) (c,![a,b])

set_option maxHeartbeats 800000 in
lemma boxRect (p : X × X → Fin k) (v : X → Fin j) (a b : Fin j) (c : Fin k)
    (u : Block v a → Prop) (w : Block v b → Prop) :
    ∃ t, discrepancy (paint p) (fun x => x.2.2) rectangle v (fun _ => ()) (pairBox a b c) t =
      prob v a * (prob v b * ((𝔼 x, 𝔼 y, (matchColor p v a b c x y - estimate p v a b c) *
        bit (u x) * bit (w y)) / k)) := by
  classical
  let U (x : X) := ∃ z : Block v a, z.val = x ∧ u z
  let W (y : X) := ∃ z : Block v b, z.val = y ∧ w z
  let t : Fin 2 → X → Bool := ![fun x => decide (U x),fun y => decide (W y)]
  refine ⟨t,?_⟩
  let g (x y : X) := (bit (p (x,y) = c) - estimate p v a b c) * bit (U x) * bit (W y)
  have eq (x y : X) (z : Fin k) :
      (if boxOf (fun x => x.2.2) rectangle v (fun _ => ()) (x,y,z) = pairBox a b c ∧
        ∀ i, t i (rectangle (x,y,z) i) then
        paint p (x,y,z) - fit (paint p) (observe (fun x => x.2.2) rectangle v) (x,y,z)
        else 0) = if v x = a then if v y = b then if z = c then g x y else 0 else 0 else 0 := by
    have hb : boxOf (fun x => x.2.2) rectangle v (fun _ => ()) (x,y,z) = pairBox a b c ↔
        z = c ∧ v x = a ∧ v y = b := by
      simp [boxOf,pairBox,funext_iff,Fin.forall_fin_two,rectangle]
    have ht : (∀ i, t i (rectangle (x,y,z) i)) ↔ U x ∧ W y := by
      simp only [Fin.forall_fin_two]; change (decide (U x) = true ∧ decide (W y) = true) ↔ _; simp only [decide_eq_true_eq]
    simp only [hb,ht]
    by_cases hx : v x = a
    case neg => simp [hx]
    subst a
    by_cases hy : v y = b
    case neg => simp [hy]
    subst b
    by_cases hz : z = c
    case neg => simp [hz]
    subst c
    have e : observe (fun x => x.2.2) rectangle v (x,y,z) = (z,![v x,v y]) := by
      simp [observe,funext_iff,Fin.forall_fin_two,rectangle]
    by_cases hu : U x <;> by_cases hw : W y <;> simp [g,fit,e,estimate,paint,bit,hu,hw]
  unfold discrepancy
  rw [avgProd]
  simp only [avgProd]
  rw [show (𝔼 x : X, 𝔼 y : X, 𝔼 z : Fin k, _) =
      𝔼 x : X, 𝔼 y : X, 𝔼 z : Fin k,
        if v x = a then if v y = b then if z = c then g x y else 0 else 0 else 0 from
    expect_congr rfl fun x _ => expect_congr rfl fun y _ => expect_congr rfl fun z _ => by
      convert eq x y z]
  have A (x y : X) : (𝔼 z : Fin k, if v x = a then if v y = b then
      if z = c then g x y else 0 else 0 else 0) =
      if v x = a then if v y = b then g x y / k else 0 else 0 := by
    split_ifs
    · rw [Fintype.expect_eq_sum_div_card]; simp
    · simp
    · simp
  have B (x : X) : (𝔼 y, if v x = a then if v y = b then g x y / k else 0 else 0) =
      if v x = a then prob v b * 𝔼 y : Block v b, g x y / k else 0 := by
    by_cases h : v x = a
    · simp only [if_pos h]; exact restrictAvg v b (fun y => g x y / k)
    simp [h]
  simp_rw [A,B]
  rw [restrictAvg,← mul_expect]
  have hu (x : Block v a) : U x ↔ u x := ⟨fun ⟨z,hz,h⟩ => Subtype.ext hz ▸ h, fun h => ⟨x,rfl,h⟩⟩
  have hw (y : Block v b) : W y ↔ w y := ⟨fun ⟨z,hz,h⟩ => Subtype.ext hz ▸ h, fun h => ⟨y,rfl,h⟩⟩
  simp only [g,hu,hw,matchColor,div_eq_mul_inv,← expect_mul]

lemma reindexBound {A B : Type} [Fintype A] [Fintype B] (u : A → B)
    (hi : Function.Injective u) (f : B → ℝ) (h : ∀ b, 0 ≤ f b) :
    (∑ a, f (u a)) ≤ ∑ b, f b := by
  classical
  rw [← sum_image hi.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => h i

set_option maxHeartbeats 800000 in
lemma badPairs [NeZero k] {p : X × X → Fin k} {v : X → Fin j} {η r : ℝ}
    (h : pairCuts p v η) (hr : 0 < r) :
    (𝔼 x, 𝔼 y, bit (¬ clean p v (2*r) (v x) (v y))) ≤ η*k/r := by
  classical
  obtain ⟨err,he,H⟩ := budget h
  let f (a b : Fin j) := bit (¬ clean p v (2*r) a b)
  have eq : (𝔼 x, 𝔼 y, f (v x) (v y)) =
      ∑ a, ∑ b, prob v a * (prob v b * f a b) := by
    rw [labelsAvg v (fun a => 𝔼 y, f a (v y))]
    simp_rw [labelsAvg v (f _),mul_sum]
  have hk : 0 < (k:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  change (𝔼 x, 𝔼 y, f (v x) (v y)) ≤ _
  rw [eq,le_div_iff₀ hr,← div_le_iff₀ hk,Finset.sum_mul,Finset.sum_div]
  let B (z : Fin j × Fin j × Fin k) := pairBox z.1 z.2.1 z.2.2
  have inj : Function.Injective B := by
    rintro ⟨a,b,c⟩ ⟨x,y,z⟩ h'
    simp [B,pairBox,funext_iff,Fin.forall_fin_two] at h'
    grind
  have L : (∑ a, ∑ b, ∑ c, err (pairBox a b c)) ≤ η := by
    have he' : (∑ b, err b) ≤ η := by convert he
    have G := (reindexBound B inj err (fun i => (H i).1)).trans he'
    simpa only [Fintype.sum_prod_type,B] using G
  refine le_trans ?_ L
  apply sum_le_sum
  intro a _
  rw [Finset.sum_mul,Finset.sum_div]
  apply sum_le_sum
  intro b _
  have hn := sum_nonneg (s := univ) fun c _ => (H (pairBox a b c)).1
  cases isEmpty_or_nonempty (Block v a) with
  | inl ha => simpa [prob,ha] using hn
  | inr ha =>
    cases isEmpty_or_nonempty (Block v b) with
    | inl hb => simpa [prob,hb] using hn
    | inr hb =>
      by_cases h' : clean p v (2*r) a b
      · simpa [f,bit,h'] using hn
      rw [show f a b = 1 from Links.on h',mul_one]
      have bad : ¬ ∀ c, rect (fun x y => matchColor p v a b c x y - estimate p v a b c) r :=
        fun h'' => h' (fun c => recenter _ _ _ (h'' c))
      unfold rect at bad
      push Not at bad
      obtain ⟨c,u,w,hc⟩ := bad
      obtain ⟨t,ht⟩ := boxRect p v a b c u w
      have hh := (H (pairBox a b c)).2 t
      rw [ht,abs_mul,abs_mul,abs_div,abs_of_nonneg (probNN v a),
        abs_of_nonneg (probNN v b),abs_of_pos hk] at hh
      refine le_trans ?_ (hh.trans (single_le_sum (fun z _ => (H (pairBox a b z)).1)
        (mem_univ c)))
      rw [mul_assoc,mul_div_assoc,mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hc.le hk.le) (probNN _ _)) (probNN _ _)
end
end Tight.Reg

namespace Tight.Reg
open Finset Links OMA.S_arxiv_2112_01385
open scoped BigOperators
noncomputable section

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
  [Nonempty A] [Nonempty B] [Nonempty C]

lemma avgUnit (f : A → ℝ) (h : ∀ a, unitVal (f a)) : unitVal (𝔼 a, f a) :=
  ⟨expect_nonneg fun a _ => (h a).1,expect_le univ_nonempty fun a _ => (h a).2⟩

lemma triangle (f : A → B → ℝ) (g : B → C → ℝ) (h : A → C → ℝ)
    (hf : ∀ x y, unitVal (f x y)) (hg : ∀ y z, unitVal (g y z))
    (hh : ∀ x z, unitVal (h x z)) {r : ℝ} (hr : 0 ≤ r)
    (rf : rect (fun x y => f x y - (𝔼 a, 𝔼 b, f a b)) r)
    (rg : rect (fun y z => g y z - (𝔼 b, 𝔼 c, g b c)) r) :
    (𝔼 x, 𝔼 y, 𝔼 z, f x y * (g y z * h x z)) ≤
      (𝔼 x, 𝔼 y, f x y) * (𝔼 y, 𝔼 z, g y z) * (𝔼 x, 𝔼 z, h x z) + 2*r := by
  let m := 𝔼 x, 𝔼 y, f x y
  let n := 𝔼 y, 𝔼 z, g y z
  have hm : unitVal m := avgUnit _ fun x => avgUnit _ (hf x)
  have H : (𝔼 x, 𝔼 y, 𝔼 z, (f x y-m) * (g y z * h x z)) ≤ r := by
    simp_rw [expect_comm (univ : Finset B) (univ : Finset C)]
    rw [expect_comm]
    apply expect_le univ_nonempty
    intro z _
    simp_rw [mul_comm (g _ z)]
    exact (le_abs_self _).trans (rectWeights rf (fun x => h x z) (fun y => g y z)
      (fun x => hh x z) (fun y => hg y z))
  have G : (𝔼 x, 𝔼 y, 𝔼 z, (g y z-n)*h x z) ≤ r := by
    apply expect_le univ_nonempty
    intro x _
    simpa only [one_mul] using (le_abs_self _).trans
      (rectWeights rg (fun _ => 1) (h x) (fun _ => by simp [unitVal]) (hh x))
  simp only [sub_mul,expect_sub_distrib,← mul_expect] at H G
  simp only [Fintype.expect_const] at G
  change _ ≤ m*n*_ + _
  simp_rw [← mul_expect]
  linarith only [H,mul_le_mul_of_nonneg_left G hm.1,mul_le_of_le_one_left hr hm.2]

variable {n j k : ℕ}
abbrev Triple (X : Type) := X × X × X
abbrev Col (k : ℕ) := Triple (Fin k)

def colors (p : Pair n → Fin k) (x : Triple (Fin n)) : Col k :=
  (p (x.1,x.2.1),p (x.2.1,x.2.2),p (x.1,x.2.2))

def density (E : Edges n) (p : Pair n → Fin k) (z : Col k) :=
  mean (host E) (observe (fun _ => ()) triad p) ((),![z.1,z.2.1,z.2.2])

lemma hostUnit (E : Edges n) (x) : unitVal (host E x) := by
  unfold host; split <;> simp [unitVal]

lemma modelEq (E : Edges n) (p : Pair n → Fin k) (x) :
    model (host E) p x = density E p (colors p x) := by
  unfold model fit density
  congr 1
  simp only [observe,colors,triad,Prod.mk.injEq,true_and]
  funext i; fin_cases i <;> rfl

def tripleAvg (v : Fin n → Fin j) (a b c : Fin j) (F : Triple (Fin n) → ℝ) :=
  𝔼 x : Block v a, 𝔼 y : Block v b, 𝔼 z : Block v c, F (x,y,z)

def mass3 (p : Pair n → Fin k) (v : Fin n → Fin j) (a b c : Fin j) (z : Col k) :=
  freq p v a b z.1 * freq p v b c z.2.1 * freq p v a c z.2.2

def portion (p : Pair n → Fin k) (v : Fin n → Fin j) (a b c : Fin j)
    (F : Triple (Fin n) → ℝ) (z : Col k) :=
  tripleAvg v a b c fun x => bit (colors p x = z) * F x

def errFn (E : Edges n) (p : Pair n → Fin k) (G : Triple (Fin n) → ℝ) :=
  fun x => |G x - model (host E) p x|

def keep (E : Edges n) (p : Pair n → Fin k) (v : Fin n → Fin j)
    (G : Triple (Fin n) → ℝ) (ρ τ θ : ℝ) (a b c : Fin j) (z : Col k) :=
  3*ρ ≤ density E p z ∧ τ ≤ freq p v a b z.1 ∧ τ ≤ freq p v b c z.2.1 ∧
    τ ≤ freq p v a c z.2.2 ∧ portion p v a b c (errFn E p G) z ≤ θ * mass3 p v a b c z

lemma portionSum (p : Pair n → Fin k) (v : Fin n → Fin j) (a b c : Fin j) (F) :
    ∑ z, portion p v a b c F z = tripleAvg v a b c F := by
  unfold portion tripleAvg
  simp only [← expect_sum_comm,bit,ite_mul,zero_mul]
  simp

lemma bitAnd (P Q : Prop) : bit (P ∧ Q) = bit P * bit Q := by
  by_cases h : P <;> by_cases h' : Q <;> simp [bit,h,h']

lemma freqUnit (p : Pair n → Fin k) (v : Fin n → Fin j) (a b : Fin j)
    [Nonempty (Block v a)] [Nonempty (Block v b)] (c : Fin k) :
    unitVal (freq p v a b c) := avgUnit _ fun _ => avgUnit _ fun _ => unitBit _


lemma densityUnit (E : Edges n) (p : Pair n → Fin k) (z : Col k) :
    unitVal (density E p z) := meanUnit (hostUnit E) _ _

lemma portionOne (p : Pair n → Fin k) (v : Fin n → Fin j) (a b c : Fin j) (z : Col k) :
    portion p v a b c (fun _ => 1) z =
      𝔼 x : Block v a, 𝔼 y : Block v b, 𝔼 w : Block v c,
        matchColor p v a b z.1 x y * (matchColor p v b c z.2.1 y w * matchColor p v a c z.2.2 x w) := by
  unfold portion tripleAvg matchColor colors
  refine expect_congr rfl fun x _ => expect_congr rfl fun y _ => expect_congr rfl fun w _ => ?_
  dsimp only
  rw [mul_one, Prod.mk.injEq, Prod.mk.injEq, bitAnd, bitAnd]

lemma portionOneLe {v : Fin n → Fin j} {a b c : Fin j}
    [Nonempty (Block v a)] [Nonempty (Block v b)] [Nonempty (Block v c)]
    (p : Pair n → Fin k) {r : ℝ} (hr : 0 ≤ r)
    (hab : clean p v r a b) (hbc : clean p v r b c) (z : Col k) :
    portion p v a b c (fun _ => 1) z ≤ mass3 p v a b c z + 2*r := by
  rw [portionOne]
  exact triangle _ _ _ (fun _ _ => unitBit _) (fun _ _ => unitBit _) (fun _ _ => unitBit _)
    hr (hab z.1) (hbc z.2.1)

lemma portionModel (E : Edges n) (p : Pair n → Fin k) (v : Fin n → Fin j)
    (a b c : Fin j) (z : Col k) :
    portion p v a b c (model (host E) p) z = density E p z * portion p v a b c (fun _ => 1) z := by
  unfold portion tripleAvg
  rw [mul_expect]
  refine expect_congr rfl fun x _ => ?_
  rw [mul_expect]
  refine expect_congr rfl fun y _ => ?_
  rw [mul_expect]
  refine expect_congr rfl fun w _ => ?_
  by_cases h : colors p (x,y,w) = z
  · simp [h, modelEq, bit]
  · simp [h, bit]

lemma portionNN (p : Pair n → Fin k) (v : Fin n → Fin j) (a b c : Fin j)
    {F : Triple (Fin n) → ℝ} (hF : ∀ x, 0 ≤ F x) (z : Col k) :
    0 ≤ portion p v a b c F z := by
  unfold portion tripleAvg
  exact expect_nonneg fun _ _ => expect_nonneg fun _ _ => expect_nonneg fun _ _ =>
    mul_nonneg (unitBit _).1 (hF _)

lemma sumPortion1 {v : Fin n → Fin j} {a b c : Fin j}
    [Nonempty (Block v a)] [Nonempty (Block v b)] [Nonempty (Block v c)]
    (p : Pair n → Fin k) (c₁ : Fin k) :
    (∑ c₂ : Fin k, ∑ c₃ : Fin k, portion p v a b c (fun _ => 1) (c₁,c₂,c₃)) = freq p v a b c₁ := by
  unfold portion tripleAvg freq matchColor colors
  simp only [mul_one, ← expect_sum_comm]
  refine expect_congr rfl fun x _ => expect_congr rfl fun y _ => ?_
  have eq (w : Block v c) :
      (∑ c₂ : Fin k, ∑ c₃ : Fin k,
        bit ((p (x.val,y.val), p (y.val,w.val), p (x.val,w.val)) = (c₁,c₂,c₃))) =
      bit (p (x.val,y.val) = c₁) := by
    rw [sum_eq_single (p (y.val,w.val))]
    · rw [sum_eq_single (p (x.val,w.val))]
      · simp only [Prod.mk.injEq, and_true]
      · intro c₃ _ hc₃; simp [bit, Ne.symm hc₃]
      · simp
    · intro c₂ _ hc₂
      exact sum_eq_zero fun c₃ _ => by simp [bit, Ne.symm hc₂]
    · simp
  simp_rw [eq]
  rw [Fintype.expect_const]

lemma sumPortion2 {v : Fin n → Fin j} {a b c : Fin j}
    [Nonempty (Block v a)] [Nonempty (Block v b)] [Nonempty (Block v c)]
    (p : Pair n → Fin k) (c₂ : Fin k) :
    (∑ c₁ : Fin k, ∑ c₃ : Fin k, portion p v a b c (fun _ => 1) (c₁,c₂,c₃)) = freq p v b c c₂ := by
  unfold portion tripleAvg freq matchColor colors
  simp only [mul_one, ← expect_sum_comm]
  have eq (x : Block v a) (y : Block v b) (w : Block v c) :
      (∑ c₁ : Fin k, ∑ c₃ : Fin k,
        bit ((p (x.val,y.val), p (y.val,w.val), p (x.val,w.val)) = (c₁,c₂,c₃))) =
      bit (p (y.val,w.val) = c₂) := by
    rw [sum_eq_single (p (x.val,y.val))]
    · rw [sum_eq_single (p (x.val,w.val))]
      · simp only [Prod.mk.injEq, true_and, and_true]
      · intro c₃ _ hc₃; simp [bit, Ne.symm hc₃]
      · simp
    · intro c₁ _ hc₁
      exact sum_eq_zero fun c₃ _ => by simp [bit, Ne.symm hc₁]
    · simp
  simp_rw [eq]
  rw [Fintype.expect_const]

lemma sumPortion3 {v : Fin n → Fin j} {a b c : Fin j}
    [Nonempty (Block v a)] [Nonempty (Block v b)] [Nonempty (Block v c)]
    (p : Pair n → Fin k) (c₃ : Fin k) :
    (∑ c₁ : Fin k, ∑ c₂ : Fin k, portion p v a b c (fun _ => 1) (c₁,c₂,c₃)) = freq p v a c c₃ := by
  unfold portion tripleAvg freq matchColor colors
  simp only [mul_one, ← expect_sum_comm]
  have eq (x : Block v a) (y : Block v b) (w : Block v c) :
      (∑ c₁ : Fin k, ∑ c₂ : Fin k,
        bit ((p (x.val,y.val), p (y.val,w.val), p (x.val,w.val)) = (c₁,c₂,c₃))) =
      bit (p (x.val,w.val) = c₃) := by
    rw [sum_eq_single (p (x.val,y.val))]
    · rw [sum_eq_single (p (y.val,w.val))]
      · simp only [Prod.mk.injEq, true_and]
      · intro c₂ _ hc₂; simp [bit, Ne.symm hc₂]
      · simp
    · intro c₁ _ hc₁
      exact sum_eq_zero fun c₂ _ => by simp [bit, Ne.symm hc₁]
    · simp
  simp_rw [eq]
  refine expect_congr rfl fun x _ => ?_
  rw [Fintype.expect_const]

def keepMass (E : Edges n) (p : Pair n → Fin k) (v : Fin n → Fin j)
    (G : Triple (Fin n) → ℝ) (ρ τ θ : ℝ) (a b c : Fin j) :=
  ∑ z : Col k, bit (keep E p v G ρ τ θ a b c z) * mass3 p v a b c z

lemma keepMassExpect {v : Fin n → Fin j} {a b c : Fin j}
    [Nonempty (Block v a)] [Nonempty (Block v b)] [Nonempty (Block v c)]
    (E : Edges n) (p : Pair n → Fin k)
    (G : Triple (Fin n) → ℝ) (ρ τ θ : ℝ) :
    (𝔼 x : Block v a × Block v b, 𝔼 y : Block v b × Block v c, 𝔼 z : Block v a × Block v c,
      bit (keep E p v G ρ τ θ a b c (p (x.1.val,x.2.val), p (y.1.val,y.2.val), p (z.1.val,z.2.val)))) =
      keepMass E p v G ρ τ θ a b c := by
  unfold keepMass mass3 freq matchColor
  have h1 (x : Block v a × Block v b) (y : Block v b × Block v c) (z : Block v a × Block v c) :
      bit (keep E p v G ρ τ θ a b c (p (x.1.val,x.2.val), p (y.1.val,y.2.val), p (z.1.val,z.2.val))) =
      ∑ w : Col k, bit (keep E p v G ρ τ θ a b c w) *
        (bit (p (x.1.val,x.2.val) = w.1) * (bit (p (y.1.val,y.2.val) = w.2.1) * bit (p (z.1.val,z.2.val) = w.2.2))) := by
    rw [sum_eq_single (p (x.1.val,x.2.val), p (y.1.val,y.2.val), p (z.1.val,z.2.val))]
    · simp [bit]
    · intro w _ hw
      have h' : ¬ (p (x.1.val,x.2.val) = w.1 ∧ p (y.1.val,y.2.val) = w.2.1 ∧ p (z.1.val,z.2.val) = w.2.2) := by
        rintro ⟨h1,h2,h3⟩; exact hw (Prod.ext h1.symm (Prod.ext h2.symm h3.symm))
      rw [← bitAnd, ← bitAnd, off h', mul_zero]
    · simp
  simp_rw [h1]
  simp only [expect_sum_comm]
  apply sum_congr rfl
  intro w _
  simp only [← mul_expect]
  congr 1
  simp only [← expect_mul, avgProd]
  ring

set_option maxHeartbeats 800000 in
lemma tripleAvgModelLe {v : Fin n → Fin j} {a b c : Fin j}
    [Nonempty (Block v a)] [Nonempty (Block v b)] [Nonempty (Block v c)]
    (E : Edges n) (p : Pair n → Fin k)
    (G : Triple (Fin n) → ℝ) {ρ τ θ r : ℝ} (hρ : 0 ≤ ρ) (hτ : 0 ≤ τ) (hθ : 0 < θ) (hr : 0 ≤ r)
    (hab : clean p v r a b) (hbc : clean p v r b c) :
    tripleAvg v a b c (model (host E) p) ≤
      keepMass E p v G ρ τ θ a b c + 3*ρ + 3*k*τ +
        (1/θ) * tripleAvg v a b c (errFn E p G) + 2*(k:ℝ)^3*r := by
  rw [← portionSum p v a b c]
  have hterm (z : Col k) :
      portion p v a b c (model (host E) p) z ≤
        bit (keep E p v G ρ τ θ a b c z) * mass3 p v a b c z +
        3*ρ * portion p v a b c (fun _ => 1) z +
        bit (freq p v a b z.1 < τ) * portion p v a b c (fun _ => 1) z +
        bit (freq p v b c z.2.1 < τ) * portion p v a b c (fun _ => 1) z +
        bit (freq p v a c z.2.2 < τ) * portion p v a b c (fun _ => 1) z +
        (1/θ) * portion p v a b c (errFn E p G) z + 2*r := by
    rw [portionModel]
    have hd := densityUnit E p z
    have hp1 := portionNN p v a b c (F := fun _ => (1:ℝ)) (fun _ => zero_le_one) z
    have hpe := portionNN p v a b c (F := errFn E p G) (fun _ => abs_nonneg _) z
    have hm : 0 ≤ mass3 p v a b c z := by
      unfold mass3
      exact mul_nonneg (mul_nonneg (freqUnit p v a b z.1).1 (freqUnit p v b c z.2.1).1)
        (freqUnit p v a c z.2.2).1
    have h1 : 0 ≤ bit (keep E p v G ρ τ θ a b c z) * mass3 p v a b c z :=
      mul_nonneg (unitBit _).1 hm
    have h2 : 0 ≤ 3*ρ * portion p v a b c (fun _ => 1) z := by positivity
    have h3 : 0 ≤ bit (freq p v a b z.1 < τ) * portion p v a b c (fun _ => 1) z :=
      mul_nonneg (unitBit _).1 hp1
    have h4 : 0 ≤ bit (freq p v b c z.2.1 < τ) * portion p v a b c (fun _ => 1) z :=
      mul_nonneg (unitBit _).1 hp1
    have h5 : 0 ≤ bit (freq p v a c z.2.2 < τ) * portion p v a b c (fun _ => 1) z :=
      mul_nonneg (unitBit _).1 hp1
    have h6 : 0 ≤ (1/θ) * portion p v a b c (errFn E p G) z := by positivity
    have htri := portionOneLe p hr hab hbc z
    have hcap : density E p z * portion p v a b c (fun _ => 1) z ≤ portion p v a b c (fun _ => 1) z :=
      mul_le_of_le_one_left hp1 hd.2
    by_cases hk : keep E p v G ρ τ θ a b c z
    · rw [Links.on hk, one_mul]
      linarith
    · by_cases hA : density E p z < 3*ρ
      · have := mul_le_mul_of_nonneg_right hA.le hp1
        linarith
      · by_cases hB1 : freq p v a b z.1 < τ
        · rw [Links.on hB1, one_mul]; linarith
        · by_cases hB2 : freq p v b c z.2.1 < τ
          · rw [Links.on hB2, one_mul]; linarith
          · by_cases hB3 : freq p v a c z.2.2 < τ
            · rw [Links.on hB3, one_mul]; linarith
            · have hC : θ * mass3 p v a b c z < portion p v a b c (errFn E p G) z := by
                by_contra! hle
                exact hk ⟨not_lt.mp hA, not_lt.mp hB1, not_lt.mp hB2, not_lt.mp hB3, hle⟩
              have hC' : mass3 p v a b c z ≤ (1/θ) * portion p v a b c (errFn E p G) z := by
                rw [one_div, inv_mul_eq_div, le_div_iff₀ hθ, mul_comm]
                exact hC.le
              linarith
  have H := sum_le_sum (s := (univ : Finset (Col k))) fun z _ => hterm z
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul] at H
  have s1 : (∑ z : Col k, portion p v a b c (fun _ => 1) z) = 1 := by
    rw [portionSum]; unfold tripleAvg
    rw [Fintype.expect_const, Fintype.expect_const, Fintype.expect_const]
  have s2 : (∑ z : Col k, bit (freq p v a b z.1 < τ) * portion p v a b c (fun _ => 1) z) ≤ k*τ := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, ← mul_sum, sumPortion1]
    calc
      _ ≤ ∑ _c₁ : Fin k, τ := by
        apply sum_le_sum; intro c₁ _
        by_cases h : freq p v a b c₁ < τ
        · rw [Links.on h, one_mul]; exact h.le
        · rw [off h, zero_mul]; exact hτ
      _ = k*τ := by simp
  have s3 : (∑ z : Col k, bit (freq p v b c z.2.1 < τ) * portion p v a b c (fun _ => 1) z) ≤ k*τ := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    rw [sum_comm]
    simp_rw [← mul_sum, sumPortion2]
    calc
      _ ≤ ∑ _c₂ : Fin k, τ := by
        apply sum_le_sum; intro c₂ _
        by_cases h : freq p v b c c₂ < τ
        · rw [Links.on h, one_mul]; exact h.le
        · rw [off h, zero_mul]; exact hτ
      _ = k*τ := by simp
  have s4 : (∑ z : Col k, bit (freq p v a c z.2.2 < τ) * portion p v a b c (fun _ => 1) z) ≤ k*τ := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    calc
      _ = ∑ c₁ : Fin k, ∑ c₃ : Fin k, ∑ c₂ : Fin k,
            bit (freq p v a c c₃ < τ) * portion p v a b c (fun _ => 1) (c₁,c₂,c₃) :=
        sum_congr rfl fun _ _ => sum_comm
      _ = ∑ c₃ : Fin k, ∑ c₁ : Fin k, ∑ c₂ : Fin k,
            bit (freq p v a c c₃ < τ) * portion p v a b c (fun _ => 1) (c₁,c₂,c₃) := sum_comm
      _ = ∑ c₃ : Fin k, bit (freq p v a c c₃ < τ) *
            ∑ c₁ : Fin k, ∑ c₂ : Fin k, portion p v a b c (fun _ => 1) (c₁,c₂,c₃) := by
        simp_rw [← mul_sum]
      _ ≤ ∑ _c₃ : Fin k, τ := by
        simp_rw [sumPortion3]
        apply sum_le_sum; intro c₃ _
        by_cases h : freq p v a c c₃ < τ
        · rw [Links.on h, one_mul]; exact h.le
        · rw [off h, zero_mul]; exact hτ
      _ = k*τ := by simp
  have sc : 2 * ((Fintype.card (Col k) : ℝ) * r) = 2*(k:ℝ)^3*r := by
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]; ring
  have hpe : (∑ z : Col k, portion p v a b c (errFn E p G) z) = tripleAvg v a b c (errFn E p G) :=
    portionSum p v a b c (errFn E p G)
  rw [s1, mul_one, hpe, sc] at H
  change _ ≤ keepMass E p v G ρ τ θ a b c + _ + _ + _ + _ + _ + _ at H
  linarith

lemma tinyTripleAvg {v : Fin n → Fin j} {a b c : Fin j}
    [Nonempty (Block v a)] [Nonempty (Block v b)] [Nonempty (Block v c)]
    {E : Edges n} {G : Triple (Fin n) → ℝ} {ξ : ℝ} (h : tiny (host E) G ξ) :
    |tripleAvg v a b c (host E) - tripleAvg v a b c G| ≤
      ξ / (prob v a * prob v b * prob v c) := by
  classical
  let t : Fin 3 → Pair n → Bool :=
    ![fun u => decide (v u.1 = a ∧ v u.2 = b),
      fun u => decide (v u.1 = b ∧ v u.2 = c),
      fun u => decide (v u.1 = a ∧ v u.2 = c)]
  have H := h t
  have ht (x : Triple (Fin n)) :
      (∀ i, t i (triad x i) = true) ↔ v x.1 = a ∧ v x.2.1 = b ∧ v x.2.2 = c := by
    constructor
    · intro hi
      have h0 := hi 0; have h1 := hi 1
      simp only [t, triad, Matrix.cons_val_zero, Matrix.cons_val_one, decide_eq_true_eq] at h0 h1
      exact ⟨h0.1, h0.2, h1.2⟩
    · rintro ⟨h1,h2,h3⟩ i
      fin_cases i <;> simp [t, triad, h1, h2, h3]
  have eq : (𝔼 x : Triple (Fin n), if ∀ i, t i (triad x i) then host E x - G x else 0) =
      prob v a * prob v b * prob v c * (tripleAvg v a b c (host E) - tripleAvg v a b c G) := by
    rw [avgProd]
    simp only [avgProd, ht]
    have eq1 (x y z : Fin n) :
        (if v x = a ∧ v y = b ∧ v z = c then host E (x,y,z) - G (x,y,z) else 0) =
        if v x = a then if v y = b then if v z = c then host E (x,y,z) - G (x,y,z) else 0 else 0 else 0 := by
      split_ifs <;> tauto
    simp_rw [eq1]
    have step3 (x y : Fin n) :
        (𝔼 z, if v x = a then if v y = b then if v z = c then host E (x,y,z) - G (x,y,z) else 0 else 0 else 0) =
        if v x = a then if v y = b then prob v c * 𝔼 z : Block v c, (host E (x,y,z) - G (x,y,z)) else 0 else 0 := by
      split_ifs
      · exact restrictAvg v c (fun z => host E (x,y,z) - G (x,y,z))
      · simp
      · simp
    simp_rw [step3]
    have step2 (x : Fin n) :
        (𝔼 y, if v x = a then if v y = b then prob v c * 𝔼 z : Block v c, (host E (x,y,z) - G (x,y,z)) else 0 else 0) =
        if v x = a then prob v b * 𝔼 y : Block v b, prob v c * 𝔼 z : Block v c, (host E (x,y,z) - G (x,y,z)) else 0 := by
      split_ifs
      · exact restrictAvg v b (fun y => prob v c * 𝔼 z : Block v c, (host E (x,y,z) - G (x,y,z)))
      · simp
    simp_rw [step2]
    rw [restrictAvg]
    unfold tripleAvg
    simp only [expect_sub_distrib, ← mul_expect]
    ring
  rw [eq, abs_mul, abs_of_nonneg (mul_nonneg (mul_nonneg (probNN v a) (probNN v b)) (probNN v c))] at H
  have ha : 0 < prob v a := by
    unfold prob
    have hn : 0 < Fintype.card (Fin n) := Fintype.card_pos_iff.mpr ⟨(Classical.arbitrary (Block v a)).val⟩
    exact div_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr hn)
  have hb : 0 < prob v b := by
    unfold prob
    have hn : 0 < Fintype.card (Fin n) := Fintype.card_pos_iff.mpr ⟨(Classical.arbitrary (Block v b)).val⟩
    exact div_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr hn)
  have hc : 0 < prob v c := by
    unfold prob
    have hn : 0 < Fintype.card (Fin n) := Fintype.card_pos_iff.mpr ⟨(Classical.arbitrary (Block v c)).val⟩
    exact div_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr hn)
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact H

lemma tripleAvgHostLe {v : Fin n → Fin j} {a b c : Fin j}
    [Nonempty (Block v a)] [Nonempty (Block v b)] [Nonempty (Block v c)]
    (E : Edges n) (p : Pair n → Fin k)
    (G : Triple (Fin n) → ℝ) {ρ τ θ r ξ : ℝ} (hρ : 0 ≤ ρ) (hτ : 0 ≤ τ) (hθ : 0 < θ) (hr : 0 ≤ r)
    (hab : clean p v r a b) (hbc : clean p v r b c) (hf : tiny (host E) G ξ) :
    tripleAvg v a b c (host E) ≤
      keepMass E p v G ρ τ θ a b c + 3*ρ + 3*k*τ +
        (1 + 1/θ) * tripleAvg v a b c (errFn E p G) + 2*(k:ℝ)^3*r +
        ξ / (prob v a * prob v b * prob v c) := by
  have h1 := (le_abs_self _).trans (tinyTripleAvg (v := v) (a := a) (b := b) (c := c) hf)
  have h2 : tripleAvg v a b c G - tripleAvg v a b c (model (host E) p) ≤
      tripleAvg v a b c (errFn E p G) := by
    unfold tripleAvg errFn
    simp only [← expect_sub_distrib]
    exact expect_le_expect fun _ _ => expect_le_expect fun _ _ => expect_le_expect fun _ _ =>
      le_abs_self _
  have h3 := tripleAvgModelLe (v := v) (a := a) (b := b) (c := c) E p G hρ hτ hθ hr hab hbc
  linarith

lemma tripleAvgHostSwap12 (E : Edges n) (v : Fin n → Fin j) (a b c : Fin j) :
    tripleAvg v a b c (host E) = tripleAvg v b a c (host E) := by
  unfold tripleAvg host
  rw [expect_comm]
  refine expect_congr rfl fun y _ => expect_congr rfl fun x _ => expect_congr rfl fun z _ => ?_
  have e : ({x.val, y.val, z.val} : Finset (Fin n)) = {y.val, x.val, z.val} := by ext; simp; tauto
  rw [e]

lemma tripleAvgHostSwap23 (E : Edges n) (v : Fin n → Fin j) (a b c : Fin j) :
    tripleAvg v a b c (host E) = tripleAvg v a c b (host E) := by
  unfold tripleAvg host
  refine expect_congr rfl fun x _ => ?_
  rw [expect_comm]
  refine expect_congr rfl fun z _ => expect_congr rfl fun y _ => ?_
  have e : ({x.val, y.val, z.val} : Finset (Fin n)) = {x.val, z.val, y.val} := by ext; simp; tauto
  rw [e]

lemma tripleAvgHostPerm (E : Edges n) (v : Fin n → Fin j) {a b c a' b' c' : Fin j}
    (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c)
    (he : ({a,b,c} : Finset (Fin j)) = {a',b',c'})
    (h1' : a' ≠ b') (h2' : a' ≠ c') (h3' : b' ≠ c') :
    tripleAvg v a b c (host E) = tripleAvg v a' b' c' (host E) := by
  have ha : a ∈ ({a',b',c'} : Finset _) := he ▸ by simp
  have hb : b ∈ ({a',b',c'} : Finset _) := he ▸ by simp
  have hc : c ∈ ({a',b',c'} : Finset _) := he ▸ by simp
  simp only [mem_insert, mem_singleton] at ha hb hc
  rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;> rcases hc with rfl|rfl|rfl <;>
    try (first | exact (h1 rfl).elim | exact (h2 rfl).elim | exact (h3 rfl).elim |
                 exact (h1' rfl).elim | exact (h2' rfl).elim | exact (h3' rfl).elim)
  · rfl
  · exact tripleAvgHostSwap23 E v _ _ _
  · exact tripleAvgHostSwap12 E v _ _ _
  · rw [tripleAvgHostSwap23, tripleAvgHostSwap12]
  · rw [tripleAvgHostSwap12, tripleAvgHostSwap23]
  · rw [tripleAvgHostSwap12, tripleAvgHostSwap23, tripleAvgHostSwap12]

def modPart (B₀ : ℕ) [NeZero B₀] (n : ℕ) (x : Fin n) : Fin B₀ :=
  ⟨x.val % B₀, Nat.mod_lt _ (NeZero.pos B₀)⟩

lemma modPartProb (B₀ : ℕ) [NeZero B₀] {n : ℕ} (hn : B₀ ≤ n) (c : Fin B₀) :
    prob (modPart B₀ n) c ≤ 2 / (B₀ : ℝ) := by
  have hB : 0 < B₀ := NeZero.pos B₀
  have hn0 : 0 < n := lt_of_lt_of_le hB hn
  have hcard : Fintype.card (Block (modPart B₀ n) c) ≤ n / B₀ + 1 := by
    let f : Block (modPart B₀ n) c → Fin (n / B₀ + 1) :=
      fun x => ⟨x.val.val / B₀, Nat.lt_succ_of_le (Nat.div_le_div_right x.val.isLt.le)⟩
    have hf : Function.Injective f := by
      intro x y hxy
      have hdiv : x.val.val / B₀ = y.val.val / B₀ := congrArg Fin.val hxy
      have hmod : x.val.val % B₀ = y.val.val % B₀ :=
        congrArg Fin.val ((label x).trans (label y).symm)
      apply Subtype.ext; apply Fin.ext
      rw [← Nat.div_add_mod x.val.val B₀, ← Nat.div_add_mod y.val.val B₀, hdiv, hmod]
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective f hf
  unfold prob
  rw [Fintype.card_fin, div_le_div_iff₀ (Nat.cast_pos.mpr hn0) (Nat.cast_pos.mpr hB)]
  have h1 : (Fintype.card (Block (modPart B₀ n) c) : ℝ) ≤ (n / B₀ : ℕ) + 1 := by exact_mod_cast hcard
  have h2 : ((n / B₀ : ℕ) : ℝ) * B₀ ≤ n := by exact_mod_cast Nat.div_mul_le_self n B₀
  have h3 : (B₀ : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith

lemma refineProb {B₀ : ℕ} {v₀ : Fin n → Fin B₀} {v : Fin n → Fin j} (h : refines v₀ v) (a : Fin j) :
    ∃ c : Fin B₀, prob v a ≤ prob v₀ c := by
  obtain ⟨r, hr⟩ := h
  refine ⟨r a, ?_⟩
  unfold prob
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hsub : (univ.filter fun x => v x = a) ⊆ univ.filter fun x => v₀ x = r a := by
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _, (hr x).symm.trans (congrArg r (mem_filter.mp hx).2)⟩
  simp only [Block, Fintype.card_coe]
  exact_mod_cast card_le_card hsub

lemma avgTripleAvg (v : Fin n → Fin j) (F : Triple (Fin n) → ℝ) :
    (𝔼 x₁ : Fin n, 𝔼 x₂ : Fin n, 𝔼 x₃ : Fin n, tripleAvg v (v x₁) (v x₂) (v x₃) F) =
      𝔼 x : Triple (Fin n), F x := by
  conv_rhs => rw [avgProd]; simp only [avgProd]
  rw [labelsAvg v (fun a => 𝔼 x₂, 𝔼 x₃, tripleAvg v a (v x₂) (v x₃) F)]
  simp_rw [fun a => labelsAvg v (fun b => 𝔼 x₃, tripleAvg v a b (v x₃) F),
    fun a b => labelsAvg v (fun c => tripleAvg v a b c F)]
  rw [byBlocks v (fun x => 𝔼 y, 𝔼 z, F (x,y,z))]
  apply sum_congr rfl; intro a _
  congr 1
  simp_rw [fun x : Block v a => byBlocks v (fun y => 𝔼 z, F (x,y,z)),
    fun (x : Block v a) (b : Fin j) (y : Block v b) => byBlocks v (fun z => F (x,y,z))]
  unfold tripleAvg
  rw [expect_sum_comm]
  apply sum_congr rfl; intro b _
  rw [← mul_expect]
  congr 1
  simp only [expect_sum_comm]
  apply sum_congr rfl; intro c _
  simp only [← mul_expect]

set_option maxHeartbeats 1000000 in
lemma pickClusters [NeZero n] [NeZero k] {m B₀ : ℕ}
    {v₀ : Fin n → Fin B₀} {p : Pair n → Fin k} {v : Fin n → Fin j}
    {G : Triple (Fin n) → ℝ} {E : Edges n}
    {η r σ γ δ : ℝ} (hr : 0 < r) (hγ : 0 < γ) (hσ : 0 ≤ σ)
    (href : refines v₀ v) (hB : ∀ c, prob v₀ c ≤ 2 / (B₀ : ℝ))
    (hcuts : pairCuts p v η)
    (herr : (𝔼 x, errFn E p G x) ≤ δ)
    (hsum : (m : ℝ)^2 * (2 / B₀) + m * j * σ + (m : ℝ)^2 * (η * k / r) + (m : ℝ)^3 * (δ / γ) < 1) :
    ∃ u : Fin m ↪ Fin j,
      (∀ i, σ ≤ prob v (u i)) ∧
      (∀ i₁ i₂, i₁ ≠ i₂ → clean p v (2*r) (u i₁) (u i₂)) ∧
      (∀ i₁ i₂ i₃, i₁ ≠ i₂ → i₁ ≠ i₃ → i₂ ≠ i₃ →
        tripleAvg v (u i₁) (u i₂) (u i₃) (errFn E p G) ≤ γ) := by
  classical
  let B1 (x : Fin m → Fin n) := ∑ i₁ : Fin m, ∑ i₂ : Fin m, bit (i₁ ≠ i₂ ∧ v (x i₁) = v (x i₂))
  let B2 (x : Fin m → Fin n) := ∑ i : Fin m, bit (prob v (v (x i)) < σ)
  let B3 (x : Fin m → Fin n) := ∑ i₁ : Fin m, ∑ i₂ : Fin m, bit (i₁ ≠ i₂ ∧ ¬ clean p v (2*r) (v (x i₁)) (v (x i₂)))
  let B4 (x : Fin m → Fin n) := ∑ i₁ : Fin m, ∑ i₂ : Fin m, ∑ i₃ : Fin m,
    bit (i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃ ∧ γ < tripleAvg v (v (x i₁)) (v (x i₂)) (v (x i₃)) (errFn E p G))
  have hE1 : (𝔼 x : Fin m → Fin n, B1 x) ≤ (m : ℝ)^2 * (2 / B₀) := by
    unfold B1
    simp only [expect_sum_comm]
    calc
      _ ≤ ∑ _i₁ : Fin m, ∑ _i₂ : Fin m, (2 / (B₀ : ℝ)) := by
        apply sum_le_sum; intro i₁ _
        apply sum_le_sum; intro i₂ _
        by_cases hne : i₁ = i₂
        · subst hne
          simp only [ne_eq, not_true_eq_false, false_and, bit, ite_false, expect_const_zero]
          positivity
        · simp only [hne, ne_eq, not_false_eq_true, true_and]
          rw [resample i₁]
          simp_rw [Function.update_self, Function.update_of_ne (Ne.symm hne)]
          rw [show (𝔼 a : Fin n, 𝔼 q : Fin m → Fin n, bit (v a = v (q i₂))) =
              𝔼 a : Fin n, 𝔼 b : Fin n, bit (v a = v b) from
            expect_congr rfl fun a _ => by
              rw [resample i₂]
              simp_rw [Function.update_self, Fintype.expect_const]]
          rw [labelsAvg v (fun a => 𝔼 y, bit (a = v y))]
          simp_rw [fun a => labelsAvg v (fun b => bit (a = b))]
          have hpair (a : Fin j) : (∑ b : Fin j, prob v b * bit (a = b)) = prob v a := by
            rw [sum_eq_single a]
            · simp [bit]
            · intro b _ hba; simp [bit, Ne.symm hba]
            · simp
          simp_rw [hpair]
          have hprob (a : Fin j) : prob v a ≤ 2 / (B₀ : ℝ) := by
            obtain ⟨c, hc⟩ := refineProb href a
            exact hc.trans (hB c)
          calc
            _ ≤ ∑ a : Fin j, prob v a * (2 / (B₀ : ℝ)) :=
              sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hprob a) (probNN v a)
            _ = (∑ a : Fin j, prob v a) * (2 / (B₀ : ℝ)) := (sum_mul _ _ _).symm
            _ = 2 / (B₀ : ℝ) := by
              have h1 : (∑ a : Fin j, prob v a) = 1 := by
                have := labelsAvg v (fun _ => (1:ℝ))
                simp only [mul_one, Fintype.expect_const] at this
                exact this.symm
              rw [h1, one_mul]
      _ = (m : ℝ)^2 * (2 / B₀) := by simp [sq, mul_assoc]
  have hE2 : (𝔼 x : Fin m → Fin n, B2 x) ≤ m * j * σ := by
    unfold B2
    rw [expect_sum_comm]
    calc
      _ ≤ ∑ _i : Fin m, (j : ℝ) * σ := by
        apply sum_le_sum; intro i _
        rw [resample i]
        simp_rw [Function.update_self, Fintype.expect_const]
        rw [labelsAvg v (fun a => bit (prob v a < σ))]
        calc
          _ ≤ ∑ _a : Fin j, σ := by
            apply sum_le_sum; intro a _
            by_cases h : prob v a < σ
            · rw [Links.on h, mul_one]; exact h.le
            · rw [off h, mul_zero]; exact hσ
          _ = (j : ℝ) * σ := by simp
      _ = m * j * σ := by simp [mul_assoc]
  have hE3 : (𝔼 x : Fin m → Fin n, B3 x) ≤ (m : ℝ)^2 * (η * k / r) := by
    unfold B3
    simp only [expect_sum_comm]
    calc
      _ ≤ ∑ _i₁ : Fin m, ∑ _i₂ : Fin m, (η * k / r) := by
        apply sum_le_sum; intro i₁ _
        apply sum_le_sum; intro i₂ _
        by_cases hne : i₁ = i₂
        · subst hne
          simp only [ne_eq, not_true_eq_false, false_and, bit, ite_false, expect_const_zero]
          have h0 : 0 ≤ (𝔼 x : Fin n, 𝔼 y : Fin n, bit (¬ clean p v (2*r) (v x) (v y))) :=
            expect_nonneg fun _ _ => expect_nonneg fun _ _ => (unitBit _).1
          exact h0.trans (badPairs hcuts hr)
        · simp only [hne, ne_eq, not_false_eq_true, true_and]
          rw [resample i₁]
          simp_rw [Function.update_self, Function.update_of_ne (Ne.symm hne)]
          rw [show (𝔼 a : Fin n, 𝔼 q : Fin m → Fin n, bit (¬ clean p v (2*r) (v a) (v (q i₂)))) =
              𝔼 a : Fin n, 𝔼 b : Fin n, bit (¬ clean p v (2*r) (v a) (v b)) from
            expect_congr rfl fun a _ => by
              rw [resample i₂]
              simp_rw [Function.update_self, Fintype.expect_const]]
          exact badPairs hcuts hr
      _ = (m : ℝ)^2 * (η * k / r) := by simp [sq, mul_assoc]
  have hE4 : (𝔼 x : Fin m → Fin n, B4 x) ≤ (m : ℝ)^3 * (δ / γ) := by
    unfold B4
    simp only [expect_sum_comm]
    calc
      _ ≤ ∑ _i₁ : Fin m, ∑ _i₂ : Fin m, ∑ _i₃ : Fin m, (δ / γ) := by
        apply sum_le_sum; intro i₁ _
        apply sum_le_sum; intro i₂ _
        apply sum_le_sum; intro i₃ _
        by_cases hne : i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃
        · simp only [hne.1, hne.2.1, hne.2.2, ne_eq, not_false_eq_true, true_and]
          rw [sampleThree (V := fun _ : Fin m => Fin n) hne.1 hne.2.1 hne.2.2
            (fun a b c => bit (γ < tripleAvg v (v a) (v b) (v c) (errFn E p G)))]
          have hmarkov : (𝔼 a : Fin n, 𝔼 b : Fin n, 𝔼 c : Fin n,
              bit (γ < tripleAvg v (v a) (v b) (v c) (errFn E p G))) ≤
              (𝔼 a : Fin n, 𝔼 b : Fin n, 𝔼 c : Fin n,
                tripleAvg v (v a) (v b) (v c) (errFn E p G)) / γ := by
            rw [le_div_iff₀ hγ, expect_mul]
            apply expect_le_expect; intro a _
            rw [expect_mul]
            apply expect_le_expect; intro b _
            rw [expect_mul]
            apply expect_le_expect; intro c _
            by_cases hgt : γ < tripleAvg v (v a) (v b) (v c) (errFn E p G)
            · rw [Links.on hgt, one_mul]; exact hgt.le
            · rw [off hgt, zero_mul]
              exact expect_nonneg fun _ _ => expect_nonneg fun _ _ => expect_nonneg fun _ _ =>
                abs_nonneg _
          rw [avgTripleAvg] at hmarkov
          exact hmarkov.trans (div_le_div_of_nonneg_right herr hγ.le)
        · have hfalse (x : Fin m → Fin n) :
              ¬ (i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃ ∧
                γ < tripleAvg v (v (x i₁)) (v (x i₂)) (v (x i₃)) (errFn E p G)) :=
            fun h => hne ⟨h.1, h.2.1, h.2.2.1⟩
          simp_rw [fun x => off (hfalse x), expect_const_zero]
          have hd0 : 0 ≤ δ := (expect_nonneg fun _ _ => abs_nonneg _).trans herr
          exact div_nonneg hd0 hγ.le
      _ = (m : ℝ)^3 * (δ / γ) := by simp [pow_three, mul_assoc]
  have hlt : (𝔼 x : Fin m → Fin n, (B1 x + B2 x + B3 x + B4 x)) < 1 := by
    simp only [expect_add_distrib]
    linarith
  obtain ⟨x, _, hx⟩ := exists_lt_of_expect_lt univ_nonempty hlt
  have hnn1 : 0 ≤ B1 x := sum_nonneg fun _ _ => sum_nonneg fun _ _ => (unitBit _).1
  have hnn2 : 0 ≤ B2 x := sum_nonneg fun _ _ => (unitBit _).1
  have hnn3 : 0 ≤ B3 x := sum_nonneg fun _ _ => sum_nonneg fun _ _ => (unitBit _).1
  have hnn4 : 0 ≤ B4 x := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => (unitBit _).1
  have h1 : B1 x < 1 := by linarith
  have h2 : B2 x < 1 := by linarith
  have h3 : B3 x < 1 := by linarith
  have h4 : B4 x < 1 := by linarith
  have hinj : Function.Injective (fun i => v (x i)) := by
    intro i₁ i₂ heq
    by_contra hne
    have hge : (1 : ℝ) ≤ B1 x := by
      have hm1 := single_le_sum (f := fun i₂ => bit (i₁ ≠ i₂ ∧ v (x i₁) = v (x i₂)))
        (fun _ _ => (unitBit _).1) (mem_univ i₂)
      have hm2 := single_le_sum (f := fun i₁ => ∑ i₂, bit (i₁ ≠ i₂ ∧ v (x i₁) = v (x i₂)))
        (fun _ _ => sum_nonneg fun _ _ => (unitBit _).1) (mem_univ i₁)
      rw [Links.on ⟨hne, heq⟩] at hm1
      exact hm1.trans hm2
    linarith
  refine ⟨⟨fun i => v (x i), hinj⟩, ?_, ?_, ?_⟩
  · intro i
    by_contra! hlt'
    change prob v (v (x i)) < σ at hlt'
    have hge : (1 : ℝ) ≤ B2 x := by
      have hm := single_le_sum (f := fun i => bit (prob v (v (x i)) < σ))
        (fun _ _ => (unitBit _).1) (mem_univ i)
      rw [Links.on hlt'] at hm
      exact hm
    linarith
  · intro i₁ i₂ hne
    by_contra hnc
    have hge : (1 : ℝ) ≤ B3 x := by
      have hm1 := single_le_sum (f := fun i₂ => bit (i₁ ≠ i₂ ∧ ¬ clean p v (2*r) (v (x i₁)) (v (x i₂))))
        (fun _ _ => (unitBit _).1) (mem_univ i₂)
      have hm2 := single_le_sum (f := fun i₁ => ∑ i₂, bit (i₁ ≠ i₂ ∧ ¬ clean p v (2*r) (v (x i₁)) (v (x i₂))))
        (fun _ _ => sum_nonneg fun _ _ => (unitBit _).1) (mem_univ i₁)
      rw [Links.on ⟨hne, hnc⟩] at hm1
      exact hm1.trans hm2
    linarith
  · intro i₁ i₂ i₃ h12 h13 h23
    by_contra! hgt
    have hge : (1 : ℝ) ≤ B4 x := by
      have hm1 := single_le_sum (f := fun i₃ => bit (i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃ ∧
          γ < tripleAvg v (v (x i₁)) (v (x i₂)) (v (x i₃)) (errFn E p G)))
        (fun _ _ => (unitBit _).1) (mem_univ i₃)
      have hm2 := single_le_sum (f := fun i₂ => ∑ i₃, bit (i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃ ∧
          γ < tripleAvg v (v (x i₁)) (v (x i₂)) (v (x i₃)) (errFn E p G)))
        (fun _ _ => sum_nonneg fun _ _ => (unitBit _).1) (mem_univ i₂)
      have hm3 := single_le_sum (f := fun i₁ => ∑ i₂, ∑ i₃, bit (i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃ ∧
          γ < tripleAvg v (v (x i₁)) (v (x i₂)) (v (x i₃)) (errFn E p G)))
        (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => (unitBit _).1) (mem_univ i₁)
      rw [Links.on ⟨h12, h13, h23, hgt⟩] at hm1
      exact hm1.trans (hm2.trans hm3)
    linarith

end
end Tight.Reg

namespace Tight.Reg
open Finset Function Links OMA.S_arxiv_2112_01385
open scoped BigOperators Classical
noncomputable section

abbrev WBlock {n j m : ℕ} (v : Fin n → Fin j) (u : Fin m ↪ Fin j) (i : Pair m) :=
  Block v (u i.1) × Block v (u i.2)

def RKeep {n j k m : ℕ} (E : Edges n) (p : Pair n → Fin k) (v : Fin n → Fin j)
    (G : Triple (Fin n) → ℝ) (ρ τ θ : ℝ) (u : Fin m ↪ Fin j) : Triads (WBlock v u) :=
  fun a b c x y z =>
    keep E p v G ρ τ θ (u a) (u b) (u c)
      (p (x.1.val, x.2.val), p (y.1.val, y.2.val), p (z.1.val, z.2.val))

lemma blockNonempty {n j : ℕ} [NeZero n] {v : Fin n → Fin j} {a : Fin j} {σ : ℝ}
    (hσ : 0 < σ) (h : σ ≤ prob v a) : Nonempty (Block v a) := by
  have hp : 0 < prob v a := lt_of_lt_of_le hσ h
  unfold prob at hp
  have hn : 0 < (Fintype.card (Fin n) : ℝ) := by
    rw [Fintype.card_fin]; exact Nat.cast_pos.mpr (NeZero.pos n)
  have hc : 0 < (Fintype.card (Block v a) : ℝ) := by
    by_contra! hle
    have : (Fintype.card (Block v a) : ℝ) / Fintype.card (Fin n) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hle hn.le
    linarith
  exact Fintype.card_pos_iff.mp (Nat.cast_pos.mp hc)

lemma windowTriple {l n j k m : ℕ} {E : Edges n} {p : Pair n → Fin k} {v : Fin n → Fin j}
    {G : Triple (Fin n) → ℝ} {ρ τ θ : ℝ} {u : Fin m ↪ Fin j}
    {q : ∀ i, WBlock v u i} {w : Fin l ↪ Fin m} {i : Fin l}
    (hw : window w i ∈ projection (RKeep E p v G ρ τ θ u) q) :
    ∃ α β γ : Fin l, positions i = {α, β, γ} ∧ w α < w β ∧ w β < w γ ∧
      keep E p v G ρ τ θ (u (w α)) (u (w β)) (u (w γ))
        (p ((q (w α, w β)).1.val, (q (w α, w β)).2.val),
         p ((q (w β, w γ)).1.val, (q (w β, w γ)).2.val),
         p ((q (w α, w γ)).1.val, (q (w α, w γ)).2.val)) := by
  classical
  obtain ⟨hmem, hreal⟩ := mem_filter.mp hw
  have h3 : (window w i).card = 3 := (mem_powersetCard.mp hmem).2
  unfold realizes at hreal
  rw [dif_pos h3] at hreal
  let s := (sortedExists h3).choose
  have hs : sorted (window w i) s := (sortedExists h3).choose_spec
  have hwimg : (positions i).image w = window w i := by simp [window, positions]
  have hs1 : s.1 ∈ (positions i).image w := by rw [hwimg, hs.2.2]; simp
  have hs2 : s.2.1 ∈ (positions i).image w := by rw [hwimg, hs.2.2]; simp
  have hs3 : s.2.2 ∈ (positions i).image w := by rw [hwimg, hs.2.2]; simp
  obtain ⟨α, _, hα⟩ := mem_image.mp hs1
  obtain ⟨β, _, hβ⟩ := mem_image.mp hs2
  obtain ⟨γ, _, hγ⟩ := mem_image.mp hs3
  refine ⟨α, β, γ, ?_, ?_, ?_, ?_⟩
  · ext x
    rw [← w.injective.mem_finset_image, hwimg, hs.2.2, ← hα, ← hβ, ← hγ]
    simp [w.injective.eq_iff]
  · rw [hα, hβ]; exact hs.1
  · rw [hβ, hγ]; exact hs.2.1
  · change RKeep E p v G ρ τ θ u s.1 s.2.1 s.2.2 (q (s.1, s.2.1)) (q (s.2.1, s.2.2)) (q (s.1, s.2.2)) at hreal
    rw [← hα, ← hβ, ← hγ] at hreal
    exact hreal

lemma errFnUnit {n k : ℕ} (E : Edges n) (p : Pair n → Fin k) {G : Triple (Fin n) → ℝ}
    (hG : ∀ x, unitVal (G x)) (x : Triple (Fin n)) : unitVal (errFn E p G x) := by
  unfold errFn
  have hm : unitVal (model (host E) p x) := by
    rw [modelEq]; exact densityUnit E p _
  have hg := hG x
  refine ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [hg.1, hm.2], by linarith [hg.2, hm.1]⟩⟩

set_option maxHeartbeats 1200000 in
lemma supportsOfClusters {l n j k m : ℕ} [NeZero n] (hl : 5 ≤ l)
    {E : Edges n} {p : Pair n → Fin k} {v : Fin n → Fin j}
    {G : Triple (Fin n) → ℝ} {u : Fin m ↪ Fin j}
    {ρ τ θ σ rc ξ : ℝ}
    (hG : ∀ x, unitVal (G x))
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hθ : θ ≤ ρ^(l+1) / 4)
    (hσ0 : 0 < σ) (hσ : ∀ a, σ ≤ prob v (u a))
    (hclean : ∀ a b, a ≠ b → clean p v rc (u a) (u b))
    (hrc : (l : ℝ)^2 * rc ≤ (ρ^(l+1) / 4) * τ^(l^2))
    (hξ : tiny (host E) G ξ)
    (hξle : ξ ≤ ρ^(l+1) * (τ^(l^2) * σ^l / 2)) :
    supports l E (RKeep E p v G ρ τ θ u) := by
  have : ∀ a : Fin m, Nonempty (Block v (u a)) := fun a => blockNonempty hσ0 (hσ a)
  intro q w hw
  let col (a b : Fin m) : Fin k := p ((q (a,b)).1.val, (q (a,b)).2.val)
  let V (r : Fin l) : Type := Block v (u (w r))
  have : ∀ r : Fin l, Nonempty (V r) := fun r => inferInstanceAs (Nonempty (Block v (u (w r))))
  have embInj (y : Draw V) : Injective (fun r => (y r).val) := by
    intro r₁ r₂ h
    have hv : u (w r₁) = u (w r₂) := (label (y r₁)).symm.trans ((congrArg v h).trans (label (y r₂)))
    exact w.injective (u.injective hv)
  let embFun (y : Draw V) : Fin l ↪ Fin n := ⟨fun r => (y r).val, embInj y⟩
  have hembInj : Injective embFun := by
    intro y₁ y₂ h
    funext r
    exact Subtype.ext (congrFun (congrArg DFunLike.coe h) r)
  let emb : Draw V ↪ (Fin l ↪ Fin n) := ⟨embFun, hembInj⟩
  let Ecyc : Finset (Pair l) :=
    univ.filter fun e => w e.1 < w e.2 ∧ ∃ i : Fin l, e.1 ∈ positions i ∧ e.2 ∈ positions i
  let good (y : Draw V) : Prop := ∀ e ∈ Ecyc, p ((y e.1).val, (y e.2).val) = col (w e.1) (w e.2)
  let S : Finset (Draw V) := univ.filter good
  let T : Copies l n := S.image emb
  let f : Kern V := fun e x y => matchColor p v (u (w e.1)) (u (w e.2)) (col (w e.1) (w e.2)) x y
  let mf : Pair l → ℝ := fun e => freq p v (u (w e.1)) (u (w e.2)) (col (w e.1) (w e.2))
  have hfreq : ∀ e ∈ Ecyc, τ ≤ mf e := by
    intro e he
    obtain ⟨hlt, i, h1, h2⟩ := (mem_filter.mp he).2
    obtain ⟨α, β, γ, hpos, hab, hbc, hkeep⟩ := windowTriple (hw i)
    rw [hpos] at h1 h2
    simp only [mem_insert, mem_singleton] at h1 h2
    have h12 : (e.1 = α ∧ e.2 = β) ∨ (e.1 = β ∧ e.2 = γ) ∨ (e.1 = α ∧ e.2 = γ) := by
      rcases h1 with h1|h1|h1 <;> rcases h2 with h2|h2|h2
      · rw [h1, h2] at hlt; exact (lt_irrefl _ hlt).elim
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr (Or.inr ⟨h1, h2⟩)
      · rw [h1, h2] at hlt; exact (lt_asymm hab hlt).elim
      · rw [h1, h2] at hlt; exact (lt_irrefl _ hlt).elim
      · exact Or.inr (Or.inl ⟨h1, h2⟩)
      · rw [h1, h2] at hlt; exact (lt_asymm (hab.trans hbc) hlt).elim
      · rw [h1, h2] at hlt; exact (lt_asymm hbc hlt).elim
      · rw [h1, h2] at hlt; exact (lt_irrefl _ hlt).elim
    rcases h12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hkeep.2.1
    · exact hkeep.2.2.1
    · exact hkeep.2.2.2.1
  have hEcycCard : Ecyc.card ≤ l^2 := by
    have := card_le_univ Ecyc
    simpa [Fintype.card_prod, Fintype.card_fin, sq] using this
  have hMprod : τ^(l^2) ≤ ∏ e ∈ Ecyc, mf e := by
    have h1 : τ^Ecyc.card ≤ ∏ e ∈ Ecyc, mf e := by
      calc
        τ^Ecyc.card = ∏ _e ∈ Ecyc, τ := by simp
        _ ≤ ∏ e ∈ Ecyc, mf e := prod_le_prod (fun _ _ => hτ0.le) hfreq
    exact (pow_le_pow_of_le_one hτ0.le hτ1 hEcycCard).trans h1
  have hmaskGood (y : Draw V) : mask f Ecyc y = bit (good y) := by
    by_cases hy : good y
    · rw [Links.on hy]
      unfold mask
      exact prod_eq_one fun e he => by
        simp only [f, matchColor]
        exact Links.on (hy e he)
    · rw [off hy]
      unfold good at hy
      push Not at hy
      obtain ⟨e, he, hne⟩ := hy
      exact prod_eq_zero he (by simp only [f, matchColor]; exact off hne)
  have hTcard : (T.card : ℝ) / Fintype.card (Draw V) = 𝔼 y : Draw V, mask f Ecyc y := by
    rw [card_image_of_injective _ emb.injective]
    simp_rw [hmaskGood, Fintype.expect_eq_sum_div_card]
    congr 1
    unfold S
    rw [← sum_boole]
    refine sum_congr rfl fun y _ => ?_
    by_cases hy : good y
    · rw [Links.on hy]; exact if_pos hy
    · rw [off hy]; exact if_neg hy
  have hcount1 : |(𝔼 y : Draw V, mask f Ecyc y * (1:ℝ)) - (∏ e ∈ Ecyc, mf e) * (𝔼 _y : Draw V, (1:ℝ))| ≤
      Ecyc.card * rc := by
    apply graphCount f mf (fun _ => 1) Ecyc
    intro e he
    have hlt : w e.1 < w e.2 := (mem_filter.mp he).2.1
    have hne : e.1 ≠ e.2 := fun h => (lt_irrefl _ (h ▸ hlt))
    refine ⟨hne, fun hrev => lt_asymm hlt (mem_filter.mp hrev).2.1,
      fun _ _ => unitBit _, freqUnit p v _ _ _,
      hclean (w e.1) (w e.2) (w.injective.ne hne) _,
      sepOf hne (fun _ => by simp [unitVal]) (Or.inl fun _ _ => rfl)⟩
  simp only [mul_one, Fintype.expect_const] at hcount1
  have hrcNN : 0 ≤ rc := by
    have h0 := (abs_nonneg _).trans hcount1
    by_cases he : Ecyc.card = 0
    · have := hclean (w ⟨0, by omega⟩) (w ⟨1, by omega⟩) (w.injective.ne (by simp))
        (p ((Classical.arbitrary (Fin n)), (Classical.arbitrary (Fin n))))
        (fun _ => True) (fun _ => True)
      exact (abs_nonneg _).trans this
    · exact nonneg_of_mul_nonneg_right h0 (Nat.cast_pos.mpr (Nat.pos_of_ne_zero he))
  have hErc : (Ecyc.card : ℝ) * rc ≤ (ρ^(l+1) / 4) * τ^(l^2) :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hEcycCard : (Ecyc.card : ℝ) ≤ (l : ℝ)^2) hrcNN).trans hrc
  have hρpow : ρ^(l+1) ≤ 1 := pow_le_one₀ hρ0.le hρ1
  have havgLo : (∏ e ∈ Ecyc, mf e) / 2 ≤ 𝔼 y : Draw V, mask f Ecyc y := by
    have h1 := (abs_le.mp hcount1).1
    have h2 : (ρ^(l+1) / 4) * τ^(l^2) ≤ (∏ e ∈ Ecyc, mf e) / 2 := by
      have hτp : 0 ≤ τ^(l^2) := pow_nonneg hτ0.le _
      have h3 : (ρ^(l+1) / 4) * τ^(l^2) ≤ (1 / 2) * τ^(l^2) :=
        mul_le_mul_of_nonneg_right (by linarith) hτp
      linarith [mul_le_mul_of_nonneg_left hMprod (by norm_num : (0:ℝ) ≤ 1/2)]
    linarith
  have hcardVpos : 0 < (Fintype.card (Draw V) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hTlo : ((∏ e ∈ Ecyc, mf e) / 2) * Fintype.card (Draw V) ≤ T.card := by
    rw [← le_div_iff₀ hcardVpos, hTcard]
    exact havgLo
  have hTne : T.Nonempty := by
    have hMpos : 0 < ∏ e ∈ Ecyc, mf e := lt_of_lt_of_le (pow_pos hτ0 _) hMprod
    have hpos : 0 < (T.card : ℝ) := lt_of_lt_of_le (mul_pos (div_pos hMpos two_pos) hcardVpos) hTlo
    exact card_pos.mp (Nat.cast_pos.mp hpos)
  have hcardVlo : (σ * (n : ℝ))^l ≤ Fintype.card (Draw V) := by
    rw [Fintype.card_pi, Nat.cast_prod]
    calc
      (σ * (n : ℝ))^l = ∏ _r : Fin l, (σ * (n : ℝ)) := by simp
      _ ≤ ∏ r : Fin l, (Fintype.card (V r) : ℝ) := by
        apply prod_le_prod (fun _ _ => by positivity)
        intro r _
        have hr := hσ (w r)
        unfold prob at hr
        rw [Fintype.card_fin, le_div_iff₀ (Nat.cast_pos.mpr (NeZero.pos n))] at hr
        exact hr
  refine ⟨T, ρ, hTne, hρ0, hρ1, ?_⟩
  intro i
  obtain ⟨α, β, γ, hpos, hab, hbc, hkeep⟩ := windowTriple (hw i)
  have hac : w α < w γ := hab.trans hbc
  have hαβ : α ≠ β := fun h => (lt_irrefl _ (h ▸ hab))
  have hβγ : β ≠ γ := fun h => (lt_irrefl _ (h ▸ hbc))
  have hαγ : α ≠ γ := fun h => (lt_irrefl _ (h ▸ hac))
  have hαmem : α ∈ positions i := by rw [hpos]; simp
  have hβmem : β ∈ positions i := by rw [hpos]; simp
  have hγmem : γ ∈ positions i := by rw [hpos]; simp
  have habE : (α, β) ∈ Ecyc := mem_filter.mpr ⟨mem_univ _, hab, i, hαmem, hβmem⟩
  have hbcE : (β, γ) ∈ Ecyc := mem_filter.mpr ⟨mem_univ _, hbc, i, hβmem, hγmem⟩
  have hacE : (α, γ) ∈ Ecyc := mem_filter.mpr ⟨mem_univ _, hac, i, hαmem, hγmem⟩
  let zᵢ : Col k := (col (w α) (w β), col (w β) (w γ), col (w α) (w γ))
  let dᵢ : ℝ := density E p zᵢ
  refine relativeOfModel hpos ?_ hρ0 hkeep.1 hξ ?_ ?_
  · -- determined (slice α β γ i T ext)
    intro ext x hx
    have pick (r : Fin 3) : ∃ y ∈ S, outer i (emb y) = ext ∧ triad (inner α β γ (emb y)) r = triad x r := by
      obtain ⟨u', hu', hr⟩ := hx r
      obtain ⟨z', hz', rfl⟩ := mem_image.mp hu'
      obtain ⟨hzT, hzext⟩ := mem_filter.mp hz'
      obtain ⟨y', hy'S, rfl⟩ := mem_image.mp hzT
      exact ⟨y', hy'S, hzext, hr⟩
    obtain ⟨y₀, hy₀, ho₀, ht₀⟩ := pick 0
    obtain ⟨y₁, hy₁, ho₁, ht₁⟩ := pick 1
    obtain ⟨y₂, hy₂, ho₂, ht₂⟩ := pick 2
    change ((y₀ α).val, (y₀ β).val) = (x.1, x.2.1) at ht₀
    change ((y₁ β).val, (y₁ γ).val) = (x.2.1, x.2.2) at ht₁
    change ((y₂ α).val, (y₂ γ).val) = (x.1, x.2.2) at ht₂
    let y : Draw V := fun r => if h : r = γ then h ▸ y₁ γ else y₀ r
    have hyval0 (r : Fin l) (hr : r ≠ γ) : (y r).val = (y₀ r).val := by simp [y, hr]
    have hyval1 (r : Fin l) (hr : r ≠ α) : (y r).val = (y₁ r).val := by
      by_cases hγ' : r = γ
      · subst hγ'; simp [y]
      · rw [hyval0 r hγ']
        by_cases hβ' : r = β
        · subst hβ'; exact (congrArg Prod.snd ht₀).trans (congrArg Prod.fst ht₁).symm
        · exact agree hpos (ho₀.trans ho₁.symm) r hr hβ' hγ'
    have hyval2 (r : Fin l) (hr : r ≠ β) : (y r).val = (y₂ r).val := by
      by_cases hγ' : r = γ
      · subst hγ'
        simp only [y, dif_pos rfl]
        exact (congrArg Prod.snd ht₁).trans (congrArg Prod.snd ht₂).symm
      · rw [hyval0 r hγ']
        by_cases hα' : r = α
        · subst hα'; exact (congrArg Prod.fst ht₀).trans (congrArg Prod.fst ht₂).symm
        · exact agree hpos (ho₀.trans ho₂.symm) r hα' hr hγ'
    have hyS : y ∈ S := by
      refine mem_filter.mpr ⟨mem_univ _, fun e he => ?_⟩
      have hne : e.1 ≠ e.2 := fun h => lt_irrefl _ (h ▸ (mem_filter.mp he).2.1)
      by_cases h1 : e.1 ≠ γ ∧ e.2 ≠ γ
      · rw [hyval0 e.1 h1.1, hyval0 e.2 h1.2]; exact (mem_filter.mp hy₀).2 e he
      · by_cases h2 : e.1 ≠ α ∧ e.2 ≠ α
        · rw [hyval1 e.1 h2.1, hyval1 e.2 h2.2]; exact (mem_filter.mp hy₁).2 e he
        · have h3 : e.1 ≠ β ∧ e.2 ≠ β := by
            by_cases he1g : e.1 = γ
            · have he2a : e.2 = α := by
                by_contra hne2
                exact h2 ⟨fun h => hαγ (h.symm.trans he1g), hne2⟩
              exact ⟨he1g ▸ hβγ.symm, he2a ▸ hαβ⟩
            · have he2g : e.2 = γ := by
                by_contra hne2; exact h1 ⟨he1g, hne2⟩
              have he1a : e.1 = α := by
                by_contra hne1
                exact h2 ⟨hne1, fun h => hαγ (h.symm.trans he2g)⟩
              exact ⟨he1a ▸ hαβ, he2g ▸ hβγ.symm⟩
          rw [hyval2 e.1 h3.1, hyval2 e.2 h3.2]; exact (mem_filter.mp hy₂).2 e he
    refine mem_image.mpr ⟨emb y, mem_filter.mpr ⟨mem_image.mpr ⟨y, hyS, rfl⟩, ?_⟩, ?_⟩
    · funext j'
      have hjγ : j'.val ≠ γ := fun h => j'.property (h ▸ hγmem)
      exact (hyval0 j'.val hjγ).trans (congrFun ho₀ j')
    · apply Prod.ext
      · exact (hyval0 α hαγ).trans (congrArg Prod.fst ht₀)
      · apply Prod.ext
        · exact (hyval0 β hβγ).trans (congrArg Prod.snd ht₀)
        · exact (by simp [y] : (y γ).val = (y₁ γ).val).trans (congrArg Prod.snd ht₁)
  · -- hc : ∑ x ∈ T, |G (inner α β γ x) - dᵢ| ≤ ρ * (ρ^l * T.card)
    let Ein : Finset (Pair l) := {(α, β), (β, γ), (α, γ)}
    let Eout : Finset (Pair l) := Ecyc \ Ein
    have hEinSub : Ein ⊆ Ecyc := by
      intro e he
      simp only [Ein, mem_insert, mem_singleton] at he
      rcases he with rfl|rfl|rfl <;> assumption
    let FinFn (y : Draw V) : ℝ :=
      mask f Ein y * errFn E p G ((y α).val, (y β).val, (y γ).val)
    have hmaskSplit (y : Draw V) : mask f Ecyc y = mask f Eout y * mask f Ein y := by
      unfold mask
      rw [← prod_union disjoint_sdiff_self_left, sdiff_union_of_subset hEinSub]
    have hFinEq (y : Draw V) :
        mask f Ein y = bit (colors p ((y α).val, (y β).val, (y γ).val) = zᵢ) := by
      unfold mask Ein
      have h1 : (α, β) ∉ ({(β, γ), (α, γ)} : Finset (Pair l)) := by
        simp [Prod.mk.injEq, hαβ, hβγ]
      have h2 : (β, γ) ∉ ({(α, γ)} : Finset (Pair l)) := by
        simp [Prod.mk.injEq, hαβ.symm]
      rw [prod_insert h1, prod_insert h2, prod_singleton]
      simp only [f, matchColor, colors, zᵢ, Prod.mk.injEq, bitAnd]
    have hsumEq :
        (∑ x ∈ T, |G (inner α β γ x) - dᵢ|) =
          Fintype.card (Draw V) * (𝔼 y : Draw V, mask f Eout y * FinFn y) := by
      rw [sum_image (fun a _ b _ h => emb.injective h)]
      rw [Fintype.expect_eq_sum_div_card, mul_div_cancel₀ _ hcardVpos.ne']
      have hS : (∑ y ∈ S, |G (inner α β γ (emb y)) - dᵢ|) =
          ∑ y : Draw V, bit (good y) * errFn E p G ((y α).val, (y β).val, (y γ).val) := by
        unfold S
        rw [sum_filter]
        refine sum_congr rfl fun y _ => ?_
        by_cases hy : good y
        · rw [if_pos hy, Links.on hy, one_mul]
          unfold errFn
          have hc : colors p ((y α).val, (y β).val, (y γ).val) = zᵢ := by
            simp only [colors, zᵢ, Prod.mk.injEq]
            exact ⟨hy (α, β) habE, hy (β, γ) hbcE, hy (α, γ) hacE⟩
          rw [modelEq, hc]
          rfl
        · rw [if_neg hy, off hy, zero_mul]
      rw [hS]
      refine sum_congr rfl fun y _ => ?_
      rw [← hmaskGood y, hmaskSplit y]
      simp only [FinFn, mul_assoc]
    have hcount2 : |(𝔼 y : Draw V, mask f Eout y * FinFn y) -
        (∏ e ∈ Eout, mf e) * (𝔼 y : Draw V, FinFn y)| ≤ Eout.card * rc := by
      apply graphCount f mf FinFn Eout
      intro e he
      have heC : e ∈ Ecyc := (mem_sdiff.mp he).1
      have heN : e ∉ Ein := (mem_sdiff.mp he).2
      have hlt : w e.1 < w e.2 := (mem_filter.mp heC).2.1
      have hne : e.1 ≠ e.2 := fun h => lt_irrefl _ (h ▸ hlt)
      refine ⟨hne, fun hrev => lt_asymm hlt (mem_filter.mp (mem_sdiff.mp hrev).1).2.1,
        fun _ _ => unitBit _, freqUnit p v _ _ _,
        hclean (w e.1) (w e.2) (w.injective.ne hne) _, ?_⟩
      apply sepOf hne
      · intro y
        dsimp only [FinFn]
        rw [hFinEq y]
        exact unitMul (unitBit _) (errFnUnit E p hG _)
      · have hout : (e.1 ≠ α ∧ e.1 ≠ β ∧ e.1 ≠ γ) ∨ (e.2 ≠ α ∧ e.2 ≠ β ∧ e.2 ≠ γ) := by
          by_contra! H
          obtain ⟨h1', h2'⟩ := H
          have h1 : e.1 = α ∨ e.1 = β ∨ e.1 = γ := by tauto
          have h2 : e.2 = α ∨ e.2 = β ∨ e.2 = γ := by tauto
          rcases h1 with h1|h1|h1 <;> rcases h2 with h2|h2|h2
          · rw [h1, h2] at hlt; exact lt_irrefl _ hlt
          · exact heN (by rw [show e = (α, β) from Prod.ext h1 h2]; simp [Ein])
          · exact heN (by rw [show e = (α, γ) from Prod.ext h1 h2]; simp [Ein])
          · rw [h1, h2] at hlt; exact lt_asymm hab hlt
          · rw [h1, h2] at hlt; exact lt_irrefl _ hlt
          · exact heN (by rw [show e = (β, γ) from Prod.ext h1 h2]; simp [Ein])
          · rw [h1, h2] at hlt; exact lt_asymm hac hlt
          · rw [h1, h2] at hlt; exact lt_asymm hbc hlt
          · rw [h1, h2] at hlt; exact lt_irrefl _ hlt
        rcases hout with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
        · left; intro y a
          simp only [FinFn, hFinEq, update_of_ne ha.symm, update_of_ne hb.symm, update_of_ne hc.symm]
        · right; intro y a
          simp only [FinFn, hFinEq, update_of_ne ha.symm, update_of_ne hb.symm, update_of_ne hc.symm]
    have hEFin : (𝔼 y : Draw V, FinFn y) =
        portion p v (u (w α)) (u (w β)) (u (w γ)) (errFn E p G) zᵢ := by
      simp_rw [FinFn, hFinEq]
      exact sampleThree (V := V) hαβ hαγ hβγ
        (fun a b c => bit (colors p (a.val, b.val, c.val) = zᵢ) * errFn E p G (a.val, b.val, c.val))
    have hEinProd : (∏ e ∈ Ein, mf e) = mass3 p v (u (w α)) (u (w β)) (u (w γ)) zᵢ := by
      unfold Ein mass3
      have h1 : (α, β) ∉ ({(β, γ), (α, γ)} : Finset (Pair l)) := by
        simp [Prod.mk.injEq, hαβ, hβγ]
      have h2 : (β, γ) ∉ ({(α, γ)} : Finset (Pair l)) := by
        simp [Prod.mk.injEq, hαβ.symm]
      rw [prod_insert h1, prod_insert h2, prod_singleton]
      simp only [mf, zᵢ]; ring
    have hprodSplit : (∏ e ∈ Eout, mf e) * mass3 p v (u (w α)) (u (w β)) (u (w γ)) zᵢ =
        ∏ e ∈ Ecyc, mf e := by
      rw [← hEinProd, ← prod_union disjoint_sdiff_self_left, sdiff_union_of_subset hEinSub]
    have hEoutNN : 0 ≤ ∏ e ∈ Eout, mf e := prod_nonneg fun e _ => (freqUnit p v _ _ _).1
    have hEoutCard : Eout.card ≤ Ecyc.card := card_le_card sdiff_subset
    have hbound : (𝔼 y : Draw V, mask f Eout y * FinFn y) ≤ ρ * (ρ^l * (𝔼 y : Draw V, mask f Ecyc y)) := by
      have h1 := (abs_le.mp hcount2).2
      have h2 : (∏ e ∈ Eout, mf e) * (𝔼 y : Draw V, FinFn y) ≤ θ * (∏ e ∈ Ecyc, mf e) := by
        rw [hEFin]
        calc
          _ ≤ (∏ e ∈ Eout, mf e) * (θ * mass3 p v (u (w α)) (u (w β)) (u (w γ)) zᵢ) :=
            mul_le_mul_of_nonneg_left hkeep.2.2.2.2 hEoutNN
          _ = θ * ((∏ e ∈ Eout, mf e) * mass3 p v (u (w α)) (u (w β)) (u (w γ)) zᵢ) := by ring
          _ = θ * (∏ e ∈ Ecyc, mf e) := by rw [hprodSplit]
      have h3 : (Eout.card : ℝ) * rc ≤ (ρ^(l+1) / 4) * (∏ e ∈ Ecyc, mf e) :=
        ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hEoutCard) hrcNN).trans hErc).trans
          (mul_le_mul_of_nonneg_left hMprod (by positivity))
      have h4 : θ * (∏ e ∈ Ecyc, mf e) ≤ (ρ^(l+1) / 4) * (∏ e ∈ Ecyc, mf e) :=
        mul_le_mul_of_nonneg_right hθ (prod_nonneg fun e _ => (freqUnit p v _ _ _).1)
      have h5 : ρ^(l+1) * ((∏ e ∈ Ecyc, mf e) / 2) ≤ ρ * (ρ^l * (𝔼 y : Draw V, mask f Ecyc y)) := by
        rw [pow_succ', mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left havgLo (pow_nonneg hρ0.le _)) hρ0.le
      linarith
    rw [hsumEq]
    calc
      (Fintype.card (Draw V) : ℝ) * (𝔼 y : Draw V, mask f Eout y * FinFn y)
          ≤ (Fintype.card (Draw V) : ℝ) * (ρ * (ρ^l * (𝔼 y : Draw V, mask f Ecyc y))) :=
        mul_le_mul_of_nonneg_left hbound hcardVpos.le
      _ = ρ * (ρ^l * ((T.card : ℝ) / Fintype.card (Draw V) * Fintype.card (Draw V))) := by
        rw [← hTcard]; ring
      _ = ρ * (ρ^l * T.card) := by rw [div_mul_cancel₀ _ hcardVpos.ne']
  · -- hs : Fintype.card (Exterior n i) * (ξ * (Fintype.card (Fin n) : ℝ)^3) ≤ ρ * (ρ^l * T.card)
    have hposCard : (positions i).card = 3 := by
      rw [hpos, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · simp [hβγ]
      · simp [hαβ, hαγ]
    have hsubCard : Fintype.card {j : Fin l // j ∉ positions i} = l - 3 := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin, hposCard]
    have hext : (Fintype.card (Exterior n i) : ℝ) * (Fintype.card (Fin n) : ℝ)^3 = (n : ℝ)^l := by
      rw [Fintype.card_fun, hsubCard, Fintype.card_fin, Nat.cast_pow, ← pow_add,
        Nat.sub_add_cancel (by omega : 3 ≤ l)]
    have hTlo2 : (τ^(l^2) * σ^l / 2) * (n : ℝ)^l ≤ T.card := by
      calc
        (τ^(l^2) * σ^l / 2) * (n : ℝ)^l = (τ^(l^2) / 2) * (σ * (n : ℝ))^l := by
          rw [mul_pow]; ring
        _ ≤ ((∏ e ∈ Ecyc, mf e) / 2) * Fintype.card (Draw V) :=
          mul_le_mul (div_le_div_of_nonneg_right hMprod (by norm_num)) hcardVlo (by positivity)
            (div_nonneg (prod_nonneg fun e _ => (freqUnit p v _ _ _).1) (by norm_num))
        _ ≤ T.card := hTlo
    calc
      (Fintype.card (Exterior n i) : ℝ) * (ξ * (Fintype.card (Fin n) : ℝ)^3)
          = ξ * ((Fintype.card (Exterior n i) : ℝ) * (Fintype.card (Fin n) : ℝ)^3) := by ring
      _ = ξ * (n : ℝ)^l := by rw [hext]
      _ ≤ (ρ^(l+1) * (τ^(l^2) * σ^l / 2)) * (n : ℝ)^l :=
        mul_le_mul_of_nonneg_right hξle (by positivity)
      _ = ρ * (ρ^l * ((τ^(l^2) * σ^l / 2) * (n : ℝ)^l)) := by rw [pow_succ']; ring
      _ ≤ ρ * (ρ^l * T.card) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hTlo2 (by positivity)) hρ0.le

set_option maxHeartbeats 800000 in
lemma notMonoLight {n j k m b t : ℕ} [NeZero n] [NeZero b] [NeZero t]
    {E : Edges n} (hu : ∀ e ∈ E, e.card = 3)
    {p_dens ε d d' : ℝ} (hp : unitVal p_dens)
    (hd_edges : ∀ U : Finset (Fin n), ε * n ≤ U.card →
      p_dens * (U.card.choose 3 : ℝ) ≤ inducedEdgeCount E U)
    (hb : 3 ≤ (b : ℝ)) (ht : ε * n ≤ t) (hgap : d' + 9 / b < p_dens) (hd'0 : 0 ≤ d')
    {p : Pair n → Fin k} {v : Fin n → Fin j} {G : Triple (Fin n) → ℝ}
    {u : Fin m ↪ Fin j} {ρ τ θ σ rc γ ξ : ℝ}
    (hρ0 : 0 ≤ ρ) (hτ0 : 0 ≤ τ) (hθ0 : 0 < θ) (hrc0 : 0 ≤ rc) (hξ0 : 0 ≤ ξ) (hσ0 : 0 < σ)
    (hσ : ∀ a, σ ≤ prob v (u a))
    (hc : ∀ a, t ≤ Fintype.card (Block v (u a)))
    (hclean : ∀ a b, a ≠ b → clean p v rc (u a) (u b))
    (herr : ∀ a b c, a ≠ b → a ≠ c → b ≠ c →
      tripleAvg v (u a) (u b) (u c) (errFn E p G) ≤ γ)
    (hξ : tiny (host E) G ξ)
    (hbudget : d + 3*ρ + 3*k*τ + (1 + 1/θ)*γ + 2*(k:ℝ)^3*rc + ξ / σ^3 ≤ d') :
    ¬ monoSet univ (fun e => ¬ heavy (RKeep E p v G ρ τ θ u) d e) 3 b := by
  classical
  have : ∀ a : Fin m, Nonempty (Block v (u a)) := fun a => blockNonempty hσ0 (hσ a)
  rintro ⟨s_set, _, hs_card, hlight⟩
  let s : Fin b ↪ Fin m := (s_set.orderEmbOfFin hs_card).toEmbedding
  refine uniformCut (b := b) (t := t) (V := fun i => Block v (u (s i)))
    hu hp hd_edges hb ht hgap hd'0
    (fun i x => x.val) (fun _ => Subtype.val_injective)
    (fun i₁ i₂ x y h => s.injective (u.injective ((label x).symm.trans ((congrArg v h).trans (label y)))))
    (fun i => hc (s i)) ?_
  intro i₁ i₂ i₃ h12 h13 h23
  let e : Finset (Fin m) := {s i₁, s i₂, s i₃}
  have hs12 : s i₁ ≠ s i₂ := s.injective.ne h12
  have hs13 : s i₁ ≠ s i₃ := s.injective.ne h13
  have hs23 : s i₂ ≠ s i₃ := s.injective.ne h23
  have he_sub : e ⊆ s_set := by
    intro x hx
    simp only [e, mem_insert, mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;> exact s_set.orderEmbOfFin_mem hs_card _
  have he_card : e.card = 3 := by
    simp [e, card_insert_of_notMem, hs12, hs13, hs23]
  have hnl := hlight e he_sub he_card
  unfold heavy at hnl
  push Not at hnl
  obtain ⟨a, b', c, hab, hbc, heq, hlt⟩ := hnl
  have hac : a < c := hab.trans hbc
  have hkeepLt : keepMass E p v G ρ τ θ (u a) (u b') (u c) < d := by
    rw [← keepMassExpect (v := v) (a := u a) (b := u b') (c := u c) E p G ρ τ θ]
    refine lt_of_eq_of_lt ?_ hlt
    exact expect_congr rfl fun _ _ => expect_congr rfl fun _ _ => expect_congr rfl fun _ _ => by
      unfold bit RKeep; split_ifs <;> rfl
  have hhost : tripleAvg v (u a) (u b') (u c) (host E) ≤ d' := by
    have h1 := tripleAvgHostLe (v := v) (a := u a) (b := u b') (c := u c)
      E p G hρ0 hτ0 hθ0 hrc0 (hclean a b' hab.ne) (hclean b' c hbc.ne) hξ
    have h2 : tripleAvg v (u a) (u b') (u c) (errFn E p G) ≤ γ :=
      herr a b' c hab.ne hac.ne hbc.ne
    have h3 : ξ / (prob v (u a) * prob v (u b') * prob v (u c)) ≤ ξ / σ^3 := by
      apply div_le_div_of_nonneg_left hξ0 (pow_pos hσ0 3)
      have hpa := hσ a; have hpb := hσ b'; have hpc := hσ c
      rw [pow_three, ← mul_assoc]
      exact mul_le_mul (mul_le_mul hpa hpb hσ0.le (probNN _ _)) hpc hσ0.le
        (mul_nonneg (probNN _ _) (probNN _ _))
    have h1θ : 0 ≤ 1 + 1 / θ := by positivity
    linarith [mul_le_mul_of_nonneg_left h2 h1θ]
  have hperm : tripleAvg v (u (s i₁)) (u (s i₂)) (u (s i₃)) (host E) =
      tripleAvg v (u a) (u b') (u c) (host E) := by
    apply tripleAvgHostPerm E v (u.injective.ne hs12) (u.injective.ne hs13) (u.injective.ne hs23) _
      (u.injective.ne hab.ne) (u.injective.ne hac.ne) (u.injective.ne hbc.ne)
    have hmap : ({u (s i₁), u (s i₂), u (s i₃)} : Finset (Fin j)) = e.image u := by
      simp [e]
    rw [hmap, heq]; simp
  exact hperm.le.trans hhost

set_option maxHeartbeats 1200000 in
theorem extractionProof {l : ℕ} (hl : 5 ≤ l) : Tight.extraction l := by
  intro p_dens d hd hdp hp1
  have hgap : 0 < p_dens - d := sub_pos.mpr hdp
  have hp0 : 0 ≤ p_dens := by linarith
  let gap := p_dens - d
  let d' := d + gap / 2
  have hd'0 : 0 ≤ d' := by unfold d' gap; linarith
  obtain ⟨b, hb_gt⟩ := exists_nat_gt (max (3 : ℝ) (18 / gap))
  have hb3 : (3 : ℝ) ≤ b := (le_max_left _ _).trans hb_gt.le
  have hb0 : 0 < b := by
    have : (0 : ℝ) < b := lt_of_lt_of_le (by norm_num) hb3
    exact Nat.cast_pos.mp this
  have : NeZero b := ⟨hb0.ne'⟩
  have hbgap : d' + 9 / (b : ℝ) < p_dens := by
    have h1 : 18 / gap < (b : ℝ) := lt_of_le_of_lt (le_max_right _ _) hb_gt
    rw [div_lt_iff₀ hgap] at h1
    have h2 : 9 / (b : ℝ) < gap / 2 := by
      rw [div_lt_div_iff₀ (Nat.cast_pos.mpr hb0) (by norm_num)]
      linarith
    unfold d' gap at h2 ⊢; linarith
  refine ⟨b, ?_⟩
  intro M
  let m := max M 1
  have hmM : M ≤ m := le_max_left _ _
  have hm1 : 1 ≤ m := le_max_right _ _
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  let ρ : ℝ := min (1 / 2) (gap / 30)
  have hρ0 : 0 < ρ := lt_min (by norm_num) (by positivity)
  have hρ1 : ρ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hρgap : 3 * ρ ≤ gap / 10 := by
    have : ρ ≤ gap / 30 := min_le_right _ _
    linarith
  let θ : ℝ := ρ^(l+1) / 4
  have hθ0 : 0 < θ := by positivity
  let γ : ℝ := (gap / 10) / (1 + 1 / θ)
  have hγ0 : 0 < γ := div_pos (by positivity) (by positivity)
  have hγgap : (1 + 1 / θ) * γ = gap / 10 := mul_div_cancel₀ _ (by positivity)
  let δ : ℝ := γ / (8 * (m : ℝ)^3)
  have hδ0 : 0 < δ := by positivity
  let B₀ : ℕ := 16 * m^2 + 1
  have : NeZero B₀ := ⟨by positivity⟩
  let τ : ℕ → ℝ := fun k => min (1 / 2) ((gap / 10) / (3 * ((max k 1 : ℕ) : ℝ)))
  have hτ0 (k : ℕ) : 0 < τ k := lt_min (by norm_num) (div_pos (by positivity) (by
    have : (1 : ℝ) ≤ (max k 1 : ℕ) := by exact_mod_cast le_max_right k 1
    positivity))
  have hτ1 (k : ℕ) : τ k ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hτgap (k : ℕ) : 3 * (k : ℝ) * τ k ≤ gap / 10 := by
    have h1 : τ k ≤ (gap / 10) / (3 * ((max k 1 : ℕ) : ℝ)) := min_le_right _ _
    have hk : (k : ℝ) ≤ ((max k 1 : ℕ) : ℝ) := by exact_mod_cast le_max_left k 1
    have hkm : (0 : ℝ) < ((max k 1 : ℕ) : ℝ) := by
      have : 1 ≤ max k 1 := le_max_right k 1
      exact Nat.cast_pos.mpr (by omega)
    calc
      3 * (k : ℝ) * τ k ≤ 3 * ((max k 1 : ℕ) : ℝ) * ((gap / 10) / (3 * ((max k 1 : ℕ) : ℝ))) :=
        mul_le_mul (by linarith) h1 (hτ0 k).le (by positivity)
      _ = gap / 10 := mul_div_cancel₀ _ (by positivity)
  let r : ℕ → ℝ := fun k =>
    min ((gap / 10) / (4 * ((max k 1 : ℕ) : ℝ)^3))
        ((ρ^(l+1) / 4) * (τ k)^(l^2) / (2 * (l : ℝ)^2))
  have hr0 (k : ℕ) : 0 < r k := by
    have hkm : (0 : ℝ) < ((max k 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hl0 : (0 : ℝ) < l := Nat.cast_pos.mpr (by omega)
    exact lt_min (div_pos (by positivity) (by positivity))
      (div_pos (mul_pos (by positivity) (pow_pos (hτ0 k) _)) (by positivity))
  have hrgap (k : ℕ) : 2 * (k : ℝ)^3 * (2 * r k) ≤ gap / 10 := by
    have h1 : r k ≤ (gap / 10) / (4 * ((max k 1 : ℕ) : ℝ)^3) := min_le_left _ _
    have hk : (k : ℝ) ≤ ((max k 1 : ℕ) : ℝ) := by exact_mod_cast le_max_left k 1
    have hkm : (0 : ℝ) < ((max k 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    calc
      2 * (k : ℝ)^3 * (2 * r k) = 4 * (k : ℝ)^3 * r k := by ring
      _ ≤ 4 * ((max k 1 : ℕ) : ℝ)^3 * ((gap / 10) / (4 * ((max k 1 : ℕ) : ℝ)^3)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg k) hk 3) (by norm_num))
          h1 (hr0 k).le (by positivity)
      _ = gap / 10 := mul_div_cancel₀ _ (by positivity)
  have hrcyc (k : ℕ) : (l : ℝ)^2 * (2 * r k) ≤ (ρ^(l+1) / 4) * (τ k)^(l^2) := by
    have h1 : r k ≤ (ρ^(l+1) / 4) * (τ k)^(l^2) / (2 * (l : ℝ)^2) := min_le_right _ _
    have hl0 : (0 : ℝ) < l := Nat.cast_pos.mpr (by omega)
    calc
      (l : ℝ)^2 * (2 * r k) = (2 * (l : ℝ)^2) * r k := by ring
      _ ≤ (2 * (l : ℝ)^2) * ((ρ^(l+1) / 4) * (τ k)^(l^2) / (2 * (l : ℝ)^2)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (ρ^(l+1) / 4) * (τ k)^(l^2) := mul_div_cancel₀ _ (by positivity)
  let η : ℕ → ℝ := fun k => r k / (8 * (m : ℝ)^2 * ((max k 1 : ℕ) : ℝ))
  have hη0 (k : ℕ) : 0 < η k := by
    have hkm : (0 : ℝ) < ((max k 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    exact div_pos (hr0 k) (by positivity)
  let σ : ℕ → ℝ := fun j => 1 / (8 * (m : ℝ) * ((max j 1 : ℕ) : ℝ))
  have hσ0 (j : ℕ) : 0 < σ j := by
    have hjm : (0 : ℝ) < ((max j 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    exact div_pos one_pos (by positivity)
  let ξ : ℕ → ℕ → ℝ := fun k j =>
    min (ρ^(l+1) * ((τ k)^(l^2) * (σ j)^l / 2)) ((gap / 10) * (σ j)^3)
  have hξ0 (k j : ℕ) : 0 < ξ k j :=
    lt_min (mul_pos (by positivity) (div_pos (mul_pos (pow_pos (hτ0 k) _) (pow_pos (hσ0 j) _)) (by norm_num)))
      (mul_pos (by positivity) (pow_pos (hσ0 j) 3))
  obtain ⟨K, J, hSP⟩ := strongPartition B₀ hδ0 η hη0 ξ hξ0
  let Jmax : ℕ := (Finset.range (K + 1)).sup J
  let σmin : ℝ := σ Jmax
  have hσmin0 : 0 < σmin := hσ0 Jmax
  have hσminLe (k : ℕ) (hk : k ≤ K) : σmin ≤ σ (J k) := by
    have hJ : J k ≤ Jmax := le_sup (f := J) (mem_range.mpr (Nat.lt_succ_of_le hk))
    have hmax : max (J k) 1 ≤ max Jmax 1 := max_le_max_right 1 hJ
    have h1 : (0 : ℝ) < 8 * (m : ℝ) * ((max (J k) 1 : ℕ) : ℝ) := by
      have : 1 ≤ max (J k) 1 := le_max_right _ _
      exact mul_pos (by positivity) (Nat.cast_pos.mpr (by omega))
    exact one_div_le_one_div_of_le h1 (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hmax) (by positivity))
  let ε : ℝ := σmin / 2
  have hε0 : 0 < ε := by positivity
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 / σmin)
  let N : ℕ := max B₀ N₀
  refine ⟨ε, hε0, N, ?_⟩
  intro n hn E hu hdens
  have hnB : B₀ ≤ n := (le_max_left B₀ N₀).trans hn
  have hn0 : 0 < n := lt_of_lt_of_le (NeZero.pos B₀) hnB
  have : NeZero n := ⟨hn0.ne'⟩
  obtain ⟨k, hkK, p, v, G, href, hcuts, hG, herr, htiny⟩ :=
    hSP (Fin n) (host E) (modPart B₀ n) (hostUnit E)
  have hk0 : 0 < k := Fin.pos (p (⟨0, hn0⟩, ⟨0, hn0⟩))
  have : NeZero k := ⟨hk0.ne'⟩
  have hsum : (m : ℝ)^2 * (2 / B₀) + m * (J k : ℝ) * σ (J k) +
      (m : ℝ)^2 * (η k * k / r k) + (m : ℝ)^3 * (δ / γ) < 1 := by
    have h1 : (m : ℝ)^2 * (2 / B₀) ≤ 1 / 8 := by
      have hBpos : (0 : ℝ) < B₀ := Nat.cast_pos.mpr (NeZero.pos B₀)
      rw [← mul_div_assoc, div_le_div_iff₀ hBpos (by norm_num)]
      have : (B₀ : ℝ) = 16 * (m : ℝ)^2 + 1 := by unfold B₀; push_cast; ring
      linarith
    have h2 : (m : ℝ) * (J k : ℝ) * σ (J k) ≤ 1 / 8 := by
      have hjm : (0 : ℝ) < ((max (J k) 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hj : (J k : ℝ) ≤ ((max (J k) 1 : ℕ) : ℝ) := by exact_mod_cast le_max_left (J k) 1
      calc
        (m : ℝ) * (J k : ℝ) * σ (J k)
            ≤ (m : ℝ) * ((max (J k) 1 : ℕ) : ℝ) * (1 / (8 * (m : ℝ) * ((max (J k) 1 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj hm0.le) (hσ0 (J k)).le
        _ = 1 / 8 := by field_simp
    have h3 : (m : ℝ)^2 * (η k * k / r k) ≤ 1 / 8 := by
      have hkm : (0 : ℝ) < ((max k 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hk' : (k : ℝ) ≤ ((max k 1 : ℕ) : ℝ) := by exact_mod_cast le_max_left k 1
      have hrp := hr0 k
      calc
        (m : ℝ)^2 * (η k * k / r k)
            ≤ (m : ℝ)^2 * (η k * ((max k 1 : ℕ) : ℝ) / r k) := by
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hk' (hη0 k).le) hrp.le
        _ = 1 / 8 := by unfold η; field_simp
    have h4 : (m : ℝ)^3 * (δ / γ) = 1 / 8 := by unfold δ; field_simp
    linarith
  obtain ⟨u, huσ, huclean, huerr⟩ :=
    pickClusters (hr0 k) hγ0 (hσ0 (J k)).le href (modPartProb B₀ hnB) hcuts herr hsum
  have : ∀ a : Fin m, Nonempty (Block v (u a)) := fun a => blockNonempty (hσ0 (J k)) (huσ a)
  refine ⟨m, hmM, WBlock v u, inferInstance, inferInstance, RKeep E p v G ρ (τ k) θ u, ?_, ?_⟩
  · exact supportsOfClusters hl hG hρ0 hρ1 (hτ0 k) (hτ1 k) le_rfl (hσ0 (J k)) huσ huclean
      (hrcyc k) htiny (min_le_left _ _)
  · let t : ℕ := Nat.floor (σmin * (n : ℝ))
    have hσn2 : 2 ≤ σmin * (n : ℝ) := by
      have h1 : 2 / σmin < (N₀ : ℝ) := hN₀
      rw [div_lt_iff₀ hσmin0] at h1
      have h2 : (N₀ : ℝ) ≤ n := by exact_mod_cast (le_max_right B₀ N₀).trans hn
      nlinarith
    have ht1 : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr (by linarith)).ne'
    have : NeZero t := ⟨by omega⟩
    have htε : ε * (n : ℝ) ≤ (t : ℝ) := by
      have hfl : σmin * (n : ℝ) - 1 < (t : ℝ) := Nat.sub_one_lt_floor _
      unfold ε; linarith
    have hcard (a : Fin m) : t ≤ Fintype.card (Block v (u a)) := by
      have h1 : σmin * (n : ℝ) ≤ (Fintype.card (Block v (u a)) : ℝ) := by
        have h2 := (hσminLe k hkK).trans (huσ a)
        unfold prob at h2
        rw [Fintype.card_fin, le_div_iff₀ (Nat.cast_pos.mpr hn0)] at h2
        exact h2
      exact Nat.floor_le_of_le (by exact_mod_cast h1)
    have hξgap : ξ k (J k) / (σ (J k))^3 ≤ gap / 10 := by
      rw [div_le_iff₀ (pow_pos (hσ0 (J k)) 3)]
      exact min_le_right _ _
    have hbudget : d + 3*ρ + 3*(k:ℝ)*(τ k) + (1 + 1/θ)*γ + 2*(k:ℝ)^3*(2*r k) +
        ξ k (J k) / (σ (J k))^3 ≤ d' := by
      unfold d'
      linarith [hρgap, hτgap k, hγgap, hrgap k, hξgap]
    exact notMonoLight (b := b) (t := t) hu ⟨hp0, hp1⟩ hdens hb3 htε hbgap hd'0
      hρ0.le (hτ0 k).le hθ0 (by linarith [hr0 k]) (hξ0 k (J k)).le (hσ0 (J k))
      huσ hcard huclean huerr htiny hbudget

end
end Tight.Reg

namespace Tight
open OMA.S_arxiv_2112_01385

theorem mainProof :
    ∀ length : ℕ, 5 ≤ length →
      IsLUB {p : ℝ | AttainableDensity length p} (if 3 ∣ length then 0 else (4 / 27 : ℝ)) :=
  fun l hl => viaExtraction l hl (fun _ => Reg.extractionProof hl)

end Tight

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_01385.main := Tight.mainProof
