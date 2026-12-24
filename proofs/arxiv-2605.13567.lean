import OMAStatements.S_arxiv_2605_13567

open Finset
noncomputable section
namespace ChainDensity

variable {V : Type}

def weight (F : Finset (Finset V)) (x : V → ℝ) : ℝ :=
  ∑ f ∈ F, ∏ i ∈ f, x i

def Uniform (k : ℕ) (F : Finset (Finset V)) : Prop :=
  ∀ f ∈ F, f.card = k

lemma weight_continuous (F : Finset (Finset V)) : Continuous (weight F) := by
  unfold weight
  fun_prop

lemma weight_scale {F : Finset (Finset V)} (hF : Uniform 3 F) (x : V → ℝ) (c : ℝ) :
    weight F (fun i => c * x i) = c ^ 3 * weight F x := by
  unfold weight
  rw [mul_sum]
  refine sum_congr rfl fun f hf => ?_
  rw [prod_mul_distrib, prod_const, hF f hf]

section Counting

variable [DecidableEq V] {n : ℕ}

def counts (C : Fin n → V) (S : Finset (Fin n)) (i : V) : ℕ :=
  (S.filter fun j => C j = i).card

lemma counts_sum [Fintype V] (C : Fin n → V) (S : Finset (Fin n)) :
    ∑ i, counts C S i = S.card := by
  simpa [counts] using sum_card_fiberwise_eq_card_filter S univ C

lemma assign_classes [Fintype V] (p : V → ℕ) :
    ∃ C : Fin (∑ i, p i) → V, ∀ i, counts C univ i = p i := by
  let e : (Σ i, Fin (p i)) ≃ Fin (∑ i, p i) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma])
  refine ⟨fun j => (e.symm j).1, fun i => ?_⟩
  unfold counts
  symm
  rw [← Fintype.card_fin (p i), ← card_univ]
  refine card_bij (fun j _ => e ⟨i,j⟩) ?_ ?_ ?_
  · intro j _
    simp
  · intro j _ k _ h
    simpa using e.injective h
  · intro j hj
    have hj' : (e.symm j).1 = i := (mem_filter.mp hj).2
    obtain ⟨⟨i', k⟩, hk⟩ := e.surjective j
    subst j
    simp only [Equiv.symm_apply_apply] at hj'
    subst i'
    exact ⟨k, mem_univ _, rfl⟩

-- A triple of distinct labels has one lift for each independent choice
-- of a vertex in each of its three fibers.
lemma lift_count (C : Fin n → V) (S : Finset (Fin n)) {f : Finset V} (hf : f.card = 3) :
    ((S.powersetCard 3).filter (fun e => e.image C = f)).card =
      ∏ i ∈ f, counts C S i := by
  let B : f → Finset (Fin n) := fun i => S.filter fun j => C j = i.val
  have hs (z : f → Fin n) (hz : z ∈ Fintype.piFinset B) (i : f) :
      z i ∈ S ∧ C (z i) = i.val := mem_filter.mp (Fintype.mem_piFinset.mp hz i)
  have hi (z : f → Fin n) (hz : z ∈ Fintype.piFinset B) : Function.Injective z := by
    intro i j h
    apply Subtype.ext
    rw [← (hs z hz i).2, h, (hs z hz j).2]
  have hc (z : f → Fin n) (hz : z ∈ Fintype.piFinset B) :
      (univ.image z).card = 3 := by
    rw [card_image_of_injective _ (hi z hz), card_univ, Fintype.card_coe, hf]
  rw [← prod_coe_sort f (counts C S)]
  change _ = ∏ i : f, (B i).card
  rw [← Fintype.card_piFinset]
  symm
  refine card_bij (fun z _ => univ.image z) ?_ ?_ ?_
  · intro z hz
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, hc z hz⟩, ?_⟩
    · intro j hj
      obtain ⟨i, _, rfl⟩ := mem_image.mp hj
      exact (hs z hz i).1
    · ext i
      constructor
      · intro h
        obtain ⟨j,hj,rfl⟩ := mem_image.mp h
        obtain ⟨a,_,rfl⟩ := mem_image.mp hj
        rw [(hs z hz a).2]
        exact a.property
      · intro h
        let a : f := ⟨i,h⟩
        exact mem_image.mpr ⟨z a, mem_image_of_mem z (mem_univ _), (hs z hz a).2⟩
  · intro z hz w hw h
    funext i
    have hm : z i ∈ univ.image w := h ▸ mem_image_of_mem z (mem_univ i)
    obtain ⟨j, _, hj⟩ := mem_image.mp hm
    have hji : j = i := Subtype.ext (by rw [← (hs w hw j).2, hj, (hs z hz i).2])
    exact hj.symm.trans (congrArg w hji)
  · intro e he
    obtain ⟨he', heq⟩ := mem_filter.mp he
    obtain ⟨hes, he3⟩ := mem_powersetCard.mp he'
    have hex : ∀ i : f, ∃ j ∈ e, C j = i.val := by
      intro i
      apply mem_image.mp
      rw [heq]
      exact i.property
    choose z hz hz' using hex
    have hb : z ∈ Fintype.piFinset B :=
      Fintype.mem_piFinset.mpr fun i => mem_filter.mpr ⟨hes (hz i),hz' i⟩
    refine ⟨z, hb, eq_of_subset_of_card_le ?_ (by rw [he3, hc z hb])⟩
    intro j hj
    obtain ⟨i, _, rfl⟩ := mem_image.mp hj
    exact hz i

def blowup (F : Finset (Finset V)) (C : Fin n → V) : Finset (Finset (Fin n)) :=
  (univ.powersetCard 3).filter fun e => e.image C ∈ F

lemma blowup_uniform (F : Finset (Finset V)) (C : Fin n → V) :
    Uniform 3 (blowup F C) := by
  intro e he
  exact (mem_powersetCard.mp (mem_filter.mp he).1).2

lemma blowup_weight {F : Finset (Finset V)} (hF : Uniform 3 F)
    (C : Fin n → V) (S : Finset (Fin n)) :
    (((blowup F C).filter fun e => e ⊆ S).card : ℝ) =
      weight F (fun i => ↑(counts C S i)) := by
  have heq : ((blowup F C).filter fun e => e ⊆ S) =
      (S.powersetCard 3).filter (fun e => e.image C ∈ F) := by
    ext e
    simp only [blowup, mem_filter, mem_powersetCard, subset_univ, true_and]
    tauto
  rw [heq, ← sum_card_fiberwise_eq_card_filter (S.powersetCard 3) F
    (fun e => e.image C), Nat.cast_sum]
  refine sum_congr rfl fun f hf => ?_
  rw [lift_count C S (hF f hf), Nat.cast_prod]

end Counting
end ChainDensity
end

open Finset Filter Topology
noncomputable section
namespace ChainDensity

variable {V : Type} [Fintype V]

-- The density parameter includes the factor 3!.
def Attained (b : ℝ) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (F : Finset (Finset A)), Uniform 3 F ∧
    (∃ x ∈ stdSimplex ℝ A, 6 * weight F x = b) ∧
    ∀ y ∈ stdSimplex ℝ A, 6 * weight F y ≤ b

lemma approx_point {x : V → ℝ} (hx : x ∈ stdSimplex ℝ V)
    {F : Finset (Finset V)} (hF : Uniform 3 F)
    {r : ℝ} (hr : r < 6 * weight F x) (N : ℕ) :
    ∃ p : V → ℕ, N ≤ ∑ i, p i ∧
      r * (↑(∑ i, p i) : ℝ) ^ 3 < 6 * weight F (fun i => ↑(p i)) := by
  let p : ℕ → V → ℕ := fun m i => ⌊(m : ℝ) * x i⌋₊ + 1
  let y : ℕ → V → ℝ := fun m i => (p m i : ℝ) / m
  have hlim : Tendsto y atTop (𝓝 x) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have hup : Tendsto (fun m : ℕ => x i + 1 / (m : ℝ)) atTop (𝓝 (x i)) := by
      simpa using (tendsto_const_nhds (x := x i)).add
        (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
      apply (le_div_iff₀ (by positivity : (0 : ℝ) < m)).mpr
      dsimp [p]
      push_cast
      rw [mul_comm]
      exact (Nat.lt_floor_add_one _).le
    · filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
      have hm' : (0 : ℝ) < m := by exact_mod_cast hm
      apply (div_le_iff₀ hm').mpr
      dsimp [p]
      push_cast
      rw [add_mul, div_mul_cancel₀ _ hm'.ne', mul_comm (x i)]
      exact add_le_add_left (Nat.floor_le (mul_nonneg hm'.le (hx.1 i))) _
  have hsum : Tendsto (fun m => ∑ i, y m i) atTop (𝓝 1) := by
    rw [← hx.2]
    exact tendsto_finsetSum _ fun i _ => tendsto_pi_nhds.mp hlim i
  have hlarge : ∀ᶠ m in atTop, r * (∑ i, y m i) ^ 3 < 6 * weight F (y m) := by
    have hl := (tendsto_const_nhds (x := r)).mul (hsum.pow 3)
    have hu := (tendsto_const_nhds (x := (6 : ℝ))).mul
      (((weight_continuous F).tendsto x).comp hlim)
    exact hl.eventually_lt hu (by simpa using hr)
  obtain ⟨m, hm, hmN, hm0⟩ := (hlarge.and
    ((eventually_ge_atTop N).and (eventually_gt_atTop 0))).exists
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm0
  refine ⟨p m, hmN.trans ?_, ?_⟩
  · have hmle : (m : ℝ) ≤ ∑ i, (p m i : ℝ) := by
      calc
        (m : ℝ) = ∑ i, (m : ℝ) * x i := by rw [← mul_sum, hx.2, mul_one]
        _ ≤ _ := by
          refine sum_le_sum fun i _ => ?_
          simpa [p] using (Nat.lt_floor_add_one ((m : ℝ) * x i)).le
    exact_mod_cast hmle
  · have heq : (fun i => (p m i : ℝ)) = fun i => (m : ℝ) * y m i := by
      funext i
      exact (mul_div_cancel₀ _ hm'.ne').symm
    have hs : (↑(∑ i, p m i) : ℝ) = (m : ℝ) * ∑ i, y m i := by
      rw [Nat.cast_sum, mul_sum]
      exact sum_congr rfl fun i _ => congrFun heq i
    rw [hs, heq, weight_scale hF, mul_pow]
    linarith only [mul_lt_mul_of_pos_left hm (pow_pos hm' 3)]

lemma choose_three (n : ℕ) :
    6 * (n.choose 3 : ℝ) = (n : ℝ)^3 - 3 * (n : ℝ)^2 + 2 * n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Nat.choose_succ_succ n 2, Nat.cast_add, Nat.cast_choose_two]
    push_cast
    change 6 * (_ + (n.choose 3 : ℝ)) = _
    linarith only [ih]

lemma choose_upper (n : ℕ) : 6 * (n.choose 3 : ℝ) ≤ (n : ℝ)^3 := by
  rw [choose_three]
  cases n <;> push_cast <;> nlinarith

lemma large_sample {b u : ℝ} (hu : 0 < u) (h : b < u) :
    ∃ t : ℕ, 3 ≤ t ∧ b * (t : ℝ)^3 < 6 * u * (t.choose 3 : ℝ) := by
  obtain ⟨t, ht⟩ := exists_nat_gt (max 3 (3 * u / (u - b)))
  obtain ⟨h3, ht'⟩ := max_lt_iff.mp ht
  have ht0 : 0 < (t : ℝ) := by linarith
  have ht3 : 3 < t := by exact_mod_cast h3
  refine ⟨t, ht3.le, ?_⟩
  have hgap := (div_lt_iff₀ (sub_pos.mpr h)).mp ht'
  have hmul := mul_lt_mul_of_pos_right hgap (pow_pos ht0 2)
  linarith only [hmul, congrArg (fun z => u * z) (choose_three t), mul_pos hu ht0]

lemma induced_bound {F : Finset (Finset V)} (hF : Uniform 3 F) {b : ℝ}
    (hmax : ∀ y ∈ stdSimplex ℝ V, 6 * weight F y ≤ b)
    [DecidableEq V] {n : ℕ} (C : Fin n → V) (S : Finset (Fin n)) (hS : 0 < S.card) :
    6 * (((blowup F C).filter fun e => e ⊆ S).card : ℝ) ≤ b * (S.card : ℝ)^3 := by
  let z : V → ℝ := fun i => ↑(counts C S i) / S.card
  have hpos : 0 < (S.card : ℝ) := by exact_mod_cast hS
  have hz : z ∈ stdSimplex ℝ V := by
    refine ⟨fun i => by dsimp [z]; positivity, ?_⟩
    dsimp [z]
    rw [← sum_div, ← Nat.cast_sum, counts_sum, div_self hpos.ne']
  have heq : (fun i => (counts C S i : ℝ)) = (fun i => (S.card : ℝ) * z i) := by
    funext i
    exact (mul_div_cancel₀ _ hpos.ne').symm
  rw [blowup_weight hF, heq, weight_scale hF]
  linarith only [mul_le_mul_of_nonneg_right (hmax z hz) (pow_pos hpos 3).le]

open OMA.S_arxiv_2605_13567

lemma gap_contradiction {α c b : ℝ} (ha : 0 ≤ α) (hab : α < b) (hbc : b < α + c)
    (hb : Attained b)
    (hj : ∀ ε : ℝ, ε > 0 → ∀ t : ℕ, 3 ≤ t → ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n →
      ∀ E : Finset (Finset (Fin n)), (∀ e ∈ E, e.card = 3) →
        (E.card : ℝ) ≥ (α + ε) * (n.choose 3 : ℝ) →
        ∃ S : Finset (Fin n), S.card = t ∧
          ((E.filter (fun e => e ⊆ S)).card : ℝ) ≥ (α + c) * (t.choose 3 : ℝ)) :
    False := by
  classical
  obtain ⟨A, inst, F, hF, ⟨x,hx,hval⟩, hmax⟩ := hb
  obtain ⟨t,ht,hu⟩ := large_sample ((ha.trans_lt hab).trans hbc) hbc
  obtain ⟨r,hr,hr'⟩ := exists_between hab
  obtain ⟨N,hN⟩ := hj (r - α) (sub_pos.mpr hr) t ht
  obtain ⟨p,hp,hgood⟩ := approx_point hx hF (hr'.trans_eq hval.symm) N
  obtain ⟨C,hC⟩ := assign_classes p
  have hall : ((blowup F C).card : ℝ) = weight F (fun i => ↑(p i)) := by
    simpa [hC] using blowup_weight hF C univ
  have hd : ((blowup F C).card : ℝ) ≥ (α + (r - α)) * ((∑ i, p i).choose 3 : ℝ) := by
    rw [hall, add_sub_cancel]
    linarith only [hgood, mul_le_mul_of_nonneg_left (choose_upper (∑ i, p i)) (ha.trans hr.le)]
  obtain ⟨S,hS,he⟩ := hN _ hp _ (blowup_uniform F C) hd
  have hbound := induced_bound hF hmax C S (by omega)
  rw [hS] at hbound
  linarith only [hbound, he, hu]

theorem limit_nonjump (b : ℕ → ℝ) (hatt : ∀ k, Attained (b k))
    (hl : ∀ k, 409 / 1000 < b k) (hu : b 0 < 4 / 9)
    (hd : ∀ k, b (k+1) < b k) :
    ∃ α : ℝ, 409 / 1000 ≤ α ∧ α < 4 / 9 ∧ ¬ IsJump α := by
  let α := ⨅ k, b k
  have ha : 409 / 1000 ≤ α := le_ciInf fun i => (hl i).le
  have lb : BddBelow (Set.range b) := by
    refine ⟨409 / 1000, ?_⟩
    rintro _ ⟨k,rfl⟩
    exact (hl k).le
  have hlt (k : ℕ) : α < b k := (ciInf_le lb (k+1)).trans_lt (hd k)
  refine ⟨α, ha, (hlt 0).trans hu, ?_⟩
  rintro ⟨c,hc,hj⟩
  have hlc : (⨅ k, b k) < α + c := lt_add_of_pos_right _ hc
  obtain ⟨k,hk⟩ := exists_lt_of_ciInf_lt hlc
  exact gap_contradiction (by linarith) (hlt k) hk (hatt k) hj

end ChainDensity
end

noncomputable section
namespace ChainDensity

-- Tail d s p q records mass, the weight of the pairs available to the
-- preceding vertex, and the internal triple weight. The four terminal
-- vertices can be taken equal, since this maximizes their pair weight.
inductive Tail : ℕ → ℝ → ℝ → ℝ → Prop where
  | base {s : ℝ} (hs : 0 ≤ s) : Tail 0 s (3 * s^2 / 8) 0
  | step {d : ℕ} {a s p q : ℝ} (ha : 0 ≤ a) (h : Tail d s p q) :
      Tail (d+1) (a+s) (a*s) (a*p+q)

variable {d : ℕ} {s p q a : ℝ}

lemma Tail.nonneg (h : Tail d s p q) : 0 ≤ s ∧ 0 ≤ p ∧ 0 ≤ q := by
  induction h with
  | base hs => exact ⟨hs, by positivity, le_rfl⟩
  | step ha h ih =>
    obtain ⟨hs, hp, hq⟩ := ih
    exact ⟨add_nonneg ha hs, mul_nonneg ha hs, add_nonneg (mul_nonneg ha hp) hq⟩

lemma Tail.dilate (h : Tail d s p q) {z : ℝ} (hz : 0 ≤ z) :
    Tail d (z*s) (z^2*p) (z^3*q) := by
  induction h with
  | @base s hs =>
    rw [mul_zero, show z^2 * (3*s^2/8) = 3*(z*s)^2/8 by ring]
    exact .base (mul_nonneg hz hs)
  | @step d a s p q ha h ih =>
    rw [mul_add, show z^2*(a*s) = z*a*(z*s) by ring,
      show z^3*(a*p+q) = z*a*(z^2*p)+z^3*q by ring]
    exact .step (mul_nonneg hz ha) ih

lemma Tail.exists_mass (d : ℕ) (hs : 0 ≤ s) : ∃ p q, Tail d s p q := by
  induction d with
  | zero => exact ⟨_,_,.base hs⟩
  | succ d ih =>
    obtain ⟨p,q,h⟩ := ih
    exact ⟨_,_, by simpa only [zero_add, zero_mul] using Tail.step (le_refl (0 : ℝ)) h⟩

lemma tail_ineq {b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    15*a*b*t + t*(2*b+t)*(b+t) ≤ (b+t)*(2*a+(b+t))*(a+(b+t)) := by
  by_cases h : 0 < 15*a+(b+t)
  · apply le_of_mul_le_mul_left _ (show 0 < 4*(15*a+(b+t)) by positivity)
    have hsq : 0 ≤ (2*(15*a+(b+t))*b-15*a*(b+t))^2 +
        a*(b+t)*(((240*a-37*(b+t))^2+4391*(b+t)^2)/480) := by positivity
    linarith only [hsq]
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    have ht0 : t = 0 := by linarith
    simp [ha0,hb0,ht0]

lemma Tail.bound (h : Tail d s p q) (ha : 0 ≤ a) :
    15*(a*p+q) ≤ s*(2*a+s)*(a+s) := by
  induction h generalizing a with
  | @base s hs =>
    have hsq : 0 ≤ s * ((32*a-21*s)^2 + 71*s^2) := by positivity
    linarith only [hsq]
  | @step d b t p q hb h ih =>
    linarith only [ih hb, tail_ineq ha hb h.nonneg.1]

lemma Tail.cubic (h : Tail d s p q) : 15*q ≤ s^3 := by
  linarith only [h.bound (le_refl (0 : ℝ))]

-- A root of total mass t may be split evenly between its two vertices.
def Value (d : ℕ) (v : ℝ) : Prop :=
  ∃ t s p q : ℝ, 0 ≤ t ∧ t+s = 1 ∧ Tail d s p q ∧
    v = 6*(t^2*s/4+t*p+q)

def Peak (d : ℕ) (v : ℝ) : Prop :=
  Value d v ∧ ∀ w, Value d w → w ≤ v

lemma root_square {t b z : ℝ} (ht : 0 ≤ t) (hs : t+(a+s) = 1)
    (hc : 15*b ≤ s*(2*a+s)*(a+s))
    (hgap : 0 < 4*(14*t+1)*(z-t^2*(1-t)/4-(1-t)^3/15) - 15*t^2*(1-t)^2) :
    t^2*(a+s)/4+t*(a*s)+b < z := by
  have hs' : s = 1-t-a := by linarith
  subst s
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 4*(14*t+1) by positivity)
  linarith only [hgap, sq_nonneg (2*(14*t+1)*a-15*t*(1-t)),
    mul_le_mul_of_nonneg_left hc (show 0 ≤ 14*t+1 by positivity)]

lemma root_global {t : ℝ} (ht : 0 ≤ t) :
    0 < 4*(14*t+1)*(2/27-t^2*(1-t)/4-(1-t)^3/15) - 15*t^2*(1-t)^2 := by
  have h : 0 < 4 + 369*t^2*(t-1/3)^2 + t*((2130*t-797)^2+63431)/4260 := by
    positivity
  linarith only [h]

lemma root_small {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 11/50) :
    0 < 4*(14*t+1)*(409/6000-t^2*(1-t)/4-(1-t)^3/15) - 15*t^2*(1-t)^2 := by
  let v := 50*t/11
  let w := 1-v
  have hv : 0 ≤ v := by unfold v; positivity
  have hw : 0 ≤ w := by unfold w v; linarith
  have h : 0 < 36*w^4+32772*v*w^3/25+10452*v^2*w^2/5+
      487342*v^3*w/625+41331*v^4/15625 := by
    rcases hv.eq_or_lt with h0|h0
    · have hw' : w = 1 := by unfold w; rw [← h0, sub_zero]
      rw [hw', ← h0]
      norm_num
    · positivity
  unfold w v at h
  linarith only [h]

lemma Value.upper {v : ℝ} (h : Value (d+1) v) : v < 4/9 := by
  obtain ⟨t,s,p,q,ht,hs,h,rfl⟩ := h
  cases h with
  | step ha h =>
    linarith only [root_square ht hs (h.bound ha) (root_global ht)]

lemma root_mass {t : ℝ} (h : Tail (d+1) s p q) (ht : 0 ≤ t) (hs : t+s=1)
    (hv : 409/1000 < 6*(t^2*s/4+t*p+q)) : 11/50 < t ∧ 0 < s := by
  constructor
  · by_contra! hle
    cases h with
    | step ha h =>
      linarith only [hv, root_square ht hs (h.bound ha) (root_small ht hle)]
  · have hn := h.nonneg
    by_contra! hle
    have he : s = 0 := le_antisymm hle hn.1
    have ht1 : t = 1 := by linarith
    have hbd := h.bound ht
    rw [he, ht1] at hv hbd
    linarith only [hv, hbd]

lemma Peak.lower {v : ℝ} (h : Peak (d+3) v) : 409/1000 < v := by
  obtain ⟨p,q,hT⟩ := Tail.exists_mass d (by norm_num : (0:ℝ) ≤ 35/432)
  have h3 := Tail.step (by norm_num : (0:ℝ) ≤ 35/432) hT
  have h2 := Tail.step (by norm_num : (0:ℝ) ≤ 35/216) h3
  have h1 := Tail.step (by norm_num : (0:ℝ) ≤ 7/27) h2
  have hm := h.2 _ ⟨5/12,_,_,_, by norm_num, by norm_num, h1, rfl⟩
  linarith only [hm,hT.nonneg.2.1,hT.nonneg.2.2]

-- Small first weights cannot maximize the objective with outside mass H.
-- Increase the first weight to one third, scaling everything behind it.
lemma head_gain {H : ℝ} (hH : 11*(a+s) ≤ 39*H)
    (ha : 0 ≤ a) (hpos : 0 < a+s) (hl : 10*a ≤ 3*(a+s)) :
    (s^3-(2*((a+s)/3))^3)/15 <
      H * (((a+s)/3)*(2*((a+s)/3))-a*s) := by
  have hdiff : 0 < (a+s)/3-a := by linarith
  have hmid : 0 ≤ 2*(a+s)/3-a := by linarith
  have hb : 0 < 83/1755*(a+s)^2 - 61/585*a*(a+s) - a^2/15 := by
    linarith only [mul_le_mul_of_nonneg_right hl hpos.le, mul_le_mul_of_nonneg_right hl ha,
      pow_pos hpos 2]
  linarith only [mul_pos hdiff hb,
    mul_le_mul_of_nonneg_right hH (mul_nonneg hdiff.le hmid)]

lemma shifted_value {H : ℝ} (h : Tail d s p q) (ha : 0 ≤ a)
    (hpos : 0 < a+s) (hH : 11*(a+s) ≤ 39*H) (hl : 10*a ≤ 3*(a+s)) :
    ∃ p' q', Tail (d+1) (a+s) p' q' ∧
      H*(a*s)+(a*p+q) < H*p'+q' := by
  let b := (a+s)/3
  let z := 2*b/s
  have hs : 0 < s := by linarith
  have hb : 0 < b := by unfold b; positivity
  have hz : 0 ≤ z := by unfold z; positivity
  have he : z*s = 2*b := div_mul_cancel₀ _ hs.ne'
  have hz1 : z ≤ 1 := by
    apply le_of_mul_le_mul_right _ hs
    rw [he]
    unfold b
    linarith
  have hg : a ≤ b*z^2 := by
    apply le_of_mul_le_mul_right _ (pow_pos hs 2)
    rw [mul_assoc b, ← mul_pow, he]
    have hrem : 0 ≤ ((a+s)/3-a)^2*(4*(a+s)/3-a) :=
      mul_nonneg (sq_nonneg _) (by linarith)
    unfold b
    linarith only [hrem]
  have hq : q-z^3*q ≤ (s^3-(2*b)^3)/15 := by
    have h3 : z^3 ≤ 1 := pow_le_one₀ hz hz1
    rw [← he, mul_pow]
    linarith only [mul_le_mul_of_nonneg_left h.cubic (sub_nonneg.mpr h3)]
  have hmass : b+z*s = a+s := by rw [he]; unfold b; ring
  have ht := Tail.step hb.le (h.dilate hz)
  rw [hmass, he] at ht
  refine ⟨_,_,ht,?_⟩
  have hgain : (s^3-(2*b)^3)/15 < H*(b*(2*b)-a*s) := head_gain hH ha hpos hl
  linarith only [hgain,hq,mul_le_mul_of_nonneg_right hg h.nonneg.2.1]

lemma last_gain {H : ℝ} (hs : 0 ≤ s) (hpos : 0 < a+s) (hH : 3*(a+s) ≤ 7*H) :
    H*(a*s)+(a*(3*s^2/8)+0) < H*(3*(a+s)^2/8)+0 := by
  have hcoef : 0 ≤ 3*(a+s)^2/8-a*s := by
    linarith only [sq_nonneg (a-s), sq_nonneg (a+s)]
  have hid : 0 < 7*s*(a-(a+s)/2)^2+8*(a+s)*(a-25*(a+s)/64)^2+
      15/512*(a+s)^3 := by positivity
  linarith only [hid, mul_le_mul_of_nonneg_right hH hcoef]

def Optimal (d : ℕ) (H s p q : ℝ) : Prop :=
  ∀ p' q', Tail d s p' q' → H*p'+q' ≤ H*p+q

lemma rest_pos {H : ℝ} (h : Tail d s p q) (hpos : 0 < a+s)
    (hH : 11*(a+s) ≤ 39*H)
    (hm : Optimal (d+1) H (a+s) (a*s) (a*p+q)) : 0 < s := by
  by_contra! hle
  have heq : s = 0 := le_antisymm hle h.nonneg.1
  subst s
  have hn := h.nonneg
  have hb := h.bound (show (0:ℝ) ≤ 1 by norm_num)
  have hp : p = 0 := by linarith [hn.2.1,hn.2.2]
  have hq : q = 0 := by linarith [hn.2.1,hn.2.2]
  have ha : 0 < a := by linarith
  have hh : 0 < H := by linarith
  obtain ⟨p',q',h'⟩ := Tail.exists_mass d (by positivity : 0 ≤ a/2)
  have ht := Tail.step (by positivity : 0 ≤ a/2) h'
  rw [show a/2+a/2 = a+0 by ring] at ht
  have hm' := hm _ _ ht
  rw [hp,hq] at hm'
  linarith only [hm', mul_pos hh (pow_pos ha 2),
    mul_nonneg ha.le h'.nonneg.2.1, h'.nonneg.2.2]

-- At an optimum the first weight passes a sufficiently large outside
-- mass to the next tail. Shortening at the end then gives strict gain.
lemma shorten {H : ℝ} (h : Tail (d+1) s p q) (hs : 0 < s)
    (hH : 11*s ≤ 39*H) (h0 : d = 0 → 3*s ≤ 7*H)
    (hm : Optimal (d+1) H s p q) :
    ∃ p' q', Tail d s p' q' ∧ H*p+q < H*p'+q' := by
  induction d generalizing H s p q with
  | zero =>
    cases h with
    | step ha ht =>
      cases ht with
      | base hb => exact ⟨_,_,.base hs.le,last_gain hb hs (h0 rfl)⟩
  | succ d ih =>
    cases h with
    | @step _ a s p q ha ht =>
      have hsp := rest_pos ht hs hH hm
      have hbig : 3*(a+s) < 10*a := by
        by_contra! hle
        obtain ⟨p',q',ht',hg⟩ := shifted_value ht ha hs hH hle
        exact hg.not_ge (hm p' q' ht')
      have hm' : Optimal (d+1) a s p q := by
        intro p' q' ht'
        have hi := hm _ _ (Tail.step ha ht')
        linarith only [hi]
      obtain ⟨p',q',ht',hg⟩ := ih ht hsp (by linarith) (by intro; linarith) hm'
      exact ⟨_,_,Tail.step ha ht', by linarith only [hg]⟩

lemma Peak.decrease {v w : ℝ} (hv : Peak (d+3) v) (hw : Peak (d+3+1) w) : w < v := by
  have hl := hw.lower
  obtain ⟨⟨t,s,p,q,ht,hs,h,rfl⟩,hmax⟩ := hw
  obtain ⟨ht',hs'⟩ := root_mass h ht hs hl
  have hm : Optimal (d+3+1) t s p q := by
    intro p' q' h'
    have hi := hmax _ ⟨t,s,p',q',ht,hs,h',rfl⟩
    linarith only [hi]
  obtain ⟨p',q',h',hg⟩ := shorten h hs' (by linarith) (by omega) hm
  have hi := hv.2 _ ⟨t,s,p',q',ht,hs,h',rfl⟩
  linarith only [hi,hg]

end ChainDensity
end

open Finset
noncomputable section
namespace ChainDensity

variable {V : Type}

def Realized (k : ℕ) (P : (V → ℝ) → ℝ) : Prop :=
  ∃ F : Finset (Finset V), Uniform k F ∧ ∀ x, weight F x = P x

def dropHead (x : Option V → ℝ) (i : V) : ℝ := x (some i)

def prepend (a : ℝ) (x : V → ℝ) (i : Option V) : ℝ := i.elim a x

lemma prepend_nonneg {a : ℝ} {x : V → ℝ} (ha : 0 ≤ a) (hx : ∀ i, 0 ≤ x i) :
    ∀ i, 0 ≤ prepend a x i := by
  rintro (_|i)
  · exact ha
  · exact hx i

def extendBy (P Q : (V → ℝ) → ℝ) (x : Option V → ℝ) : ℝ :=
  x none * P (dropHead x) + Q (dropHead x)

-- Keep the edges of Q and adjoin a new vertex to each edge of P.
lemma Realized.extendBy {k : ℕ} {P Q : (V → ℝ) → ℝ} (hP : Realized k P)
    (hQ : Realized (k+1) Q) : Realized (k+1) (extendBy P Q) := by
  classical
  obtain ⟨F,hF,hp⟩ := hP
  obtain ⟨G,hG,hq⟩ := hQ
  let f : Finset V ↪ Finset (Option V) := insertNone.toEmbedding
  let g : Finset V ↪ Finset (Option V) := (mapEmbedding Function.Embedding.some).toEmbedding
  have hd : Disjoint (F.map f) (G.map g) := by
    refine disjoint_left.mpr ?_
    intro e he he'
    obtain ⟨a,_,rfl⟩ := mem_map.mp he
    obtain ⟨b,_,hb⟩ := mem_map.mp he'
    have hn : none ∈ g b := hb.symm ▸ (show none ∈ f a from none_mem_insertNone)
    change none ∈ b.map Function.Embedding.some at hn
    simp at hn
  refine ⟨F.map f ∪ G.map g, ?_, ?_⟩
  · intro e he
    rcases mem_union.mp he with he|he
    · obtain ⟨a,ha,rfl⟩ := mem_map.mp he
      change (insertNone a).card = _
      rw [card_insertNone, hF a ha]
    · obtain ⟨b,hb,rfl⟩ := mem_map.mp he
      change (b.map Function.Embedding.some).card = _
      rw [card_map, hG b hb]
  · intro x
    rw [ChainDensity.extendBy, ← hp, ← hq]
    unfold weight
    rw [sum_union hd, sum_map, sum_map, mul_sum]
    congr 1
    · refine sum_congr rfl fun a _ => ?_
      exact prod_insertNone x a
    · refine sum_congr rfl fun b _ => ?_
      exact prod_map b Function.Embedding.some x

lemma empty_realized (k : ℕ) : Realized k (fun _ : V → ℝ => (0:ℝ)) := by
  exact ⟨∅,by simp [Uniform],by simp [weight]⟩

def mass [Fintype V] (x : V → ℝ) := ∑ i, x i

lemma mass_split [Fintype V] (x : Option V → ℝ) :
    mass x = x none + mass (dropHead x) := Fintype.sum_option x

lemma mass_prepend [Fintype V] (a : ℝ) (x : V → ℝ) :
    mass (prepend a x) = a + mass x := mass_split _

lemma singletons [Fintype V] : Realized 1 (mass (V := V)) := by
  classical
  have hi : Function.Injective (fun i : V => ({i} : Finset V)) := by
    intro i j h
    simpa using h
  refine ⟨univ.image (fun i : V => ({i} : Finset V)), ?_, ?_⟩
  · intro e he
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    exact card_singleton _
  · intro x
    unfold weight mass
    rw [sum_image hi.injOn]
    simp

-- Complete graph on four labels, built by extending one label at a time.
abbrev Four := Option (Option (Option Unit))

def completePairs : (Four → ℝ) → ℝ :=
  extendBy mass (extendBy mass (extendBy mass (fun _ : Unit → ℝ => 0)))

lemma completePairs_realized : Realized 2 completePairs :=
  singletons.extendBy (singletons.extendBy (singletons.extendBy (empty_realized 2)))

lemma pairs_upper (x : Four → ℝ) : completePairs x ≤ 3 * (mass x)^2 / 8 := by
  let a := x none
  let b := x (some none)
  let c := x (some (some none))
  let d := x (some (some (some ())))
  have hm : mass x = a+(b+(c+d)) := by
    simp [Four, mass, Fintype.sum_option, a, b, c, d]
  have hp : completePairs x = a*(b+(c+d))+(b*(c+d)+c*d) := by
    simp [completePairs, extendBy, mass, Fintype.sum_option, dropHead, a, b, c, d]
  rw [hm,hp]
  linarith only [sq_nonneg (a-b), sq_nonneg (a-c), sq_nonneg (a-d),
    sq_nonneg (b-c), sq_nonneg (b-d), sq_nonneg (c-d)]

lemma pairs_equal (s : ℝ) :
    mass (fun _ : Four => s/4) = s ∧
    completePairs (fun _ : Four => s/4) = 3*s^2/8 := by
  constructor
  · change (∑ _i : Option (Option (Option Unit)), s/4) = s
    simp
    ring
  · simp [completePairs, extendBy, mass, dropHead]
    ring

-- The numerical tails dominate all nonnegative vectors of the same
-- mass, and every numerical tail is achieved by an actual vector.
structure Model [Fintype V] (d : ℕ) (P Q : (V → ℝ) → ℝ) : Prop where
  pairs : Realized 2 P
  triples : Realized 3 Q
  bound : ∀ x, (∀ i, 0 ≤ x i) →
    ∃ p q, Tail d (mass x) p q ∧ P x ≤ p ∧ Q x ≤ q
  attain : ∀ s p q, Tail d s p q →
    ∃ x, (∀ i, 0 ≤ x i) ∧ mass x = s ∧ P x = p ∧ Q x = q

lemma base_model : Model 0 completePairs (fun _ => 0) := by
  refine ⟨completePairs_realized, empty_realized 3, ?_, ?_⟩
  · intro x hx
    have hs : 0 ≤ mass x := sum_nonneg fun i _ => hx i
    exact ⟨_,_,.base hs,pairs_upper x,le_rfl⟩
  · intro s p q ht
    cases ht with
    | @base s hs =>
      exact ⟨fun _ => s/4,fun _ => by positivity,(pairs_equal s).1,(pairs_equal s).2,rfl⟩

lemma Model.cons [Fintype V] {d : ℕ} {P Q : (V → ℝ) → ℝ} (h : Model d P Q) :
    Model (d+1) (extendBy mass (fun _ : V → ℝ => 0)) (extendBy P Q) := by
  refine ⟨singletons.extendBy (empty_realized 2), h.pairs.extendBy h.triples, ?_, ?_⟩
  · intro x hx
    obtain ⟨p,q,ht,hp,hq⟩ := h.bound (dropHead x) (fun i => hx (some i))
    rw [mass_split]
    exact ⟨_,_,.step (hx none) ht, (add_zero _).le,
      add_le_add (mul_le_mul_of_nonneg_left hp (hx none)) hq⟩
  · intro s p q ht
    cases ht with
    | @step _ a t p q ha ht =>
      obtain ⟨x,hx,hm,hp,hq⟩ := h.attain _ _ _ ht
      refine ⟨prepend a x, prepend_nonneg ha hx, ?_, ?_, ?_⟩
      · rw [mass_prepend, hm]
      · change a * mass x + 0 = _
        rw [hm, add_zero]
      · change a * P x + Q x = _
        rw [hp,hq]

lemma models (d : ℕ) : ∃ (A : Type) (_ : Fintype A) (P Q : (A → ℝ) → ℝ),
    Model d P Q := by
  induction d with
  | zero => exact ⟨Four, inferInstance, _, _, base_model⟩
  | succ d ih =>
    obtain ⟨A,inst,P,Q,h⟩ := ih
    exact ⟨Option A, inferInstance, _, _, h.cons⟩

variable [Fintype V] {d : ℕ} {P Q : (V → ℝ) → ℝ}

-- The first root is joined to the tail pairs. The second is joined
-- both to the same pairs and to the first root with any tail label.
def rooted (P Q : (V → ℝ) → ℝ) : (Option (Option V) → ℝ) → ℝ :=
  extendBy (extendBy mass P) (extendBy P Q)

lemma Model.root_edges (h : Model d P Q) : Realized 3 (rooted P Q) :=
  (singletons.extendBy h.pairs).extendBy (h.pairs.extendBy h.triples)

lemma Model.root_bound (h : Model d P Q) (x : Option (Option V) → ℝ)
    (hx : x ∈ stdSimplex ℝ (Option (Option V))) :
    ∃ v, Value d v ∧ 6 * rooted P Q x ≤ v := by
  let u := x none
  let w := x (some none)
  let y := dropHead (dropHead x)
  have hu : 0 ≤ u := hx.1 _
  have hw : 0 ≤ w := hx.1 _
  have hy : ∀ i, 0 ≤ y i := fun i => hx.1 (some (some i))
  obtain ⟨p,q,ht,hp,hq⟩ := h.bound y hy
  have hm : u+w+mass y = 1 := by
    have he : mass x = 1 := hx.2
    rw [mass_split, mass_split] at he
    exact (add_assoc u w (mass y)).trans he
  refine ⟨_, ⟨u+w,mass y,p,q,add_nonneg hu hw,hm,ht,rfl⟩, ?_⟩
  change 6*(u*(w*mass y + P y)+(w*P y + Q y)) ≤ _
  linarith only [mul_nonneg (sq_nonneg (u-w)) ht.nonneg.1,
    mul_le_mul_of_nonneg_left hp (add_nonneg hu hw), hq]

lemma Model.root_attain (h : Model d P Q) {v : ℝ} (hv : Value d v) :
    ∃ x ∈ stdSimplex ℝ (Option (Option V)), 6 * rooted P Q x = v := by
  obtain ⟨t,s,p,q,ht,hs,htail,rfl⟩ := hv
  obtain ⟨y,hy,hm,hp,hq⟩ := h.attain _ _ _ htail
  have hn : 0 ≤ t/2 := by positivity
  refine ⟨prepend (t/2) (prepend (t/2) y),
    ⟨prepend_nonneg hn (prepend_nonneg hn hy), ?_⟩, ?_⟩
  · change mass (prepend (t/2) (prepend (t/2) y)) = 1
    rw [mass_prepend, mass_prepend, hm]
    linarith only [hs]
  · change 6*(t/2*(t/2*mass y + P y)+(t/2*P y+Q y)) = _
    rw [hm, hp, hq]
    ring

theorem peak_exists (d : ℕ) : ∃ v : ℝ, Peak d v ∧ Attained v := by
  classical
  obtain ⟨A,inst,P,Q,h⟩ := models d
  obtain ⟨F,hF,hweight⟩ := h.root_edges
  have hne : (stdSimplex ℝ (Option (Option A))).Nonempty :=
    ⟨_, single_mem_stdSimplex ℝ none⟩
  obtain ⟨x,hx,hmax⟩ := (isCompact_stdSimplex ℝ (Option (Option A))).exists_isMaxOn
    hne (weight_continuous F).continuousOn
  have hm (w : ℝ) (hw : Value d w) : w ≤ 6 * weight F x := by
    obtain ⟨y,hy,he⟩ := h.root_attain hw
    rw [← he, ← hweight]
    exact mul_le_mul_of_nonneg_left (hmax hy) (by norm_num)
  obtain ⟨v,hv,hle⟩ := h.root_bound x hx
  rw [← hweight] at hle
  have he := le_antisymm hle (hm v hv)
  refine ⟨6 * weight F x, ⟨he.symm ▸ hv, hm⟩,
    ⟨Option (Option A),inferInstance,F,hF,⟨x,hx,rfl⟩,?_⟩⟩
  intro y hy
  exact mul_le_mul_of_nonneg_left (hmax hy) (by norm_num)

theorem chain_nonjump :
    ∃ α : ℝ, 409 / 1000 ≤ α ∧ α < 4 / 9 ∧ ¬ OMA.S_arxiv_2605_13567.IsJump α := by
  choose b hb ha using fun k : ℕ => peak_exists (k+3)
  refine limit_nonjump b ha (fun k => (hb k).lower) (hb 0).1.upper ?_
  exact fun k => (hb k).decrease (hb (k+1))

end ChainDensity
end

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2605_13567.main) := by
  intro h
  obtain ⟨α,hα,hlt,hnj⟩ := ChainDensity.chain_nonjump
  exact hnj (h.2 α (by linarith) hlt)
