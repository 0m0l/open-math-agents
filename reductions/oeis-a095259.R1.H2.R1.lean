import OMAReductions.R_oeis_a095259_R1

/-!
A missing m forces exceptional relative growth at least logarithmic
in the length of every sufficiently late block. Split this growth
according to whether the earlier divisor divides its successor.
Uses @wzwzwz9394's paired growth idea (desk note #2386916)
and the greedy lemma of the parent reduction.
-/
namespace OMA.R_oeis_a095259_R1_H2_R1
open Finset OMA.S_oeis_a095259 OMA.R_oeis_a095259_R1

private theorem greedy (index : ℕ) :
    0 < a095258 (index+1) ∧ a095258 (index+1) ∉ prefixA095258 index ∧
    a095258 (index+1) ∣ 2 + (prefixA095258 index).sum ∧
    ∀ value : ℕ, 0 < value → value ∉ prefixA095258 index → value ∣ 2 + (prefixA095258 index).sum →
      a095258 (index+1) ≤ value := by
  cases index with
  | zero => simp [a095258, prefixA095258]; exact fun _ positive _ => positive
  | succ index =>
    let previous := prefixA095258 (index+1)
    let choices : Set ℕ := {value | 1 ≤ value ∧ value ∉ previous ∧ value ∣ 2 + previous.sum}
    have existsChoice : choices.Nonempty := by
      refine ⟨2+previous.sum, by omega, ?_, dvd_rfl⟩
      intro member
      have := List.le_sum_of_mem member
      omega
    have selected : a095258 (index+1+1) = sInf choices := by simp [a095258, prefixA095258, choices, previous]
    rw [selected]
    obtain ⟨positive, fresh, divides⟩ := Nat.sInf_mem existsChoice
    exact ⟨positive, fresh, divides, fun value pos unused divisor => Nat.sInf_le ⟨pos, unused, divisor⟩⟩


def H1 : Prop :=
  let d := fun i : ℕ => a095258 (i+1)
  let T := fun i : ℕ => 2 + (prefixA095258 i).sum
  let weight := fun r : ℕ => if r % 3 = 0 then 3 else if r % 2 = 0 then 2 else 1
  let excess := fun i : ℕ =>
    if d (i+1) * d i ≤ weight (d (i+1)%6) * T (i+1) then 0 else (d i:ℝ) / T i
  ∀ m : ℕ, 0 < m → (∀ i, ¬ m ∣ d i) → ∀ k : ℕ, (∀ i ≥ k, 24 ≤ d (i+1)) →
    ∃ C : ℝ, ∀ n : ℕ, 0 < n →
      48*(m:ℝ)*(∑ j ∈ range n, if d (k+j) ∣ d (k+j+1) then excess (k+j) else 0)
        ≤ Real.log ((n:ℝ)+1) + C

def H2 : Prop :=
  let d := fun i : ℕ => a095258 (i+1)
  let T := fun i : ℕ => 2 + (prefixA095258 i).sum
  let weight := fun r : ℕ => if r % 3 = 0 then 3 else if r % 2 = 0 then 2 else 1
  let excess := fun i : ℕ =>
    if d (i+1) * d i ≤ weight (d (i+1)%6) * T (i+1) then 0 else (d i:ℝ) / T i
  ∀ m : ℕ, 0 < m → (∀ i, ¬ m ∣ d i) → ∀ k : ℕ, (∀ i ≥ k, 24 ≤ d (i+1)) →
    ∀ B : ℝ, ∃ n : ℕ, 0 < n ∧
      B + 48*(m:ℝ)*(∑ j ∈ range n, if d (k+j) ∣ d (k+j+1) then 0 else excess (k+j))
        < Real.log ((n:ℝ)+1)

theorem main : H1 → H2 → OMA.R_oeis_a095259_R1.H2 := set_option maxHeartbeats 6000000 in by
  intro nested other
  let d (i : ℕ) := a095258 (i+1)
  let T (i : ℕ) := 2 + (prefixA095258 i).sum

  have inj : Function.Injective d := by
    intro i j h
    have e := congrArg a h
    unfold d at e
    rw [inverse_on_terms, inverse_on_terms] at e
    omega

  have step (i : ℕ) : T (i+1) = T i + d i := by
    simp [T, d, prefix_snoc, add_assoc]

  have pos (i : ℕ) : 0 < T i := by unfold T; omega

  have overlap (i : ℕ) :
      d (i+1) * d i ≤ Nat.gcd (d (i+1)) (d i) * T (i+1) := by
    have ha : d i ∣ T (i+1) := by rw [step]; exact dvd_add (greedy i).2.2.1 dvd_rfl
    have hb : d (i+1) ∣ T (i+1) := (greedy (i+1)).2.2.1
    rw [← Nat.gcd_mul_lcm]
    exact Nat.mul_le_mul_left _ (Nat.le_of_dvd (pos _) (Nat.lcm_dvd hb ha))

  let factor (n : ℕ) : ℝ := ((n : ℝ)+1) / n

  have pack (s : Finset ℕ) (h : ∀ i ∈ s, 0 < i) :
      (∏ i ∈ s, factor i) ≤ s.card + (1:ℝ) ∧ s.card * (s.card+1) ≤ 2 * ∑ i ∈ s, i := by
    induction s using Finset.induction_on_max with
    | empty => simp
    | insert a s gt ih =>
      have ha := h a (by simp)
      have hs : ∀ i ∈ s, 0 < i := fun i hi => h i (by simp [hi])
      have fresh : a ∉ s := fun ha => (gt a ha).false
      have size : s.card ≤ a-1 := by
        have sub : s ⊆ Ico 1 a := fun i hi => mem_Ico.mpr ⟨hs i hi, gt i hi⟩
        simpa using card_le_card sub
      rw [prod_insert fresh, card_insert_of_notMem fresh, sum_insert fresh]
      obtain ⟨left,right⟩ := ih hs
      constructor
      · have hreal : (s.card : ℝ)+1 ≤ a := by exact_mod_cast (show s.card+1 ≤ a by omega)
        have ar : (0:ℝ) < a := by exact_mod_cast ha
        push_cast
        refine (mul_le_mul_of_nonneg_left left (show 0 ≤ factor a by unfold factor; positivity)).trans ?_
        unfold factor
        rw [div_mul_eq_mul_div, div_le_iff₀ ar]
        nlinarith
      · nlinarith [show s.card+1 ≤ a by omega]

  have product (s : Finset ℕ) (f : ℕ → ℕ) (hi : Set.InjOn f s)
      (hp : ∀ i ∈ s, 0 < f i) :
      (∏ i ∈ s, factor (f i)) ≤ s.card + (1:ℝ) := by
    have h := (pack (s.image f) (by simpa using hp)).1
    rwa [prod_image hi, card_image_of_injOn hi] at h

  have lower (n : ℕ) : n * (n+1) ≤ 2 * T n := by
    have h := (pack ((range n).image d) (by
      simp only [mem_image, forall_exists_index, and_imp]
      rintro _ i _ rfl
      exact (greedy i).1)).2
    rw [card_image_of_injective _ inj, card_range, sum_image inj.injOn] at h
    have add : T n = 2 + ∑ i ∈ range n, d i := by
      clear h
      induction n with
      | zero => simp [T, prefixA095258]
      | succ n ih => rw [step, ih, sum_range_succ, add_assoc]
    omega

  let weight (r : ℕ) := if r % 3 = 0 then 3 else if r % 2 = 0 then 2 else 1

  let charge (y : ℕ) := factor (y/6-3) ^ weight (y%6)

  have factor_pos (n : ℕ) (h : 0 < n) : 0 < factor n := by unfold factor; positivity

  have factor_eq (n : ℕ) (h : 0 < n) : factor n = 1 + 1/(n:ℝ) := by
    unfold factor
    have hn : (0:ℝ) < n := by exact_mod_cast h
    field_simp

  have charge_step (i : ℕ) (large : 24 ≤ d (i+1))
      (small : d (i+1) * d i ≤ weight (d (i+1)%6) * T (i+1)) :
      (T (i+1):ℝ)^6 ≤ (T i:ℝ)^6 * charge (d (i+1)) := by
    let y := d (i+1)
    let g := weight (y%6)
    let z := y/6-3
    change 24 ≤ y at large
    have size : 6*(z+g) ≤ y := by unfold z g weight; split_ifs <;> omega
    have hp : (0:ℝ) < y := by exact_mod_cast (show 0 < y by omega)
    have hn : 0 < z := by unfold z; omega
    have hz : (0:ℝ) < z := by exact_mod_cast hn
    have hs : 6*((z:ℝ)+g) ≤ y := by exact_mod_cast size
    have cm : (y:ℝ)*d i ≤ (g:ℝ)*T (i+1) := by
      exact_mod_cast small
    let x : ℝ := -(g:ℝ)/y
    have hx : -2 ≤ x := by unfold x; rw [le_div_iff₀ hp]; linarith
    have hx' : 0 ≤ 1+6*x := by unfold x; field_simp; linarith
    have smallstep : (T (i+1):ℝ) * (1+x) ≤ T i := by
      have eq : (T (i+1):ℝ) = T i + (d i:ℝ) := by exact_mod_cast step i
      unfold x
      field_simp
      nlinarith
    have rev : (1:ℝ) ≤ (1+x)^6 * charge y := by
      change (1:ℝ) ≤ (1+x)^6 * factor z ^ g
      rw [factor_eq z hn]
      have a := one_add_mul_le_pow hx 6
      norm_num at a
      refine le_trans ?_ (mul_le_mul a (one_add_mul_le_pow (by
        have : (0:ℝ) < 1 / z := by positivity
        linarith : (-2:ℝ) ≤ 1/z) g) (by positivity) (by positivity))
      unfold x
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) g)]
    calc
      _ ≤ (T (i+1):ℝ)^6 * ((1+x)^6 * charge y) := le_mul_of_one_le_right (by positivity) rev
      _ = ((T (i+1):ℝ)*(1+x))^6 * charge y := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (mul_nonneg (by positivity) (by linarith)) smallstep _)
        (pow_nonneg (factor_pos z hn).le g)

  have charge_bound (s : Finset ℕ) (large : ∀ y ∈ s, 24 ≤ y) :
      (∏ y ∈ s, charge y) ≤ (s.card+1:ℝ)^12 := by
    have hm : ∀ y ∈ s, y%6 ∈ range 6 := fun y _ => mem_range.mpr (by omega)
    rw [← prod_fiberwise_of_maps_to hm charge, show 12 = ∑ r ∈ range 6, weight r by unfold weight; decide,
      ← prod_pow_eq_pow_sum]
    apply prod_le_prod
    · intro r hr
      apply prod_nonneg
      intro y hy
      have := large y (mem_filter.mp hy).1
      exact pow_nonneg (factor_pos _ (by omega : 0 < y/6-3)).le _
    intro r hr
    let B := s.filter (fun y => y%6 = r)
    have b := product B (fun y => y/6-3) (by
      intro i hi j hj e
      obtain ⟨mi,ei⟩ := mem_filter.mp hi
      obtain ⟨mj,ej⟩ := mem_filter.mp hj
      have := large i mi
      have := large j mj
      change i/6-3 = j/6-3 at e
      omega) (by intro i hi; have := large i (mem_filter.mp hi).1; omega)
    have cap : (B.card:ℝ)+1 ≤ (s.card:ℝ)+1 := by exact_mod_cast Nat.add_le_add_right (card_filter_le _ _) 1
    refine le_trans ?_ (pow_le_pow_left₀ (prod_nonneg fun y hy =>
      (factor_pos _ (by have := large y (mem_filter.mp hy).1; omega : 0 < y/6-3)).le) (b.trans cap) (weight r))
    rw [← prod_pow]
    exact le_of_eq (prod_congr rfl fun y hy => by unfold charge; rw [(mem_filter.mp hy).2])

  let pad (m j : ℕ) := 24*m*(j+1)

  have pad_large (m j : ℕ) (hm : 0 < m) : 24 ≤ pad m j := by
    unfold pad
    nlinarith

  have padding (m n : ℕ) (hm : 0 < m) :
      (n+1:ℝ) ≤ (∏ j ∈ range n, charge (pad m j))^(4*m) := by
    have local_bound (j : ℕ) : factor (j+1) ≤ charge (pad m j)^(4*m) := by
      let z := pad m j / 6 - 3
      have hz : 0 < z := by have := pad_large m j hm; unfold z; omega
      have zp : (0:ℝ) < z := by exact_mod_cast hz
      have sz : (z:ℝ) ≤ (↑(4*m:ℕ):ℝ)*↑(j+1:ℕ) := by
        exact_mod_cast (show z ≤ 4*m*(j+1) by
          unfold z pad
          rw [show 24*m*(j+1) = 6*(4*m*(j+1)) by ring]
          omega)
      have h1 : (1:ℝ) ≤ factor z := by rw [factor_eq z hz]; simp
      have hw : 1 ≤ weight (pad m j%6) := by unfold weight; split_ifs <;> decide
      have h2 : factor z ≤ charge (pad m j) := by
        have v := pow_le_pow_right₀ h1 hw; rw [pow_one] at v; exact v
      refine le_trans ?_ (pow_le_pow_left₀ (factor_pos _ hz).le h2 (4*m))
      rw [factor_eq z hz, factor_eq (j+1) (by omega)]
      refine le_trans ?_ (one_add_mul_le_pow (by
        have : (0:ℝ) < 1 / z := by positivity
        linarith : (-2:ℝ) ≤ 1/z) (4*m))
      have hj : (0:ℝ) < ↑(j+1:ℕ) := by positivity
      gcongr
      field_simp
      rw [mul_comm]; exact sz
    have tel : (∏ j ∈ range n, factor (j+1)) = (n+1:ℝ) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [prod_range_succ, ih]
        unfold factor
        push_cast
        field_simp
    rw [← tel, ← prod_pow]
    exact prod_le_prod (fun j _ => (factor_pos _ (by omega : 0 < j+1)).le) (fun j _ => local_bound j)


  let excess (i : ℕ) : ℝ :=
    if d (i+1) * d i ≤ weight (d (i+1)%6) * T (i+1) then 0 else (d i:ℝ) / T i

  have excess_nonneg (i : ℕ) : 0 ≤ excess i := by
    unfold excess
    split <;> positivity

  let mass (k n : ℕ) := ∑ j ∈ range n, excess (k+j)

  have corrected (i : ℕ) (large : 24 ≤ d (i+1)) :
      (T (i+1):ℝ)^6 ≤ (T i:ℝ)^6 * charge (d (i+1)) * Real.exp (6*excess i) := by
    unfold excess
    split_ifs with h
    · rw [mul_zero,Real.exp_zero,mul_one]
      exact charge_step i large h
    have ht : (0:ℝ) < T i := by exact_mod_cast pos i
    have hz : 0 < d (i+1)/6-3 := by omega
    have ch : 1 ≤ charge (d (i+1)) := by
      unfold charge
      rw [factor_eq _ hz]
      exact one_le_pow₀ (by simp)
    have st : (T (i+1):ℝ) ≤ T i * Real.exp ((d i:ℝ)/T i) := by
      have e := Real.add_one_le_exp ((d i:ℝ)/T i)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left e ht.le)
      rw [step, Nat.cast_add]
      field_simp
      linarith
    have e := pow_le_pow_left₀ (by positivity) st 6
    rw [mul_pow,← Real.exp_nat_mul] at e
    push_cast at e
    exact e.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) ch)
      (Real.exp_pos _).le)

  have forced_bound (k m n : ℕ) (hm : 0 < m) (missing : ∀ i, d i ≠ m)
      (large : ∀ i ≥ k, 24 ≤ d (i+1)) :
      (T (k+n):ℝ)^6 * (∏ j ∈ range n, charge (pad m j)) ≤
        ((T k:ℝ)^6 * Real.exp (6*mass k n)) * (2*n+1:ℝ)^12 := by
    let y (i : ℕ) := d (k+i+1)
    have hy (i : ℕ) : 24 ≤ y i := large _ (by omega)
    have yi : Function.Injective y := by
      intro i j e
      have := inj e
      omega
    have pi : Function.Injective (pad m) := by
      intro i j e
      unfold pad at e
      have := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 24*m) e
      omega
    let S := (range n).image y
    let P := (range n).image (pad m)
    have sep : Disjoint S P := by
      rw [disjoint_left]
      intro x hx hx'
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      obtain ⟨j,_,hj⟩ := mem_image.mp hx'
      have h : m ∣ y i := hj ▸ dvd_mul_of_dvd_left (dvd_mul_left m 24) (j+1)
      obtain ⟨a,_,ea⟩ := divisor_occurs (index := k+i+1) h
      exact missing a ea
    have big (a : ℕ) (ha : a ∈ S ∪ P) : 24 ≤ a := by
      rcases mem_union.mp ha with h|h
      · obtain ⟨i,_,rfl⟩ := mem_image.mp h
        exact hy i
      · obtain ⟨i,_,rfl⟩ := mem_image.mp h
        exact pad_large m i hm
    have b := charge_bound (S ∪ P) big
    rw [prod_union sep, card_union_of_disjoint sep] at b
    unfold S P at b
    rw [card_image_of_injective _ yi, card_image_of_injective _ pi, card_range,
      prod_image yi.injOn,prod_image pi.injOn, ← two_mul] at b
    push_cast at b
    have cp (x : ℕ) (hx : 24 ≤ x) : 0 ≤ charge x :=
      pow_nonneg (factor_pos _ (by omega : 0 < x/6-3)).le _
    have growth (t : ℕ) :
        (T (k+t):ℝ)^6 ≤ ((T k:ℝ)^6 * Real.exp (6*mass k t)) *
          ∏ j ∈ range t, charge (y j) := by
      induction t with
      | zero => simp [mass]
      | succ t ih =>
        have add : mass k (t+1) = mass k t + excess (k+t) := by simp [mass,sum_range_succ]
        rw [prod_range_succ,add,mul_add,Real.exp_add]
        refine (corrected (k+t) (hy t)).trans ?_
        refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ih (cp _ (hy t)))
          (Real.exp_pos _).le).trans ?_
        unfold y
        exact le_of_eq (by ring)
    refine (mul_le_mul_of_nonneg_right (growth n)
      (prod_nonneg fun j _ => cp _ (pad_large m j hm))).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left b (by positivity)


  have pressure (k m n : ℕ) (hm : 0 < m) (missing : ∀ i, d i ≠ m)
      (large : ∀ i ≥ k, 24 ≤ d (i+1)) (hn : 0 < n) :
      (n:ℝ)+1 ≤ (2^6 * ((T k:ℝ)^6 * Real.exp (6*mass k n)) * 3^12)^(4*m) := by
    let C := 2^6 * ((T k:ℝ)^6 * Real.exp (6*mass k n)) * 3^12
    let P := ∏ j ∈ range n, charge (pad m j)
    have nr : (0:ℝ) < n := by exact_mod_cast hn
    have np : 0 ≤ P := prod_nonneg fun j _ =>
      pow_nonneg (factor_pos _ (by have := pad_large m j hm; omega : 0 < pad m j/6-3)).le _
    have f := forced_bound k m n hm missing large
    have a : (n:ℝ)^2 ≤ 2*(T (k+n):ℝ) := by
      exact_mod_cast (show n^2 ≤ 2*T (k+n) by nlinarith [lower (k+n)])
    have b : (2*(n:ℝ)+1)^12 ≤ (3*(n:ℝ))^12 := by
      apply pow_le_pow_left₀ (by positivity)
      have : (1:ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have upper : P ≤ (C:ℝ) := by
      apply (mul_le_mul_iff_right₀ (show (0:ℝ) < (n:ℝ)^12 by positivity)).mp
      calc
        _ = ((n:ℝ)^2)^6 * P := by ring
        _ ≤ (2*(T (k+n):ℝ))^6 * P := mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) a 6) np
        _ = 2^6 * ((T (k+n):ℝ)^6 * P) := by ring
        _ ≤ 2^6 * (((T k:ℝ)^6 * Real.exp (6*mass k n)) * (2*n+1:ℝ)^12) := mul_le_mul_of_nonneg_left f (by positivity)
        _ ≤ 2^6 * (((T k:ℝ)^6 * Real.exp (6*mass k n)) * (3*(n:ℝ))^12) := by gcongr
        _ = _ := by unfold C; ring
    exact (padding m n hm).trans (pow_le_pow_left₀ np upper (4*m))

  have log_pressure (k m n : ℕ) (hm : 0 < m) (missing : ∀ i, d i ≠ m)
      (large : ∀ i ≥ k, 24 ≤ d (i+1)) (hn : 0 < n) :
      Real.log ((n:ℝ)+1) ≤ (4*(m:ℝ)) *
        (Real.log (2^6 * (T k:ℝ)^6 * 3^12) + 6*mass k n) := by
    have p := pressure k m n hm missing large hn
    have t := pos k
    have h := Real.log_le_log (by positivity) p
    rw [Real.log_pow, show (2:ℝ)^6 * ((T k:ℝ)^6 * Real.exp (6*mass k n)) * 3^12 =
      2^6 * (T k:ℝ)^6 * 3^12 * Real.exp (6*mass k n) by ring,
      Real.log_mul (by positivity) (Real.exp_pos _).ne',Real.log_exp] at h
    push_cast at h
    exact h


  apply (steps_of_coverage _).2
  intro m hm
  by_contra! missing
  have avoid (i) : ¬ m ∣ d i := by
    intro hd
    obtain ⟨j,_,hj⟩ := divisor_occurs (index := i) hd
    exact missing j hj
  have tend : Filter.Tendsto d Filter.atTop Filter.atTop := by
    simpa [Nat.cofinite_eq_atTop] using inj.tendsto_cofinite
  obtain ⟨k,hk⟩ := Filter.eventually_atTop.1 (tend.eventually (Filter.eventually_ge_atTop 24))
  have large (i : ℕ) (hi : k ≤ i) : 24 ≤ d (i+1) := hk (i+1) (by omega)
  obtain ⟨C,hC⟩ := nested m hm avoid k large
  obtain ⟨n,hn,lt⟩ := other m hm avoid k large
    (C + 8*(m:ℝ)*Real.log (2^6 * (T k:ℝ)^6 * 3^12))
  have h := log_pressure k m n hm missing large hn
  have e : mass k n =
      (∑ j ∈ range n, if d (k+j) ∣ d (k+j+1) then excess (k+j) else 0) +
      (∑ j ∈ range n, if d (k+j) ∣ d (k+j+1) then 0 else excess (k+j)) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    split <;> simp
  rw [e] at h
  have a1 : 48*(m:ℝ)*(∑ j ∈ range n, if d (k+j) ∣ d (k+j+1) then excess (k+j) else 0)
      ≤ Real.log ((n:ℝ)+1) + C := hC n hn
  have a2 : C + 8*(m:ℝ)*Real.log (2^6 * (T k:ℝ)^6 * 3^12) +
      48*(m:ℝ)*(∑ j ∈ range n, if d (k+j) ∣ d (k+j+1) then 0 else excess (k+j))
      < Real.log ((n:ℝ)+1) := lt
  linarith only [h,a1,a2]

end OMA.R_oeis_a095259_R1_H2_R1
