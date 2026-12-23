import OMAStatements.S_oeis_a067992

-- Credit: @sn31122
-- Greedy minimality gives coprimality from strict dilation. The proof
-- propagates both properties along the sequence by induction.
-- Only the newest edge can exhaust the smaller unused coprime neighbors
-- of a scaled endpoint. Each step supplies a surviving neighbor at a prime multiple.
-- H1 handles cofactor one with multiplier two and an even neighbor.
-- H2 handles a nonunit cofactor with a neighbor at most the cofactor.
-- H3 handles a nonunit cofactor with a neighbor larger than the cofactor.

namespace A067992
open OMA.S_oeis_a067992

private def Greedy (a : ℕ → ℕ) : Prop :=
  a 0 = 1 ∧ ∀ k, 0 < k → 0 < a k ∧ Admissible a k (a k) ∧
    ∀ m, 0 < m → m < a k → ¬ Admissible a k m

private def Fresh (a : ℕ → ℕ) (n x y : ℕ) : Prop :=
  ∀ k, 0 < k → k ≤ n → ratio (a k) (a (k - 1)) ≠ ratio y x

private def Primitive (a : ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ k < n, Nat.Coprime (a k) (a (k+1))

-- A fresh unit ratio whose nonunit endpoint is current is transient:
-- the next step is forced to 1. It is not needed in the induction.
private def Dilation (a : ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ u v d : ℕ, 0 < u → 0 < v → 1 < d → Nat.Coprime u v →
    Fresh a n u v → (u ≠ 1 ∨ v ≠ a n) →
    ∃ w, 0 < w ∧ w < d*v ∧ Nat.Coprime (d*u) w ∧ Fresh a n (d*u) w

-- It suffices to establish dilation for prime multipliers. Iterating
-- the bound through a factorization gives strict dilation for every d.
private def PrimeDilation (a : ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ u v d : ℕ, 0 < u → 0 < v → d.Prime → Nat.Coprime u v →
    Fresh a n u v → (u ≠ 1 ∨ v ≠ a n) →
    ∃ w, 0 < w ∧ w < d*v ∧ Nat.Coprime (d*u) w ∧ Fresh a n (d*u) w

private theorem prime_dilation_to_dilation {a : ℕ → ℕ} {n : ℕ}
    (h : PrimeDilation a n) : Dilation a n := by
  have lift : ∀ d u v : ℕ, 0 < u → 0 < v → 1 < d → Nat.Coprime u v →
      Fresh a n u v → (u ≠ 1 ∨ v ≠ a n) →
      ∃ w, 0 < w ∧ w < d*v ∧ Nat.Coprime (d*u) w ∧ Fresh a n (d*u) w := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro u v hu hv hd huv hf hactive
      obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd (by omega : d ≠ 1)
      obtain ⟨m,hm⟩ := hpd
      have hmpos : 0 < m := by
        by_contra! hzero
        have hmzero : m = 0 := by omega
        simp [hmzero] at hm
        omega
      by_cases hm1 : m = 1
      · have he : d = p := by simpa [hm1] using hm
        simpa only [he] using h u v p hu hv hp huv hf hactive
      have hm2 : 1 < m := by omega
      have hmlt : m < d := by
        have hp2 := hp.two_le
        rw [hm]
        nlinarith
      obtain ⟨w,hw,hwm,hwc,hwf⟩ := ih m hmlt u v hu hv hm2 huv hf hactive
      obtain ⟨z,hz,hzw,hzc,hzf⟩ := h (m*u) w (p)
        (Nat.mul_pos hmpos hu) hw hp hwc hwf (Or.inl (by nlinarith))
      refine ⟨z,hz,?_,?_,?_⟩
      · rw [hm, Nat.mul_assoc]
        exact hzw.trans (Nat.mul_lt_mul_of_pos_left hwm hp.pos)
      · simpa only [hm, Nat.mul_assoc] using hzc
      · simpa only [hm, Nat.mul_assoc] using hzf
  intro u v d
  exact lift d u v

private theorem scale_ratio (d x y : ℕ) (hd : 0 < d) :
    ratio (d*x) (d*y) = ratio x y := by
  have hc : (d : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  have f (i j : ℕ) : ((d*i : ℕ) : ℚ) / (d*j : ℕ) = (i : ℚ) / j := by
    simpa only [Nat.cast_mul] using mul_div_mul_left (i : ℚ) (j : ℚ) hc
  change min _ _ = min _ _
  rw [f x y, f y x]

private theorem positive (a : ℕ → ℕ) (h : Greedy a) (n : ℕ) : 0 < a n := by
  by_cases hn : n = 0
  · simp [hn, h.1]
  · exact (h.2 n (Nat.pos_of_ne_zero hn)).1

private theorem chosen_fresh {a : ℕ → ℕ} (h : Greedy a) (n : ℕ) :
    Fresh a n (a n) (a (n+1)) := by
  intro k hk hkn
  simpa only [Nat.add_one_sub_one] using (h.2 (n+1) (by omega)).2.1 k hk (by omega)

private theorem fresh_lower_bound {a : ℕ → ℕ} (h : Greedy a)
    {n x y : ℕ} (hx : a n = x) (hy : 0 < y) (hf : Fresh a n x y) :
    a (n+1) ≤ y := by
  by_contra! hlt
  apply (h.2 (n+1) (by omega)).2.2 y hy hlt
  intro k hk hkn
  simpa only [Nat.add_one_sub_one, hx] using hf k hk (by omega)

private theorem fresh_succ {a : ℕ → ℕ} {n x y : ℕ} :
    Fresh a (n+1) x y ↔
      Fresh a n x y ∧ ratio (a (n+1)) (a n) ≠ ratio y x := by
  constructor
  · intro h
    exact ⟨fun k hk hkn => h k hk (by omega),
      by simpa only [Nat.add_one_sub_one] using h (n+1) (by omega) (by omega)⟩
  · rintro ⟨h, he⟩ k hk hkn
    by_cases hlt : k ≤ n
    · exact h k hk hlt
    · have hEq : k = n+1 := by omega
      simpa only [hEq, Nat.add_one_sub_one] using he

private theorem fresh_scale {a : ℕ → ℕ} {n x y d : ℕ} (hd : 0 < d) :
    Fresh a n (d*x) (d*y) ↔ Fresh a n x y := by
  simp only [Fresh, scale_ratio d y x hd]

-- A missing primitive ratio forces edges between the two corresponding
-- families of multiples to run in the direction of decreasing multiplier.
private theorem decreasing_multiplier {a : ℕ → ℕ} (h : Greedy a)
    {n i u v e f : ℕ} (hi : i < n) (hv : 0 < v) (he : 0 < e)
    (hf : Fresh a n u v) (hx : a i = e*u) (hy : a (i+1) = f*v) :
    f < e := by
  have hp : Fresh a i u v := fun k hk hki => hf k hk (by omega)
  have hs : Fresh a i (e*u) (e*v) := (fresh_scale he).2 hp
  have hle := fresh_lower_bound h hx (Nat.mul_pos he hv) hs
  rw [hy] at hle
  have hfe : f ≤ e := Nat.le_of_mul_le_mul_right hle hv
  refine lt_of_le_of_ne hfe ?_
  intro hEq
  subst f
  apply hf (i+1) (by omega) (by omega)
  simpa only [Nat.add_one_sub_one, hx, hy] using scale_ratio e v u he

private theorem dilation_zero (a : ℕ → ℕ) : Dilation a 0 := by
  intro u v d hu hv hd hc hf _
  refine ⟨1, by decide, ?_, Nat.coprime_one_right _, ?_⟩
  · nlinarith
  · intro k hk hkn
    omega

private theorem fresh_current_unit_step {a : ℕ → ℕ} (h : Greedy a)
    {n : ℕ} (hf : Fresh a n (a n) 1) : a (n+1) = 1 := by
  have hb := fresh_lower_bound h rfl (by decide : 0 < (1:ℕ)) hf
  have hp := positive a h (n+1)
  omega

private theorem primitive_next {a : ℕ → ℕ} (h : Greedy a)
    {n : ℕ} (dil : Dilation a n) : Nat.Coprime (a n) (a (n+1)) := by
  by_contra hnc
  let d := Nat.gcd (a n) (a (n+1))
  let u := a n / d
  let v := a (n+1) / d
  have hdpos : 0 < d := Nat.gcd_pos_of_pos_left _ (positive a h n)
  have hd : 1 < d := by
    change d ≠ 1 at hnc
    omega
  have hx : a n = d*u := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
  have hy : a (n+1) = d*v := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
  have hu : 0 < u := Nat.pos_of_mul_pos_left (hx ▸ positive a h n)
  have hv : 0 < v := Nat.pos_of_mul_pos_left (hy ▸ positive a h (n+1))
  have hc : Nat.Coprime u v := Nat.coprime_div_gcd_div_gcd hdpos
  have hscaled : Fresh a n (d*u) (d*v) := by
    rw [← hx, ← hy]
    exact chosen_fresh h n
  have hf0 := (fresh_scale hdpos).1 hscaled
  have hactive : u ≠ 1 ∨ v ≠ a n := by
    by_contra! hbad
    obtain ⟨hu1,hvcur⟩ := hbad
    have hunit : Fresh a n (a n) 1 := by
      intro k hk hkn he
      apply hf0 k hk hkn
      simpa only [hu1, hvcur, ratio, min_comm] using he
    have hstep := fresh_current_unit_step h hunit
    rw [hy] at hstep
    nlinarith
  obtain ⟨w, hw, hlt, _, hf⟩ := dil u v d hu hv hd hc hf0 hactive
  have hle := fresh_lower_bound h hx hw hf
  omega

-- Reduced rational pairs identify both endpoint values, up to swapping.
private theorem endpoints_of_ratio {x y z w : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hw : 0 < w)
    (hxy : Nat.Coprime x y) (hzw : Nat.Coprime z w)
    (hr : ratio y x = ratio w z) : (z = x ∧ w = y) ∨ (z = y ∧ w = x) := by
  have coordinates (a b c d : ℕ) (hb : 0 < b) (hd : 0 < d)
      (hab : Nat.Coprime a b) (hcd : Nat.Coprime c d)
      (he : (a : ℚ) / b = (c : ℚ) / d) : a = c ∧ b = d := by
    obtain ⟨h1,h2⟩ := Rat.div_int_inj (a := (a : ℤ)) (b := (b : ℤ))
      (c := (c : ℤ)) (d := (d : ℤ)) (by exact_mod_cast hb) (by exact_mod_cast hd)
      (by simpa using hab) (by simpa using hcd) (by simpa using he)
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  change min ((y : ℚ)/x) ((x : ℚ)/y) = min ((w : ℚ)/z) ((z : ℚ)/w) at hr
  rcases min_choice ((y : ℚ)/x) ((x : ℚ)/y) with hl | hl
  · rcases min_choice ((w : ℚ)/z) ((z : ℚ)/w) with hm | hm
    · rw [hl, hm] at hr
      obtain ⟨h1,h2⟩ := coordinates y x w z hx hz hxy.symm hzw.symm hr
      exact Or.inl ⟨h2.symm,h1.symm⟩
    · rw [hl, hm] at hr
      obtain ⟨h1,h2⟩ := coordinates y x z w hx hw hxy.symm hzw hr
      exact Or.inr ⟨h1.symm,h2.symm⟩
  · rcases min_choice ((w : ℚ)/z) ((z : ℚ)/w) with hm | hm
    · rw [hl, hm] at hr
      obtain ⟨h1,h2⟩ := coordinates x y w z hy hz hxy hzw.symm hr
      exact Or.inr ⟨h2.symm,h1.symm⟩
    · rw [hl, hm] at hr
      obtain ⟨h1,h2⟩ := coordinates x y z w hy hw hxy hzw hr
      exact Or.inl ⟨h1.symm,h2.symm⟩


private theorem endpoint_of_ratio {x y z w : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hw : 0 < w)
    (hxy : Nat.Coprime x y) (hzw : Nat.Coprime z w)
    (hr : ratio y x = ratio w z) : z = x ∨ z = y := by
  rcases endpoints_of_ratio hx hy hz hw hxy hzw hr with h | h
  · exact Or.inl h.1
  · exact Or.inr h.1

-- A still unused unit ratio prevents any earlier occurrence of its endpoint.
private theorem fresh_unit_no_occurrence {a : ℕ → ℕ} (h : Greedy a)
    {N u i : ℕ} (hf : Fresh a N u 1) (hi : i < N) : a i ≠ u := by
  intro he
  have hfi : Fresh a i u 1 := fun k hk hki => hf k hk (by omega)
  have hle := fresh_lower_bound h he (by decide : 0 < (1 : ℕ)) hfi
  have hpos := positive a h (i+1)
  have hone : a (i+1) = 1 := by omega
  exact hf (i+1) (by omega) (by omega) (by simp only [Nat.add_one_sub_one, he, hone])

-- Arrival at a proper multiple requires an earlier edge at the divisor.
-- Thus a missing unit ratio cannot coexist with an already visited multiple.
private theorem fresh_unit_no_multiple {a : ℕ → ℕ} (h : Greedy a)
    {N u d i : ℕ} (prim : Primitive a N) (hf : Fresh a N u 1)
    (hu : 0 < u) (hd : 1 < d) (hi : i ≤ N) : a i ≠ d*u := by
  intro he
  have hdu : u < d*u := by nlinarith
  cases i with
  | zero =>
    rw [h.1] at he
    omega
  | succ i =>
    have hp : Nat.Coprime (a i) (a (i+1)) := prim i (by omega)
    have hpu : Nat.Coprime (a i) u := hp.of_dvd_right (by rw [he]; exact dvd_mul_left u d)
    have hused : ¬ Fresh a i (a i) u := by
      intro hfr
      have hle := fresh_lower_bound h rfl hu hfr
      rw [he] at hle
      omega
    unfold Fresh at hused
    push Not at hused
    obtain ⟨k, hk, hki, hratio⟩ := hused
    have hkp : Nat.Coprime (a (k-1)) (a k) := by
      have hke : k-1+1 = k := by omega
      simpa only [hke] using prim (k-1) (by omega)
    have hsym : ratio u (a i) = ratio (a i) u := by unfold ratio; exact min_comm _ _
    rcases endpoint_of_ratio (positive a h (k-1)) (positive a h k) hu
        (positive a h i) hkp hpu.symm (hratio.trans hsym) with hleft | hright
    · exact fresh_unit_no_occurrence h hf (by omega : k-1 < N) hleft.symm
    · exact fresh_unit_no_occurrence h hf (by omega : k < N) hright.symm

private theorem fresh_comm {a : ℕ → ℕ} {N x y : ℕ} :
    Fresh a N x y ↔ Fresh a N y x := by
  unfold Fresh ratio
  rw [min_comm ((y : ℚ) / x) ((x : ℚ) / y)]

-- Every used primitive edge really occurred with exactly its two
-- endpoints, in one orientation, at some earlier index.
private theorem used_edge {a : ℕ → ℕ} (h : Greedy a) {N x y : ℕ}
    (prim : Primitive a N) (hx : 0 < x) (hy : 0 < y)
    (hcop : Nat.Coprime x y) (hused : ¬ Fresh a N x y) :
    ∃ k < N, (a k = x ∧ a (k+1) = y) ∨ (a k = y ∧ a (k+1) = x) := by
  unfold Fresh at hused
  push Not at hused
  obtain ⟨k,hk,hkn,hr⟩ := hused
  have he : k-1+1 = k := by omega
  have hkp : Nat.Coprime (a (k-1)) (a k) := by
    simpa only [he] using prim (k-1) (by omega)
  refine ⟨k-1,by omega,?_⟩
  rw [he]
  rcases endpoints_of_ratio (positive a h (k-1)) (positive a h k) hx hy
    hkp hcop hr with hl | hr
  · exact Or.inl ⟨hl.1.symm,hl.2.symm⟩
  · exact Or.inr ⟨hr.2.symm,hr.1.symm⟩

private theorem departure_below_fresh {a : ℕ → ℕ} (h : Greedy a)
    {N i u v : ℕ} (hf : Fresh a N u v) (hv : 0 < v)
    (hi : i < N) (he : a i = u) : a (i+1) < v := by
  have hfi : Fresh a i u v := fun k hk hki => hf k hk (by omega)
  have hl := fresh_lower_bound h he hv hfi
  refine lt_of_le_of_ne hl ?_
  intro hn
  exact hf (i+1) (by omega) (by omega) (by simp only [Nat.add_one_sub_one,he,hn])

-- Above the bound v every used incident edge at u is an arrival.
private theorem high_used_incoming {a : ℕ → ℕ} (h : Greedy a)
    {N u v z : ℕ} (prim : Primitive a N) (hu : 0 < u) (hv : 0 < v)
    (hcop : Nat.Coprime u z) (hf : Fresh a N u v)
    (hz : v ≤ z) (hused : ¬ Fresh a N u z) :
    ∃ k < N, a k = z ∧ a (k+1) = u := by
  obtain ⟨k,hk,he⟩ := used_edge h prim hu (by omega) hcop hused
  rcases he with he | he
  · have hl := departure_below_fresh h hf hv hk he.1
    omega
  · exact ⟨k,hk,he⟩

-- A larger destination must wait until the corresponding primitive
-- ratio to every proper divisor is already spent.
private theorem divisor_arrival_used {a : ℕ → ℕ} (h : Greedy a)
    {i u d : ℕ} (hu : 0 < u) (hd : 1 < d)
    (he : a (i+1) = d*u) : ¬ Fresh a i (a i) u := by
  intro hf
  have hle := fresh_lower_bound h rfl hu hf
  rw [he] at hle
  nlinarith

-- A high arrival at a multiple injects into a strictly earlier high
-- arrival at its divisor, preserving the exact predecessor.
private theorem high_arrival_lift {a : ℕ → ℕ} (h : Greedy a)
    {N i u v d : ℕ} (prim : Primitive a N) (hu : 0 < u) (hv : 0 < v)
    (hd : 1 < d) (hf : Fresh a N u v) (hi : i < N)
    (he : a (i+1) = d*u) (hz : v ≤ a i) :
    ∃ j < i, a j = a i ∧ a (j+1) = u := by
  have hc : Nat.Coprime u (a i) := by
    have hc := (prim i hi).symm
    rw [he] at hc
    exact hc.of_dvd_left (dvd_mul_left u d)
  have hfr : Fresh a i u v := fun k hk hki => hf k hk (by omega)
  have hused : ¬ Fresh a i u (a i) := fun hfr' =>
    divisor_arrival_used h hu hd he (fresh_comm.mp hfr')
  exact high_used_incoming h (fun k hk => prim k (by omega))
    hu hv hc hfr hz hused

-- Any used edge must be saturated at at least one endpoint: a departure
-- cannot pass over any still-fresh candidate in its own row.
private theorem used_edge_saturation {a : ℕ → ℕ} (h : Greedy a)
    {N x y : ℕ} (prim : Primitive a N) (hx : 0 < x) (hy : 0 < y)
    (hcop : Nat.Coprime x y) (hused : ¬ Fresh a N x y) :
    (∀ z, 0 < z → z ≤ y → ¬ Fresh a N x z) ∨
    (∀ z, 0 < z → z ≤ x → ¬ Fresh a N y z) := by
  obtain ⟨k,hk,he⟩ := used_edge h prim hx hy hcop hused
  rcases he with he | he
  · left
    intro z hz hzy hf
    have hl := departure_below_fresh h hf hz hk he.1
    omega
  · right
    intro z hz hzx hf
    have hl := departure_below_fresh h hf hz hk he.1
    omega

open Finset in
private def ArrI (a : ℕ → ℕ) (N x : ℕ) : Finset ℕ :=
  (range N).filter (fun k => a (k+1) = x)

open Finset in
private def DepI (a : ℕ → ℕ) (N x : ℕ) : Finset ℕ :=
  (range N).filter (fun k => a k = x)

private def Arr (a : ℕ → ℕ) (N x : ℕ) : Finset ℕ :=
  (ArrI a N x).image a

private def Dep (a : ℕ → ℕ) (N x : ℕ) : Finset ℕ :=
  (DepI a N x).image (fun k => a (k+1))

open Finset in
private def Low (x B : ℕ) : Finset ℕ :=
  (range B).filter (fun k => 0 < k ∧ Nat.Coprime x k)

-- The arrival and departure counts telescope, without any graph assumption.
private theorem visit_balance (a : ℕ → ℕ) (N x : ℕ) :
    (ArrI a N x).card + (if a 0 = x then 1 else 0) =
      (DepI a N x).card + (if a N = x then 1 else 0) := by
  induction N with
  | zero => simp [ArrI, DepI]
  | succ N ih =>
    have hfilter (P : ℕ → Prop) [DecidablePred P] :
        ((Finset.range (N+1)).filter P).card =
          ((Finset.range N).filter P).card + (if P N then 1 else 0) := by
      rw [Finset.range_add_one, Finset.filter_insert]
      split
      · rw [Finset.card_insert_of_notMem]
        simp
      · simp
    unfold ArrI DepI at *
    rw [hfilter, hfilter]
    omega

private theorem edge_ratio_injective {a : ℕ → ℕ} (h : Greedy a)
    {i j : ℕ}
    (he : ratio (a (i+1)) (a i) = ratio (a (j+1)) (a j)) : i = j := by
  rcases lt_trichotomy i j with hij | hij | hij
  · have hf := chosen_fresh h j
    exact False.elim (hf (i+1) (by omega) (by omega) (by simpa using he))
  · exact hij
  · have hf := chosen_fresh h i
    exact False.elim (hf (j+1) (by omega) (by omega) (by simpa using he.symm))

private theorem arr_card {a : ℕ → ℕ} (h : Greedy a) (N x : ℕ) :
    (Arr a N x).card = (ArrI a N x).card := by
  apply Finset.card_image_iff.mpr
  intro i hi j hj he
  have hi' := (Finset.mem_filter.mp hi).2
  have hj' := (Finset.mem_filter.mp hj).2
  exact edge_ratio_injective h (by rw [hi', hj', he])

private theorem dep_card {a : ℕ → ℕ} (h : Greedy a) (N x : ℕ) :
    (Dep a N x).card = (DepI a N x).card := by
  apply Finset.card_image_iff.mpr
  intro i hi j hj he
  have hi' := (Finset.mem_filter.mp hi).2
  have hj' := (Finset.mem_filter.mp hj).2
  change a (i+1) = a (j+1) at he
  exact edge_ratio_injective h (by rw [hi', hj', he])

private theorem arr_dep_disjoint {a : ℕ → ℕ} (h : Greedy a)
    {N x : ℕ} (prim : Primitive a N) (hx : 1 < x) :
    Disjoint (Arr a N x) (Dep a N x) := by
  apply Finset.disjoint_left.mpr
  intro z hz hzd
  obtain ⟨i,hi,hez⟩ := Finset.mem_image.mp hz
  obtain ⟨j,hj,hjz⟩ := Finset.mem_image.mp hzd
  have hi' := Finset.mem_filter.mp hi
  have hj' := Finset.mem_filter.mp hj
  have hij := edge_ratio_injective h (show
    ratio (a (i+1)) (a i) = ratio (a (j+1)) (a j) by
      rw [hi'.2, hj'.2, hez, hjz]
      exact min_comm _ _)
  subst j
  have hc := prim i (Finset.mem_range.mp hi'.1)
  rw [hi'.2, hj'.2] at hc
  simp at hc
  omega

private theorem dep_low {a : ℕ → ℕ} (h : Greedy a) {N x B : ℕ}
    (prim : Primitive a N) (hB : 0 < B) (hf : Fresh a N x B) :
    Dep a N x ⊆ Low x B := by
  intro z hz
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨hi,he⟩ := Finset.mem_filter.mp hi
  have hi := Finset.mem_range.mp hi
  have hc := prim i hi
  rw [he] at hc
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
    (departure_below_fresh h hf hB hi he), positive a h _, hc⟩

private theorem arr_low {a : ℕ → ℕ} (h : Greedy a) {N x B : ℕ}
    (prim : Primitive a N) :
    (Arr a N x).filter (fun z => z < B) ⊆ Low x B := by
  intro z hz
  obtain ⟨ha,hlt⟩ := Finset.mem_filter.mp hz
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨hi,he⟩ := Finset.mem_filter.mp hi
  have hc := prim i (Finset.mem_range.mp hi)
  rw [he] at hc
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, positive a h _, hc.symm⟩

-- High predecessors at a multiple are a subset of high predecessors
-- at its divisor, by the strictly earlier arrival lift.
private theorem high_arr_subset {a : ℕ → ℕ} (h : Greedy a) {N u v d : ℕ}
    (prim : Primitive a N) (hu : 0 < u) (hv : 0 < v) (hd : 1 < d)
    (hf : Fresh a N u v) :
    (Arr a N (d*u)).filter (fun z => v ≤ z) ⊆
      (Arr a N u).filter (fun z => v ≤ z) := by
  intro z hz
  obtain ⟨ha,hz⟩ := Finset.mem_filter.mp hz
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨hi,he⟩ := Finset.mem_filter.mp hi
  have hi := Finset.mem_range.mp hi
  obtain ⟨j,hj,hej,hju⟩ := high_arrival_lift h prim hu hv hd hf hi he hz
  exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
    ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hj.trans hi), hju⟩,hej⟩,hz⟩

private theorem saturation_subset {a : ℕ → ℕ} (h : Greedy a)
    {N x B : ℕ} (prim : Primitive a N) (hx : 0 < x)
    (hs : ∀ z, 0 < z → z < B → Nat.Coprime x z → ¬ Fresh a N x z) :
    Low x B ⊆ Arr a N x ∪ Dep a N x := by
  intro z hz
  obtain ⟨hz,hpos,hcop⟩ := Finset.mem_filter.mp hz
  obtain ⟨i,hi,he⟩ := used_edge h prim hx hpos hcop
    (hs z hpos (Finset.mem_range.mp hz) hcop)
  rcases he with he | he
  · exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr
      ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,he.1⟩,he.2⟩))
  · exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr
      ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,he.2⟩,he.1⟩))

-- An arrival at a proper multiple must be charged to a low candidate
-- or to a high arrival at its divisor, with a penalty for low arrivals there.
private theorem multiple_arrival_bound {a : ℕ → ℕ} (h : Greedy a)
    {N u v d : ℕ} (prim : Primitive a N) (hu : 1 < u) (hv : 0 < v)
    (hd : 1 < d) (hf : Fresh a N u v) (hcur : a N ≠ u) :
    (Arr a N (d*u)).card + 2*((Arr a N u).filter (fun z => z < v)).card ≤
      (Low u v).card + (Low (d*u) v).card := by
  have hbal := visit_balance a N u
  rw [h.1] at hbal
  have hu1 : 1 ≠ u := by omega
  simp only [hu1, hcur, if_false, Nat.add_zero] at hbal
  rw [← arr_card h, ← dep_card h] at hbal
  have hD := dep_low h prim hv hf
  have hA := arr_low h (x := u) (B := v) prim
  have hdj := arr_dep_disjoint h prim hu
  have hdl : Disjoint ((Arr a N u).filter (fun z => z < v)) (Dep a N u) :=
    Disjoint.mono_left (Finset.filter_subset _ _) hdj
  have hl := Finset.card_le_card (Finset.union_subset hA hD)
  rw [Finset.card_union_of_disjoint hdl] at hl
  have hsplit (x : ℕ) :
      ((Arr a N x).filter (fun z => z < v)).card +
      ((Arr a N x).filter (fun z => v ≤ z)).card = (Arr a N x).card := by
    simpa only [not_lt] using
      Finset.card_filter_add_card_filter_not (s := Arr a N x) (fun z => z < v)
  have hsu := hsplit u
  have hsdu := hsplit (d*u)
  have hhigh := Finset.card_le_card (high_arr_subset h prim (by omega) hv hd hf)
  have hlow := Finset.card_le_card (arr_low h (x := d*u) (B := v) prim)
  omega

private theorem nonunit_dep_le_arr {a : ℕ → ℕ} (h : Greedy a)
    {N x : ℕ} (hx : 1 < x) : (Dep a N x).card ≤ (Arr a N x).card := by
  have hb := visit_balance a N x
  rw [h.1, ← arr_card h, ← dep_card h] at hb
  have hx1 : 1 ≠ x := by omega
  simp only [hx1, if_false, Nat.add_zero] at hb
  split at hb <;> omega

-- At the current nonunit endpoint exactly one arrival has not yet
-- been paired with a departure. Retain the lost slot in the count.
private theorem nonunit_dep_balance {a : ℕ → ℕ} (h : Greedy a)
    {N x : ℕ} (hx : 1 < x) :
    (Dep a N x).card + (if a N = x then 1 else 0) = (Arr a N x).card := by
  have hb := visit_balance a N x
  rw [h.1, ← arr_card h, ← dep_card h] at hb
  have hx1 : 1 ≠ x := by omega
  simpa only [hx1, if_false, Nat.add_zero] using hb.symm

-- Exact lower-arrival penalty for saturation at a proper multiple.
private theorem saturation_count {a : ℕ → ℕ} (h : Greedy a)
    {N u v d : ℕ} (prim : Primitive a N) (hu : 1 < u) (hv : 0 < v)
    (hd : 1 < d) (hf : Fresh a N u v) (hcur : a N ≠ u)
    (hs : ∀ z, 0 < z → z < d*v → Nat.Coprime (d*u) z →
      ¬ Fresh a N (d*u) z) :
    (Low (d*u) (d*v)).card +
      4*((Arr a N u).filter (fun z => z < v)).card ≤
      2*((Low u v).card + (Low (d*u) v).card) := by
  have ha := multiple_arrival_bound h prim hu hv hd hf hcur
  have hb := nonunit_dep_le_arr h (N := N) (x := d*u) (by nlinarith)
  have hsat := Finset.card_le_card (saturation_subset h prim (Nat.mul_pos (by omega : 0 < d) (by omega : 0 < u)) hs)
  have hunion := Finset.card_union_le (Arr a N (d*u)) (Dep a N (d*u))
  omega

-- Sharpen saturation by the unmatched last arrival at the current row.
private theorem saturation_count_endpoint {a : ℕ → ℕ} (h : Greedy a)
    {N u v d : ℕ} (prim : Primitive a N) (hu : 1 < u) (hv : 0 < v)
    (hd : 1 < d) (hf : Fresh a N u v) (hcur : a N ≠ u)
    (hs : ∀ z, 0 < z → z < d*v → Nat.Coprime (d*u) z →
      ¬ Fresh a N (d*u) z) :
    (Low (d*u) (d*v)).card +
      4*((Arr a N u).filter (fun z => z < v)).card +
      (if a N = d*u then 1 else 0) ≤
      2*((Low u v).card + (Low (d*u) v).card) := by
  have ha := multiple_arrival_bound h prim hu hv hd hf hcur
  have hb := nonunit_dep_balance h (N := N) (x := d*u) (by nlinarith)
  have hsat := Finset.card_le_card (saturation_subset h prim (Nat.mul_pos (by omega : 0 < d) (by omega : 0 < u)) hs)
  have hunion := Finset.card_union_le (Arr a N (d*u)) (Dep a N (d*u))
  omega

-- Multiples k*v below the dilation cutoff cannot arrive at d*u:
-- the still-fresh ratio v:u would furnish the smaller destination k*u.
private theorem saturated_scaled_departure {a : ℕ → ℕ} (h : Greedy a)
    {N u v d k : ℕ} (prim : Primitive a N) (hu : 0 < u) (hv : 0 < v)
    (hk : 0 < k) (hkd : k < d) (hf : Fresh a N u v)
    (hc : Nat.Coprime (d*u) (k*v))
    (hs : ∀ z, 0 < z → z < d*v → Nat.Coprime (d*u) z →
      ¬ Fresh a N (d*u) z) : k*v ∈ Dep a N (d*u) := by
  have hpos : 0 < d*u := Nat.mul_pos (by omega) hu
  have hkpos : 0 < k*v := Nat.mul_pos hk hv
  have hlt : k*v < d*v := Nat.mul_lt_mul_of_pos_right hkd hv
  obtain ⟨i,hi,he⟩ := used_edge h prim hpos hkpos hc (hs _ hkpos hlt hc)
  rcases he with he | he
  · exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,he.1⟩,he.2⟩
  · have hdec := decreasing_multiplier h hi hu hk (fresh_comm.mp hf) he.1 he.2
    omega

-- The direction of a missing-neighbor scaled departure is relevant:
-- for an arrival at the current row, one fewer departure is possible.
private theorem scaled_departure_count_endpoint {a : ℕ → ℕ} (h : Greedy a)
    {N u v d : ℕ} (prim : Primitive a N) (hu : 1 < u) (hv : 0 < v)
    (hd : 1 < d) (hf : Fresh a N u v) (hcur : a N ≠ u)
    (hc : Nat.Coprime (d*u) v)
    (hs : ∀ z, 0 < z → z < d*v → Nat.Coprime (d*u) z →
      ¬ Fresh a N (d*u) z) :
    (Low (d*u) d).card + 2*((Arr a N u).filter (fun z => z < v)).card +
      (if a N = d*u then 1 else 0) ≤
      (Low u v).card + (Low (d*u) v).card := by
  have hcard : (Low (d*u) d).card ≤ (Dep a N (d*u)).card := by
    apply Finset.card_le_card_of_injOn (fun k : ℕ => k*v)
    · intro k hk
      obtain ⟨hklt,hkp,hkc⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hk)
      exact Finset.mem_coe.mpr (saturated_scaled_departure h prim (by omega) hv hkp
        (Finset.mem_range.mp hklt) hf (hkc.mul_right hc) hs)
    · intro k hk l hl he
      exact Nat.eq_of_mul_eq_mul_right hv he
  have ha := multiple_arrival_bound h prim hu hv hd hf hcur
  have hb := nonunit_dep_balance h (N := N) (x := d*u) (by nlinarith)
  omega

-- All coprime multiples of v below d*v are distinct forced departures.
private theorem scaled_departure_count {a : ℕ → ℕ} (h : Greedy a)
    {N u v d : ℕ} (prim : Primitive a N) (hu : 1 < u) (hv : 0 < v)
    (hd : 1 < d) (hf : Fresh a N u v) (hcur : a N ≠ u)
    (hc : Nat.Coprime (d*u) v)
    (hs : ∀ z, 0 < z → z < d*v → Nat.Coprime (d*u) z →
      ¬ Fresh a N (d*u) z) :
    (Low (d*u) d).card + 2*((Arr a N u).filter (fun z => z < v)).card ≤
      (Low u v).card + (Low (d*u) v).card := by
  have hcard : (Low (d*u) d).card ≤ (Dep a N (d*u)).card := by
    apply Finset.card_le_card_of_injOn (fun k : ℕ => k*v)
    · intro k hk
      obtain ⟨hklt,hkp,hkc⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hk)
      exact Finset.mem_coe.mpr (saturated_scaled_departure h prim (by omega) hv hkp
        (Finset.mem_range.mp hklt) hf (hkc.mul_right hc) hs)
    · intro k hk l hl he
      exact Nat.eq_of_mul_eq_mul_right hv he
  have ha := multiple_arrival_bound h prim hu hv hd hf hcur
  have hb := nonunit_dep_le_arr h (N := N) (x := d*u) (by nlinarith)
  omega

private theorem low_card_bound (x v : ℕ) (hv : 0 < v) :
    (Low x v).card + 1 ≤ v := by
  have hs : insert 0 (Low x v) ⊆ Finset.range v := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact Finset.mem_range.mpr hv
    · exact (Finset.mem_filter.mp hz).1
  have h0 : 0 ∉ Low x v := by simp [Low]
  have hc := Finset.card_le_card hs
  rwa [Finset.card_insert_of_notMem h0, Finset.card_range] at hc

-- For the missing neighbor 2, all three powers 2,4,8 must be
-- departures when d≥5. The arrival bound permits at most two.
private theorem two_neighbor_no_saturation {a : ℕ → ℕ} (h : Greedy a)
    {N u d : ℕ} (prim : Primitive a N) (hu : 1 < u) (hd : d.Prime)
    (hd5 : 5 ≤ d) (hcop : Nat.Coprime u 2) (hf : Fresh a N u 2)
    (hcur : a N ≠ u) :
    ∃ w, 0 < w ∧ w < d*2 ∧ Nat.Coprime (d*u) w ∧ Fresh a N (d*u) w := by
  by_contra! hs
  have hcd : Nat.Coprime d 2 := (Nat.coprime_primes hd Nat.prime_two).mpr (by omega)
  have hc : Nat.Coprime (d*u) 2 := hcd.mul_left hcop
  have h₂ : 2 ∈ Dep a N (d*u) := by
    simpa using saturated_scaled_departure h prim (by omega : 0 < u)
      (by decide : 0 < (2:ℕ)) (k := 1) (by decide) (by omega) hf
      (by simpa using hc) hs
  have h₄ : 4 ∈ Dep a N (d*u) := by
    have hc4 : Nat.Coprime (d*u) (2*2) := hc.mul_right hc
    exact saturated_scaled_departure h prim (by omega : 0 < u)
      (by decide : 0 < (2:ℕ)) (k := 2) (by decide) (by omega) hf hc4 hs
  have h₈ : 8 ∈ Dep a N (d*u) := by
    have hc8 : Nat.Coprime (d*u) (4*2) := (hc.mul_right hc).mul_right hc
    exact saturated_scaled_departure h prim (by omega : 0 < u)
      (by decide : 0 < (2:ℕ)) (k := 4) (by decide) (by omega) hf hc8 hs
  have hsub : ({2,4,8} : Finset ℕ) ⊆ Dep a N (d*u) := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have hcard := Finset.card_le_card hsub
  have hthree : ({2,4,8} : Finset ℕ).card = 3 := by decide
  rw [hthree] at hcard
  have ha := multiple_arrival_bound h prim hu (by decide : 0 < (2:ℕ)) hd.one_lt hf hcur
  have hb := nonunit_dep_le_arr h (N := N) (x := d*u) (by nlinarith [hd.two_le])
  have hlow := low_card_bound u 2 (by decide)
  have hlow' := low_card_bound (d*u) 2 (by decide)
  omega

-- For a missing edge u:2, saturation at 3*u forces both departures
-- to 2 and 4. There can be no third departure, and the last edge must
-- be outgoing to 4, not incoming to 3*u.
private theorem two_three_endpoint {a : ℕ → ℕ} (h : Greedy a) {n u : ℕ}
    (prim : Primitive a (n+1)) (hu : 1 < u) (hcop : Nat.Coprime u 2)
    (hf : Fresh a (n+1) u 2) (hcur : a (n+1) ≠ u)
    (he : 3*u = a n ∨ 3*u = a (n+1))
    (hs : ∀ z, 0 < z → z < 3*2 → Nat.Coprime (3*u) z →
      ¬ Fresh a (n+1) (3*u) z) :
    a n = 3*u ∧ a (n+1) = 4 := by
  have hc : Nat.Coprime (3*u) 2 := (by decide : Nat.Coprime 3 2).mul_left hcop
  have h₂ : 2 ∈ Dep a (n+1) (3*u) := by
    simpa using saturated_scaled_departure h prim (by omega : 0 < u)
      (by decide : 0 < (2:ℕ)) (k := 1) (by decide) (by decide : 1 < 3)
      hf (by simpa using hc) hs
  have h₄ : 4 ∈ Dep a (n+1) (3*u) := by
    exact saturated_scaled_departure h prim (by omega : 0 < u)
      (by decide : 0 < (2:ℕ)) (k := 2) (by decide) (by decide : 2 < 3)
      hf (hc.mul_right hc) hs
  have hsub : ({2,4} : Finset ℕ) ⊆ Dep a (n+1) (3*u) := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have hcard := Finset.card_le_card hsub
  have htwo : ({2,4} : Finset ℕ).card = 2 := by decide
  rw [htwo] at hcard
  have ha := multiple_arrival_bound h prim hu (by decide : 0 < (2:ℕ))
    (by decide : 1 < 3) hf hcur
  have hb := nonunit_dep_balance h (N := n+1) (x := 3*u) (by omega)
  have hlow := low_card_bound u 2 (by decide)
  have hlow' := low_card_bound (3*u) 2 (by decide)
  have hnc : a (n+1) ≠ 3*u := by
    intro hEq
    simp only [hEq, if_true] at hb
    omega
  have hsrc : a n = 3*u := he.resolve_right (Ne.symm hnc) |>.symm
  have hdepcard : (Dep a (n+1) (3*u)).card ≤ 2 := by
    simp only [hnc, if_false, Nat.add_zero] at hb
    omega
  have hdep : Dep a (n+1) (3*u) = ({2,4} : Finset ℕ) := by
    symm
    apply Finset.eq_of_subset_of_card_le hsub
    rw [htwo]
    exact hdepcard
  have hlast : a (n+1) ∈ Dep a (n+1) (3*u) :=
    Finset.mem_image.mpr ⟨n,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hsrc⟩,rfl⟩
  rw [hdep] at hlast
  simp only [Finset.mem_insert, Finset.mem_singleton] at hlast
  refine ⟨hsrc, hlast.resolve_left ?_⟩
  intro hlast2
  obtain ⟨i,hi,hei⟩ := Finset.mem_image.mp h₄
  obtain ⟨hi,hsi⟩ := Finset.mem_filter.mp hi
  have hi' := Finset.mem_range.mp hi
  have hi_lt : i < n := by
    by_contra! hle
    have hEq : i = n := by omega
    subst i
    omega
  have hf2 : Fresh a i (3*u) 2 := by
    intro k hk hki hr
    have hratio : ratio (a (n+1)) (a n) = ratio (a k) (a (k-1)) := by
      rw [hlast2,hsrc]
      exact hr.symm
    exact chosen_fresh h n k hk (by omega) hratio.symm
  have hbound := fresh_lower_bound h hsi (by decide : 0 < (2:ℕ)) hf2
  omega

-- If the exceptional departure 3*u -> 4 saturates its row, the
-- unit edge must have been incoming. At that earlier unit departure,
-- the smaller unit ratio 1:(2*u) was already consumed. Prior dilation
-- then requires the still-fresh competitor 3 at 2*u.
private theorem two_three_coprime_three {a : ℕ → ℕ} (h : Greedy a) {n u : ℕ}
    (prim : Primitive a (n+1)) (dil : Dilation a n)
    (hu : 1 < u) (hcop : Nat.Coprime u 2)
    (hf : Fresh a (n+1) u 2) (hcur : a (n+1) ≠ u)
    (he : 3*u = a n ∨ 3*u = a (n+1))
    (hs : ∀ z, 0 < z → z < 3*2 → Nat.Coprime (3*u) z →
      ¬ Fresh a (n+1) (3*u) z) :
    Nat.Coprime u 3 := by
  obtain ⟨hsrc, hdst⟩ := two_three_endpoint h prim hu hcop hf hcur he hs
  have hc : Nat.Coprime (3*u) 2 := (by decide : Nat.Coprime 3 2).mul_left hcop
  have h₂ : 2 ∈ Dep a (n+1) (3*u) := by
    simpa using saturated_scaled_departure h prim (by omega : 0 < u)
      (by decide : 0 < (2:ℕ)) (k := 1) (by decide) (by decide : 1 < 3)
      hf (by simpa using hc) hs
  have h₄ : 4 ∈ Dep a (n+1) (3*u) :=
    saturated_scaled_departure h prim (by omega : 0 < u)
      (by decide : 0 < (2:ℕ)) (k := 2) (by decide) (by decide : 2 < 3)
      hf (hc.mul_right hc) hs
  have ha := multiple_arrival_bound h prim hu (by decide : 0 < (2:ℕ))
    (by decide : 1 < 3) hf hcur
  have hb := nonunit_dep_le_arr h (N := n+1) (x := 3*u) (by omega)
  have hl := low_card_bound u 2 (by decide)
  have hl' := low_card_bound (3*u) 2 (by decide)
  have hnot : 1 ∉ Dep a (n+1) (3*u) := by
    intro h₁
    have hsub : ({1,2,4} : Finset ℕ) ⊆ Dep a (n+1) (3*u) := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    have hcard := Finset.card_le_card hsub
    have hthree : ({1,2,4} : Finset ℕ).card = 3 := by decide
    rw [hthree] at hcard
    omega
  obtain ⟨i,hi,hiE⟩ := used_edge h prim (by omega : 0 < 3*u)
    (by decide : 0 < (1:ℕ)) (Nat.coprime_one_right _) (hs 1 (by decide) (by decide)
    (Nat.coprime_one_right _))
  have hiE : a i = 1 ∧ a (i+1) = 3*u := by
    rcases hiE with hiE | hiE
    · exact False.elim (hnot (Finset.mem_image.mpr
        ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,hiE.1⟩,hiE.2⟩))
    · exact hiE
  have hin : i < n := by
    by_contra! hle
    have heq : i = n := by omega
    subst i
    omega
  have hspent : ¬ Fresh a n 1 (2*u) := by
    intro hfr
    have hfi : Fresh a i 1 (2*u) := fun k hk hki => hfr k hk (by omega)
    have hle := fresh_lower_bound h hiE.1 (by omega : 0 < 2*u) hfi
    omega
  obtain ⟨w, hw, hlt, hwc, hwf⟩ := dil u 2 2 (by omega) (by decide)
    (by decide) hcop (fresh_succ.mp hf).1 (Or.inl (by omega))
  have hw3 : w = 3 := by
    interval_cases w
    · exact False.elim (hspent (fresh_comm.mp hwf))
    · have hself : Nat.Coprime 2 2 := hwc.of_dvd_left (dvd_mul_right 2 u)
      exact False.elim ((by decide : ¬ Nat.Coprime 2 2) hself)
    · rfl
  subst w
  exact hwc.of_dvd_left (dvd_mul_left u 2)

-- For two prime factors, the excluded multiples occupy at most
-- v+d slots in the interval [0,d*v), provided v ≤ u.
private theorem prime_pair_low_bound {u v d : ℕ}
    (hu : u.Prime) (hd : d.Prime) (hvu : v ≤ u) :
    d*v ≤ (Low (d*u) (d*v)).card + v + d := by
  let D := (Finset.range v).image (fun k => d*k)
  let U := (Finset.range d).image (fun k => u*k)
  have hs : Finset.range (d*v) ⊆ Low (d*u) (d*v) ∪ D ∪ U := by
    intro z hz
    have hzlt := Finset.mem_range.mp hz
    by_cases hdz : d ∣ z
    · obtain ⟨k, hk⟩ := hdz
      have hklt : k < v := by
        rw [hk] at hzlt
        exact Nat.lt_of_mul_lt_mul_left hzlt
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
        (Or.inr (Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr hklt,hk.symm⟩))))
    by_cases huz : u ∣ z
    · obtain ⟨k,hk⟩ := huz
      have hlt : z < u*d := by
        calc
          z < d*v := hzlt
          _ ≤ d*u := Nat.mul_le_mul_left d hvu
          _ = u*d := Nat.mul_comm _ _
      rw [hk] at hlt
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr
        ⟨k, Finset.mem_range.mpr (Nat.lt_of_mul_lt_mul_left hlt),hk.symm⟩))
    · have hpos : 0 < z := by
        by_contra! hzero
        have hz0 : z = 0 := by omega
        exact hdz (hz0 ▸ dvd_zero d)
      have hcd := hd.coprime_iff_not_dvd.mpr hdz
      have hcu := hu.coprime_iff_not_dvd.mpr huz
      have hc : Nat.Coprime (d*u) z := hcd.mul_left hcu
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
        (Or.inl (Finset.mem_filter.mpr ⟨hz,hpos,hc⟩))))
  have h1 := Finset.card_le_card hs
  have h2 := Finset.card_union_le (Low (d*u) (d*v) ∪ D) U
  have h3 := Finset.card_union_le (Low (d*u) (d*v)) D
  have hD : D.card ≤ v := by
    dsimp [D]
    simpa using (Finset.card_image_le (s := Finset.range v) (f := fun k => d*k))
  have hU : U.card ≤ d := by
    dsimp [U]
    simpa using (Finset.card_image_le (s := Finset.range d) (f := fun k => u*k))
  rw [Finset.card_range] at h1
  omega

private theorem prime_pair_large_no_saturation {a : ℕ → ℕ} (h : Greedy a)
    {N u v d : ℕ} (prim : Primitive a N) (hu : u.Prime) (hd : d.Prime)
    (hv : 2 ≤ v) (hvu : v ≤ u) (hd7 : 7 ≤ d)
    (hf : Fresh a N u v) (hcur : a N ≠ u) :
    ∃ w, 0 < w ∧ w < d*v ∧ Nat.Coprime (d*u) w ∧ Fresh a N (d*u) w := by
  by_contra! hs
  have hct := saturation_count h prim hu.one_lt (by omega) hd.one_lt hf hcur hs
  have hlo := prime_pair_low_bound hu hd hvu
  have hb₁ := low_card_bound u v (by omega)
  have hb₂ := low_card_bound (d*u) v (by omega)
  have hprod : 0 ≤ (d-7)*(v-2) := Nat.zero_le _
  have hprod' : (d-7)*(v-2) + 2*d + 7*v = d*v + 14 := by
    have hd' : d-7+7=d := by omega
    have hv' : v-2+2=v := by omega
    nlinarith
  omega


private def Visited (a : ℕ → ℕ) (N : ℕ) : Finset ℕ :=
  (Finset.range (N+1)).image a

private theorem saturated_visited {a : ℕ → ℕ} (h : Greedy a)
    {N x B : ℕ} (prim : Primitive a N) (hx : 0 < x)
    (hs : ∀ z, 0 < z → z < B → Nat.Coprime x z → ¬ Fresh a N x z) :
    Low x B ⊆ Visited a N := by
  intro z hz
  obtain ⟨hz,hpos,hcop⟩ := Finset.mem_filter.mp hz
  obtain ⟨i,hi,he⟩ := used_edge h prim hx hpos hcop
    (hs z hpos (Finset.mem_range.mp hz) hcop)
  rcases he with he | he
  · exact Finset.mem_image.mpr ⟨i+1,Finset.mem_range.mpr (by omega),he.2⟩
  · exact Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),he.1⟩

-- Except for the current endpoint, every visited vertex has already
-- used its unit ratio. Each visit to 1 exposes at most two such vertices.
private theorem visited_unit_bound {a : ℕ → ℕ} (h : Greedy a)
    {N v : ℕ} (prim : Primitive a N) (hv : 0 < v)
    (hf : Fresh a N 1 v) :
    (Visited a N).card + 1 ≤ 2*v := by
  have hs : Visited a N ⊆ insert (a N) (Arr a N 1 ∪ Dep a N 1) := by
    intro z hz
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hz
    have hi := Finset.mem_range.mp hi
    by_cases hie : i = N
    · exact Finset.mem_insert.mpr (Or.inl (he.symm.trans (congrArg a hie)))
    have hused : ¬ Fresh a N z 1 := fun hfr =>
      fresh_unit_no_occurrence h hfr (by omega : i < N) he
    have hzpos : 0 < z := he ▸ positive a h i
    obtain ⟨k,hk,hkz⟩ := used_edge h prim hzpos (by decide : 0 < (1:ℕ))
      (Nat.coprime_one_right z) hused
    apply Finset.mem_insert.mpr
    right
    apply Finset.mem_union.mpr
    rcases hkz with hkz | hkz
    · exact Or.inl (Finset.mem_image.mpr
        ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk,hkz.2⟩,hkz.1⟩)
    · exact Or.inr (Finset.mem_image.mpr
        ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk,hkz.1⟩,hkz.2⟩)
  have hc := Finset.card_le_card hs
  have hi := Finset.card_insert_le (a N) (Arr a N 1 ∪ Dep a N 1)
  have hu := Finset.card_union_le (Arr a N 1) (Dep a N 1)
  have hD := Finset.card_le_card (dep_low h prim hv hf)
  have hB := low_card_bound 1 v hv
  have hb := visit_balance a N 1
  rw [h.1] at hb
  simp only [if_true] at hb
  rw [← arr_card h, ← dep_card h] at hb
  split at hb <;> omega

private theorem prime_low_bound {d v : ℕ} (hd : d.Prime) :
    d*v ≤ (Low d (d*v)).card + v := by
  let D := (Finset.range v).image (fun k => d*k)
  have hs : Finset.range (d*v) ⊆ Low d (d*v) ∪ D := by
    intro z hz
    have hzl := Finset.mem_range.mp hz
    by_cases hdz : d ∣ z
    · obtain ⟨k,hk⟩ := hdz
      rw [hk] at hzl
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr
        ⟨k,Finset.mem_range.mpr (Nat.lt_of_mul_lt_mul_left hzl),hk.symm⟩))
    · have hp : 0 < z := by
        by_contra! hzero
        have h0 : z = 0 := by omega
        exact hdz (h0 ▸ dvd_zero d)
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr
        ⟨hz,hp,hd.coprime_iff_not_dvd.mpr hdz⟩))
  have h₁ := Finset.card_le_card hs
  have h₂ := Finset.card_union_le (Low d (d*v)) D
  have h₃ : D.card ≤ v := by
    dsimp [D]
    simpa using (Finset.card_image_le (s := Finset.range v) (f := fun k => d*k))
  rw [Finset.card_range] at h₁
  omega

-- A fresh unit ratio makes a prime-multiple frontier of size d*v
-- impossible for d≥3, by counting distinct visited vertices.
private theorem unit_large_no_saturation {a : ℕ → ℕ} (h : Greedy a)
    {N v d : ℕ} (prim : Primitive a N) (hd : d.Prime)
    (hd3 : 3 ≤ d) (hv : 0 < v) (hf : Fresh a N 1 v) :
    ∃ w, 0 < w ∧ w < d*v ∧ Nat.Coprime d w ∧ Fresh a N d w := by
  by_contra! hs
  have hc := Finset.card_le_card (saturated_visited h prim hd.pos hs)
  have hb := visited_unit_bound h prim hv hf
  have hl := prime_low_bound (v := v) hd
  have hmul : 3*v ≤ d*v := Nat.mul_le_mul_right v hd3
  omega


-- If the fresh unit endpoint is not current, it has never occurred.
-- Thus it furnishes a fresh primitive competitor at every coprime row.
private theorem absent_unit_competitor {a : ℕ → ℕ} (h : Greedy a)
    {N x v : ℕ} (prim : Primitive a N) (hx : 0 < x) (hv : 0 < v)
    (hf : Fresh a N 1 v) (hcur : a N ≠ v) (hc : Nat.Coprime x v) :
    Fresh a N x v := by
  by_contra hused
  obtain ⟨i,hi,he⟩ := used_edge h prim hx hv hc hused
  rcases he with he | he
  · by_cases hiN : i+1 = N
    · exact hcur (hiN ▸ he.2)
    · exact fresh_unit_no_occurrence h (fresh_comm.mp hf)
        (by omega : i+1 < N) he.2
  · exact fresh_unit_no_occurrence h (fresh_comm.mp hf) hi he.1

-- The prime-power case admits a uniform residue count, regardless of
-- how large the cofactor is compared with the missing neighbor.
private theorem prime_power_no_saturation {a : ℕ → ℕ} (h : Greedy a)
    {N v d k : ℕ} (prim : Primitive a N) (hd : d.Prime)
    (hd5 : 5 ≤ d) (hk : 0 < k) (hv : 0 < v)
    (hf : Fresh a N (d^k) v) (hcur : a N ≠ d^k) :
    ∃ w, 0 < w ∧ w < d*v ∧ Nat.Coprime (d*(d^k)) w ∧
      Fresh a N (d*(d^k)) w := by
  have hu : 1 < d^k := by
    exact one_lt_pow₀ hd.one_lt (by omega : k ≠ 0)
  by_contra! hs
  have hc := saturation_count h prim hu hv hd.one_lt hf hcur hs
  have he : Low (d*(d^k)) (d*v) = Low d (d*v) := by
    rw [← pow_succ']
    unfold Low
    congr 1
    funext z
    rw [Nat.coprime_pow_left_iff (by omega : 0 < k+1)]
  rw [he] at hc
  have hl := prime_low_bound (v := v) hd
  have h₁ := low_card_bound (d^k) v hv
  have h₂ := low_card_bound (d*(d^k)) v hv
  have hm := Nat.mul_le_mul_right v hd5
  omega


-- An unspent prime unit ratio bounds the entire primitive prefix.
private theorem fresh_prime_bound {a : ℕ → ℕ} (h : Greedy a)
    {N p : ℕ} (prim : Primitive a N) (hp : p.Prime)
    (hf : Fresh a N p 1) : ∀ i ≤ N, a i ≤ p := by
  intro i hi
  cases i with
  | zero => rw [h.1]; exact hp.one_lt.le
  | succ i =>
    have hnd : ¬ p ∣ a i := by
      rintro ⟨d, hd⟩
      have hdpos : 0 < d := by
        have hpos := positive a h i
        rw [hd] at hpos
        exact Nat.pos_of_mul_pos_left hpos
      by_cases he : d = 1
      · exact fresh_unit_no_occurrence h hf (by omega : i < N) (by simpa [he] using hd)
      · exact fresh_unit_no_multiple h prim hf hp.pos (by omega : 1 < d)
          (by omega : i ≤ N) (by simpa [Nat.mul_comm] using hd)
    have hcop : Nat.Coprime (a i) p := (hp.coprime_iff_not_dvd.mpr hnd).symm
    apply fresh_lower_bound h rfl hp.pos
    intro k hk hki hr
    have hkp : Nat.Coprime (a (k-1)) (a k) := by
      have he : k-1+1 = k := by omega
      simpa only [he] using prim (k-1) (by omega)
    have hrs : ratio (a k) (a (k-1)) = ratio (a i) p := by
      exact hr.trans (min_comm _ _)
    rcases endpoint_of_ratio (positive a h (k-1)) (positive a h k) hp.pos
        (positive a h i) hkp hcop.symm hrs with hleft | hright
    · exact fresh_unit_no_occurrence h hf (by omega : k-1 < N) hleft.symm
    · exact fresh_unit_no_occurrence h hf (by omega : k < N) hright.symm

-- An unseen prime supplies a fresh primitive edge from any visited vertex.
private theorem unseen_prime_competitor {a : ℕ → ℕ} (h : Greedy a)
    {N x q i : ℕ} (prim : Primitive a N) (hq : q.Prime)
    (bound : ∀ j ≤ N, a j < q) (hi : i ≤ N) (he : a i = x) :
    Nat.Coprime x q ∧ Fresh a N x q := by
  have hx : 0 < x := he ▸ positive a h i
  have hxq : x < q := he ▸ bound i hi
  have hcop : Nat.Coprime x q := (hq.coprime_iff_not_dvd.mpr
    (fun hdiv => (not_lt_of_ge (Nat.le_of_dvd hx hdiv)) hxq)).symm
  refine ⟨hcop,?_⟩
  intro k hk hkN hr
  have hkp : Nat.Coprime (a (k-1)) (a k) := by
    have heq : k-1+1 = k := by omega
    simpa only [heq] using prim (k-1) (by omega)
  have hrs : ratio (a k) (a (k-1)) = ratio x q := hr.trans (min_comm _ _)
  rcases endpoint_of_ratio (positive a h (k-1)) (positive a h k) hq.pos
    hx hkp hcop.symm hrs with hleft | hright
  · have hb := bound (k-1) (by omega)
    omega
  · have hb := bound k hkN
    omega

-- A missing prime unit ratio rules out saturated competitor intervals
-- containing a prime strictly larger than the missing prime.
private theorem prime_gap_competitor {a : ℕ → ℕ} (h : Greedy a)
    {N p q x B i : ℕ} (prim : Primitive a N) (hp : p.Prime)
    (hf : Fresh a N p 1) (hq : q.Prime) (hpq : p < q) (hqB : q < B)
    (hi : i ≤ N) (he : a i = x) :
    ∃ w, 0 < w ∧ w < B ∧ Nat.Coprime x w ∧ Fresh a N x w := by
  have bound := fresh_prime_bound h prim hp hf
  obtain ⟨hc, hfr⟩ := unseen_prime_competitor h prim hq
    (fun j hj => (bound j hj).trans_lt hpq) hi he
  exact ⟨q,hq.pos,hqB,hc,hfr⟩

private theorem prime_bound_competitor {a : ℕ → ℕ} (h : Greedy a)
    {N p x B i : ℕ} (prim : Primitive a N) (hp : p.Prime)
    (hf : Fresh a N p 1) (hpB : 2*p ≤ B) (hi : i ≤ N) (he : a i = x) :
    ∃ w, 0 < w ∧ w < B ∧ Nat.Coprime x w ∧ Fresh a N x w := by
  obtain ⟨q, hq, hpq, hqle⟩ := Nat.exists_prime_lt_and_le_two_mul p hp.ne_zero
  have hqne : q ≠ 2*p := by
    intro heq
    have hdiv : 2 ∣ q := by rw [heq]; exact dvd_mul_right 2 p
    have htwo := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp hdiv
    have hp2 := hp.two_le
    omega
  exact prime_gap_competitor h prim hp hf hq hpq
    ((lt_of_le_of_ne hqle hqne).trans_le hpB) hi he

-- A complete period of a coprime row has Euler's totient cardinality.
private theorem low_eq_filter {x B : ℕ} (hx : 1 < x) :
    Low x B = (Finset.range B).filter (fun z => Nat.Coprime x z) := by
  ext z
  simp only [Low, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hl,_,hc⟩
    exact ⟨hl,hc⟩
  · rintro ⟨hl,hc⟩
    refine ⟨hl, ?_, hc⟩
    by_contra! hz
    have he : z = 0 := by omega
    subst z
    simp at hc
    omega

private theorem low_period_card {x : ℕ} (hx : 1 < x) (q : ℕ) :
    (Low x (q*x)).card = q*x.totient := by
  rw [low_eq_filter hx]
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, Finset.range_eq_Ico]
    have he : Finset.Ico 0 (q*x+x) = Finset.Ico 0 (q*x) ∪ Finset.Ico (q*x) (q*x+x) :=
      (Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _) (Nat.le_add_right _ _)).symm
    rw [he, Finset.filter_union, Finset.card_union_of_disjoint]
    · rw [Nat.Ico_zero_eq_range, ih, Nat.filter_coprime_Ico_eq_totient, Nat.succ_mul]
    · exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        (Finset.Ico_disjoint_Ico_consecutive 0 (q*x) (q*x+x))

private theorem low_mono_card (x : ℕ) {B C : ℕ} (hBC : B ≤ C) :
    (Low x B).card ≤ (Low x C).card := by
  apply Finset.card_le_card
  intro z hz
  obtain ⟨hz,hpos,hcop⟩ := Finset.mem_filter.mp hz
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((Finset.mem_range.mp hz).trans_le hBC),hpos,hcop⟩

private theorem low_coprime_card {u d B : ℕ} :
    (Low (d*u) B).card ≤ (Low u B).card := by
  apply Finset.card_le_card
  intro z hz
  obtain ⟨hz,hpos,hcop⟩ := Finset.mem_filter.mp hz
  exact Finset.mem_filter.mpr ⟨hz,hpos,hcop.of_dvd_left (dvd_mul_left u d)⟩

private theorem period_no_saturation {a : ℕ → ℕ} (h : Greedy a)
    {N u v d : ℕ} (prim : Primitive a N) (hu : 1 < u) (hv : 0 < v)
    (hd : d.Prime) (hperiod : 4*(v/u+1) < (d-1)*(v/u))
    (hf : Fresh a N u v) (hcur : a N ≠ u) :
    ∃ w, 0 < w ∧ w < d*v ∧ Nat.Coprime (d*u) w ∧ Fresh a N (d*u) w := by
  by_contra! hs
  have hct := saturation_count h prim hu hv hd.one_lt hf hcur hs
  have hdu : 1 < d*u := by have := hd.two_le; nlinarith
  let q := v/u
  have hq : q*u ≤ v := by dsimp [q]; exact Nat.div_mul_le_self v u
  have hq' : v ≤ (q+1)*u := by
    have hmod := Nat.mod_lt v (by omega : 0 < u)
    have hdiv := Nat.mod_add_div v u
    dsimp [q]
    nlinarith
  have hl := low_mono_card (d*u) (B := q*(d*u)) (C := d*v) (by nlinarith)
  rw [low_period_card hdu] at hl
  have hb := low_mono_card u (B := v) (C := (q+1)*u) hq'
  rw [low_period_card hu] at hb
  have hc := low_coprime_card (u := u) (d := d) (B := v)
  have htot := Nat.totient_super_multiplicative d u
  rw [Nat.totient_prime hd] at htot
  have hmul := Nat.mul_le_mul_left q htot
  have hpos : 0 < u.totient := Nat.totient_pos.mpr (by omega)
  have hstrict := Nat.mul_lt_mul_of_pos_right hperiod hpos
  change 4*(q+1)*u.totient < (d-1)*q*u.totient at hstrict
  have hmul' : q*((d-1)*u.totient) ≤ q*(d*u).totient := hmul
  have hcomm : q*((d-1)*u.totient) = (d-1)*q*u.totient := by ring
  rw [hcomm] at hmul'
  have hupper : (Low (d*u) (d*v)).card ≤ 4*((q+1)*u.totient) := by omega
  nlinarith

private theorem surviving_competitor {a : ℕ → ℕ} (h : Greedy a) {n : ℕ}
    (dil : Dilation a n) (hc : Nat.Coprime (a n) (a (n+1)))
    {u v d : ℕ} (hu : 0 < u) (hv : 0 < v) (hd : 1 < d)
    (huv : Nat.Coprime u v) (hf : Fresh a (n+1) u v)
    (hsrc : d*u ≠ a n) (hdst : d*u ≠ a (n+1)) :
    ∃ w, 0 < w ∧ w < d*v ∧ Nat.Coprime (d*u) w ∧ Fresh a (n+1) (d*u) w := by
  have hactive : u ≠ 1 ∨ v ≠ a n := by
    by_contra! hbad
    obtain ⟨hu1,hvcur⟩ := hbad
    have hunit : Fresh a n (a n) 1 := by
      simpa only [hu1, hvcur] using fresh_comm.mp (fresh_succ.mp hf).1
    have hstep := fresh_current_unit_step h hunit
    apply (fresh_succ.mp hf).2
    rw [hstep, hu1, hvcur, ratio, ratio, min_comm]
  obtain ⟨w, hw, hlt, hcop, hwf⟩ := dil u v d hu hv hd huv (fresh_succ.mp hf).1 hactive
  refine ⟨w,hw,hlt,hcop,fresh_succ.mpr ⟨hwf,?_⟩⟩
  intro he
  have ht := endpoint_of_ratio (positive a h n) (positive a h (n+1))
    (Nat.mul_pos (by omega) hu) hw hc hcop he
  exact ht.elim hsrc hdst

-- Conditions that survive the counting and freshness arguments.
private def EndpointResidual : Prop :=
  ∀ {a : ℕ → ℕ} {n u v d : ℕ},
    Greedy a → Primitive a (n+1) → Dilation a n →
    0 < u → 2 ≤ v → d.Prime → Nat.Coprime u v → Fresh a (n+1) u v →
    (d*u = a n ∨ d*u = a (n+1)) → (u ≠ 1 ∨ v ≠ a (n+1)) →
    (∀ p, p.Prime → Fresh a (n+1) p 1 → d*v < 2*p) →
    (u = 1 → ¬ Nat.Coprime d v) → (u = 1 → d = 2) →
    (1 < u → a (n+1) ≠ u) →
    (5 ≤ d → ∀ k : ℕ, 0 < k → u ≠ d^k) →
    (1 < u → (Low (d*u) (d*v)).card +
      4*((Arr a (n+1) u).filter (fun z => z < v)).card ≤
      2*((Low u v).card + (Low (d*u) v).card)) →
    (1 < u → Nat.Coprime (d*u) v → (Low (d*u) d).card +
      2*((Arr a (n+1) u).filter (fun z => z < v)).card ≤
      (Low u v).card + (Low (d*u) v).card) →
    (1 < u → v = 2 → d < 5) →
    (1 < u → v = 2 → d = 3 → a n = 3*u ∧ a (n+1) = 4) →
    (1 < u → v = 2 → d = 3 → Nat.Coprime u 3) →
    (1 < u → (d-1)*(v/u) ≤ 4*(v/u+1)) →
    (1 < u → u ≤ v → d < 11) →
    (u.Prime → v ≤ u → d < 7) →
    (∀ z, 0 < z → z < d*v → Nat.Coprime (d*u) z → ¬ Fresh a (n+1) (d*u) z) →
    False

-- Any failure of preservation must consume the last small competitor
-- at a multiple of an endpoint of a ratio that remains fresh.
private theorem endpoint_dilation (residual : EndpointResidual) {a : ℕ → ℕ} (h : Greedy a) {n : ℕ}
    (prim : Primitive a n) (dil : Dilation a n)
    (hc : Nat.Coprime (a n) (a (n+1)))
    {u v d : ℕ} (hu : 0 < u) (hv : 0 < v) (hdp : d.Prime)
    (huv : Nat.Coprime u v) (hf : Fresh a (n+1) u v)
    (he : d*u = a n ∨ d*u = a (n+1))
    (hactive : u ≠ 1 ∨ v ≠ a (n+1)) :
    ∃ w, 0 < w ∧ w < d*v ∧ Nat.Coprime (d*u) w ∧ Fresh a (n+1) (d*u) w := by
  have hd : 1 < d := hdp.one_lt
  have hp : Primitive a (n+1) := by
    intro k hk
    by_cases hkn : k = n
    · simpa only [hkn] using hc
    · exact prim k (by omega)
  by_cases hv1 : v = 1
  · subst v
    rcases he with he | he
    · exact False.elim (fresh_unit_no_multiple h hp hf hu hd (by omega : n ≤ n+1) he.symm)
    · exact False.elim (fresh_unit_no_multiple h hp hf hu hd (by omega : n+1 ≤ n+1) he.symm)
  have hv2 : 2 ≤ v := by omega
  by_cases hprime : ∃ p, p.Prime ∧ Fresh a (n+1) p 1 ∧ 2*p ≤ d*v
  · obtain ⟨p,hp',hfp,hpB⟩ := hprime
    rcases he with he | he
    · exact prime_bound_competitor h hp hp' hfp hpB (by omega : n ≤ n+1) he.symm
    · exact prime_bound_competitor h hp hp' hfp hpB (by omega : n+1 ≤ n+1) he.symm
  have hnprime : ∀ p, p.Prime → Fresh a (n+1) p 1 → d*v < 2*p := by
    intro p hp' hfp
    by_contra! hle
    exact hprime ⟨p,hp',hfp,hle⟩
  have hunit : u = 1 → ¬ v.Prime := by
    intro hu1 hpv
    subst u
    have hlt := hnprime v hpv (fresh_comm.mp hf)
    have hle : 2*v ≤ d*v := Nat.mul_le_mul_right v (by omega)
    omega
  by_cases hlargeunit : u = 1 ∧ 3 ≤ d
  · obtain ⟨rfl, hd3⟩ := hlargeunit
    simpa only [Nat.mul_one] using unit_large_no_saturation h hp hdp hd3 hv hf
  by_cases hunitcop : u = 1 ∧ Nat.Coprime d v ∧ a (n+1) ≠ v
  · obtain ⟨rfl,hcop,hvcur⟩ := hunitcop
    refine ⟨v,hv,?_,?_,?_⟩
    · nlinarith
    · simpa only [Nat.mul_one] using hcop
    · simpa only [Nat.mul_one] using
        absent_unit_competitor h hp hdp.pos hv hf hvcur hcop
  have hunit_noncoprime : u = 1 → ¬ Nat.Coprime d v := by
    intro hu1 hcop
    exact hunitcop ⟨hu1, hcop, Ne.symm (hactive.resolve_left (by simpa using hu1))⟩
  have hunit2 : u = 1 → d = 2 := by
    intro hu'
    by_contra! hd'
    exact hlargeunit ⟨hu', by omega⟩
  by_contra! hsat
  have hsat' : ∀ z, 0 < z → z < d*v → Nat.Coprime (d*u) z →
      ¬ Fresh a (n+1) (d*u) z := by
    intro z hz hlt hc hfr
    exact hsat z hz hlt hc hfr
  have hcur (hu' : 1 < u) : a (n+1) ≠ u := by
    intro hcur
    rcases he with he | he
    · have hcu := hc
      rw [← he, hcur] at hcu
      have hself : Nat.Coprime u u := hcu.of_dvd_left (dvd_mul_left u d)
      simp at hself
      omega
    · rw [hcur] at he
      nlinarith
  have hnotpow : 5 ≤ d → ∀ k : ℕ, 0 < k → u ≠ d^k := by
    intro hd5 k hk heq
    subst u
    have hu' : 1 < d^k := one_lt_pow₀ hdp.one_lt (by omega : k ≠ 0)
    obtain ⟨w, hw, hlt, hcop, hfr⟩ :=
      prime_power_no_saturation h hp hdp hd5 hk hv hf (hcur hu')
    exact hsat' w hw hlt hcop hfr
  have hcount : 1 < u →
      (Low (d*u) (d*v)).card +
        4*((Arr a (n+1) u).filter (fun z => z < v)).card ≤
        2*((Low u v).card + (Low (d*u) v).card) := by
    intro hu'
    exact saturation_count h hp hu' hv hd hf (hcur hu') hsat'
  have hscaled : 1 < u → Nat.Coprime (d*u) v →
      (Low (d*u) d).card + 2*((Arr a (n+1) u).filter (fun z => z < v)).card ≤
        (Low u v).card + (Low (d*u) v).card := by
    intro hu' hcop
    exact scaled_departure_count h hp hu' hv hd hf (hcur hu') hcop hsat'
  have htwo : 1 < u → v = 2 → d < 5 := by
    intro hu' hv'
    subst v
    by_contra! hd5
    obtain ⟨w, hw, hlt, hcop, hfr⟩ :=
      two_neighbor_no_saturation h hp hu' hdp hd5 huv hf (hcur hu')
    exact hsat' w hw hlt hcop hfr
  have htwo_three : 1 < u → v = 2 → d = 3 →
      a n = 3*u ∧ a (n+1) = 4 := by
    intro hu' hv' hd'
    subst v
    subst d
    exact two_three_endpoint h hp hu' huv hf (hcur hu') he hsat'
  have htwo_three_coprime : 1 < u → v = 2 → d = 3 → Nat.Coprime u 3 := by
    intro hu' hv' hd'
    subst v
    subst d
    exact two_three_coprime_three h hp dil hu' huv hf (hcur hu') he hsat'
  have hperiod : 1 < u → (d-1)*(v/u) ≤ 4*(v/u+1) := by
    intro hu'
    by_contra! hlarge
    obtain ⟨w, hw, hlt, hcop, hfr⟩ :=
      period_no_saturation h hp hu' hv hdp hlarge hf (hcur hu')
    exact hsat' w hw hlt hcop hfr
  have hlargefactor : 1 < u → u ≤ v → d < 11 := by
    intro hu' huv'
    by_contra! hd11
    have hq : 1 ≤ v/u := (Nat.le_div_iff_mul_le (by omega : 0 < u)).mpr (by simpa using huv')
    have hb := hperiod hu'
    have hmul := Nat.mul_le_mul_right (v/u) (by omega : 10 ≤ d-1)
    omega
  have hprimepair : u.Prime → v ≤ u → d < 7 := by
    intro hup hvu
    by_contra! hd7
    obtain ⟨w, hw, hlt, hcop, hfr⟩ :=
      prime_pair_large_no_saturation h hp hup hdp hv2 hvu hd7 hf (hcur hup.one_lt)
    exact hsat' w hw hlt hcop hfr
  exact residual h hp dil hu hv2 hdp huv hf he hactive hnprime
    hunit_noncoprime hunit2 hcur hnotpow hcount hscaled htwo htwo_three htwo_three_coprime
    hperiod hlargefactor hprimepair hsat'

private theorem dilation_step (residual : EndpointResidual) {a : ℕ → ℕ} (h : Greedy a) {n : ℕ}
    (prim : Primitive a n) (dil : Dilation a n)
    (hc : Nat.Coprime (a n) (a (n+1))) : Dilation a (n+1) := by
  apply prime_dilation_to_dilation
  intro u v d hu hv hdp huv hf hactive
  by_cases he : d*u = a n ∨ d*u = a (n+1)
  · exact endpoint_dilation residual h prim dil hc hu hv hdp huv hf he hactive
  · push Not at he
    exact surviving_competitor h dil hc hu hv hdp.one_lt huv hf he.1 he.2

private theorem prefix_invariant (residual : EndpointResidual) {a : ℕ → ℕ} (h : Greedy a) (n : ℕ) :
    Primitive a n ∧ Dilation a n := by
  induction n with
  | zero =>
    exact ⟨fun k hk => by omega, dilation_zero a⟩
  | succ n ih =>
    have hc := primitive_next h ih.2
    refine ⟨?_, dilation_step residual h ih.1 ih.2 hc⟩
    intro k hk
    by_cases he : k = n
    · simpa only [he] using hc
    · exact ih.1 k (by omega)

theorem root (residual : EndpointResidual) : type_of% @OMA.S_oeis_a067992.main := by
  intro a ha hg n
  exact primitive_next ⟨ha,hg⟩ (prefix_invariant residual ⟨ha,hg⟩ n).2

end A067992

namespace OMA.R_oeis_a067992_R3
open OMA.S_oeis_a067992

def H1 : Prop :=
  ∀ (a : ℕ → ℕ) (n v : ℕ),
    a 0 = 1 →
    (∀ k, 0 < k → 0 < a k ∧ Admissible a k (a k) ∧
      ∀ m, 0 < m → m < a k → ¬ Admissible a k m) →
    (∀ k < n+1, Nat.Coprime (a k) (a (k+1))) →
    (∀ x y e : ℕ, 0 < x → 0 < y → 1 < e → Nat.Coprime x y →
      (∀ k, 0 < k → k ≤ n → ratio (a k) (a (k-1)) ≠ ratio y x) →
      (x ≠ 1 ∨ y ≠ a n) →
      ∃ z, 0 < z ∧ z < e*y ∧ Nat.Coprime (e*x) z ∧
        ∀ k, 0 < k → k ≤ n → ratio (a k) (a (k-1)) ≠ ratio z (e*x)) →
    2 ≤ v → 2 ∣ v → v ≠ a (n+1) → (2 = a n ∨ 2 = a (n+1)) →
    (∀ k, 0 < k → k ≤ n+1 → ratio (a k) (a (k-1)) ≠ ratio v 1) →
    (∀ p, p.Prime →
      (∀ k, 0 < k → k ≤ n+1 → ratio (a k) (a (k-1)) ≠ ratio 1 p) → 2*v < 2*p) →
    ∃ w, 0 < w ∧ w < 2*v ∧ Nat.Coprime 2 w ∧
      ∀ k, 0 < k → k ≤ n+1 → ratio (a k) (a (k-1)) ≠ ratio w 2

def H2 : Prop :=
  ∀ (a : ℕ → ℕ) (n u v d : ℕ),
    let low := fun x b : ℕ => ((Finset.range b).filter (fun z => 0 < z ∧ Nat.Coprime x z)).card
    let arrivals := ((((Finset.range (n+1)).filter (fun k => a (k+1) = u)).image a).filter
      (fun z => z < v)).card
    a 0 = 1 →
    (∀ k, 0 < k → 0 < a k ∧ Admissible a k (a k) ∧
      ∀ m, 0 < m → m < a k → ¬ Admissible a k m) →
    (∀ k < n+1, Nat.Coprime (a k) (a (k+1))) →
    (∀ x y e : ℕ, 0 < x → 0 < y → 1 < e → Nat.Coprime x y →
      (∀ k, 0 < k → k ≤ n → ratio (a k) (a (k-1)) ≠ ratio y x) →
      (x ≠ 1 ∨ y ≠ a n) →
      ∃ z, 0 < z ∧ z < e*y ∧ Nat.Coprime (e*x) z ∧
        ∀ k, 0 < k → k ≤ n → ratio (a k) (a (k-1)) ≠ ratio z (e*x)) →
    1 < u → 2 ≤ v → v ≤ u → d.Prime → Nat.Coprime u v →
    (d*u = a n ∨ d*u = a (n+1)) → a (n+1) ≠ u →
    (∀ k, 0 < k → k ≤ n+1 → ratio (a k) (a (k-1)) ≠ ratio v u) →
    (∀ p, p.Prime →
      (∀ k, 0 < k → k ≤ n+1 → ratio (a k) (a (k-1)) ≠ ratio 1 p) → d*v < 2*p) →
    (5 ≤ d → ∀ k : ℕ, 0 < k → u ≠ d^k) →
    low (d*u) (d*v) + 4*arrivals ≤ 2*(low u v + low (d*u) v) →
    (Nat.Coprime (d*u) v → low (d*u) d + 2*arrivals ≤ low u v + low (d*u) v) →
    (v = 2 → d < 5) →
    (v = 2 → d = 3 → a n = 3*u ∧ a (n+1) = 4) →
    (v = 2 → d = 3 → Nat.Coprime u 3) →
    (u.Prime → d < 7) →
    ∃ w, 0 < w ∧ w < d*v ∧ Nat.Coprime (d*u) w ∧
      ∀ k, 0 < k → k ≤ n+1 → ratio (a k) (a (k-1)) ≠ ratio w (d*u)

def H3 : Prop :=
  ∀ (a : ℕ → ℕ) (n u v d : ℕ),
    let low := fun x b : ℕ => ((Finset.range b).filter (fun z => 0 < z ∧ Nat.Coprime x z)).card
    let arrivals := ((((Finset.range (n+1)).filter (fun k => a (k+1) = u)).image a).filter
      (fun z => z < v)).card
    a 0 = 1 →
    (∀ k, 0 < k → 0 < a k ∧ Admissible a k (a k) ∧
      ∀ m, 0 < m → m < a k → ¬ Admissible a k m) →
    (∀ k < n+1, Nat.Coprime (a k) (a (k+1))) →
    (∀ x y e : ℕ, 0 < x → 0 < y → 1 < e → Nat.Coprime x y →
      (∀ k, 0 < k → k ≤ n → ratio (a k) (a (k-1)) ≠ ratio y x) →
      (x ≠ 1 ∨ y ≠ a n) →
      ∃ z, 0 < z ∧ z < e*y ∧ Nat.Coprime (e*x) z ∧
        ∀ k, 0 < k → k ≤ n → ratio (a k) (a (k-1)) ≠ ratio z (e*x)) →
    1 < u → 2 ≤ v → u < v → d.Prime → Nat.Coprime u v →
    (d*u = a n ∨ d*u = a (n+1)) → a (n+1) ≠ u →
    (∀ k, 0 < k → k ≤ n+1 → ratio (a k) (a (k-1)) ≠ ratio v u) →
    (∀ p, p.Prime →
      (∀ k, 0 < k → k ≤ n+1 → ratio (a k) (a (k-1)) ≠ ratio 1 p) → d*v < 2*p) →
    (5 ≤ d → ∀ k : ℕ, 0 < k → u ≠ d^k) →
    low (d*u) (d*v) + 4*arrivals ≤ 2*(low u v + low (d*u) v) →
    (Nat.Coprime (d*u) v → low (d*u) d + 2*arrivals ≤ low u v + low (d*u) v) →
    (d-1)*(v/u) ≤ 4*(v/u+1) → d < 11 →
    ∃ w, 0 < w ∧ w < d*v ∧ Nat.Coprime (d*u) w ∧
      ∀ k, 0 < k → k ≤ n+1 → ratio (a k) (a (k-1)) ≠ ratio w (d*u)

open A067992 in
private theorem endpoint_residual (h1 : H1) (h2 : H2) (h3 : H3) : EndpointResidual := by
  intro a n u v d h hp dil hu hv hdp huv hf he hactive hnprime hunit_noncoprime hunit2
    hcur hnotpow hcount hscaled htwo htwo_three htwo_three_coprime hperiod hlargefactor
    hprimepair hsat
  by_cases hu1 : u = 1
  · have hd2 := hunit2 hu1
    subst u
    subst d
    have heven : 2 ∣ v := by
      by_contra hn
      exact hunit_noncoprime rfl (Nat.prime_two.coprime_iff_not_dvd.mpr hn)
    obtain ⟨w, hw, hlt, hwc, hwf⟩ :=
      h1 a n v h.1 h.2 hp dil hv heven (hactive.resolve_left (by simp))
        (by simpa only [Nat.mul_one] using he) hf hnprime
    exact hsat w hw hlt (by simpa only [Nat.mul_one] using hwc)
      (by simpa only [A067992.Fresh, Nat.mul_one] using hwf)
  · have hu' : 1 < u := by omega
    by_cases hle : v ≤ u
    · obtain ⟨w, hw, hlt, hwc, hwf⟩ :=
        h2 a n u v d h.1 h.2 hp dil hu' hv hle hdp huv he (hcur hu') hf hnprime
          hnotpow (hcount hu') (hscaled hu') (htwo hu') (htwo_three hu')
          (htwo_three_coprime hu') (fun hup => hprimepair hup hle)
      exact hsat w hw hlt hwc hwf
    · have hlt : u < v := by omega
      obtain ⟨w, hw, hwlt, hwc, hwf⟩ :=
        h3 a n u v d h.1 h.2 hp dil hu' hv hlt hdp huv he (hcur hu') hf hnprime
          hnotpow (hcount hu') (hscaled hu') (hperiod hu') (hlargefactor hu' hlt.le)
      exact hsat w hw hwlt hwc hwf

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a067992.main := by
  intro h1 h2 h3
  exact A067992.root (endpoint_residual h1 h2 h3)

end OMA.R_oeis_a067992_R3
