import OMAReductions.R_Erdos1135_erdos_1135_R3

-- Reduction Erdos1135.erdos_1135.R3.H1.R3 of step Erdos1135.erdos_1135.R3.H1
-- Credit: @kumagi

/-!
# A three-quarters exponent for inverse Collatz shells

For odd x take the odd predecessors y with 3y+1 = 2^e x, 1 ≤ e ≤ 16.
The weight c(x mod 243) / x^(3/4) gains at least one percent in total
on these children. The table is checked modulo 729 with integer arithmetic.
Different pairs (x,e) have different children, even in the presence of
cycles. Subtracting the entire mass inside X⁴ gives a lower bound of
order X³ in the outer shell, for any locally backward-closed set.

The inverse growth approach is related to the difference inequalities
of Krasikov and Lagarias. Here a single generation and a finite sum
suffice. No theorem about the global behavior of orbits is assumed
in proving the shell bound.
-/

namespace OMA.R_Erdos1135_erdos_1135_R3_H1_R3

open Finset Function CollatzConjecture

/- The 243 entries of c were found by repeatedly replacing each
entry r by the minimum weighted child sum over its three lifts modulo
729 and then rescaling. Indices divisible by 3 have zero weight.
The 16 entries of b round down a million times (3/2^e)^(3/4).
The search is unnecessary for verification. Cubing the scale ratio
and taking fourth powers gives the integer test in the second clause. -/
set_option maxRecDepth 4000 in
set_option maxHeartbeats 5000000 in
lemma certificate :
    ∃ c b : ℕ → ℕ,
    (∀ r : ℕ, r < 243 → c r ≤ 150000 ∧ (r % 3 ≠ 0 → 10000 ≤ c r)) ∧
    (∀ i : ℕ, i < 16 → (b i)^4 * (2^(i+1))^3 ≤ 27 * 1000000^4) ∧
    ∀ r : ℕ, r < 729 →
      1010000 * c (r%243) ≤
        ∑ i ∈ (range 16).filter (fun i => 2^(i+1)*r % 3 = 1),
          b i * c ((2^(i+1)*r / 3)%243) := by
  let c := fun r : ℕ => ([
    0,42494,71465,0,34654,38358,0,16007,58280,0,64520,49186,
    0,61080,26921,0,14940,72786,0,39492,108509,0,47303,18747,
    0,10687,102724,0,45312,53631,0,25449,25126,0,11259,33040,
    0,45200,66417,0,44693,26834,0,21684,79555,0,31608,79259,
    0,42496,17973,0,11558,50802,0,31345,76206,0,21906,38744,
    0,15005,42801,0,42271,56329,0,38987,18936,0,15975,104847,
    0,28312,76017,0,87591,19896,0,10000,75164,0,45171,57478,
    0,25922,36469,0,15587,46438,0,77743,53158,0,67595,34426,
    0,16658,71469,0,30271,103167,0,68015,19439,0,10911,147568,
    0,44114,52715,0,24207,27752,0,10807,36841,0,65179,52003,
    0,64044,25235,0,22808,89817,0,29246,71091,0,43279,23458,
    0,11147,65568,0,31889,97420,0,19646,26867,0,15956,49237,
    0,47128,47614,0,30207,18604,0,23037,147310,0,33493,87722,
    0,62342,16818,0,11830,143877,0,34176,75968,0,27612,46220,
    0,20470,43595,0,61343,55028,0,87745,26215,0,16501,75036,
    0,30921,130748,0,53405,17352,0,13948,113681,0,57926,51477,
    0,29277,28016,0,11062,38298,0,52159,50909,0,85550,20304,
    0,27482,114388,0,32720,78527,0,44616,18350,0,10318,63813,
    0,30609,74191,0,22772,31005,0,12073,40711,0,46692,51259,
    0,37943,18175,0,18436,109145,0,30479,109617,0,64898,18110,
    0,10768,107709] : List ℕ).getD r 0
  let b := fun i : ℕ =>
    ([1355403,805927,479207,284938,169425,100740,59900,35617,21178,12592,7487,4452,2647,1574,935,556] : List ℕ).getD i 0
  refine ⟨c, b, ?_, ?_, ?_⟩
  · intro r hr
    exact (by decide : ∀ r : Fin 243, c r ≤ 150000 ∧ (r.val % 3 ≠ 0 → 10000 ≤ c r)) ⟨r,hr⟩
  · intro i hi
    exact (by decide : ∀ i : Fin 16, (b i)^4 * (2^(i.val+1))^3 ≤ 27*1000000^4) ⟨i,hi⟩
  · intro r hr
    rw [sum_filter, ← List.toFinset_range, List.sum_toFinset _ List.nodup_range]
    exact (by decide : ∀ r : Fin 729, 1010000 * c (r.val%243) ≤
      ((List.range 16).map fun i => if 2^(i+1)*r.val % 3 = 1 then
        b i * c ((2^(i+1)*r.val / 3)%243) else 0).sum) ⟨r, hr⟩


lemma lift_table (c b : ℕ → ℕ)
    (tab : ∀ r : ℕ, r < 729 →
      1010000 * c (r%243) ≤
        ∑ i ∈ (range 16).filter (fun i => 2^(i+1)*r % 3 = 1),
          b i * c ((2^(i+1)*r / 3)%243)) (x : ℕ) :
    1010000 * c (x%243) ≤
      ∑ i ∈ (range 16).filter (fun i => 2^(i+1)*x % 3 = 1),
        b i * c ((2^(i+1)*x / 3)%243) := by
  have h := tab (x%729) (by omega)
  rw [Nat.mod_mod_of_dvd _ (by decide : 243 ∣ 729), sum_filter] at h
  rw [sum_filter]
  refine h.trans (le_of_eq (sum_congr rfl ?_))
  intro i _
  have he : 2^(i+1)*(x%729) % 729 = 2^(i+1)*x % 729 :=
    (Nat.mod_modEq x 729).mul_left _
  rw [show 2^(i+1)*(x%729) % 3 = 2^(i+1)*x % 3 by omega,
    show 2^(i+1)*(x%729) / 3 % 243 = 2^(i+1)*x / 3 % 243 by omega]

lemma child {x i : ℕ} (hx : 1 < x) (ho : x % 2 = 1)
    (hi : i ∈ (range 16).filter (fun i => 2^(i+1)*x % 3 = 1)) :
    let y := 2^(i+1)*x / 3
    3*y+1 = 2^(i+1)*x ∧ 1 < y ∧ y%2 = 1 ∧ 2^(i+1)*x ≤ 65536*x := by
  intro y
  obtain ⟨hr, hmod⟩ := mem_filter.mp hi
  have hil := mem_range.mp hr
  have hpow : 1 ≤ (2:ℕ)^i := Nat.one_le_pow i 2 (by omega)
  have he : 2^(i+1)*x = 2*(2^i*x) := by rw [pow_succ]; ring
  have hge := Nat.mul_le_mul_right x hpow
  have hle : 2^(i+1)*x ≤ 65536*x :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : i+1 ≤ 16))
  unfold y
  omega

lemma unique_label {x x' i i' : ℕ} (h : x % 2 = 1) (h' : x' % 2 = 1)
    (he : 2^(i+1)*x = 2^(i'+1)*x') : x = x' ∧ i = i' := by
  have aux (u v j k : ℕ) (hu : u%2 = 1) (hj : j < k)
      (eq : 2^(j+1)*u = 2^(k+1)*v) : False := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show j+1 ≤ k by omega)
    rw [hd, add_assoc, pow_add 2 (j+1) (d+1), mul_assoc] at eq
    have hu' := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (2:ℕ)^(j+1)) eq
    rw [pow_succ, mul_comm (2^d), mul_assoc] at hu'
    omega
  rcases lt_trichotomy i i' with hlt | rfl | hgt
  · exact (aux x x' i i' h hlt he).elim
  · exact ⟨Nat.eq_of_mul_eq_mul_left (by positivity) he, rfl⟩
  exact (aux x' x i' i h' hgt he.symm).elim


lemma three_quarters_power (x : ℕ) : ((x:ℝ)^(3/4:ℝ))^4 = (x:ℝ)^3 := by
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num

lemma one_weight {x y d b : ℕ} (hx : 0 < x) (hy : 0 < y)
    (he : 3*y+1 = d*x) (hb : b^4 * d^3 ≤ 27*1000000^4) (v : ℕ) :
    ((b*v : ℕ) : ℝ) / (x:ℝ)^(3/4:ℝ) ≤ 1000000 * ((v:ℝ) / (y:ℝ)^(3/4:ℝ)) := by
  have hn : b^4 * y^3 ≤ 1000000^4 * x^3 := by
    have h : b^4 * (3*y)^3 ≤ b^4 * (d*x)^3 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3)
    rw [mul_pow, mul_pow] at h
    nlinarith [Nat.mul_le_mul_right (x^3) hb]
  have hrat : (b:ℝ) * (y:ℝ)^(3/4:ℝ) ≤ 1000000 * (x:ℝ)^(3/4:ℝ) := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 4 ≠ 0)).mp
    rw [mul_pow, mul_pow, three_quarters_power, three_quarters_power]
    exact_mod_cast hn
  rw [Nat.cast_mul, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hrat (Nat.cast_nonneg (α := ℝ) v)]


/-- An expanding measure on odd sources. Only the parent residue
modulo 729 is needed to certify this inequality for all x. -/
lemma expanding_measure :
    ∃ w : ℕ → ℝ,
      (∀ x, 0 ≤ w x) ∧
      (∀ x, x % 3 ≠ 0 → 0 < w x) ∧
      (∀ X x : ℕ, X^4 < x → w x * (X:ℝ)^3 ≤ 150000) ∧
      ∀ x : ℕ, 1 < x → x % 2 = 1 →
        1010000 * w x ≤ 1000000 *
          ∑ i ∈ (range 16).filter (fun i => 2^(i+1)*x % 3 = 1), w (2^(i+1)*x / 3) := by
  obtain ⟨c, b, hc, hb, ht⟩ := certificate
  let w := fun x : ℕ => (c (x%243) : ℝ) / (x:ℝ)^(3/4:ℝ)
  refine ⟨w, fun x => by unfold w; positivity, ?_, ?_, ?_⟩
  · intro x hx
    have hp : 0 < x := by omega
    have he := (hc (x%243) (by omega)).2 (by omega)
    have hv : 0 < c (x%243) := by omega
    unfold w
    positivity
  · intro X x h
    have hx : 0 < x := by omega
    have he : (X:ℝ)^3 ≤ (x:ℝ)^(3/4:ℝ) := by
      apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 4 ≠ 0)).mp
      rw [three_quarters_power, ← pow_mul, mul_comm (3:ℕ) 4, pow_mul]
      exact_mod_cast Nat.pow_le_pow_left h.le 3
    have hmul := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) (c (x%243)))
    have hc' : (c (x%243) : ℝ) ≤ 150000 := by exact_mod_cast (hc (x%243) (by omega)).1
    unfold w
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact hmul.trans (mul_le_mul_of_nonneg_right hc' (by positivity))
  · intro x hx ho
    let E := (range 16).filter (fun i => 2^(i+1)*x % 3 = 1)
    have he : (1010000:ℝ) * c (x%243) ≤
        ∑ i ∈ E, ((b i * c ((2^(i+1)*x / 3)%243) : ℕ) : ℝ) := by
      exact_mod_cast lift_table c b ht x
    unfold w
    rw [← mul_div_assoc, mul_sum]
    have ha := div_le_div_of_nonneg_right he (by positivity : 0 ≤ (x:ℝ)^(3/4:ℝ))
    rw [Finset.sum_div] at ha
    apply ha.trans
    apply sum_le_sum
    intro i hi
    have h := child hx ho hi
    exact one_weight (by omega : 0 < x) (by have := h.2.1; omega) h.1
      (hb i (mem_range.mp (mem_filter.mp hi).1)) _


lemma transfer (w : ℕ → ℝ) (hw : ∀ x, 0 ≤ w x)
    (grow : ∀ x : ℕ, 1 < x → x % 2 = 1 →
        1010000 * w x ≤ 1000000 *
          ∑ i ∈ (range 16).filter (fun i => 2^(i+1)*x % 3 = 1), w (2^(i+1)*x / 3))
    (S T : Finset ℕ) (hs : ∀ x ∈ S, 1 < x ∧ x%2 = 1)
    (ht : ∀ x ∈ S, ∀ y i : ℕ, i < 16 → 3*y+1 = 2^(i+1)*x → 1 < y → y%2 = 1 →
      y ∈ T) :
    1010000 * (∑ x ∈ S, w x) ≤ 1000000 * (∑ y ∈ T, w y) := by
  let E := fun x : ℕ => (range 16).filter (fun i => 2^(i+1)*x % 3 = 1)
  let F := fun a : (Σ _ : ℕ, ℕ) => 2^(a.2+1)*a.1 / 3
  have inj : Set.InjOn F ↑(S.sigma E) := by
    rintro ⟨x,i⟩ hi ⟨u,j⟩ hj he
    obtain ⟨hx, hi'⟩ := mem_sigma.mp hi
    obtain ⟨hu, hj'⟩ := mem_sigma.mp hj
    obtain ⟨h1,h2⟩ := hs x hx
    obtain ⟨h3,h4⟩ := hs u hu
    have a := (child h1 h2 hi').1
    have b := (child h3 h4 hj').1
    change 2^(i+1)*x / 3 = 2^(j+1)*u / 3 at he
    obtain ⟨e, e'⟩ := unique_label h2 h4 (a.symm.trans (by rw [he]; exact b))
    change i = j at e'
    subst u j
    rfl
  have sub : (S.sigma E).image F ⊆ T := by
    intro y hy
    obtain ⟨⟨x,i⟩, hi, rfl⟩ := mem_image.mp hy
    obtain ⟨hx, hi'⟩ := mem_sigma.mp hi
    obtain ⟨h1,h2⟩ := hs x hx
    obtain ⟨he,hy,ho,_⟩ := child h1 h2 hi'
    exact ht x hx _ i (mem_range.mp (mem_filter.mp hi').1) he hy ho
  have ht' := sum_le_sum_of_subset_of_nonneg (f := w) sub (fun x _ _ => hw x)
  rw [sum_image inj, sum_sigma] at ht'
  have h := sum_le_sum (s := S) (fun x hx => grow x (hs x hx).1 (hs x hx).2)
  rw [← mul_sum, ← mul_sum] at h
  exact h.trans (mul_le_mul_of_nonneg_left ht' (by norm_num : (0:ℝ) ≤ 1000000))

/-- The constant M depends only on the root, not on X or on the
property P. Only closure at odd sources in the inner interval is
required. The proof remains valid if the root lies on a cycle. -/
lemma shell {n : ℕ} (hn : 1 < n) (ho : n%2 = 1) (h3 : n%3 ≠ 0) :
    ∃ M : ℕ, ∀ X ≥ n, ∀ P : ℕ → Prop, ∀ [DecidablePred P], P n →
      (∀ x : ℕ, 1 < x → x ≤ X^4 → x%2 = 1 → P x →
        ∀ y i : ℕ, i < 16 → 3*y+1 = 2^(i+1)*x → 1 < y → y%2 = 1 → P y) →
      X^3 ≤ M * ((Ioc (X^4) (65536*X^4)).filter fun x => x%2 = 1 ∧ P x).card := by
  obtain ⟨w, hw, hp, htop, grow⟩ := expanding_measure
  have hnw := hp n h3
  obtain ⟨M,hM⟩ := exists_nat_gt (15000000 / w n)
  have hc := (div_lt_iff₀ hnw).mp hM
  refine ⟨M, ?_⟩
  intro X hX P _ hroot hback
  let S := (Icc 2 (X^4)).filter fun x => x%2 = 1 ∧ P x
  let U := (Ioc (X^4) (65536*X^4)).filter fun x => x%2 = 1 ∧ P x
  have hs (x : ℕ) (hx : x ∈ S) : 1 < x ∧ x%2 = 1 :=
    ⟨(mem_Icc.mp (mem_filter.mp hx).1).1, (mem_filter.mp hx).2.1⟩
  have hnS : n ∈ S := by
    have hpow : X ≤ X^4 := Nat.le_self_pow (by decide) X
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hn,hX.trans hpow⟩,ho,hroot⟩
  have hdis : Disjoint S U := by
    apply disjoint_left.mpr
    intro x hx hu
    exact (mem_Ioc.mp (mem_filter.mp hu).1).1.not_ge (mem_Icc.mp (mem_filter.mp hx).1).2
  have htr : 1010000 * (∑ x ∈ S, w x) ≤ 1000000 * (∑ y ∈ S ∪ U, w y) := by
    apply transfer w hw grow S (S ∪ U) hs
    intro x hx y i hi he hy hyo
    obtain ⟨hI,hxo,hpx⟩ := mem_filter.mp hx
    obtain ⟨hlo,hhi⟩ := mem_Icc.mp hI
    have hpy := hback x hlo hhi hxo hpx y i hi he hy hyo
    by_cases h : y ≤ X^4
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨mem_Icc.mpr ⟨hy,h⟩,hyo,hpy⟩))
    have hbound : 2^(i+1)*x ≤ 65536*X^4 :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : i+1 ≤ 16)) hhi
    exact mem_union.mpr (.inr (mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,hyo,hpy⟩))
  rw [sum_union hdis] at htr
  have hbase : w n ≤ 100 * ∑ y ∈ U, w y := by
    linarith [single_le_sum (f := w) (fun x _ => hw x) hnS]
  have hu : (∑ y ∈ U, w y) * (X:ℝ)^3 ≤ U.card * 150000 := by
    rw [sum_mul]
    simpa using (sum_le_sum (s := U) (fun y hy =>
      htop X y (mem_Ioc.mp (mem_filter.mp hy).1).1))
  have final : (X:ℝ)^3 ≤ M * (U.card:ℝ) := by
    apply le_of_mul_le_mul_left _ hnw
    linarith [mul_le_mul_of_nonneg_right hbase (by positivity : 0 ≤ (X:ℝ)^3),
      mul_le_mul_of_nonneg_right hc.le (Nat.cast_nonneg (α := ℝ) U.card)]
  exact_mod_cast final


lemma bounded_of_repeat {n a b : ℕ} (hab : a < b)
    (heq : collatzStep^[a] n = collatzStep^[b] n) :
    ∃ B : ℕ, ∀ k : ℕ, collatzStep^[k] n ≤ B := by
  refine ⟨∑ j ∈ range b, collatzStep^[j] n, ?_⟩
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k < b
    · exact single_le_sum (f := fun j => collatzStep^[j] n)
        (fun _ _ => Nat.zero_le _) (mem_range.mpr hk)
    have h := ih (k-b+a) (by omega)
    rw [iterate_add_apply, heq, ← iterate_add_apply, Nat.sub_add_cancel (by omega : b ≤ k)] at h
    exact h

lemma step_double (x : ℕ) : collatzStep (2*x) = x := by
  simp [collatzStep]

lemma undo_power (i x : ℕ) : collatzStep^[i] (2^i*x) = x := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', mul_assoc, iterate_succ_apply, step_double]
    exact ih

lemma undo_child {x y i : ℕ} (he : 3*y+1 = 2^(i+1)*x) (ho : y%2 = 1) :
    collatzStep^[i+1+1] y = x := by
  have hn : ¬Even y := by rw [Nat.even_iff]; omega
  rw [iterate_succ_apply, collatzStep, if_neg hn, he, undo_power]

/-- Even the intermediate values before reaching the odd parent
are controlled by the same outer cutoff. -/
lemma bounded_power {x H : ℕ} (hx : ∀ k : ℕ, 1 < collatzStep^[k] x ∧ collatzStep^[k] x ≤ H)
    (i : ℕ) (h : 2^i*x ≤ H) :
    ∀ k : ℕ, 1 < collatzStep^[k] (2^i*x) ∧ collatzStep^[k] (2^i*x) ≤ H := by
  induction i with
  | zero => simpa using hx
  | succ i ih =>
    rw [pow_succ', mul_assoc] at h ⊢
    intro k
    cases k with
    | zero =>
      have h1 : 1 < x := (hx 0).1
      have h2 := Nat.mul_le_mul_right x (Nat.one_le_pow i 2 (by omega))
      exact ⟨by change 1 < 2 * (2^i*x); omega, h⟩
    | succ k =>
      rw [iterate_succ_apply, step_double]
      exact ih (by omega) k

lemma bounded_child {x y i X : ℕ} (hX : x ≤ X^4)
    (hx : ∀ k : ℕ, 1 < collatzStep^[k] x ∧ collatzStep^[k] x ≤ 65536*X^4)
    (hi : i < 16) (he : 3*y+1 = 2^(i+1)*x) (hy : 1 < y) (ho : y%2 = 1) :
    ∀ k : ℕ, 1 < collatzStep^[k] y ∧ collatzStep^[k] y ≤ 65536*X^4 := by
  have h : 2^(i+1)*x ≤ 65536*X^4 :=
    Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : i+1 ≤ 16)) hX
  intro k
  cases k with
  | zero => exact ⟨hy, by change y ≤ _; omega⟩
  | succ k =>
    have hn : ¬Even y := by rw [Nat.even_iff]; omega
    rw [iterate_succ_apply, collatzStep, if_neg hn, he]
    exact bounded_power hx _ h _


open scoped Classical

/-- Unconditional predecessor count. The same root is reached
from at least X³/M distinct odd inputs in every indicated shell. -/
lemma ancestors {n : ℕ} (hn : 1 < n) (ho : n%2 = 1) (h3 : n%3 ≠ 0) :
    ∃ M : ℕ, ∀ X ≥ n, X^3 ≤ M * ((Ioc (X^4) (65536*X^4)).filter
      fun y => y%2 = 1 ∧ ∃ k : ℕ, collatzStep^[k] y = n).card := by
  obtain ⟨M, hm⟩ := shell hn ho h3
  refine ⟨M, fun X hX => hm X hX (fun y => ∃ k : ℕ, collatzStep^[k] y = n) ⟨0,rfl⟩ ?_⟩
  rintro x _ _ _ ⟨k, hk⟩ y i _ he _ hy
  exact ⟨k+(i+1+1), by rw [iterate_add_apply, undo_child he hy, hk]⟩

/-- A finite count of long paths with no repetitions. Only
arbitrarily late shells with a small count are needed. -/
def H1 : Prop :=
  ∀ M J : ℕ, ∃ X ≥ J,
    let H := 65536*X^4
    M * ((Ioc (X^4) H).filter fun m => m%2 = 1 ∧
      ∀ b ≤ H, ∀ a < b, collatzStep^[a] m ≠ collatzStep^[b] m).card < X^3

/-- A separate count of paths trapped between 2 and H for H steps.
These must repeat by pigeonhole. The scales may differ from those
for the long distinct paths. -/
def H2 : Prop :=
  ∀ M J : ℕ, ∃ X ≥ J,
    let H := 65536*X^4
    M * ((Ioc (X^4) H).filter fun m => m%2 = 1 ∧
      ∀ k ≤ H, 1 < collatzStep^[k] m ∧ collatzStep^[k] m ≤ H).card < X^3

lemma descent (sparse : H1) (trapped : H2)
    {n : ℕ} (hn : 1 < n) (ho : n%2 = 1) (h3 : n%3 ≠ 0) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨M, hm⟩ := shell hn ho h3
  by_contra! hnd
  by_cases h : ∃ B : ℕ, ∀ k : ℕ, collatzStep^[k] n ≤ B
  · obtain ⟨B,hB⟩ := h
    obtain ⟨X,hX,ht⟩ := trapped M (max n B)
    let P := fun y : ℕ => ∀ k : ℕ,
      1 < collatzStep^[k] y ∧ collatzStep^[k] y ≤ 65536*X^4
    have hp : P n := by
      intro k
      have hpow : X ≤ X^4 := Nat.le_self_pow (by decide) X
      exact ⟨hn.trans_le (hnd k), (hB k).trans (by omega)⟩
    have lower := hm X (by omega) P hp (by
      intro x _ hx _ hpx y i hi he hy hyo
      exact bounded_child hx hpx hi he hy hyo)
    apply ht.not_ge
    refine lower.trans (Nat.mul_le_mul_left _ (card_le_card ?_))
    intro m hm'
    obtain ⟨hI,hodd,hall⟩ := mem_filter.mp hm'
    exact mem_filter.mpr ⟨hI,hodd,fun k _ => hall k⟩
  · obtain ⟨X,hX,ht⟩ := sparse M n
    let P := fun y : ℕ => ¬ ∃ B : ℕ, ∀ k : ℕ, collatzStep^[k] y ≤ B
    have lower := hm X hX P h (by
      intro x _ _ _ hpx y i _ he _ hyo
      rintro ⟨B,hB⟩
      apply hpx
      refine ⟨B, fun k => ?_⟩
      have hx := hB (k+(i+1+1))
      rwa [iterate_add_apply, undo_child he hyo] at hx)
    apply ht.not_ge
    refine lower.trans (Nat.mul_le_mul_left _ (card_le_card ?_))
    intro m hm'
    obtain ⟨hI,hodd,hun⟩ := mem_filter.mp hm'
    exact mem_filter.mpr ⟨hI,hodd,fun _ _ _ hab he => hun (bounded_of_repeat hab he)⟩

theorem main : H1 → H2 → OMA.R_Erdos1135_erdos_1135_R3.H1 := by
  intro sparse trapped n hn hr hs _ _
  apply descent sparse trapped hn
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    omega

end OMA.R_Erdos1135_erdos_1135_R3_H1_R3
