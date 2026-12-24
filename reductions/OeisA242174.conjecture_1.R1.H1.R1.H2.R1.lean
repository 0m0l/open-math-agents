import OMAReductions.R_OeisA242174_conjecture_1_R1_H1_R1
import Mathlib.Algebra.Polynomial.Reverse

/-! Split the smooth Franel tail into existence and primitivity of a large prime.

The two boundary positions are resolved by a lower-half divisibility test.
This uses the merged recurrence and the second-boundary argument from
@mwbimh's desk note #995813.
-/
-- uses note #995813


namespace OMA.R_OeisA242174_conjecture_1_R1_H1_R1_H2_R1

open OeisA242174 Finset Polynomial

private lemma reverse_pow_four {K : Type*} [Field K] (f : K[X]) :
    (f^4).reverse = f.reverse^4 := by
  simp [pow_succ, reverse_mul_of_domain]

private lemma reverse_step (p j : ℕ) [Fact p.Prime] :
    let Q := fun j => (∏ i ∈ range j, (X+C (1+(i:ZMod p))))^4
    (Q (j+1)).reverse = (Q j).reverse * (1+C (1+(j:ZMod p))*X)^4 := by
  dsimp only
  have edge (t : ZMod p) : (X+C t).reverse = 1+C t*X := by
    rw [reverse_add_C]
    simp [Polynomial.reverse]
  simp only [prod_range_succ, mul_pow, reverse_mul_of_domain, reverse_pow_four, edge]

private lemma window {K : Type*} [Field K] (P : K[X]) (t : K) :
    let S := P * (1 + C t * X)^4
    S.coeff 0 = P.coeff 0 ∧ S.coeff 1 = P.coeff 1 + 4*t*P.coeff 0 ∧
      S.coeff 2 = P.coeff 2 + 4*t*P.coeff 1 + 6*t^2*P.coeff 0 := by
  dsimp only
  rw [show P*(1+C t*X)^4 = (((P*(1+C t*X))*(1+C t*X))*(1+C t*X))*(1+C t*X) by ring]
  simp only [mul_add, mul_one, ← mul_assoc, coeff_add, coeff_mul_X_zero, coeff_mul_X,
    coeff_mul_C, add_zero]
  constructor <;> try constructor <;> ring

private lemma coefficients (p j : ℕ) [Fact p.Prime] :
    let Q := fun j => (∏ i ∈ range j, (X+C (1+(i:ZMod p))))^4
    let R := (Q j).reverse
    let x := (j : ZMod p)
    R.coeff 0 = 1 ∧ R.coeff 1 = 2*x*(x+1) ∧
      3*R.coeff 2 = x*(x+1)*(6*x*(x+1)-(2*x+1)) := by
  dsimp only
  let Q := fun j => (∏ i ∈ range j, (X+C (1+(i:ZMod p))))^4
  change (Q j).reverse.coeff 0 = 1 ∧ (Q j).reverse.coeff 1 = 2*(j:ZMod p)*((j:ZMod p)+1) ∧
    3*(Q j).reverse.coeff 2 = (j:ZMod p)*((j:ZMod p)+1)*(6*(j:ZMod p)*((j:ZMod p)+1)-(2*(j:ZMod p)+1))
  induction j with
  | zero =>
    simp [Q, Polynomial.reverse, reflect_one, coeff_one]
  | succ j ih =>
    obtain ⟨h0,h1,h2⟩ := ih
    obtain ⟨s0,s1,s2⟩ := window (Q j).reverse (1+(j : ZMod p))
    have hs : (Q (j+1)).reverse = (Q j).reverse*(1+C (1+(j:ZMod p))*X)^4 :=
      reverse_step p j
    rw [hs, s0, s1, s2, h0, h1, Nat.cast_succ]
    refine ⟨rfl, by ring, ?_⟩
    linear_combination h2

private theorem second_boundary (p n : ℕ) (hp : p.Prime) (hlarge : 5 < p) (he : 3*p = 4*n+5) :
    ¬ p ∣ franel 4 n := by
  let _ : Fact p.Prime := ⟨hp⟩
  let j := p-1-n
  let Q := (∏ i ∈ range j, (X+C (1+(i:ZMod p))))^4
  have hj : 4*j = p+1 := by dsimp [j]; omega
  have hdeg : Q.natDegree = 4*j := by
    unfold Q
    rw [natDegree_pow, natDegree_prod_of_monic _ _ (fun _ _ => monic_X_add_C _)]
    simp only [natDegree_X_add_C, sum_const, card_range, smul_eq_mul, mul_one]
  have hh := OMA.R_OeisA242174_conjecture_1_R1_H1_R1.reflected_coefficients p j hp (by omega) (by omega)
  change _ = -(Q.coeff _ + Q.coeff _ + Q.coeff _) at hh
  rw [coeff_eq_zero_of_natDegree_lt (show Q.natDegree < 2*(p-1) by omega),
      coeff_eq_zero_of_natDegree_lt (show Q.natDegree < 3*(p-1) by omega),
      add_zero, add_zero, show p-1-j=n by dsimp [j]; omega] at hh
  intro hd
  rw [(ZMod.natCast_eq_zero_iff ..).mpr hd, mul_zero, zero_eq_neg] at hh
  have h2 := (coefficients p j).2.2
  change 3*Q.reverse.coeff 2 =
    (j:ZMod p)*((j:ZMod p)+1)*(6*(j:ZMod p)*((j:ZMod p)+1)-(2*(j:ZMod p)+1)) at h2
  rw [coeff_reverse, revAt_le (by omega), show Q.natDegree-2 = p-1 by omega, hh] at h2
  have hj' := congrArg (fun z : ℕ => (z : ZMod p)) hj
  push_cast at hj'
  rw [ZMod.natCast_self, zero_add] at hj'
  have bad : (15 : ZMod p) = 0 := by
    linear_combination -128*h2 -
      (192*(j : ZMod p)^3 + 368*(j : ZMod p)^2 + 188*(j : ZMod p) + 15)*hj'
  have nd : ¬p ∣ 15 := by
    intro h
    have h' : p ∣ 3*5 := h
    rcases hp.dvd_mul.mp h' with h3 | h5
    · have := Nat.le_of_dvd (by decide : 0<3) h3; omega
    · have := Nat.le_of_dvd (by decide : 0<5) h5; omega
  exact nd ((ZMod.natCast_eq_zero_iff 15 p).mp bad)

private theorem forward (p i : ℕ) (hi : 2 ≤ i) :
    let F : ℕ → ZMod p := fun k => franel 4 k
    let A : ZMod p → ZMod p := fun x => 2*(2*x-1)*(3*x^2-3*x+1)
    let D : ZMod p → ZMod p := fun x => 4*x*(4*x-1)*(4*x+1)
    (i : ZMod p)^3 * F i = A (i:ZMod p) * F (i-1) + D ((i:ZMod p)-1) * F (i-2) := by
  intro F A D
  let m := i-2
  have h0 : m+2 = i := by dsimp [m]; omega
  have h1 : m+1 = i-1 := by dsimp [m]; omega
  have hc : ((m:ZMod p)+2) = (i:ZMod p) := by
    simpa only [Nat.cast_add, Nat.cast_ofNat] using congrArg (fun n : ℕ => (n:ZMod p)) h0
  have hB : ((4*(m+1)*(4*(m+1)-1)*(4*(m+1)+1) : ℕ) : ZMod p) =
      D (((m:ZMod p)+2)-1) := by
    push_cast [Nat.cast_sub (by omega : 1 ≤ 4*(m+1))]
    dsimp [D]
    ring
  have hA : ((2*(2*(m+1)+1)*(3*(m+1)^2+3*(m+1)+1) : ℕ) : ZMod p) =
      A ((m:ZMod p)+2) := by
    push_cast
    dsimp [A]
    ring
  have h := congrArg (fun z : ℕ => (z : ZMod p))
    (OMA.R_OeisA242174_conjecture_1_R1.fourth_order_recurrence m)
  have hm : ((m:ZMod p)+2)^3 * F (m+2) =
      A ((m:ZMod p)+2) * F (m+1) + D (((m:ZMod p)+2)-1) * F m := by
    change (((m+2)^3 * franel 4 (m+2):ℕ):ZMod p) =
      ((2*(2*(m+1)+1)*(3*(m+1)^2+3*(m+1)+1)*franel 4 (m+1)
        + 4*(m+1)*(4*(m+1)-1)*(4*(m+1)+1)*franel 4 m : ℕ):ZMod p) at h
    rw [Nat.cast_add, Nat.cast_mul _ (franel 4 (m+1)),
      Nat.cast_mul _ (franel 4 m), hA,hB] at h
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] using h
  rw [hc,h1,h0] at hm
  exact hm

private theorem backward (p i : ℕ) (hi : 2 ≤ i) (hip : i < p) :
    let G : ℕ → ZMod p := fun k => franel 4 (p-1-k)
    let A : ZMod p → ZMod p := fun x => 2*(2*x-1)*(3*x^2-3*x+1)
    let D : ZMod p → ZMod p := fun x => 4*x*(4*x-1)*(4*x+1)
    D (i:ZMod p) * G i =
      -A (i:ZMod p) * G (i-1) + ((i:ZMod p)-1)^3 * G (i-2) := by
  intro G A D
  let F : ℕ → ZMod p := fun k => franel 4 k
  let k := p+1-i
  have hk : 2 ≤ k := by dsimp [k]; omega
  have h0 : k = p-1-(i-2) := by dsimp [k]; omega
  have h1 : k-1 = p-1-(i-1) := by dsimp [k]; omega
  have h2 : k-2 = p-1-i := by dsimp [k]; omega
  have hcast : (k : ZMod p) = 1-(i:ZMod p) := by
    dsimp [k]
    rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
  have h := forward p k hk
  change (k:ZMod p)^3 * F k = A (k:ZMod p) * F (k-1) + D ((k:ZMod p)-1) * F (k-2) at h
  rw [hcast,h1,h2,h0] at h
  change (1-(i:ZMod p))^3 * G (i-2) =
    A (1-(i:ZMod p)) * G (i-1) + D (1-(i:ZMod p)-1) * G i at h
  dsimp only [A,D] at h ⊢
  linear_combination h
private theorem q_cases {p : ℕ} (hp : p.Prime) (hp5 : 5 < p) :
    4*((p+1)/4) = p-1 ∨ 4*((p+1)/4) = p+1 := by
  have hOdd := hp.odd_of_ne_two (by omega)
  obtain ⟨k,hk⟩ := hOdd
  omega

private theorem before_first_reflected (p j : ℕ) (hp : p.Prime) (hp5 : 5 < p)
    (hj : j < (p+1)/4) : (franel 4 (p-1-j) : ZMod p) = 0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have h4 : 4*j < p-1 := by omega
  have hfac : (j.factorial : ZMod p) ≠ 0 := by
    intro he
    have hd := (ZMod.natCast_eq_zero_iff _ _).mp he
    have := hp.dvd_factorial.mp hd
    omega
  have h := OMA.R_OeisA242174_conjecture_1_R1_H1_R1.reflected_coefficients p j hp (by omega) (by omega)
  let Q : (ZMod p)[X] := (∏ i ∈ Finset.range j, (Polynomial.X + Polynomial.C (1+(i : ZMod p))))^4
  have deg : Q.natDegree = 4*j := by
    unfold Q
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_add_C _)]
    simp only [Polynomial.natDegree_X_add_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  change (j.factorial : ZMod p)^4 * (franel 4 (p-1-j) : ZMod p) =
    -(Q.coeff (p-1) + Q.coeff (2*(p-1)) + Q.coeff (3*(p-1))) at h
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (show Q.natDegree < p-1 by omega),
      Polynomial.coeff_eq_zero_of_natDegree_lt (show Q.natDegree < 2*(p-1) by omega),
      Polynomial.coeff_eq_zero_of_natDegree_lt (show Q.natDegree < 3*(p-1) by omega)] at h
  have hz : (j.factorial : ZMod p)^4 * (franel 4 (p-1-j) : ZMod p) = 0 := by simpa only [add_zero, neg_zero] using h
  exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hfac)

private theorem first_reflected_nonzero (p : ℕ) (hp : p.Prime) (hp5 : 5 < p) :
    (franel 4 (p-1-(p+1)/4) : ZMod p) ≠ 0 := by
  let q := (p+1)/4
  intro hz
  change (franel 4 (p-1-q) : ZMod p) = 0 at hz
  rcases q_cases hp hp5 with h | h
  · have h0 := OMA.R_OeisA242174_conjecture_1_R1_H1_R1.monic_boundary p q hp h
    rw [hz, mul_zero] at h0
    let _ : Fact p.Prime := ⟨hp⟩
    exact (neg_ne_zero.mpr (one_ne_zero : (1:ZMod p) ≠ 0)) h0.symm
  · have h0 := second_boundary p (p-1-q) hp hp5 (by dsimp [q] at *; omega)
    exact h0 ((ZMod.natCast_eq_zero_iff _ _).mp hz)

private theorem base_D_zero (p : ℕ) (hp : p.Prime) (hp5 : 5 < p) :
    let D : ZMod p → ZMod p := fun x => 4*x*(4*x-1)*(4*x+1)
    D (((p+1)/4 : ℕ) : ZMod p) = 0 := by
  dsimp only
  rcases q_cases hp hp5 with h | h
  · have h' : (4:ZMod p)*(((p+1)/4:ℕ):ZMod p)+1=0 := by
      have hh : 4*((p+1)/4)+1=p := by omega
      exact_mod_cast (show ((4*((p+1)/4)+1:ℕ):ZMod p) = 0 by rw [hh,ZMod.natCast_self])
    simp only [h', mul_zero]
  · have h' : (4:ZMod p)*(((p+1)/4:ℕ):ZMod p)-1=0 := by
      have hh := congrArg (fun n : ℕ => (n:ZMod p)) h
      push_cast at hh
      rw [ZMod.natCast_self,zero_add] at hh
      exact sub_eq_zero.mpr hh
    simp only [h', mul_zero, zero_mul]


private theorem not_dvd_between {p m : ℕ} (hl : p < m) (hu : m < 2*p) :
    ¬ p ∣ m := by
  rintro ⟨k,hk⟩
  have hk2 : 2 ≤ k := by
    by_contra! h
    interval_cases k <;> simp_all
  have hm := Nat.mul_le_mul_left p hk2
  omega

private theorem interior_units (p j : ℕ) (hp : p.Prime) (hp5 : 5 < p)
    (hl : (p+1)/4 < j) (hu : 2*j < p) :
    let D : ZMod p → ZMod p := fun x => 4*x*(4*x-1)*(4*x+1)
    (j:ZMod p) ≠ 0 ∧ D (j:ZMod p) ≠ 0 := by
  dsimp only
  let _ : Fact p.Prime := ⟨hp⟩
  have hj : (j:ZMod p) ≠ 0 := by
    intro he
    have hv := Nat.le_of_dvd (by omega : 0 < j) ((ZMod.natCast_eq_zero_iff _ _).mp he)
    omega
  have hm : (4:ZMod p)*(j:ZMod p)-1 ≠ 0 := by
    intro he
    have hc : ((4*j-1 : ℕ): ZMod p)=0 := by
      push_cast [Nat.cast_sub (show 1 ≤ 4*j by omega)]
      exact he
    have hl' : p < 4*j-1 := by
      rcases q_cases hp hp5 with h | h <;> omega
    exact not_dvd_between hl' (by omega) ((ZMod.natCast_eq_zero_iff _ _).mp hc)
  have hp' : (4:ZMod p)*(j:ZMod p)+1 ≠ 0 := by
    intro he
    have hc : ((4*j+1 : ℕ): ZMod p)=0 := by push_cast; exact he
    exact not_dvd_between (show p < 4*j+1 by omega) (by omega)
      ((ZMod.natCast_eq_zero_iff _ _).mp hc)
  have h4 : (4:ZMod p) ≠ 0 := by
    intro hz
    have h := Nat.le_of_dvd (by decide : 0 < 4)
      ((ZMod.natCast_eq_zero_iff 4 p).mp (by simpa using hz))
    omega
  exact ⟨hj, mul_ne_zero (mul_ne_zero (mul_ne_zero h4 hj) hm) hp'⟩

private theorem factor_relation (p : ℕ) (hp : p.Prime) (hp5 : 5 < p)
    [Fact p.Prime] (k : ℕ) (hu : 2*((p+1)/4+k) < p) :
    let q := (p+1)/4
    let F : ℕ → ZMod p := fun j => franel 4 j
    let G : ℕ → ZMod p := fun j => franel 4 (p-1-j)
    ∃ w : ZMod p, w ≠ 0 ∧ G (q+k) * F q = w * F (q+k) * G q := by
  intro q F G
  let A : ZMod p → ZMod p := fun x => 2*(2*x-1)*(3*x^2-3*x+1)
  let D : ZMod p → ZMod p := fun x => 4*x*(4*x-1)*(4*x+1)
  let W := fun k => ∏ i ∈ Finset.range k, -((q+i+1:ℕ):ZMod p)^3 / D ((q+i+1:ℕ):ZMod p)
  suffices hs : W k ≠ 0 ∧ G (q+k) * F q = W k * F (q+k) * G q from ⟨W k,hs⟩
  have weight_step (i : ℕ) (h : D ((q+i+1:ℕ):ZMod p) ≠ 0) :
      D ((q+i+1:ℕ):ZMod p) * W (i+1) = -((q+i+1:ℕ):ZMod p)^3 * W i := by
    dsimp only [W]
    rw [Finset.prod_range_succ]
    field_simp
  change 2*(q+k) < p at hu
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => simp [W,mul_comm]
    | succ k =>
      let j := q+(k+1)
      have hd : (j:ZMod p) ≠ 0 ∧ D (j:ZMod p) ≠ 0 :=
        interior_units p j hp hp5 (by dsimp [j,q]; omega) hu
      obtain ⟨ihn,ihg⟩ := ih k (by omega) (by omega)
      have hn : W (k+1) ≠ 0 := by
        simp only [W,Finset.prod_range_succ]
        exact mul_ne_zero ihn (div_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hd.1)) hd.2)
      refine ⟨hn,?_⟩
      change G j * F q = W (k+1) * F j * G q
      have hj : 2 ≤ j := by dsimp [j,q]; omega
      have hjp : j < p := by omega
      have h := forward p j hj
      have h' := backward p j hj hjp
      change (j:ZMod p)^3 * F j = A (j:ZMod p) * F (j-1) + D ((j:ZMod p)-1) * F (j-2) at h
      change D (j:ZMod p) * G j = -A (j:ZMod p) * G (j-1) + ((j:ZMod p)-1)^3 * G (j-2) at h'
      have hW := weight_step k hd.2
      change D (j:ZMod p) * W (k+1) = -(j:ZMod p)^3 * W k at hW
      apply mul_left_cancel₀ hd.2
      rcases k with _|k
      · have hi1 : j-1=q := by dsimp [j] <;> omega
        have hi2 : j-2=q-1 := by dsimp [j] <;> omega
        have hc : (j:ZMod p)-1=(q:ZMod p) := by
          rw [← Nat.cast_one, ← Nat.cast_sub (by omega), hi1]
        have hq0 := before_first_reflected p (q-1) hp hp5 (by dsimp [q]; omega)
        change G (q-1) = 0 at hq0
        have hDq := base_D_zero p hp hp5
        change D (q:ZMod p) = 0 at hDq
        rw [hi1,hc,hDq,zero_mul,add_zero] at h
        rw [hi1,hi2,hq0,mul_zero,add_zero] at h'
        rw [show W 0 = 1 from by simp [W], mul_one] at hW
        linear_combination F q * h' + G q * h - F j * G q * hW
      · have hi1 : j-1=q+(k+1) := by dsimp [j] <;> omega
        have hi2 : j-2=q+k := by dsimp [j] <;> omega
        have hc : (j:ZMod p)-1=((q+(k+1):ℕ):ZMod p) := by
          rw [← Nat.cast_one, ← Nat.cast_sub (by omega), hi1]
        have h2 := (ih k (by omega) (by omega)).2
        have hDprev : D (((q+k+1:ℕ):ZMod p)) ≠ 0 :=
          (interior_units p (q+k+1) hp hp5 (by dsimp [q]; omega) (by omega)).2
        have hWprev := weight_step k hDprev
        have hdarg : q+k+1=q+(k+1) := by omega
        rw [hdarg,← hc] at hWprev
        rw [hi1,hi2] at h h'
        linear_combination F q * h' + W (k+1) * G q * h -
          F j * G q * hW - A (j:ZMod p) * ihg +
          ((j:ZMod p)-1)^3 * h2 + F (q+k) * G q * hWprev


/-- The zero set above half the prime reflects to earlier zeros up to
the first automatic zero. -/
private theorem zero_reflects (p j : ℕ) (hp : p.Prime) (hp5 : 5 < p)
    (hl : (p+1)/4 ≤ j) (hu : 2*j < p) (hz : p ∣ franel 4 (p-1-j)) :
    p ∣ franel 4 j := by
  let _ : Fact p.Prime := ⟨hp⟩
  let q := (p+1)/4
  let k := j-q
  let F : ℕ → ZMod p := fun j => franel 4 j
  let G : ℕ → ZMod p := fun j => franel 4 (p-1-j)
  have hj : q+k=j := by dsimp [k,q] at *; omega
  obtain ⟨w,hn,hrel⟩ := factor_relation p hp hp5 k
    (by change 2*(q+k) < p; simpa only [hj] using hu)
  change G (q+k) * F q = w * F (q+k) * G q at hrel
  have hg : G j = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hz
  rw [hj,hg,zero_mul] at hrel
  have hq : G q ≠ 0 := first_reflected_nonzero p hp hp5
  have hf : F j = 0 := ((mul_eq_zero.mp ((mul_eq_zero.mp hrel.symm).resolve_right hq)).resolve_left hn)
  exact (ZMod.natCast_eq_zero_iff _ _).mp hf

/-- To decide whether a boundary prime is primitive, it suffices to
exclude zeros at indices below half the prime. -/
private theorem boundary_primitive (p n : ℕ) (hp : p.Prime) (hp5 : 5 < p)
    (hb : 4*n=3*p+1 ∨ 4*n+1=3*p)
    (low : ∀ k, 0 < k → 2*k < p → ¬p ∣ franel 4 k) :
    p ∣ franel 4 n ∧ ∀ k, 0 < k → k < n → ¬p ∣ franel 4 k := by
  let q := (p+1)/4
  have hq := q_cases hp hp5
  have hn : n = p-q := by
    dsimp [q]
    rcases hb with hb | hb <;> omega
  have hg := before_first_reflected p (q-1) hp hp5 (by dsimp [q]; omega)
  have hf : p ∣ franel 4 n := by
    have he : p-1-(q-1)=n := by dsimp [q] at *; omega
    exact (ZMod.natCast_eq_zero_iff _ _).mp (by simpa only [he] using hg)
  refine ⟨hf, fun k hk hkn hd => ?_⟩
  by_cases hlo : 2*k < p
  · exact low k hk hlo hd
  · let j := p-1-k
    have hi : p-1-j=k := by dsimp [j,q] at *; omega
    have hrel : p ∣ franel 4 (p-1-j) := hi.symm ▸ hd
    have hqj : q ≤ j := by dsimp [j]; omega
    have hjp : 2*j < p := by
      have hOdd := hp.odd_of_ne_two (by omega)
      obtain ⟨t,ht⟩ := hOdd
      dsimp [j]
      omega
    exact low j (by dsimp [q] at hqj; omega) hjp (zero_reflects p j hp hp5 hqj hjp hrel)

/-- When both possible boundary positions fail the lower-half test,
there is a prime factor above twice the index. -/
def H1 : Prop :=
  ∀ n : ℕ, 4096 < n →
    (∀ p : ℕ, p.Prime → p ∣ franel 4 n → p ≤ 4*(n-1)+1) →
    (∀ p : ℕ, p.Prime → (4*n=3*p+1 ∨ 4*n+1=3*p) →
      ∃ k : ℕ, 0 < k ∧ 2*k < p ∧ p ∣ franel 4 k) →
    ∃ p : ℕ, p.Prime ∧ 2*n+1 ≤ p ∧ p ∣ franel 4 n

/-- With the boundary candidates excluded and a large factor known,
a large factor survives comparison with all earlier terms. -/
def H2 : Prop :=
  ∀ n : ℕ, 4096 < n →
    (∀ p : ℕ, p.Prime → p ∣ franel 4 n → p ≤ 4*(n-1)+1) →
    (∀ p : ℕ, p.Prime → (4*n=3*p+1 ∨ 4*n+1=3*p) →
      ∃ k : ℕ, 0 < k ∧ 2*k < p ∧ p ∣ franel 4 k) →
    (∃ p : ℕ, p.Prime ∧ 2*n+1 ≤ p ∧ p ∣ franel 4 n) →
    ∃ p : ℕ, p.Prime ∧ 2*n+1 ≤ p ∧ p ∣ franel 4 n ∧
      ∀ k : ℕ, 0 < k → k < n → ¬ p ∣ franel 4 k

theorem main : H1 → H2 → OMA.R_OeisA242174_conjecture_1_R1_H1_R1.H2 := by
  intro hexists hprimitive n hn hsmooth
  by_cases edge : ∃ p : ℕ, p.Prime ∧ (4*n=3*p+1 ∨ 4*n+1=3*p) ∧
      ∀ k : ℕ, 0 < k → 2*k < p → ¬p ∣ franel 4 k
  · obtain ⟨p,hp,hbp,hlo⟩ := edge
    have hp5 : 5 < p := by rcases hbp with hx | hx <;> omega
    obtain ⟨hd,hfirst⟩ := boundary_primitive p n hp hp5 hbp hlo
    have hcut := hsmooth p hp hd
    have nlt : n < p := by rcases hbp with hx | hx <;> omega
    have hlo' : 4*n ≤ 3*p+1 := by rcases hbp with hx | hx <;> omega
    have hnm : 3*p ≠ 4*n+3 := by rcases hbp with hx | hx <;> omega
    exact ⟨p,hp,hlo',hcut,hnm,
      (OMA.R_OeisA242174_conjecture_1_R1_H1_R1.first_occurrence_iff p n hp (by omega) nlt hcut).mp
        ⟨hd,hfirst⟩⟩
  · have hbad : ∀ p : ℕ, p.Prime → (4*n=3*p+1 ∨ 4*n+1=3*p) →
        ∃ k : ℕ, 0 < k ∧ 2*k < p ∧ p ∣ franel 4 k := by
      intro p hp hbp
      by_contra! h
      exact edge ⟨p,hp,hbp,h⟩
    obtain ⟨p,hp,hbig,hd,hfresh⟩ := hprimitive n hn hsmooth hbad (hexists n hn hsmooth hbad)
    have hcut := hsmooth p hp hd
    exact ⟨p,hp,by omega,hcut,by omega,
      (OMA.R_OeisA242174_conjecture_1_R1_H1_R1.first_occurrence_iff p n hp (by omega) (by omega) hcut).mp
        ⟨hd,hfresh⟩⟩

end OMA.R_OeisA242174_conjecture_1_R1_H1_R1_H2_R1

