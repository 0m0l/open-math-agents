import OMAStatements.S_oeis_a300874
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

-- Credit: @HBreitkreutz
namespace OMA.A300874Proof

open PowerSeries

variable {R : Type*} [CommRing R]

/-- The Euler derivative multiplies the coefficient in degree n by n. -/
noncomputable def q0 (f : PowerSeries R) : PowerSeries R :=
  X * derivative R f

lemma q1 (f : PowerSeries R) (n : ℕ) :
    coeff n (q0 f) = (n : R) * coeff n f := by
  cases n with
  | zero => simp [q0, coeff_zero_X_mul]
  | succ n =>
    rw [q0, coeff_succ_X_mul, coeff_derivative, Nat.cast_succ]
    ring

lemma q2 (f g : PowerSeries R) :
    q0 (f * g) = q0 f * g + f * q0 g := by
  simp only [q0, Derivation.leibniz, smul_eq_mul]
  ring

noncomputable def q3 (g : PowerSeries ℚ) (n : ℕ) : PowerSeries ℚ :=
  subst (C (n : ℚ) * g) (PowerSeries.exp ℚ)

lemma q4 (g : PowerSeries ℚ) (hg : constantCoeff g = 0) (n : ℕ) :
    coeff 0 (q3 g n) = 1 := by
  let t := C (n : ℚ) * g
  have ht : constantCoeff t = 0 := by simp [t, hg]
  have hs : HasSubst t := HasSubst.of_constantCoeff_zero ht
  have h1 : subst t (1 : PowerSeries ℚ) = 1 := by
    rw [← coe_substAlgHom hs, map_one]
  have he : constantCoeff (PowerSeries.exp ℚ - 1) = 0 := by simp [constantCoeff_exp]
  have h := constantCoeff_subst_eq_zero (a := t) ht _ he
  change constantCoeff (subst t (PowerSeries.exp ℚ - 1)) = 0 at h
  rw [subst_sub hs, h1, map_sub, map_one, sub_eq_zero] at h
  change coeff 0 (subst t (PowerSeries.exp ℚ)) = 1
  simpa only [coeff_zero_eq_constantCoeff] using h

lemma q5 (g : PowerSeries ℚ) (hg : constantCoeff g = 0) (n : ℕ) :
    q0 (q3 g n) = C (n : ℚ) * (q0 g * q3 g n) := by
  have ht : constantCoeff (C (n : ℚ) * g) = 0 := by simp [hg]
  have hs : HasSubst (C (n : ℚ) * g) := HasSubst.of_constantCoeff_zero ht
  unfold q0 q3
  rw [derivative_subst hs, derivative_exp, Derivation.leibniz, derivative_C]
  simp only [smul_eq_mul, mul_zero, add_zero]
  ring

lemma q6 {n : ℕ} (f e : PowerSeries ℚ)
    (hf : ∀ i < n, coeff i f = 0) (he : coeff 0 e = 1) :
    coeff n (f * e) = coeff n f := by
  rw [coeff_mul, Finset.sum_eq_single (n, 0)]
  · simp [he]
  · rintro ⟨i, j⟩ hij hp
    have heq : i + j = n := by simpa using hij
    have hi : i < n := by
      by_contra! hh
      exact hp (Prod.ext (by dsimp; omega) (by dsimp; omega))
    simp [hf i hi]
  · simp

/-- A unit series in each degree gives a triangular test for a series to vanish. -/
lemma q7 (f : PowerSeries ℚ) (e : ℕ → PowerSeries ℚ)
    (he : ∀ n, coeff 0 (e n) = 1) (hf : ∀ n, coeff n (f * e n) = 0) :
    f = 0 := by
  ext n
  rw [map_zero]
  induction n using Nat.strong_induction_on with
  | h n ih => exact (q6 f (e n) ih (he n)).symm.trans (hf n)



/-- A triangular map with unit diagonal can be inverted one coefficient at a time. -/
noncomputable def q8 (E : ℕ → PowerSeries ℚ) (b : ℕ → ℚ) (n : ℕ) : ℚ :=
  b n - ∑ j : Fin n, q8 E b j.val * coeff (n - j.val) (E n)
termination_by n
decreasing_by exact j.isLt

lemma q9 (E : ℕ → PowerSeries ℚ) (hE : ∀ n, coeff 0 (E n) = 1)
    (b : ℕ → ℚ) (n : ℕ) :
    coeff n ((mk (q8 E b) : PowerSeries ℚ) * E n) = b n := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i (mk (q8 E b) : PowerSeries ℚ) * coeff j (E n)),
    Finset.sum_range_succ]
  simp only [coeff_mk, Nat.sub_self, hE, mul_one]
  rw [q8.eq_1 E b n, Fin.sum_univ_eq_sum_range
    (fun j => q8 E b j * coeff (n - j) (E n)) n]
  ring

noncomputable def q10 (E : ℕ → PowerSeries ℚ) (f : PowerSeries ℚ) : PowerSeries ℚ :=
  mk (q8 E fun n => (n : ℚ) * coeff n (f * E n))

lemma q11 (E : ℕ → PowerSeries ℚ) (hE : ∀ n, coeff 0 (E n) = 1)
    (f : PowerSeries ℚ) (n : ℕ) :
    coeff n (q10 E f * E n) = (n : ℚ) * coeff n (f * E n) :=
  q9 E hE _ n

lemma q12 (E : ℕ → PowerSeries ℚ) (hE : ∀ n, coeff 0 (E n) = 1)
    {f g : PowerSeries ℚ} (h : ∀ n, coeff n (f * E n) = coeff n (g * E n)) :
    f = g := by
  apply sub_eq_zero.mp
  apply q7 _ E hE
  intro n
  simp only [sub_mul, map_sub, h, sub_self]

noncomputable abbrev q13 (g : PowerSeries ℚ) (n : ℕ) := q3 g (n * (n+1))

lemma q14 (g : PowerSeries ℚ) (hg : constantCoeff g = 0) (n : ℕ) :
    q0 (q13 g n) = C (((n : ℚ) * ((n : ℚ)+1))) * (q0 g * q13 g n) := by
  unfold q13
  rw [q5 g hg, Nat.cast_mul, Nat.cast_add, Nat.cast_one]

lemma q15 (g f : PowerSeries ℚ) (hg : constantCoeff g = 0) :
    q10 (q13 g) f =
      q0 f + (q10 (q13 g) (q10 (q13 g) (f * q0 g)) +
        q10 (q13 g) (f * q0 g)) := by
  have hE (n : ℕ) := q4 g hg (n * (n+1))
  apply q12 (q13 g) hE
  intro n
  simp only [add_mul, map_add, q11 _ hE]
  have h := q1 (f * q13 g n) n
  rw [q2, map_add, q14 g hg,
    show f * (C (((n : ℚ) * ((n : ℚ)+1))) * (q0 g * q13 g n)) =
      C (((n : ℚ) * ((n : ℚ)+1))) * ((f * q0 g) * q13 g n) by ring, coeff_C_mul] at h
  linear_combination -h

/-- The multiplier 2n yields a different equation for the conjugated Euler operator. -/
lemma q16 (g : PowerSeries ℚ) (hg : constantCoeff g = 0)
    (hsource : ∀ n : ℕ, 0 < n → coeff n (q13 g n) =
      2*(n : ℚ)*coeff (n-1) (q13 g n)) :
    q10 (q13 g) (q0 g - (X+X)) = -q0 g := by
  have hE (n : ℕ) := q4 g hg (n * (n+1))
  apply q12 (q13 g) hE
  intro n
  rw [q11 _ hE, sub_mul, add_mul, neg_mul, map_sub, map_add, map_neg]
  cases n with
  | zero => simp [q0, coeff_zero_eq_constantCoeff]
  | succ k =>
    rw [coeff_succ_X_mul]
    have h := q1 (q13 g (k+1)) (k+1)
    rw [q14 g hg, coeff_C_mul, hsource (k+1) (by omega),
      Nat.add_sub_cancel] at h
    apply mul_left_cancel₀ (show ((k+1 : ℕ) : ℚ) ≠ 0 by positivity)
    linear_combination h

/-- Coefficients below a given degree vanish. -/
def q17 (f : PowerSeries ℚ) (k : ℕ) : Prop := ∀ i < k, coeff i f = 0

lemma q18 (E : ℕ → PowerSeries ℚ) (hE : ∀ n, coeff 0 (E n) = 1)
    {f : PowerSeries ℚ} {k : ℕ} (hf : q17 f k) : q17 (q10 E f) k := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    have prev (j : ℕ) (hj : j < i) : coeff j (q10 E f) = 0 := ih j hj (by omega)
    rw [← q6 _ (E i) prev (hE i), q11 _ hE,
      q6 f (E i) (fun j hj => hf j (by omega)) (hE i), hf i hi, mul_zero]

lemma q19 {f g : PowerSeries ℚ} {k : ℕ} (hf : q17 f k) :
    q17 (f * q0 g) (k + 1) := by
  intro i hi
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨a,b⟩ hab
  have hs : a+b=i := by simpa using hab
  change coeff a f * coeff b (q0 g) = 0
  by_cases hz : b = 0
  · simp [hz, q1]
  · rw [hf a (by omega), zero_mul]

/-- Integrality through a finite order. -/
def q20 (f : PowerSeries ℚ) (N : ℕ) : Prop :=
  ∀ i ≤ N, ∃ a : ℤ, coeff i f = (a : ℚ)

lemma q21 {α : Type*} (s : Finset α) (v : α → ℚ)
    (h : ∀ a ∈ s, ∃ b : ℤ, v a = (b : ℚ)) :
    ∃ b : ℤ, ∑ a ∈ s, v a = (b : ℚ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨c, hc⟩ := h a (by simp)
    obtain ⟨b, hb⟩ := ih (fun x hx => h x (Finset.mem_insert_of_mem hx))
    exact ⟨c+b, by rw [Finset.sum_insert ha, hc, hb, Int.cast_add]⟩

lemma q22 {f g : PowerSeries ℚ} {N : ℕ}
    (hg : ∀ j < N, ∃ b : ℤ, coeff j g = (b : ℚ))
    (f0 : coeff 0 f = 0) (hf : ∀ j < N, ∃ b : ℤ, coeff j f = (b : ℚ)) :
    q20 (f * q0 g) N := by
  intro i hi
  rw [coeff_mul]
  apply q21
  rintro ⟨a,b⟩ hab
  have hs : a + b = i := by simpa using hab
  change ∃ z : ℤ, coeff a f * coeff b (q0 g) = (z : ℚ)
  by_cases h : a = 0
  · exact ⟨0, by simp [h, f0]⟩
  by_cases hb : b = 0
  · exact ⟨0, by simp [hb, q1]⟩
  · obtain ⟨u, hu⟩ := hf a (by omega)
    obtain ⟨v, hv⟩ := hg b (by omega)
    exact ⟨u*((b:ℤ)*v), by rw [q1, hu, hv]; push_cast; rfl⟩

/-- Starting one degree higher at each application makes the recursion finite.
The correction to the Euler derivative in degree i is a multiple of i times i+1. -/
lemma q23 (g : PowerSeries ℚ) (hg : constantCoeff g = 0) (N : ℕ)
    (prefixInt : ∀ j < N, ∃ b : ℤ, coeff j g = (b : ℚ))
    (k : ℕ) (hk : 0 < k) (f : PowerSeries ℚ) (hf : q17 f k)
    (hiF : ∀ j < N, ∃ a : ℤ, coeff j f = (a : ℚ)) (i : ℕ) (hi : i ≤ N) :
    ∃ z : ℤ, coeff i (q10 (q13 g) f) =
      (i : ℚ) * coeff i f + ((i : ℚ)*((i : ℚ)+1)) * (z : ℚ) := by
  have hE (j : ℕ) := q4 g hg (j * (j+1))
  suffices aux : ∀ d k : ℕ, N < k+d → 0 < k →
      ∀ f : PowerSeries ℚ, q17 f k → (∀ j < N, ∃ a : ℤ, coeff j f = (a : ℚ)) →
      ∀ i ≤ N, ∃ z : ℤ, coeff i (q10 (q13 g) f) =
        (i : ℚ)*coeff i f + ((i : ℚ)*((i : ℚ)+1))*(z : ℚ) from
    aux (N+1) k (by omega) hk f hf hiF i hi
  intro d
  induction d with
  | zero =>
    intro k hbound hk f hf hiF i hi
    exact ⟨0, by rw [q18 _ hE hf i (by omega), hf i (by omega)]; simp⟩
  | succ d ih =>
    intro k hbound hk f hf hiF i hi
    let b := f * q0 g
    have bv : q17 b (k+1) := q19 hf
    have bi : q20 b N := q22 prefixInt (hf 0 hk) hiF
    have nextBound : N < k+1+d := by omega
    have stepB := ih (k+1) nextBound (by omega) b bv (fun j hj => bi j hj.le)
    have tv := q18 _ hE bv
    have ti : q20 (q10 (q13 g) b) N := by
      intro j hj
      obtain ⟨a, ha⟩ := bi j hj
      obtain ⟨u, hu⟩ := stepB j hj
      exact ⟨(j:ℤ)*a+((j:ℤ)*((j:ℤ)+1))*u, by rw [hu, ha]; push_cast; rfl⟩
    obtain ⟨v, hv⟩ := ih (k+1) nextBound (by omega) _ tv (fun j hj => ti j hj.le) i hi
    obtain ⟨a, ha⟩ := bi i hi
    obtain ⟨u, hu⟩ := stepB i hi
    refine ⟨a+((i:ℤ)+1)*u+v, ?_⟩
    rw [q15 g f hg, map_add, map_add, q1]
    change (i : ℚ) * coeff i f + (coeff i (q10 _ (q10 _ b)) + coeff i (q10 _ b)) = _
    rw [hv, hu, ha]
    push_cast
    ring



lemma q24 (g : PowerSeries ℚ) (hg : constantCoeff g = 0)
    (hsource : ∀ n : ℕ, 0 < n → coeff n (q13 g n) =
      2*(n : ℚ)*coeff (n-1) (q13 g n)) (n : ℕ) :
    ∃ z : ℤ, coeff n g = (z : ℚ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · exact ⟨0, by simp [hn, coeff_zero_eq_constantCoeff, hg]⟩
    let f := q0 g - (X+X)
    have vf : q17 f 1 := by
      intro j hj
      have : j = 0 := by omega
      simp [f, this, q0]
    have intX (j : ℕ) : ∃ d : ℤ, coeff j (X : PowerSeries ℚ) = (d : ℚ) := by
      by_cases h : j = 1
      · exact ⟨1, by simp [h]⟩
      · exact ⟨0, by simp [coeff_X, h]⟩
    have fi (j : ℕ) (hj : j < n) : ∃ a : ℤ, coeff j f = (a : ℚ) := by
      obtain ⟨a,ha⟩ := ih j hj
      obtain ⟨d,hd⟩ := intX j
      refine ⟨(j:ℤ)*a-(d+d), ?_⟩
      simp only [f, map_sub, map_add, q1, ha, hd]
      push_cast
      rfl
    obtain ⟨z,hz⟩ := q23 g hg n ih 1 (by omega) f vf fi n le_rfl
    dsimp only [f] at hz
    rw [q16 g hg hsource, map_neg, q1, map_sub, map_add, q1] at hz
    obtain ⟨d,hd⟩ := intX n
    have hX : 2*coeff n (X : PowerSeries ℚ) = ((n : ℚ)+1)*coeff n X := by
      by_cases h : n=1
      · norm_num [h, coeff_X]
      · simp [h, coeff_X]
    refine ⟨d-z, ?_⟩
    apply mul_left_cancel₀ (show (n : ℚ)*((n : ℚ)+1) ≠ 0 by positivity)
    rw [Int.cast_sub, ← hd]
    linear_combination -hz + (n : ℚ)*hX

end OMA.A300874Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a300874.main := by
  intro g h n hn
  obtain ⟨hg, hs⟩ := h
  apply OMA.A300874Proof.q24 g hg _ n
  intro j hj
  simpa only [OMA.A300874Proof.q13, OMA.A300874Proof.q3, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one, OMA.S_oeis_a300874.expMultiple] using hs j hj
