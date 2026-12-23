import OMAStatements.S_mo_491826

/-!
# The first linear slice of the graph gives the pushforward

Credit: @Cameron-Lyons (Codex)

Here is how to compute the presentation from finite input. Form the
saturated graph ideal in k[X,Y]. For each bihomogeneous generator of
X-degree one, take the column of its X-coefficients. For each generator
h(Y) of X-degree zero, take h(Y) times each standard basis vector.
Take the cokernel over k[Y], with all row generators in degree zero.
Indeed the bidegree (1,d) component of any ideal expression can involve
only these columns, by projecting each multiplier to its required
bidegree. Higher X-degrees cannot contribute. This computes exactly the
span of 'relations' in the theorem, independently of the generator list.

A homogeneous relation holding on a single standard chart can be made
global by a power of that chart's variable. This is proved twice locally:
first pass to the intersection using homogeneity, then clear denominators
on the other chart. The maximum of the exponents works everywhere.
-/

open MvPolynomial OMA.S_mo_491826

namespace GraphSlice

variable {k I J : Type} [Field k]

lemma scale_form {D : Type} [CommRing D] (f g : MvPolynomial J k →+* D) (ρ : D)
    (hc : ∀ c, f (C c) = g (C c)) (hy : ∀ j, f (X j) = ρ * g (X j))
    {p : MvPolynomial J k} {d : ℕ} (hp : p.IsHomogeneous d) :
    f p = ρ ^ d * g p := by
  induction hp using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q _ _ ih ih' => rw [map_add, map_add, ih, ih', mul_add]
  | monomial m c hm =>
    have e : ∑ i ∈ m.support, m i = d := by
      rw [← Finsupp.degree_apply, Finsupp.degree_eq_weight_one]
      exact hm
    rw [monomial_eq, Finsupp.prod, map_mul, map_mul, hc, map_prod, map_prod]
    simp_rw [map_pow, hy, mul_pow]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, e, mul_left_comm]

/-- Homogenize with a specified variable up to any sufficient degree. -/
lemma lift_form {A : Type} [CommRing A] (f : MvPolynomial J k →+* A)
    {j : J} (hj : f (X j) = 1) (p : MvPolynomial J k) (d : ℕ)
    (hd : p.totalDegree ≤ d) :
    ∃ q : MvPolynomial J k, q.IsHomogeneous d ∧ f q = f p := by
  refine ⟨∑ i ∈ Finset.range (p.totalDegree + 1),
    X j ^ (d - i) * homogeneousComponent i p, ?_, ?_⟩
  · apply IsHomogeneous.sum
    intro i hi
    have h := (isHomogeneous_X_pow (R := k) j (d - i)).mul
      (homogeneousComponent_isHomogeneous i p)
    rw [Nat.sub_add_cancel (le_trans (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hd)] at h
    exact h
  · simp_rw [map_sum, map_mul, map_pow, hj, one_pow, one_mul]
    rw [← map_sum, sum_homogeneousComponent]

variable [Fintype I]

section Values
variable {A V : Type} [CommRing A] [AddCommGroup V] [Module A V]
    (f : MvPolynomial J k →+* A) (x : I → V)

lemma value_smul (h : MvPolynomial J k) (p : I → MvPolynomial J k) :
    value f x (h • p) = f h • value f x p := by
  simp only [value, Pi.smul_apply, smul_eq_mul, map_mul, mul_smul, Finset.smul_sum]

lemma value_sub (p q : I → MvPolynomial J k) :
    value f x (p - q) = value f x p - value f x q := by
  simp only [value, Pi.sub_apply, map_sub, sub_smul, Finset.sum_sub_distrib]

omit [Fintype I] in
lemma hom_smul {p : I → MvPolynomial J k} {d : ℕ} (hp : Homogeneous p d)
    (j : J) (n : ℕ) : Homogeneous ((X j : MvPolynomial J k) ^ n • p) (n + d) :=
  fun i => (isHomogeneous_X_pow j n).mul (hp i)

omit [Fintype I] in
lemma hom_sub {p q : I → MvPolynomial J k} {d : ℕ}
    (hp : Homogeneous p d) (hq : Homogeneous q d) : Homogeneous (p - q) d :=
  fun i => (hp i).sub (hq i)

end Values

section Transition
variable {A D B V T W : Type} [CommRing A] [CommRing D] [CommRing B]
    [AddCommGroup V] [AddCommGroup T] [AddCommGroup W]
    [Module A V] [Module D T] [Module B W]
    {j l : J} {f : MvPolynomial J k →+* A} {g : MvPolynomial J k →+* D}
    {x : I → V} {z : I → T} {a : A →+* B} {b : D →+* B}
    {u : V →ₛₗ[a] W} {v : T →ₛₗ[b] W}

lemma transition (o : Overlap j l f g x z a b u v)
    {p : I → MvPolynomial J k} {d : ℕ} (hp : Homogeneous p d) :
    u (value f x p) = a (f (X l)) ^ d • v (value g z p) := by
  unfold value
  rw [map_sum, map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h : a (f (p i)) = a (f (X l)) ^ d * b (g (p i)) :=
    scale_form (a.comp f) (b.comp g) _ o.1 o.2.1 (hp i)
  rw [map_smulₛₗ, map_smulₛₗ, h, o.2.2.2.1 i, mul_smul]

lemma extend_chart (o : Overlap j l f g x z a b u v)
    {p : I → MvPolynomial J k} {d : ℕ} (hp : Homogeneous p d)
    (h : value f x p = 0) : ∃ n : ℕ, g (X j) ^ n • value g z p = 0 := by
  apply (o.2.2.2.2.2 _).mp
  apply (o.2.2.1.pow d).smul_left_cancel.mp
  rw [← transition o hp, h, map_zero, smul_zero]

end Transition

section Presentation
variable {A V : J → Type} [∀ j, CommRing (A j)] [∀ j, AddCommGroup (V j)]
    [∀ j, Module (A j) (V j)] (f : ∀ j, MvPolynomial J k →+* A j)
    (x : ∀ j, I → V j)

lemma rel_vanish (j : J) {p : I → MvPolynomial J k}
    (hp : p ∈ Submodule.span (MvPolynomial J k) (relations f x)) :
    value (f j) (x j) p = 0 := by
  induction hp using Submodule.span_induction with
  | mem p hp => exact hp.2 j
  | zero => simp [value]
  | add p q _ _ ih ih' =>
    simp only [value, Pi.add_apply, map_add, add_smul, Finset.sum_add_distrib] at *
    rw [ih, ih', add_zero]
  | smul a p _ ih => rw [value_smul, ih, smul_zero]

variable [Fintype J]

/-- Lift an arbitrary family to one common numerator degree at least r. -/
lemma lift_family (hf : ∀ j, Function.Surjective (f j)) (hy : ∀ j, f j (X j) = 1)
    (hx : ∀ j, Submodule.span (A j) (Set.range (x j)) = ⊤)
    (r : ℕ) (w : ∀ j, V j) :
    ∃ (t : ℕ) (p : J → I → MvPolynomial J k),
      ∀ j, Homogeneous (p j) (r + t) ∧ value (f j) (x j) (p j) = w j := by
  classical
  have h (j : J) : ∃ c : I → A j, ∑ i, c i • x j i = w j := by
    apply (Submodule.mem_span_range_iff_exists_fun (A j)).mp
    rw [hx]
    exact Submodule.mem_top
  choose c hc using h
  choose q hq using fun j i => hf j (c j i)
  let t := Finset.univ.sup fun j => Finset.univ.sup fun i => (q j i).totalDegree
  have ht (j : J) (i : I) : (q j i).totalDegree ≤ r + t := by
    apply le_trans _ (Nat.le_add_left _ _)
    exact le_trans (Finset.le_sup (f := fun i => (q j i).totalDegree) (Finset.mem_univ i))
      (Finset.le_sup (f := fun j => Finset.univ.sup fun i => (q j i).totalDegree)
        (Finset.mem_univ j))
  choose p hp he using fun j i => lift_form (f j) (hy j) (q j i) (r + t) (ht j i)
  refine ⟨t, p, fun j => ⟨hp j, ?_⟩⟩
  simp only [value, he, hq, hc]

lemma clear_powers {j : J} {p : I → MvPolynomial J k} {d : ℕ}
    (hp : Homogeneous p d)
    (h : ∀ l, ∃ n : ℕ, f l (X j) ^ n • value (f l) (x l) p = 0) :
    ∃ n : ℕ, X (R := k) j ^ n • p ∈
      Submodule.span (MvPolynomial J k) (relations f x) := by
  classical
  choose n hn using h
  let N := Finset.univ.sup n
  refine ⟨N, Submodule.subset_span ⟨⟨N + d, hom_smul hp j N⟩, fun l => ?_⟩⟩
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show n l ≤ N from Finset.le_sup (Finset.mem_univ l))
  rw [value_smul, map_pow, hm, add_comm (n l), pow_add, mul_smul, hn l, smul_zero]

end Presentation

omit [Fintype I] in
/-- Multiplying further to obtain a common exponent on both coordinates. -/
lemma pair_power {K : Submodule (MvPolynomial J k) (I → MvPolynomial J k)}
    {p : I → MvPolynomial J k} {j l : J} {m n : ℕ}
    (h : X (R := k) j ^ m • X (R := k) l ^ n • p ∈ K) :
    ∃ N : ℕ, (X (R := k) j * X l) ^ N • p ∈ K := by
  refine ⟨m + n, ?_⟩
  have e : (X (R := k) j * X l) ^ (m + n) =
      (X j ^ n * X l ^ m) * (X j ^ m * X l ^ n) := by ring
  rw [e, mul_smul, mul_smul (X (R := k) j ^ m)]
  exact K.smul_mem _ h

/-- The twisted chart condition is a vanishing after restriction. -/
lemma twisted {A D B V T W : Type} [CommRing A] [CommRing D] [CommRing B]
    [AddCommGroup V] [AddCommGroup T] [AddCommGroup W]
    [Module A V] [Module D T] [Module B W]
    {j l : J} {f : MvPolynomial J k →+* A} {g : MvPolynomial J k →+* D}
    {x : I → V} {z : I → T} {a : A →+* B} {b : D →+* B}
    {u : V →ₛₗ[a] W} {v : T →ₛₗ[b] W}
    (o : Overlap j l f g x z a b u v) (hj : f (X j) = 1)
    (r s t : ℕ) (p q : I → MvPolynomial J k) (hq : Homogeneous q (r + t)) :
    (a (f (X l)) ^ s • u (value f x p) = a (f (X l)) ^ r • v (value g z q)) ↔
    (∃ n : ℕ, f (X l) ^ n • value f x
      (X (R := k) l ^ (s + t) • p - X (R := k) j ^ (s + t) • q) = 0) := by
  rw [← o.2.2.2.2.1, value_sub, value_smul, value_smul, map_pow, map_pow, hj,
    one_pow, one_smul, map_sub, map_smulₛₗ, map_pow, transition o hq, sub_eq_zero]
  rw [add_comm s, add_comm r, pow_add, pow_add, mul_smul, mul_smul,
    (o.2.2.1.pow t).smul_left_cancel]

end GraphSlice

open GraphSlice

theorem OMA.solution : type_of% @OMA.S_mo_491826.main := by
  intro k I J _ _ _ A V _ _ _ f x hf hy hx B W _ _ _ a b u v ho
  classical
  let K := Submodule.span (MvPolynomial J k) (relations f x)
  obtain ⟨G, hG, hK⟩ :=
    (Submodule.fg_span_iff_fg_span_finset_subset (R := MvPolynomial J k)
      (relations f x)).mp (IsNoetherian.noetherian K)
  refine ⟨G, hG, hK, ?_⟩
  rw [← hK]
  have globalize (j : J) {p : I → MvPolynomial J k} {d : ℕ}
      (hp : Homogeneous p d) (h : value (f j) (x j) p = 0) :
      ∃ n : ℕ, X (R := k) j ^ n • p ∈ K :=
    clear_powers f x hp (fun l => extend_chart (ho j l) hp h)
  refine ⟨lift_family f x hf hy hx, ?_, ?_⟩
  · intro j d e p q hp hq
    have h := hom_smul hq j d
    rw [add_comm d] at h
    constructor
    · intro heq
      apply globalize j (hom_sub (hom_smul hp j e) h)
      rw [value_sub, value_smul, value_smul, map_pow, map_pow, hy, one_pow,
        one_pow, one_smul, one_smul, heq, sub_self]
    · rintro ⟨N, hN⟩
      have hz := rel_vanish f x j hN
      simpa only [value_smul, map_pow, hy, one_pow, one_smul, value_sub, sub_eq_zero] using hz
  · intro r s t p hp
    constructor
    · intro h j l
      obtain ⟨n, hn⟩ := (twisted (ho j l) (hy j) r s t (p j) (p l) (hp l)).mp (h j l)
      have hdiff := hom_sub (hom_smul (hp j) l (s + t)) (hom_smul (hp l) j (s + t))
      obtain ⟨m, hm⟩ := globalize j (hom_smul hdiff l n) (by rwa [value_smul, map_pow])
      exact pair_power hm
    · intro h j l
      obtain ⟨n, hn⟩ := h j l
      apply (twisted (ho j l) (hy j) r s t (p j) (p l) (hp l)).mpr
      have hz := rel_vanish f x j hn
      rw [value_smul, map_pow, map_mul, hy, one_mul] at hz
      exact ⟨n, hz⟩
