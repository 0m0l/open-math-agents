import OMAStatements.S_mo_507680

/-! The norm of the conjugate pair is rational. Its logarithms separate solutions.
The second coordinate restriction reduces to the first by swapping the variables. -/

open OMA.S_mo_507680
namespace Pell507680

theorem zero_case {a b : ℕ} (h : ¬ IsSquare (a * b)) :
    positiveSolutions a b 0 = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro ⟨x, y⟩ ⟨_, hy, he⟩
  change (a : ℤ) * (x : ℤ)^2 - (b : ℤ) * (y : ℤ)^2 = 0 at he
  have e : a*x^2 = b*y^2 := by exact_mod_cast sub_eq_zero.mp he
  have g : (a*x)^2 = a*b*y^2 := by rw [mul_pow, sq a, mul_assoc, e, mul_assoc]
  have d : y ∣ a*x := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    (g.symm ▸ dvd_mul_left _ _)
  apply h
  refine ⟨a*x/y, ?_⟩
  apply mul_right_cancel₀ (pow_ne_zero 2 (Nat.ne_of_gt hy))
  rw [← g, ← sq, ← mul_pow, Nat.div_mul_cancel d]

theorem swap_mem {a b : ℕ} {c : ℤ} {p : ℕ × ℕ} (hp : p ∈ secondRestricted a b c) :
    p.swap ∈ firstRestricted b a (-c) := by
  obtain ⟨⟨hx, hy, e⟩, hs⟩ := hp
  exact ⟨⟨hy, hx, by rw [← e, neg_sub]; rfl⟩, hs⟩

theorem fst_injective {a b : ℕ} {c : ℤ} (hb : 0 < b) :
    Set.InjOn Prod.fst (positiveSolutions a b c) := by
  rintro ⟨x,y⟩ ⟨_,_,he⟩ ⟨z,w⟩ ⟨_,_,hf⟩ (rfl : x = z)
  dsimp at he hf
  have h : (b : ℤ) * y^2 = (b : ℤ) * w^2 := by linarith
  have : y^2 = w^2 := by
    exact_mod_cast mul_left_cancel₀ (by positivity : (b : ℤ) ≠ 0) h
  exact Prod.ext rfl (Nat.pow_left_injective (by decide : 2 ≠ 0) this)

def productVal (a : ℕ) (c : ℤ) (x : ℕ) : ℚ :=
  c / (4 * (a : ℚ) * x^2)

theorem product_injective {a b : ℕ} {c : ℤ} (ha : 0 < a) (hb : 0 < b) (hc : c ≠ 0) :
    Set.InjOn (fun p => productVal a c p.1) (positiveSolutions a b c) := by
  intro p hp q hq h
  apply fst_injective hb hp hq
  have xp := hp.1
  have xq := hq.1
  unfold productVal at h
  have h' := (div_eq_div_iff (by positivity) (by positivity)).mp h
  have h'' := mul_left_cancel₀ (by exact_mod_cast hc : (c : ℚ) ≠ 0) h'
  have h''' := mul_left_cancel₀ (by positivity : 4 * (a : ℚ) ≠ 0) h''
  apply Nat.pow_left_injective (by decide : 2 ≠ 0)
  exact_mod_cast h'''.symm

section
variable {K : Type*} [Field K] [CharZero K]

def rootPart (a : ℕ) (p : ℕ × ℕ) (r : K) : K :=
  ((a : K) * p.1 + p.2 * r) / (2 * a * p.1)

theorem pair_properties {a b : ℕ} {c : ℤ} {p : ℕ × ℕ} {r : K}
    (ha : 0 < a) (hp : p ∈ positiveSolutions a b c) (hr : r^2 = (a : K)*b) :
    rootPart a p r + rootPart a p (-r) = 1 ∧
    rootPart a p r * rootPart a p (-r) = (productVal a c p.1 : K) := by
  have hx := hp.1
  have e : (a : K) * p.1^2 - (b : K) * p.2^2 = c := by exact_mod_cast hp.2.2
  have haK : (a : K) ≠ 0 := by exact_mod_cast ha.ne'
  have hxK : (p.1 : K) ≠ 0 := by exact_mod_cast hx.ne'
  unfold rootPart productVal
  push_cast
  constructor
  · field_simp
    ring
  · rw [← e]
    field_simp
    ring_nf
    rw [hr]
    ring
end

theorem bound_mono {m n : ℕ} (hd : m ∣ n) (hn : n ≠ 0) :
    unitEquationBound m ≤ unitEquationBound n := by
  unfold unitEquationBound
  have := Finset.card_le_card (Nat.primeFactors_mono hd hn)
  gcongr
  all_goals omega

def FirstBound : Prop :=
  ∀ a b : ℕ, ∀ c : ℤ, 0 < a → 0 < b → ¬ IsSquare (a*b) → c ≠ 0 →
    (firstRestricted a b c).Finite ∧
    Nat.card (firstRestricted a b c) ≤ unitEquationBound (2*a*c.natAbs)

end Pell507680

open OMA.S_mo_507680
namespace Pell507680

abbrev Places (N : ℕ) := Option ↥N.primeFactors
abbrev LogSpace (N : ℕ) := PiLp 1 (fun _ : Places N => ℝ)

noncomputable def logs (N m : ℕ) : LogSpace N :=
  WithLp.toLp 1 fun
    | none => Real.log m
    | some p => -(m.factorization p : ℝ) * Real.log p.val

noncomputable def vec (a : ℕ) (c : ℤ) (p : ℕ × ℕ) : LogSpace (2*a*c.natAbs) :=
  let N := 2*a*c.natAbs
  logs N c.natAbs - logs N (4*a) - (2:ℝ) • logs N p.1

lemma factor_outside {m N : ℕ} (hs : m.primeFactors ⊆ N.primeFactors)
    {p : ℕ} (hp : p ∉ N.primeFactors) : m.factorization p = 0 := by
  by_contra hn
  exact hp (hs (by rwa [← Nat.support_factorization, Finsupp.mem_support_iff]))

lemma logs_sum {m N : ℕ} (hm : m ≠ 0) (hs : m.primeFactors ⊆ N.primeFactors) :
    ∑ i, logs N m i = 0 := by
  have prod : ∏ p ∈ N.primeFactors, (p : ℝ) ^ m.factorization p = (m : ℝ) := by
    rw [← Finset.prod_subset hs (fun p _ h => by
      rw [show m.factorization p = 0 by
        simpa [← Nat.support_factorization] using h, pow_zero])]
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hm).symm
  have log := congrArg Real.log prod
  rw [Real.log_prod (fun (p : ℕ) (hp : p ∈ N.primeFactors) => pow_ne_zero (m.factorization p)
    (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero : (p : ℝ) ≠ 0))] at log
  simp_rw [Real.log_pow] at log
  rw [Fintype.sum_option]
  change Real.log m + ∑ p : ↥N.primeFactors,
    -(m.factorization p : ℝ) * Real.log p.val = 0
  simp_rw [neg_mul, Finset.sum_neg_distrib]
  rw [← log, ← Finset.sum_attach N.primeFactors (fun p => (m.factorization p : ℝ) * Real.log p)]
  simp

lemma factor_sep {x y N : ℕ} (hx : x ≠ 0) (hy : y ≠ 0)
    (h₁ : x.primeFactors ⊆ N.primeFactors) (h₂ : y.primeFactors ⊆ N.primeFactors)
    (h : x ≠ y) : ∃ p : ↥N.primeFactors, x.factorization p ≠ y.factorization p := by
  by_contra! e
  apply h
  apply Nat.factorization_inj hx hy
  ext p
  by_cases hp : p ∈ N.primeFactors
  · exact e ⟨p,hp⟩
  rw [factor_outside h₁ hp, factor_outside h₂ hp]

lemma supp {a b : ℕ} {c : ℤ} (ha : 0 < a) (hc : c ≠ 0) {p : ℕ × ℕ}
    (hp : p ∈ firstRestricted a b c) :
    p.1.primeFactors ⊆ (2*a*c.natAbs).primeFactors := by
  intro q hq
  have prime := Nat.prime_of_mem_primeFactors hq
  have hd := hp.2 q prime (Nat.dvd_of_mem_primeFactors hq)
  have := Int.natAbs_pos.mpr hc
  exact Nat.mem_primeFactors.mpr ⟨prime, dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _,
    by positivity⟩

lemma log_prime_bound {p : ℕ} (h : p.Prime) : (1:ℝ)/2 ≤ Real.log p := by
  have e := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)
  rw [Real.log_inv] at e
  exact le_trans (by norm_num at e; linarith : (1:ℝ)/2 ≤ Real.log 2)
    (Real.log_le_log (by norm_num) (by exact_mod_cast h.two_le))

lemma vec_sep {a b : ℕ} {c : ℤ} (ha : 0 < a) (hb : 0 < b) (hc : c ≠ 0)
    {p q : ℕ × ℕ} (hp : p ∈ firstRestricted a b c) (hq : q ∈ firstRestricted a b c)
    (h : p ≠ q) : 1 ≤ ‖vec a c p - vec a c q‖ := by
  obtain ⟨r,hr⟩ := factor_sep hp.1.1.ne' hq.1.1.ne' (supp ha hc hp) (supp ha hc hq)
    (fun e => h (fst_injective hb hp.1 hq.1 e))
  apply le_trans _ (PiLp.norm_apply_le _ (some r))
  rw [Real.norm_eq_abs]
  change 1 ≤ |(_ - _ - 2 * (-(p.1.factorization r : ℝ) * Real.log r.val)) -
    (_ - _ - 2 * (-(q.1.factorization r : ℝ) * Real.log r.val))|
  have e := log_prime_bound (Nat.prime_of_mem_primeFactors r.property)
  rcases lt_or_gt_of_ne hr with h₁ | h₁
  · have h₂ : (p.1.factorization r : ℝ) + 1 ≤ q.1.factorization r := by exact_mod_cast h₁
    apply le_trans _ (neg_le_abs _)
    nlinarith
  · have h₂ : (q.1.factorization r : ℝ) + 1 ≤ p.1.factorization r := by exact_mod_cast h₁
    apply le_trans _ (le_abs_self _)
    nlinarith

end Pell507680

/-! The rational product formula for elements whose square is rational.
One extension of each rational absolute value suffices. -/

namespace Pell507680
open Real
variable {K : Type*} [Field K] [CharZero K]

def place {N : ℕ} (i : Places N) : Option ℕ := i.map Subtype.val

def loss : Option ℕ → ℝ
  | none => 2
  | some _ => 1

lemma loss_ge (i : Option ℕ) : 1 ≤ loss i := by cases i <;> norm_num [loss]

structure System (K : Type*) [Field K] [CharZero K] where
  w : Option ℕ → AbsoluteValue K ℝ
  tri : ∀ N, ∀ i : Places N, ∀ x y, w (place i) (x+y) ≤
    loss (place i) * max (w (place i) x) (w (place i) y)
  natlog : ∀ N, ∀ i : Places N, ∀ m : ℕ, m ≠ 0 →
    log (w (place i) m) = logs N m i

lemma abs_int (w : AbsoluteValue K ℝ) (z : ℤ) : w (z : K) = w z.natAbs := by
  rcases Int.natAbs_eq z with h|h
  · exact congrArg w (by rw [← Int.cast_natCast, ← h])
  rw [show (z : K) = -(z.natAbs : K) by exact_mod_cast h, w.map_neg]

lemma sum_place (N : ℕ) (f : Option ℕ → ℝ) :
    ∑ i : Places N, f (place i) = f none + ∑ p ∈ N.primeFactors, f (some p) := by
  rw [Fintype.sum_option, ← Finset.sum_attach N.primeFactors (fun p => f (some p))]
  simp [place]

lemma log_rational (s : System K) {d : K} (hd : d ≠ 0)
    {q : ℚ} (hq : d^2 = (q : K)) (N : ℕ) (i : Places N) :
    2 * log (s.w (place i) d) = logs N q.num.natAbs i - logs N q.den i := by
  have h : q ≠ 0 := fun e => pow_ne_zero 2 hd (by rw [hq,e,Rat.cast_zero])
  have hn := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr h)
  have hd' := q.den_ne_zero
  rw [← s.natlog _ i _ hn, ← s.natlog _ i _ hd', ← Nat.cast_ofNat (R := ℝ) (n := 2),
    ← log_pow, ← map_pow, hq, Rat.cast_def, map_div₀, abs_int, log_div]
  · exact (s.w _).pos (by exact_mod_cast hn) |>.ne'
  · exact (s.w _).pos (by exact_mod_cast hd') |>.ne'

lemma sum_log_nonneg (s : System K) {N : ℕ} (hN : N ≠ 0) {d : K} (hd : d ≠ 0)
    (rat : ∃ q : ℚ, d^2 = (q : K))
    (outside : ∀ p : ℕ, p.Prime → p ∉ N.primeFactors → log (s.w (some p) d) ≤ 0) :
    0 ≤ ∑ i : Places N, log (s.w (place i) d) := by
  obtain ⟨q,hq⟩ := rat
  have h : q ≠ 0 := fun e => pow_ne_zero 2 hd (by rw [hq,e,Rat.cast_zero])
  have hn := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr h)
  have hd' := q.den_ne_zero
  let M := N*q.num.natAbs*q.den
  have hm : M ≠ 0 := by unfold M; positivity
  let F := fun i => log (s.w i d)
  have z : 2 * ∑ i : Places M, F (place i) = 0 := by
    unfold F
    rw [Finset.mul_sum]
    simp_rw [log_rational s hd hq M]
    rw [Finset.sum_sub_distrib, logs_sum hn (Nat.primeFactors_mono
      (show q.num.natAbs ∣ M from dvd_mul_of_dvd_left (dvd_mul_left _ _) _) hm),
      logs_sum hd' (Nat.primeFactors_mono (dvd_mul_left _ _) hm), sub_self]
  change 0 ≤ ∑ i : Places N, F (place i)
  rw [sum_place] at z ⊢
  have sub := Nat.primeFactors_mono (show N ∣ M from
    dvd_mul_of_dvd_left (dvd_mul_right _ _) _) hm
  have ub : ∑ p ∈ M.primeFactors, F (some p) ≤ ∑ p ∈ N.primeFactors, F (some p) :=
    by
      rw [← Finset.sum_sdiff sub]
      apply add_le_of_nonpos_left
      apply Finset.sum_nonpos
      intro p hp
      exact outside p (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1)
        (Finset.mem_sdiff.mp hp).2
  linarith

lemma vec_eq (s : System K) {a : ℕ} {c : ℤ} {p : ℕ × ℕ}
    (ha : 0 < a) (hc : c ≠ 0) (hx : 0 < p.1) (i : Places (2*a*c.natAbs)) :
    log (s.w (place i) (productVal a c p.1 : K)) = vec a c p i := by
  have h := Int.natAbs_ne_zero.mpr hc
  have h₄ : 4*a ≠ 0 := by positivity
  have hxK : (p.1 : K) ≠ 0 := by exact_mod_cast hx.ne'
  have haK : ((4*a : ℕ) : K) ≠ 0 := by exact_mod_cast h₄
  rw [show (productVal a c p.1 : K) = (c : K) / ((4*a : ℕ) * (p.1:K)^2) by
    unfold productVal; push_cast; rfl, map_div₀, abs_int, map_mul, map_pow]
  rw [log_div ((s.w _).pos (by exact_mod_cast h)).ne'
    (mul_ne_zero ((s.w _).pos haK).ne' (pow_ne_zero _ ((s.w _).pos hxK).ne')),
    log_mul ((s.w _).pos haK).ne' (pow_ne_zero _ ((s.w _).pos hxK).ne'),
    log_pow, s.natlog _ i _ h, s.natlog _ i _ h₄, s.natlog _ i _ hx.ne']
  unfold vec
  simp [PiLp.sub_apply, PiLp.smul_apply, sub_sub]


open OMA.S_mo_507680

lemma supp_four {a : ℕ} {c : ℤ} (ha : 0 < a) (hc : c ≠ 0) :
    (4*a).primeFactors ⊆ (2*a*c.natAbs).primeFactors := by
  intro p hp
  have prime := Nat.prime_of_mem_primeFactors hp
  have := Int.natAbs_pos.mpr hc
  refine Nat.mem_primeFactors.mpr ⟨prime, dvd_mul_of_dvd_left ?_ _, by positivity⟩
  rcases prime.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hp) with h|h
  · exact dvd_mul_of_dvd_left (prime.dvd_of_dvd_pow (show p ∣ 2^2 from h)) _
  exact dvd_mul_of_dvd_right h _

lemma vec_sum {a b : ℕ} {c : ℤ} {p : ℕ × ℕ}
    (ha : 0 < a) (hc : c ≠ 0) (hp : p ∈ firstRestricted a b c) :
    ∑ i, vec a c p i = 0 := by
  have h := Int.natAbs_pos.mpr hc
  have hm : 2*a*c.natAbs ≠ 0 := by positivity
  unfold vec
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  rw [logs_sum h.ne' (Nat.primeFactors_mono (dvd_mul_left _ _) hm),
    logs_sum (by positivity) (supp_four ha hc), logs_sum hp.1.1.ne' (supp ha hc hp)]
  ring

lemma outside_log (s : System K) {a b : ℕ} {c : ℤ} {p : ℕ × ℕ}
    (ha : 0 < a) (hc : c ≠ 0) (hp : p ∈ firstRestricted a b c)
    {l : ℕ} (hl : l.Prime) (ho : l ∉ (2*a*c.natAbs).primeFactors) :
    log (s.w (some l) (productVal a c p.1 : K)) = 0 := by
  let i : Places l := some ⟨l, Nat.mem_primeFactors.mpr ⟨hl,dvd_refl _,hl.ne_zero⟩⟩
  have h := Int.natAbs_pos.mpr hc
  have z (m : ℕ) (hm : m ≠ 0) (hs : m.primeFactors ⊆ (2*a*c.natAbs).primeFactors) :
      log (s.w (some l) m) = 0 := by
    change log (s.w (place i) m) = 0
    rw [s.natlog _ i m hm]
    change -(m.factorization l : ℝ) * log l = 0
    rw [factor_outside hs ho, Nat.cast_zero, neg_zero, zero_mul]
  have hxK : (p.1 : K) ≠ 0 := by exact_mod_cast hp.1.1.ne'
  have haK : ((4*a : ℕ) : K) ≠ 0 := by exact_mod_cast (by positivity : 4*a ≠ 0)
  rw [show (productVal a c p.1 : K) = (c : K) / ((4*a : ℕ) * (p.1:K)^2) by
    unfold productVal; push_cast; rfl, map_div₀, abs_int, map_mul, map_pow]
  rw [log_div ((s.w _).pos (by exact_mod_cast h.ne')).ne'
    (mul_ne_zero ((s.w _).pos haK).ne' (pow_ne_zero _ ((s.w _).pos hxK).ne')),
    log_mul ((s.w _).pos haK).ne' (pow_ne_zero _ ((s.w _).pos hxK).ne'),
    log_pow, z _ h.ne' (Nat.primeFactors_mono (dvd_mul_left _ _) (by positivity)),
    z _ (by positivity) (supp_four ha hc), z _ hp.1.1.ne' (supp ha hc hp)]
  ring

end Pell507680

namespace Pell507680
open Real

noncomputable def pulled {K L : Type*} [Field K] [NormedField L]
    (e : K →+* L) : AbsoluteValue K ℝ where
  toFun z := ‖e z‖
  map_mul' x y := by rw [map_mul, norm_mul]
  nonneg' _ := norm_nonneg _
  eq_zero' x := by rw [norm_eq_zero, map_eq_zero_iff e e.injective]
  add_le' x y := by rw [map_add]; exact norm_add_le _ _

abbrev Quad (D : ℕ) := QuadraticAlgebra ℚ (D : ℚ) 0

variable (D : ℕ) [Fact (∀ r : ℚ, r^2 ≠ (D : ℚ) + 0*r)]

lemma root_sq :
    (QuadraticAlgebra.omega : Quad D)^2 = (D : Quad D) := by
  rw [sq, QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
  simp

omit [Fact (∀ r : ℚ, r^2 ≠ (D : ℚ) + 0*r)] in
lemma root_star :
    star (QuadraticAlgebra.omega : Quad D) = -QuadraticAlgebra.omega := by
  ext <;> simp

noncomputable def realMap : Quad D →+* ℝ :=
  (QuadraticAlgebra.lift (R := ℚ) (a := (D:ℚ)) (b := 0) (A := ℝ)
    ⟨√D, by rw [← sq, sq_sqrt (by positivity)]; simp [Algebra.smul_def]⟩).toRingHom

omit [Fact (∀ r : ℚ, r^2 ≠ (D : ℚ) + 0*r)] in
lemma realMap_root :
    realMap D QuadraticAlgebra.omega = √D := by
  change (0:ℚ) • (1:ℝ) + (1:ℚ) • √D = √D
  simp

noncomputable def padMap (p : ℕ) [Fact p.Prime] : Quad D →+* PadicAlgCl p :=
  let r := (IsAlgClosed.exists_pow_nat_eq (D : PadicAlgCl p) (by decide : 0 < 2)).choose
  (QuadraticAlgebra.lift (R := ℚ) (a := (D:ℚ)) (b := 0) (A := PadicAlgCl p)
    ⟨r, by
      have h : r^2 = (D : PadicAlgCl p) :=
        (IsAlgClosed.exists_pow_nat_eq (D : PadicAlgCl p) (by decide : 0 < 2)).choose_spec
      rw [← sq, h]
      simp [Algebra.smul_def]⟩).toRingHom

noncomputable def atPlace : Option ℕ → AbsoluteValue (Quad D) ℝ
  | none => pulled (realMap D)
  | some p => if h : p.Prime then
      let _ : Fact p.Prime := ⟨h⟩
      pulled (padMap D p)
    else pulled (realMap D)

lemma pad_val (p : ℕ) [hp : Fact p.Prime] (x : Quad D) :
    atPlace D (some p) x = ‖padMap D p x‖ := by
  rw [atPlace, dif_pos hp.out]
  rfl

noncomputable def system : System (Quad D) where
  w := atPlace D
  tri N i x y := by
    cases i with
    | none =>
      change ‖realMap D (x+y)‖ ≤ 2 * max ‖realMap D x‖ ‖realMap D y‖
      rw [map_add]
      exact (norm_add_le _ _).trans (by rw [two_mul]; exact add_le_add (le_max_left _ _) (le_max_right _ _))
    | some p =>
      let _ : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
      change atPlace D (some p.val) (x+y) ≤ 1 *
        max (atPlace D (some p.val) x) (atPlace D (some p.val) y)
      rw [one_mul, pad_val, pad_val, pad_val, map_add]
      exact PadicAlgCl.isNonarchimedean _ _ _
  natlog N i m hm := by
    cases i with
    | none =>
      change log ‖realMap D m‖ = log m
      simp
    | some p =>
      let _ : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
      change log (atPlace D (some p.val) m) = -(m.factorization p.val : ℝ) * log p.val
      rw [pad_val, map_natCast, ← map_natCast (algebraMap (Padic p.val) (PadicAlgCl p.val)),
        PadicAlgCl.norm_extends, Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast hm),
        Padic.valuation_natCast, log_zpow, Nat.factorization_def m
          (Nat.prime_of_mem_primeFactors p.property)]
      simp only [Int.cast_neg, Int.cast_natCast]

lemma rational_square {z : Quad D} (h : star z = z ∨ star z = -z) :
    ∃ q : ℚ, z^2 = (q : Quad D) := by
  have e := QuadraticAlgebra.algebraMap_norm_eq_mul_star z
  rw [eq_ratCast] at e
  rcases h with h|h
  · exact ⟨z.norm, by rw [e,h,sq]⟩
  · exact ⟨-z.norm, by rw [Rat.cast_neg,e,h,mul_neg,neg_neg,sq]⟩

end Pell507680

/-! A three-term polynomial identity for odd indices. The recursion computes the
coefficients of the residues at the three poles 0, x and 1 after clearing denominators.
The two edge cases and the recursion prove the identity in a commutative ring. -/

namespace Pell507680
section
variable {K : Type*} [CommRing K] (u v : K)

/-- Homogeneous coefficients obtained by expanding the two factors at a pole. -/
def coeff : ℕ → ℕ → ℕ → K
  | 0, _, _ => 0
  | i+1, 0, k => (Nat.multichoose k i : K) * u^i
  | i+1, j+1, k => coeff (i+1) j k + v * coeff i (j+1) k
termination_by i j _ => i+j

lemma coeff_one (j k : ℕ) : coeff u v 1 j k = 1 := by
  induction j with
  | zero => simp [coeff]
  | succ j ih => rw [coeff, ih, coeff]; ring

lemma coeff_right (i j k : ℕ) :
    coeff u v (i+1) j (k+1) = coeff u v (i+1) j k + u * coeff u v i j (k+1) := by
  induction i generalizing j with
  | zero => rw [coeff_one, coeff_one, coeff]; ring
  | succ i ih =>
    induction j with
    | zero =>
      rw [coeff, coeff, coeff, Nat.multichoose_succ_succ, Nat.cast_add, pow_succ]
      ring
    | succ j hj =>
      rw [coeff.eq_3 u v _ (i+1) j, coeff.eq_3 u v _ (i+1) j, hj]
      nth_rw 1 [ih (j+1)]
      rw [coeff.eq_3 u v (k+1) i j]
      ring

lemma coeff_last_zero (i j : ℕ) :
    coeff u v (i+1) j 0 = (Nat.multichoose j i : K) * v^i := by
  induction i generalizing j with
  | zero => simp [coeff_one]
  | succ i ih =>
    induction j with
    | zero => simp [coeff]
    | succ j hj =>
      rw [coeff, hj, ih, Nat.multichoose_succ_succ, Nat.cast_add, pow_succ]
      ring

lemma choose_flip (i j : ℕ) :
    Nat.multichoose (j+1) i = Nat.multichoose (i+1) j := by
  rw [Nat.multichoose_eq, Nat.multichoose_eq, show j+1+i-1 = i+j by omega,
    show i+1+j-1 = i+j by omega]
  exact Nat.choose_symm_of_eq_add (by omega)

end

section
variable {K : Type*} [CommRing K] (x y : K)

def residueSum (i j k : ℕ) : K :=
  (-1 : K)^(j+k) * x * y^(j+k) * coeff x 1 i j k -
  (-1 : K)^k * y * x^(i+j) * coeff y 1 k j i +
  (-1 : K)^k * x * y * coeff x (-y) j i k

lemma edge_left (j k : ℕ) : residueSum x y 0 (j+1) (k+1) = 0 := by
  unfold residueSum
  rw [coeff.eq_1 x 1, coeff_last_zero, coeff.eq_2 x (-y), choose_flip j k,
    zero_add, pow_succ x]
  ring

lemma edge_right (i k : ℕ) : residueSum x y (i+1) 0 (k+1) = 0 := by
  unfold residueSum
  rw [coeff.eq_2 x 1, coeff.eq_2 y 1, coeff.eq_1 x (-y), choose_flip i k,
    zero_add, add_zero, pow_succ x, pow_succ y]
  ring

lemma coeff_cross (k j i : ℕ) (h : x+y = 1) :
    x * coeff y 1 (k+1) (j+1) (i+1) =
      coeff y 1 (k+1) (j+1) i - y * coeff y 1 (k+1) j (i+1) := by
  have a := coeff_right y 1 k (j+1) i
  have b : coeff y 1 (k+1) (j+1) (i+1) =
      coeff y 1 (k+1) j (i+1) + 1 * coeff y 1 k (j+1) (i+1) := by rw [coeff]
  linear_combination
    coeff y 1 (k+1) (j+1) (i+1) * h + a - y * b

lemma residue_step (i j k : ℕ) (h : x+y = 1) :
    residueSum x y (i+1) (j+1) (k+1) =
      residueSum x y i (j+1) (k+1) - y * residueSum x y (i+1) j (k+1) := by
  unfold residueSum
  rw [coeff.eq_3 x 1, coeff.eq_3 x (-y)]
  simp only [pow_add, pow_one]
  linear_combination
    (-(-1 : K)^k * -1 * y * x^i * x^j * x) * coeff_cross x y k j i h

lemma residue_vanish (i j k : ℕ) (h : x+y = 1) (hp : 0 < i+j) :
    residueSum x y i j (k+1) = 0 := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => omega
    | succ j => exact edge_left _ _ _ _
  | succ i hi =>
    induction j with
    | zero => exact edge_right _ _ _ _
    | succ j hj =>
      rw [residue_step _ _ _ _ _ h, hi _ (by omega), hj (by omega)]
      ring

end
end Pell507680

namespace Pell507680

lemma pade_identity {K : Type*} [Field K] (x y : K) (h : x+y = 1)
    (hx : x ≠ 0) (hy : y ≠ 0) (n : ℕ) (hn : Odd n) :
    y^(2*n+1) * coeff x 1 (n+1) (n+1) (n+1) -
    x^(2*n+1) * coeff y 1 (n+1) (n+1) (n+1) +
    coeff x (-y) (n+1) (n+1) (n+1) = 0 := by
  have e := residue_vanish x y (n+1) (n+1) n h (by omega)
  unfold residueSum at e
  have sign : (-1 : K)^(n+1) = 1 := by rw [pow_succ, hn.neg_one_pow]; ring
  rw [pow_add (-1 : K), sign, show n+1+(n+1) = 2*n+1+1 by omega, pow_succ y,
    pow_succ x] at e
  apply mul_left_cancel₀ (mul_ne_zero hx hy)
  linear_combination e

lemma positive_coeff (x y : ℝ) (hx : 0 < x) (hy : 0 < y)
    (n j k : ℕ) : 0 < coeff x y (n+1) j (k+1) := by
  induction n generalizing j with
  | zero => rw [coeff_one]; exact zero_lt_one
  | succ n ih =>
    induction j with
    | zero =>
      rw [coeff, Nat.multichoose_eq]
      have ht : 0 < (k+1+(n+1)-1).choose (n+1) := Nat.choose_pos (by omega)
      positivity
    | succ j hj =>
      rw [coeff]
      exact add_pos hj (mul_pos hy (ih _))

theorem pade_det (x y a b : ℝ) (h : x+y = 1) (hx : 0 < x) (hy : y ≠ 0)
    (ha : 0 < a) (hb : 0 < b) (n : ℕ) (hn : Odd n)
    (he : a*x^(2*n+1)+b*y^(2*n+1) = 1) :
    a * coeff x 1 (n+1) (n+1) (n+1) +
    b * coeff y 1 (n+1) (n+1) (n+1) ≠ 0 := by
  have p := positive_coeff x 1 hx zero_lt_one n (n+1) n
  rcases hy.lt_or_gt with hy | hy
  · intro e
    have w := pade_identity x y h hx.ne' hy.ne n hn
    have t := positive_coeff x (-y) hx (neg_pos.mpr hy) n (n+1) n
    apply (add_pos p (mul_pos hb t)).ne'
    linear_combination b * w + x^(2*n+1) * e - coeff x 1 (n+1) (n+1) (n+1) * he
  · exact (add_pos (mul_pos ha p)
      (mul_pos hb (positive_coeff y 1 hy zero_lt_one n (n+1) n))).ne'

variable {K : Type*} [Field K] (w : AbsoluteValue K ℝ) {c M : ℝ}

lemma coeff_est_step (hc : 1 ≤ c)
    (tri : ∀ x y, w (x+y) ≤ c * max (w x) (w y))
    {x y z : K} {a n : ℕ} (hM : 0 ≤ M)
    (hx : w x ≤ c^a * M^(n+1)) (hy : w y ≤ M) (hz : w z ≤ c^a * M^n) :
    w (x+y*z) ≤ c^(a+1)*M^(n+1) := by
  refine (tri _ _).trans ?_
  rw [pow_succ c, mul_comm (c^a), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  refine max_le hx ?_
  rw [map_mul]
  exact (mul_le_mul hy hz (apply_nonneg _ _) hM).trans_eq (by ring)

theorem coeff_bound (hc : 1 ≤ c)
    (tri : ∀ x y, w (x+y) ≤ c * max (w x) (w y))
    (u v : K) (hu : w u ≤ M) (hv : w v ≤ M) (n j k : ℕ) :
    w (coeff u v (n+1) j k) ≤ c^(n+j+k)*M^n := by
  have hM := (apply_nonneg w u).trans hu
  induction n generalizing j k with
  | zero =>
    rw [coeff_one, map_one, pow_zero, mul_one]
    exact one_le_pow₀ hc
  | succ n ih =>
    induction j with
    | zero =>
      induction k with
      | zero =>
        simp only [coeff, Nat.multichoose_zero_succ, Nat.cast_zero, zero_mul, map_zero]
        have : 0 ≤ c := by linarith
        positivity
      | succ k hk =>
        rw [coeff_right]
        exact coeff_est_step w hc tri (a := n+1+0+k) hM hk hu (by
          rw [show n+1+0+k = n+0+(k+1) by omega]; exact ih _ _)
    | succ j hj =>
      rw [coeff, show n+1+(j+1)+k = n+1+j+k+1 by omega]
      exact coeff_est_step w hc tri hM hj hv (by
        rw [show n+1+j+k = n+(j+1)+k by omega]
        exact ih _ _)

end Pell507680

/-! Elimination in two linear equations bounds the height of the first pair.
Ordering the two local absolute values allows us to use only the log of the product. -/

namespace Pell507680
open Real
variable {K : Type*} [Field K] (w : AbsoluteValue K ℝ) {c : ℝ}

def heightAt (x y : K) : ℝ := max 1 (max (w x) (w y))

lemma linear_estimate (hc : 1 ≤ c) (tri : ∀ x y, w (x+y) ≤ c * max (w x) (w y))
    (x y a b P Q R : K) (m : ℕ)
    (e : a*x^m + b*y^m = 1) (s : y^m*P - x^m*Q + R = 0)
    {B : ℝ} (p : w P ≤ B) (q : w Q ≤ B) (r : w R ≤ B) :
    heightAt w x y ^ m * w (a*P+b*Q) ≤ c * (heightAt w a b * B) := by
  have hc' : 0 ≤ c := by linarith
  have one : 1 ≤ heightAt w a b := le_max_left _ _
  have ha : w a ≤ heightAt w a b := le_trans (le_max_left _ _) (le_max_right _ _)
  have hb : w b ≤ heightAt w a b := le_trans (le_max_right _ _) (le_max_right _ _)
  have bound (u v : K) (hu : w u ≤ heightAt w a b) (hv : w v ≤ B) :
      w (u*v) ≤ heightAt w a b * B := by
    rw [map_mul]
    exact mul_le_mul hu hv (apply_nonneg w v) (zero_le_one.trans one)
  have est (u v : K) (hu : w u ≤ heightAt w a b * B) (hv : w v ≤ heightAt w a b * B) :
      w (u+v) ≤ c * (heightAt w a b * B) :=
    (tri _ _).trans (mul_le_mul_of_nonneg_left (max_le hu hv) hc')
  unfold heightAt
  rcases max_choice (1:ℝ) (max (w x) (w y)) with H | H <;> rw [H]
  · rw [one_pow, one_mul]
    exact est _ _ (bound _ _ ha p) (bound _ _ hb q)
  rcases max_choice (w x) (w y) with L | L <;> rw [L, ← map_pow, ← map_mul]
  · have eq : x^m * (a*P+b*Q) = 1*P + b*R := by linear_combination P*e - b*s
    rw [eq]
    exact est _ _ (bound _ _ (by rwa [map_one]) p) (bound _ _ hb r)
  · have eq : y^m * (a*P+b*Q) = 1*Q + (-a)*R := by linear_combination Q*e + a*s
    rw [eq]
    exact est _ _ (bound _ _ (by rwa [map_one]) q) (bound _ _ (by rwa [w.map_neg]) r)

lemma power_estimate (hc : 1 ≤ c) (tri : ∀ x y, w (x+y) ≤ c * max (w x) (w y))
    (x y a b : K) (hx : x ≠ 0) (hy : y ≠ 0) (h : x+y = 1)
    (n : ℕ) (hn : Odd n) (e : a*x^(2*n+1)+b*y^(2*n+1) = 1) :
    heightAt w x y ^ (n+1) * w (a*coeff x 1 (n+1) (n+1) (n+1) +
      b*coeff y 1 (n+1) (n+1) (n+1)) ≤ c^(3*n+3) * heightAt w a b := by
  have h₁ : w 1 ≤ heightAt w x y := by rw [map_one]; exact le_max_left _ _
  have h₂ : w x ≤ heightAt w x y := le_trans (le_max_left _ _) (le_max_right _ _)
  have h₃ : w y ≤ heightAt w x y := le_trans (le_max_right _ _) (le_max_right _ _)
  have hpos : 0 < heightAt w x y := zero_lt_one.trans_le (le_max_left _ _)
  have hh := linear_estimate w hc tri x y a b _ _ _ _ e (pade_identity x y h hx hy n hn)
    (coeff_bound w hc tri _ _ h₂ h₁ _ _ _) (coeff_bound w hc tri _ _ h₃ h₁ _ _ _)
    (coeff_bound w hc tri _ _ h₂ (by rw [w.map_neg]; exact h₃) _ _ _)
  apply le_of_mul_le_mul_right _ (pow_pos hpos n)
  convert! hh using 1 <;> ring

lemma simple_estimate (hc : 1 ≤ c) (tri : ∀ x y, w (x+y) ≤ c * max (w x) (w y))
    (x y a b : K) (h : x+y = 1) (e : a*x+b*y = 1) :
    heightAt w x y * w (a-b) ≤ c * heightAt w a b := by
  have hh := linear_estimate w hc tri x y a b 1 (-1) (-1) 1
    (by simpa using e) (by rw [pow_one, pow_one]; linear_combination h)
    (B := 1) (by rw [map_one]) (by rw [w.map_neg, map_one]) (by rw [w.map_neg, map_one])
  simpa [sub_eq_add_neg] using hh

end Pell507680

namespace Pell507680
open Real

lemma sortedEstimate {x y u v L m : ℝ} (hl : 0 ≤ L) (hm : 0 ≤ m)
    (hy : y ≤ x) (hv : v ≤ u) (hx : -L ≤ x) (hu : -L ≤ u)
    (xx : x ≤ L ∨ x ≤ L+y) (uu : u ≤ L ∨ u ≤ L+v) :
    max (u-m*x) (v-m*y) ≤ |u+v-m*(x+y)|+(m+1)*L := by
  have e := le_abs_self (u+v-m*(x+y))
  have z := abs_nonneg (u+v-m*(x+y))
  have ml := mul_nonneg hm hl
  apply max_le
  · rcases uu with g|g
    · linarith [mul_le_mul_of_nonneg_left hx hm]
    · linarith [mul_le_mul_of_nonneg_left hy hm]
  · rcases xx with g|g
    · linarith [mul_le_mul_of_nonneg_left g hm]
    · linarith [mul_le_mul_of_nonneg_left g hm]

variable {K : Type*} [Field K] (w : AbsoluteValue K ℝ) {c : ℝ}

lemma sortedLogs (hc : 1 ≤ c) (tri : ∀ x y, w (x+y) ≤ c * max (w x) (w y))
    (x y : K) (hx : x ≠ 0) (hy : y ≠ 0) (h : x+y = 1) (le : w y ≤ w x) :
    -log c ≤ log (w x) ∧
    (log (w x) ≤ log c ∨ log (w x) ≤ log c + log (w y)) := by
  have pos := zero_lt_one.trans_le hc
  have t := tri x y
  rw [h, map_one, max_eq_left le] at t
  have r := tri 1 (-y)
  rw [show 1 + -y = x by linear_combination -h, w.map_neg, map_one] at r
  constructor
  · have g := log_le_log zero_lt_one t
    rw [log_one, log_mul pos.ne' (w.pos hx).ne'] at g
    linarith
  · have g := log_le_log (w.pos hx) r
    rcases max_choice 1 (w y) with e|e <;> rw [e] at g
    · left; simpa using g
    right; rwa [log_mul pos.ne' (w.pos hy).ne'] at g

lemma ratio_sorted (hc : 1 ≤ c) (tri : ∀ x y, w (x+y) ≤ c * max (w x) (w y))
    (x y u v : K) (hx : x ≠ 0) (hy : y ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (h : x+y = 1) (g : u+v = 1) (le : w y ≤ w x) (le' : w v ≤ w u) (m : ℕ) :
    log (heightAt w (u/x^m) (v/y^m)) ≤
      |log (w (u*v))-m*log (w (x*y))|+(m+1)*log c := by
  have hl := log_nonneg hc
  have ⟨e,f⟩ := sortedLogs w hc tri x y hx hy h le
  have ⟨e',f'⟩ := sortedLogs w hc tri u v hu hv g le'
  have t := sortedEstimate hl (Nat.cast_nonneg m) (log_le_log (w.pos hy) le)
    (log_le_log (w.pos hv) le') e e' f f'
  rw [map_mul, map_mul, log_mul (w.pos hu).ne' (w.pos hv).ne',
    log_mul (w.pos hx).ne' (w.pos hy).ne']
  unfold heightAt
  rcases max_choice (1:ℝ) (max (w (u/x^m)) (w (v/y^m))) with E|E <;> rw [E]
  · rw [log_one]; positivity
  rcases max_choice (w (u/x^m)) (w (v/y^m)) with A|A <;> rw [A, map_div₀, map_pow]
  · rw [log_div (w.pos hu).ne' (pow_ne_zero _ (w.pos hx).ne'), log_pow]
    exact le_trans (le_max_left _ _) t
  · rw [log_div (w.pos hv).ne' (pow_ne_zero _ (w.pos hy).ne'), log_pow]
    exact le_trans (le_max_right _ _) t

lemma ratio_est (hc : 1 ≤ c) (tri : ∀ x y, w (x+y) ≤ c * max (w x) (w y))
    (x y u v : K) (hx : x ≠ 0) (hy : y ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (h : x+y = 1) (g : u+v = 1) (same : w y ≤ w x ↔ w v ≤ w u) (m : ℕ) :
    log (heightAt w (u/x^m) (v/y^m)) ≤
      |log (w (u*v))-m*log (w (x*y))|+(m+1)*log c := by
  by_cases b : w y ≤ w x
  · exact ratio_sorted w hc tri x y u v hx hy hu hv h g b (same.mp b) m
  have e := ratio_sorted w hc tri y x v u hy hx hv hu (by rwa [add_comm])
    (by rwa [add_comm]) (le_of_not_ge b) (le_of_not_ge (mt same.mpr b)) m
  rw [mul_comm v, mul_comm y] at e
  unfold heightAt at e ⊢
  rwa [max_comm (w (u/x^m))]

lemma height_lower (x y : K) (hx : x ≠ 0) (hy : y ≠ 0) :
    |log (w (x*y))| + log (w (x*y)) ≤ 4 * log (heightAt w x y) := by
  have o := log_nonneg (show 1 ≤ heightAt w x y from le_max_left _ _)
  have l : w x ≤ heightAt w x y := le_trans (le_max_left _ _) (le_max_right _ _)
  have r : w y ≤ heightAt w x y := le_trans (le_max_right _ _) (le_max_right _ _)
  rw [map_mul, log_mul (w.pos hx).ne' (w.pos hy).ne', abs_eq_max_neg, ← max_add_add_right]
  exact max_le (by linarith [log_le_log (w.pos hx) l, log_le_log (w.pos hy) r]) (by linarith)

end Pell507680

/-! Summing the local inequalities gives the height gap for pairs with the same
ordering at each place. At the real place positivity gives a nonzero determinant. -/

namespace Pell507680
open Real OMA.S_mo_507680
variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
lemma unit_order (w : AbsoluteValue K ℝ)
    (tri : ∀ x y, w (x+y) ≤ 1 * max (w x) (w y))
    (x y : K) (hx : x ≠ 0) (hy : y ≠ 0) (h : x+y = 1)
    (e : log (w (x*y)) = 0) : w y ≤ w x := by
  by_contra! h'
  have ⟨l,r⟩ := sortedLogs w le_rfl tri y x hy hx (by rwa [add_comm]) h'.le
  have lt := log_lt_log (w.pos hx) h'
  rw [map_mul, log_mul (w.pos hx).ne' (w.pos hy).ne'] at e
  rw [log_one] at l r
  rcases r with g|g <;> linarith

structure Pair (K : Type*) [Field K] [CharZero K] (a : ℕ) (c : ℤ) (p : ℕ × ℕ) where
  x : K
  y : K
  hx : x ≠ 0
  hy : y ≠ 0
  add : x + y = 1
  prod : x * y = (productVal a c p.1 : K)

variable {a b : ℕ} {c : ℤ} {p q : ℕ × ℕ}
variable (s : System K) (X : Pair K a c p) (Y : Pair K a c q)

noncomputable def color (s : System K) (X : Pair K a c p) :
    Places (2*a*c.natAbs) → Bool := by
  classical
  exact fun i => decide (s.w (place i) X.y ≤ s.w (place i) X.x)

lemma global_estimate (ha : 0 < a) (hc : c ≠ 0)
    (hp : p ∈ firstRestricted a b c) (hq : q ∈ firstRestricted a b c)
    (same : color s X = color s Y)
    (n m k : ℕ) (d : K) (hd : d ≠ 0) (rat : ∃ z : ℚ, d^2 = (z : K))
    (localEst : ∀ (w : AbsoluteValue K ℝ) (r : ℝ), 1 ≤ r →
      (∀ x y, w (x+y) ≤ r * max (w x) (w y)) →
      heightAt w X.x X.y ^ n * w d ≤
        r^k * heightAt w (Y.x / X.x^m) (Y.y / X.y^m)) :
    n * ‖vec a c p‖ / 4 ≤ ‖vec a c q - (m : ℝ) • vec a c p‖ +
      (k + (m:ℝ) + 1) * log 2 := by
  let N := 2*a*c.natAbs
  have hn : N ≠ 0 := by have := Int.natAbs_pos.mpr hc; unfold N; positivity
  have aux (w : AbsoluteValue K ℝ) (r : ℝ) (hr : 1 ≤ r)
      (tri : ∀ x y, w (x+y) ≤ r * max (w x) (w y))
      (ord : w X.y ≤ w X.x ↔ w Y.y ≤ w Y.x) :
      (n:ℝ) * (|log (w (X.x*X.y))| + log (w (X.x*X.y))) / 4 + log (w d) ≤
      |log (w (Y.x*Y.y)) - m * log (w (X.x*X.y))| + (k + (m:ℝ)+1) * log r := by
    have u : 0 < heightAt w X.x X.y := zero_lt_one.trans_le (le_max_left _ _)
    have v : 0 < heightAt w (Y.x/X.x^m) (Y.y/X.y^m) :=
      zero_lt_one.trans_le (le_max_left _ _)
    have g := log_le_log (mul_pos (pow_pos u n) (w.pos hd)) (localEst w r hr tri)
    rw [log_mul (pow_pos u n).ne' (w.pos hd).ne', log_pow,
      log_mul (pow_pos (zero_lt_one.trans_le hr) k).ne' v.ne', log_pow] at g
    linarith [mul_le_mul_of_nonneg_left (height_lower w X.x X.y X.hx X.hy)
      (Nat.cast_nonneg n : (0:ℝ) ≤ n), ratio_est w hr tri X.x X.y Y.x Y.y X.hx X.hy
        Y.hx Y.hy X.add Y.add ord m]
  have nonneg := sum_log_nonneg s hn hd rat (by
    intro l hl ho
    let i : Places l := some ⟨l,Nat.mem_primeFactors.mpr ⟨hl,dvd_refl _,hl.ne_zero⟩⟩
    have t : ∀ x y, s.w (some l) (x+y) ≤ 1 * max (s.w (some l) x) (s.w (some l) y) :=
      s.tri l i
    have e₁ : log (s.w (some l) (X.x*X.y)) = 0 := by
      rw [X.prod]; exact outside_log s ha hc hp hl ho
    have e₂ : log (s.w (some l) (Y.x*Y.y)) = 0 := by
      rw [Y.prod]; exact outside_log s ha hc hq hl ho
    have g := aux _ 1 le_rfl t (iff_of_true
      (unit_order _ t _ _ X.hx X.hy X.add e₁) (unit_order _ t _ _ Y.hx Y.hy Y.add e₂))
    rw [e₁,e₂] at g; simpa using g)
  have each (i : Places N) := aux _ _ (loss_ge _) (s.tri N i) (by
    have e := congrFun same i
    simpa [color] using e)
  simp_rw [X.prod, Y.prod, vec_eq s ha hc hp.1.1, vec_eq s ha hc hq.1.1] at each
  have total := Finset.sum_le_sum (s := Finset.univ) (fun i _ => each i)
  have lossSum : ∑ i : Places N, log (loss (place i)) = log 2 := by
    rw [Fintype.sum_option]; simp [place,loss]
  simp only [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, lossSum] at total
  rw [vec_sum ha hc hp, add_zero] at total
  simp only [PiLp.norm_eq_of_L1, PiLp.sub_apply, PiLp.smul_apply, Real.norm_eq_abs, smul_eq_mul]
  exact (le_add_of_nonneg_right nonneg).trans total

end Pell507680

namespace Pell507680
open OMA.S_mo_507680

lemma coeff_map {K L : Type*} [CommRing K] [CommRing L] (f : K →+* L)
    (u v : K) (i j k : ℕ) : f (coeff u v i j k) = coeff (f u) (f v) i j k := by
  induction i generalizing j with
  | zero => simp [coeff]
  | succ i ih =>
    induction j with
    | zero => simp [coeff]
    | succ j hj =>
      rw [coeff, coeff.eq_3 (f u) (f v), map_add, map_mul, hj, ih]

variable {a b : ℕ} {c : ℤ} {p q : ℕ × ℕ}
variable [Fact (∀ r : ℚ, r^2 ≠ ((a*b : ℕ) : ℚ) + 0*r)]

noncomputable def solutionPair (ha : 0 < a) (hc : c ≠ 0)
    (hp : p ∈ firstRestricted a b c) : Pair (Quad (a*b)) a c p := by
  have rt : (QuadraticAlgebra.omega : Quad (a*b))^2 = (a : Quad (a*b))*b := by
    rw [root_sq, Nat.cast_mul]
  have he := pair_properties ha hp.1 rt
  have nonz : (productVal a c p.1 : Quad (a*b)) ≠ 0 := by
    have hx := hp.1.1
    exact_mod_cast (by unfold productVal; positivity : productVal a c p.1 ≠ 0)
  exact ⟨_,_,left_ne_zero_of_mul (he.2.symm ▸ nonz),right_ne_zero_of_mul (he.2.symm ▸ nonz),he.1,he.2⟩

lemma conj_sol (ha : 0 < a) (hc : c ≠ 0) (hp : p ∈ firstRestricted a b c) :
    star (solutionPair ha hc hp).x = (solutionPair ha hc hp).y := by
  change star (rootPart a p (QuadraticAlgebra.omega : Quad (a*b))) =
    rootPart a p (-QuadraticAlgebra.omega)
  unfold rootPart
  simp only [star_div₀, star_add, star_mul, star_natCast, star_ofNat, root_star]
  ring

lemma real_pos (ha : 0 < a) (hc : c ≠ 0) (hp : p ∈ firstRestricted a b c) :
    0 < realMap (a*b) (solutionPair ha hc hp).x := by
  have hx := hp.1.1
  change 0 < realMap (a*b) (rootPart a p QuadraticAlgebra.omega)
  unfold rootPart
  simp only [map_div₀, map_add, map_mul, realMap_root, map_natCast, map_ofNat]
  positivity

lemma ratio_add {K : Type*} [Field K] [CharZero K] (X : Pair K a c p)
    (Y : Pair K a c q) (m : ℕ) :
    Y.x / X.x^m * X.x^m + Y.y / X.y^m * X.y^m = 1 := by
  rw [div_mul_cancel₀ _ (pow_ne_zero m X.hx), div_mul_cancel₀ _ (pow_ne_zero m X.hy), Y.add]

lemma det_ne {K : Type*} [Field K] [CharZero K] (X : Pair K a c p)
    (Y : Pair K a c q) (e : K →+* ℝ)
    (h : 0 < e X.x) (g : 0 < e Y.x) (n : ℕ) (hn : Odd n)
    (sameSign : 0 < e (Y.y / X.y^(2*n+1))) :
    Y.x / X.x^(2*n+1) * coeff X.x 1 (n+1) (n+1) (n+1) +
    Y.y / X.y^(2*n+1) * coeff X.y 1 (n+1) (n+1) (n+1) ≠ 0 := by
  have ha : 0 < e (Y.x / X.x^(2*n+1)) := by rw [map_div₀, map_pow]; positivity
  have rel := congrArg e (ratio_add X Y (2*n+1))
  rw [map_add, map_mul, map_mul e (Y.y / _), map_pow, map_pow, map_one] at rel
  have eq : e X.x + e X.y = 1 := by rw [← map_add, X.add, map_one]
  intro bad
  apply pade_det _ _ _ _ eq h ((map_ne_zero_iff e e.injective).mpr X.hy)
    ha sameSign n hn rel
  simpa only [map_add, map_mul, coeff_map, map_one, map_zero] using congrArg e bad

lemma sign_ratio (ha : 0 < a) (hc : c ≠ 0) (hp : p ∈ firstRestricted a b c)
    (hq : q ∈ firstRestricted a b c) (n : ℕ) :
    0 < realMap (a*b) ((solutionPair ha hc hq).y / (solutionPair ha hc hp).y^(2*n+1)) := by
  let X := solutionPair ha hc hp
  let Y := solutionPair ha hc hq
  let e := realMap (a*b)
  have px : 0 < e X.x := real_pos ha hc hp
  have qx : 0 < e Y.x := real_pos ha hc hq
  have r : 0 < e (X.x*X.y) * e (Y.x*Y.y) := by
    rw [X.prod,Y.prod,map_ratCast,map_ratCast]
    unfold productVal
    have hx := hp.1.1
    have hy := hq.1.1
    push_cast
    rw [div_mul_div_comm, ← sq]
    have h : (c : ℝ) ≠ 0 := by exact_mod_cast hc
    positivity
  rw [map_mul, map_mul, mul_mul_mul_comm] at r
  have u := pos_of_mul_pos_right r (mul_pos px qx).le
  change 0 < e (Y.y / X.y^(2*n+1))
  rw [map_div₀, map_pow, pow_succ, pow_mul, div_pos_iff]
  have t := (map_ne_zero_iff e e.injective).mpr X.hy
  have pp : 0 < (e X.y ^ 2)^n := by positivity
  rcases mul_pos_iff.mp u with ⟨h,k⟩|⟨h,k⟩
  · exact Or.inl ⟨k,mul_pos pp h⟩
  · exact Or.inr ⟨k,mul_neg_of_pos_of_neg pp h⟩

end Pell507680

/-! Volume bounds for separated points and a count in each cone. The ordinary
gap forces geometric growth and the higher gap bounds the ratio of the last and first norms. -/

open Metric MeasureTheory Module
namespace Pell507680

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {ι : Type*}

theorem packing (s : Finset ι) (f : ι → E) {δ : ℝ} (hd : 0 < δ)
    (hb : ∀ i ∈ s, ‖f i‖ ≤ 64*δ)
    (hs : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → δ ≤ ‖f i - f j‖) :
    s.card ≤ 129 ^ finrank ℝ E := by
  borelize E
  let μ : Measure E := Measure.addHaar
  let B := fun i => ball (f i) (δ/2)
  have dis : (s : Set ι).PairwiseDisjoint B := by
    intro i hi j hj hij
    apply ball_disjoint_ball
    rw [dist_eq_norm]
    linarith [hs i hi j hj hij]
  have sub : (⋃ i ∈ s, B i) ⊆ ball (0 : E) (129*(δ/2)) := by
    refine Set.iUnion₂_subset fun i hi => ball_subset_ball' ?_
    rw [dist_zero_right]
    linarith [hb i hi]
  have vol (x : E) {r : ℝ} (hr : 0 < r) :
      μ.real (ball x r) = r ^ finrank ℝ E * μ.real (ball 0 1) := by
    rw [measureReal_def, μ.addHaar_ball_of_pos x hr, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
    rfl
  have h := measureReal_mono (μ := μ) sub measure_ball_lt_top.ne
  rw [measureReal_biUnion_finset dis (fun _ _ => measurableSet_ball)
    (fun _ _ => measure_ball_lt_top.ne)] at h
  have half : 0 < δ/2 := by positivity
  simp only [B, vol _ half, vol (0 : E) (show 0 < 129*(δ/2) by positivity),
    Finset.sum_const, nsmul_eq_mul, mul_pow, mul_assoc] at h
  have pos : 0 < μ.real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos μ _ zero_lt_one).ne' measure_ball_lt_top.ne
  have h' : (s.card : ℝ) ≤ 129 ^ finrank ℝ E :=
    le_of_mul_le_mul_right h (by positivity)
  exact_mod_cast h'

theorem clustered (s : Finset ι) (f : ι → E) {δ : ℝ} (hd : 0 < δ)
    (hb : ∀ i ∈ s, ‖f i‖ ≤ 64*δ) (k : ℕ)
    (hk : ∀ t : Finset ι, t ⊆ s →
      (∀ i ∈ t, ∀ j ∈ t, ‖f i - f j‖ ≤ 2*δ) → t.card ≤ k) :
    s.card ≤ 129 ^ finrank ℝ E * k := by
  classical
  let sep := fun t : Finset ι => ∀ i ∈ t, ∀ j ∈ t, i ≠ j → δ ≤ ‖f i - f j‖
  have hne : (s.powerset.filter sep).Nonempty := ⟨∅, by simp [sep]⟩
  obtain ⟨u, hu, hm⟩ := Finset.exists_max_image _ Finset.card hne
  obtain ⟨hus, hsep⟩ := Finset.mem_filter.mp hu
  have us := Finset.mem_powerset.mp hus
  let C := fun j => s.filter fun i => ‖f i - f j‖ < δ
  have cov : s ⊆ u.biUnion C := by
    intro i hi
    by_contra hn
    have far (j) (hj : j ∈ u) : δ ≤ ‖f i - f j‖ := by
      exact le_of_not_gt fun e => hn (Finset.mem_biUnion.mpr
        ⟨j,hj,Finset.mem_filter.mpr ⟨hi,e⟩⟩)
    have ni : i ∉ u := fun hi' => by simpa [hd.not_ge] using far i hi'
    have new : insert i u ∈ s.powerset.filter sep := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hi us), ?_⟩
      intro x hx y hy hxy
      rcases Finset.mem_insert.mp hx with rfl | hx1 <;>
        rcases Finset.mem_insert.mp hy with rfl | hy1
      · exact (hxy rfl).elim
      · exact far _ hy1
      · rw [norm_sub_rev]
        exact far _ hx1
      · exact hsep _ hx1 _ hy1 hxy
    simpa [Finset.card_insert_of_notMem ni] using hm _ new
  have size (j) : (C j).card ≤ k := by
    apply hk _ (Finset.filter_subset _ _)
    intro x hx y hy
    have h₁ := (Finset.mem_filter.mp hx).2
    have h₂ := (Finset.mem_filter.mp hy).2
    calc
      _ ≤ ‖f x - f j‖ + ‖f j - f y‖ := by simpa only [dist_eq_norm] using dist_triangle (f x) (f j) (f y)
      _ ≤ _ := by rw [norm_sub_rev (f j)]; linarith
  calc
    _ ≤ (u.biUnion C).card := Finset.card_le_card cov
    _ ≤ ∑ j ∈ u, (C j).card := Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ u, k := Finset.sum_le_sum fun j _ => size j
    _ = u.card * k := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (packing u f hd (fun i h => hb i (us h)) hsep)

end Pell507680

namespace Pell507680
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def direction (x : E) := ‖x‖⁻¹ • x

lemma direction_unit {x : E} (h : 0 < ‖x‖) : ‖direction x‖ = 1 := by
  rw [direction, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ h.ne']

lemma dir_est {x y : E} (hx : 0 < ‖x‖) (hy : 0 < ‖y‖)
    (hd : ‖direction x - direction y‖ ≤ 1/32)
    {m : ℝ} (hm : 0 ≤ m) (hle : m * ‖x‖ ≤ ‖y‖) :
    ‖y - m • x‖ ≤ ‖y‖ - m*‖x‖ + m*‖x‖/32 := by
  have recov (z : E) (hz : 0 < ‖z‖) : ‖z‖ • direction z = z :=
    smul_inv_smul₀ hz.ne' z
  have e : y - m • x = (‖y‖ - m*‖x‖) • direction y +
      (m*‖x‖) • (direction y - direction x) := by
    rw [sub_smul, smul_sub, recov y hy, mul_smul, mul_smul, recov x hx]
    abel
  rw [e]
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_smul, direction_unit hy, Real.norm_of_nonneg (sub_nonneg.mpr hle),
    Real.norm_of_nonneg (by positivity), norm_sub_rev (direction y)]
  linarith [mul_le_mul_of_nonneg_left hd (show 0 ≤ m*‖x‖ by positivity)]

structure Gaps {ι : Type*} (f : ι → E) : Prop where
  sep : ∀ i j, i ≠ j → 1 ≤ ‖f i - f j‖
  ordinary : ∀ i j, i ≠ j → ‖f i‖/4 ≤ ‖f j - f i‖ + 3
  higher : ∀ i j, i ≠ j → ∀ n : ℕ, Odd n →
    n*‖f i‖/4 ≤ ‖f j - (2*(n : ℝ)+1) • f i‖ + 8*n

variable {ι : Type*} {f : ι → E}

theorem cone_range (h : Gaps f) {i j : ι} (hne : i ≠ j)
    (hi : 64 < ‖f i‖) (hle : ‖f i‖ ≤ ‖f j‖)
    (hd : ‖direction (f i) - direction (f j)‖ ≤ 1/32) :
    9/8 * ‖f i‖ ≤ ‖f j‖ ∧ ‖f j‖ < 192 * ‖f i‖ := by
  have hx : 0 < ‖f i‖ := by linarith
  have hy := hx.trans_le hle
  constructor
  · have e := dir_est hx hy hd (show (0 : ℝ) ≤ 1 by norm_num) (by simpa)
    rw [one_smul] at e
    linarith [h.ordinary i j hne]
  by_contra! big
  let k := ⌊(‖f j‖ / ‖f i‖ - 3)/4⌋₊
  have r : 192 ≤ ‖f j‖ / ‖f i‖ := (le_div_iff₀ hx).mpr big
  have lo : (k : ℝ) ≤ (‖f j‖ / ‖f i‖ - 3)/4 := Nat.floor_le (by linarith)
  have up : (‖f j‖ / ‖f i‖ - 3)/4 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have mlo : (2*(2*(k : ℝ)+1)+1)*‖f i‖ ≤ ‖f j‖ :=
    (le_div_iff₀ hx).mp (by linarith)
  have mup : ‖f j‖ < (2*(2*(k : ℝ)+1)+5)*‖f i‖ :=
    (div_lt_iff₀ hx).mp (by linarith)
  have aux := h.higher i j hne (2*k+1) ⟨k,rfl⟩
  push_cast at aux
  have est := dir_est hx hy hd (by positivity) mlo
  have hk : (46 : ℝ) ≤ k := by linarith
  linarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hi.le)]

lemma separated_count (s : Finset ι) (g : ι → ℝ) (a : ℝ) (l : ℕ)
    (lower : ∀ i ∈ s, a ≤ g i)
    (upper : ∀ i ∈ s, g i < (9/8)^l * a)
    (sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → g i ≤ g j → 9/8 * g i ≤ g j) :
    s.card ≤ l := by
  classical
  induction l generalizing a s with
  | zero =>
    have : s = ∅ := Finset.eq_empty_of_forall_notMem fun i hi => by
      have hu := upper i hi; rw [pow_zero, one_mul] at hu; exact (lower i hi).not_gt hu
    simp [this]
  | succ l ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image s g hs
      have sub := Finset.erase_subset i s
      have h := ih (s.erase i) (9/8*a) (by
        intro j hj
        have hj' := sub hj
        exact (mul_le_mul_of_nonneg_left (lower i hi) (by norm_num : (0:ℝ) ≤ 9/8)).trans
          (sep i hi j hj' (Finset.ne_of_mem_erase hj).symm (hmin _ hj')))
        (by
          intro j hj
          rw [← mul_assoc, ← pow_succ]
          exact upper j (sub hj))
        (fun x h₁ y h₂ => sep x (sub h₁) y (sub h₂))
      rw [Finset.card_erase_of_mem hi] at h
      omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp hs]

theorem cone_count (h : Gaps f) (s : Finset ι) (large : ∀ i ∈ s, 64 < ‖f i‖)
    (close : ∀ i ∈ s, ∀ j ∈ s, ‖direction (f i) - direction (f j)‖ ≤ 1/32) :
    s.card ≤ 48 := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  obtain ⟨i,hi,hm⟩ := Finset.exists_min_image s (fun x => ‖f x‖) hs
  apply separated_count s (fun x => ‖f x‖) ‖f i‖ 48 hm
  · intro j hj
    have pos : 0 < ‖f i‖ := by linarith [large i hi]
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right
      (show (192:ℝ) ≤ (9/8)^48 by norm_num) pos.le)
    by_cases e : i = j
    · rw [← e]; linarith
    exact (cone_range h e (large _ hi) (hm _ hj) (close _ hi _ hj)).2
  · intro x hx y hy ne le
    exact (cone_range h ne (large _ hx) le (close x hx y hy)).1

end Pell507680

/-! The two gaps and the counting argument for this conjugate-pair equation.
The height gap method is motivated by Beukers and Schlickewei, Acta Arith. 78 (1996),
Theorem 1.1. Here the dimension and the constants come from rational product coordinates. -/

namespace Pell507680
open OMA.S_mo_507680 Real
variable {a b : ℕ} {c : ℤ} {p q : ℕ × ℕ}

lemma distinct_ratio {K : Type*} [Field K] [CharZero K]
    (ha : 0 < a) (hb : 0 < b) (hc : c ≠ 0)
    (hp : p ∈ firstRestricted a b c) (hq : q ∈ firstRestricted a b c) (hne : p ≠ q)
    (X : Pair K a c p) (Y : Pair K a c q) : Y.x/X.x - Y.y/X.y ≠ 0 := by
  intro e
  have eq := sub_eq_zero.mp e
  have r := ratio_add X Y 1
  rw [pow_one,pow_one,← eq, ← mul_add,X.add,mul_one] at r
  have ex := (div_eq_one_iff_eq X.hx).mp r
  have ey := (div_eq_one_iff_eq X.hy).mp (eq.symm.trans r)
  apply hne
  apply product_injective ha hb hc hp.1 hq.1
  have z : (productVal a c p.1 : K) = (productVal a c q.1 : K) := by
    rw [← X.prod,← Y.prod,ex,ey]
  exact_mod_cast z

variable [Fact (∀ r : ℚ, r^2 ≠ ((a*b : ℕ) : ℚ) + 0*r)]
variable (ha : 0 < a) (hc : c ≠ 0)
    (hp : p ∈ firstRestricted a b c) (hq : q ∈ firstRestricted a b c)
    (same : color (system (a*b)) (solutionPair ha hc hp) =
      color (system (a*b)) (solutionPair ha hc hq))

include same in
theorem ordinary_gap (hb : 0 < b) (hne : p ≠ q) :
    ‖vec a c p‖ / 4 ≤ ‖vec a c q - vec a c p‖ + 3 := by
  let X := solutionPair ha hc hp
  let Y := solutionPair ha hc hq
  let d := Y.x/X.x - Y.y/X.y
  have hx : star X.x = X.y := conj_sol ha hc hp
  have hy : star Y.x = Y.y := conj_sol ha hc hq
  have rat : ∃ z : ℚ, d^2 = (z : Quad (a*b)) := by
    apply rational_square
    right
    unfold d
    rw [star_sub, star_div₀, star_div₀, ← hy, ← hx, star_star, star_star, neg_sub]
  have t := global_estimate (system (a*b)) X Y ha hc hp hq same 1 1 1 d
    (distinct_ratio ha hb hc hp hq hne X Y) rat (by
      intro w r hr tri
      rw [pow_one,pow_one,pow_one,pow_one]
      apply simple_estimate w hr tri _ _ _ _ X.add
      simpa only [pow_one] using ratio_add X Y 1)
  rw [Nat.cast_one, one_mul, one_smul] at t
  linarith [log_two_lt_d9]

include same in
theorem higher_gap (n : ℕ) (hn : Odd n) :
    n*‖vec a c p‖/4 ≤ ‖vec a c q - (2*(n:ℝ)+1) • vec a c p‖ + 8*n := by
  let X := solutionPair ha hc hp
  let Y := solutionPair ha hc hq
  let m := 2*n+1
  let d := Y.x/X.x^m * coeff X.x 1 (n+1) (n+1) (n+1) +
    Y.y/X.y^m * coeff X.y 1 (n+1) (n+1) (n+1)
  have hx : star X.x = X.y := conj_sol ha hc hp
  have hy : star Y.x = Y.y := conj_sol ha hc hq
  have rat : ∃ z : ℚ, d^2 = (z : Quad (a*b)) := by
    apply rational_square
    left
    change starRingEnd _ d = d
    unfold d
    rw [map_add, map_mul, map_mul, map_div₀, map_div₀, map_pow, map_pow,
      coeff_map, coeff_map, map_one]
    simp only [starRingEnd_apply, ← hx, ← hy, star_star, add_comm]
  have hd : d ≠ 0 := det_ne X Y (realMap (a*b)) (real_pos ha hc hp)
    (real_pos ha hc hq) n hn (sign_ratio ha hc hp hq n)
  have t := global_estimate (system (a*b)) X Y ha hc hp hq same (n+1) m (3*n+3)
    d hd rat (fun w _ hr tri => power_estimate w hr tri _ _ _ _ X.hx X.hy X.add n hn
      (ratio_add X Y m))
  unfold m at t
  push_cast at t
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn.pos
  linarith [norm_nonneg (vec a c p), log_two_lt_d9,
    mul_le_mul_of_nonneg_right log_two_lt_d9.le (Nat.cast_nonneg n)]

end Pell507680

open Module OMA.S_mo_507680
namespace Pell507680
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {ι : Type*}

theorem gap_count {f : ι → E} (g : Gaps f) (s : Finset ι) :
    s.card ≤ 49 * 129 ^ finrank ℝ E := by
  classical
  let small := s.filter fun i => ‖f i‖ ≤ 64
  let large := s.filter fun i => ¬ ‖f i‖ ≤ 64
  have l (i) (hi : i ∈ large) : 64 < ‖f i‖ :=
    lt_of_not_ge (Finset.mem_filter.mp hi).2
  have h₁ : small.card ≤ 129 ^ finrank ℝ E := by
    apply packing small f zero_lt_one _ (fun i _ j _ ne => g.sep i j ne)
    intro i hi
    rw [mul_one]
    exact (Finset.mem_filter.mp hi).2
  have h₂ : large.card ≤ 129 ^ finrank ℝ E * 48 := by
    apply clustered large (fun i => direction (f i)) (δ := 1/64) (by norm_num)
    · intro i hi
      rw [direction_unit (by linarith [l i hi] : 0 < ‖f i‖)]
      norm_num
    · intro t sub near
      apply cone_count g t (fun i h => l i (sub h))
      intro i hi j hj
      linarith [near i hi j hj]
  have eq : small.card + large.card = s.card := Finset.card_filter_add_card_filter_not _
  omega

theorem finite_gap_count {f : ι → E} (g : Gaps f) :
    Finite ι ∧ Nat.card ι ≤ 49 * 129 ^ finrank ℝ E := by
  let _ := fintypeOfFinsetCardLe _ (gap_count g)
  exact ⟨inferInstance, by simpa [Nat.card_eq_fintype_card] using gap_count g Finset.univ⟩

lemma budget {d : ℕ} (hd : 1 ≤ d) :
    2 ^ d * (49 * 129 ^ d) ≤ 2 ^ (8 * (2*d)) := by
  calc
    _ = 49 * 258 ^ d := by rw [show 258 = 2*129 by decide, mul_pow]; ring
    _ ≤ 49 ^ d * 258 ^ d := Nat.mul_le_mul_right _ (by
      simpa using (Nat.pow_le_pow_right (by decide : 0 < 49) hd))
    _ = (49 * 258) ^ d := (mul_pow _ _ _).symm
    _ ≤ (2 ^ 16) ^ d := Nat.pow_le_pow_left (by decide) d
    _ = _ := by rw [← pow_mul]; congr 1; ring

theorem count_by_color {C : Type*} [Fintype C] (color : ι → C) (f : ι → E)
    (h : ∀ c, Gaps (fun i : {i // color i = c} => f i.val))
    {N : ℕ} (hc : Fintype.card C ≤ 2^(1+N.primeFactors.card))
    (he : finrank ℝ E ≤ 1+N.primeFactors.card) :
    Finite ι ∧ Nat.card ι ≤ unitEquationBound N := by
  classical
  let _ (c : C) : Finite {i // color i = c} := (finite_gap_count (h c)).1
  let _ (c : C) : Fintype {i // color i = c} := Fintype.ofFinite _
  let e := Equiv.sigmaFiberEquiv color
  let _ : Fintype ι := Fintype.ofEquiv _ e
  refine ⟨inferInstance, ?_⟩
  rw [Nat.card_eq_fintype_card, ← Fintype.card_congr e, Fintype.card_sigma]
  calc
    _ ≤ ∑ _c : C, 49 * 129 ^ finrank ℝ E := by
      apply Finset.sum_le_sum
      intro c _
      simpa only [Nat.card_eq_fintype_card] using (finite_gap_count (h c)).2
    _ = Fintype.card C * (49 * 129 ^ finrank ℝ E) := by simp
    _ ≤ 2^(1+N.primeFactors.card) * (49*129^(1+N.primeFactors.card)) := by gcongr; norm_num
    _ ≤ unitEquationBound N := by
      unfold unitEquationBound
      rw [show 2+2*N.primeFactors.card = 2*(1+N.primeFactors.card) by ring]
      exact budget (by omega)

end Pell507680

open OMA.S_mo_507680
namespace Pell507680

lemma log_dim (N : ℕ) : Module.finrank ℝ (LogSpace N) ≤ 1 + N.primeFactors.card := by
  change Module.finrank ℝ (WithLp 1 (Places N → ℝ)) ≤ _
  rw [(WithLp.linearEquiv 1 ℝ (Places N → ℝ)).finrank_eq,
    Module.finrank_fintype_fun_eq_card]
  simp [Places, Nat.add_comm]

theorem firstBound : FirstBound := by
  intro a b c ha hb hs hc
  let _ : Fact (∀ r : ℚ, r^2 ≠ ((a*b : ℕ) : ℚ) + 0*r) := ⟨by
    intro r e
    rw [zero_mul,add_zero,sq] at e
    exact hs (Rat.isSquare_natCast_iff.mp ⟨r,e.symm⟩)⟩
  let N := 2*a*c.natAbs
  let F : firstRestricted a b c → LogSpace N := fun p => vec a c p.val
  let C : firstRestricted a b c → Places N → Bool :=
    fun p => color (system (a*b)) (solutionPair ha hc p.property)
  have h (z : Places N → Bool) : Gaps (fun p : {p // C p = z} => F p.val) := by
    constructor
    · intro i j ne
      exact vec_sep ha hb hc i.val.property j.val.property
        (fun e => ne (Subtype.ext (Subtype.ext e)))
    · intro i j ne
      exact ordinary_gap ha hc i.val.property j.val.property
        (i.property.trans j.property.symm) hb (fun e => ne (Subtype.ext (Subtype.ext e)))
    · intro i j _ n hn
      exact higher_gap ha hc i.val.property j.val.property (i.property.trans j.property.symm) n hn
  have hC : Fintype.card (Places N → Bool) ≤ 2 ^ (1+N.primeFactors.card) := by
    simp [Places,Nat.add_comm]
  obtain ⟨hf,hbnd⟩ := count_by_color C F h hC (log_dim N)
  exact ⟨Set.finite_coe_iff.mp hf,hbnd⟩

end Pell507680

open Pell507680

theorem OMA.solution : type_of% @OMA.S_mo_507680.main := by
  have H := firstBound
  intro a b c ha hb _ hs
  refine ⟨fun hc => hc.symm ▸ zero_case hs, fun hc => ?_⟩
  obtain ⟨hf, h₁⟩ := H a b c ha hb hs hc
  obtain ⟨hg, h₂⟩ := H b a (-c) hb ha (by rwa [Nat.mul_comm]) (neg_ne_zero.mpr hc)
  rw [Int.natAbs_neg] at h₂
  let f : secondRestricted a b c → firstRestricted b a (-c) :=
    fun p => ⟨p.val.swap, swap_mem p.property⟩
  have hi : Function.Injective f := fun p q e =>
    Subtype.ext (Prod.swap_injective (congrArg Subtype.val e))
  let _ := hg.to_subtype
  have ht : (secondRestricted a b c).Finite :=
    Set.finite_coe_iff.mp (Finite.of_injective f hi)
  have h₃ : Nat.card (secondRestricted a b c) ≤ unitEquationBound (2*a*b*c.natAbs) := by
    refine (Nat.card_le_card_of_injective f hi).trans (h₂.trans (bound_mono ?_ ?_))
    · exact ⟨a, by ring⟩
    · have := Int.natAbs_pos.mpr hc
      positivity
  refine ⟨hf, ht, h₁, h₃, ?_⟩
  rw [Nat.card_coe_set_eq] at h₁ h₃ ⊢
  exact (Set.ncard_union_le _ _).trans (Nat.add_le_add h₁ h₃)
