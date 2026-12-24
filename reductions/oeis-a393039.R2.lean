import OMAStatements.S_oeis_a393039

-- uses note #505357
-- uses note #510415
-- The upper bound, attainment, and Graeffe measure identity below are from
-- the merged R1 by @masmt555. The new steps compare integer polynomial rows.
namespace OMA.R_oeis_a393039_R2
open Polynomial Finset OMA.S_oeis_a393039
theorem mahler_eq (p : ℤ[X]) : mahler p = (p.map (Int.castRingHom ℂ)).mahlerMeasure := by
  unfold OMA.S_oeis_a393039.mahler
  rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots,
    leadingCoeff_map_of_injective (Int.castRingHom ℂ).injective_int]
  simp [Complex.norm_intCast]

/-- The large leading coefficient puts all roots of this two-term multiplier
in the closed unit disk. -/
theorem binomial_measure {n : ℕ} (hn : 0<n) {u v : ℂ} (u0 : u≠0) (h : ‖v‖≤‖u‖) :
    (C u*X^n-C v).mahlerMeasure=‖u‖ := by
  let g : ℂ[X] := C u*X^n-C v
  have ltdeg : (C v).degree < (C u*X^n).degree := by
    rw [degree_C_mul_X_pow n u0]
    exact degree_C_le.trans_lt (by exact_mod_cast hn)
  have lead : g.leadingCoeff=u := by
    rw [show g=C u*X^n-C v by rfl,leadingCoeff_sub_of_degree_lt ltdeg]
    simp [C_mul_X_pow_eq_monomial]
  have nz : g≠0 := leadingCoeff_ne_zero.mp (lead ▸ u0)
  have small {z : ℂ} (mem : z∈g.roots) : ‖z‖≤1 := by
    have root := (mem_roots nz).mp mem
    have eq : u*z^n=v := by simpa [IsRoot,g, sub_eq_zero] using root
    have norm := congrArg norm eq
    rw [norm_mul,norm_pow] at norm
    by_contra! big
    have := mul_lt_mul_of_pos_left (one_lt_pow₀ big hn.ne') (norm_pos_iff.mpr u0)
    linarith
  change g.mahlerMeasure=_
  rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots,lead]
  have prod : (g.roots.map (fun a => max 1 ‖a‖)).prod=1 := by
    apply Multiset.prod_eq_one
    intro a ha
    obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp ha
    exact max_eq_left (small hz)
  rw [prod,mul_one]
/-- Displacing one copy by exactly d creates just one overlap. The overlap
is made destructive by the sign of the product of the endpoint coefficients. -/
theorem energy_gap {d : ℕ} (hd : 1≤d) {q : ℂ[X]} (dq : q.natDegree=d)
    (hc : ∀ n,‖q.coeff n‖≤1) (endpoint : q.coeff d*q.coeff d=1) :
    q.mahlerMeasure^2 ≤ (d:ℝ)+1-1/((d:ℝ)+1) := by
  classical
  let N : ℝ := (d:ℝ)+1
  let v := q.coeff 0*q.coeff d
  let g : ℂ[X] := C (N:ℂ)*X^d-C v
  let H := g*q
  have hn : 1≤N := by dsimp [N]; linarith [Nat.cast_nonneg (α:=ℝ) d]
  have np : 0<N := by linarith
  have nv : ‖v‖≤1 := by
    dsimp [v]; rw [norm_mul]
    exact mul_le_one₀ (hc 0) (norm_nonneg _) (hc d)
  have mg : g.mahlerMeasure=N := by
    have nn : ‖(N:ℂ)‖=N := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos np]
    exact (binomial_measure (show 0<d by omega)
      (show (N:ℂ)≠0 by exact_mod_cast np.ne') (by rw [nn]; exact nv.trans hn)).trans nn
  have coeff (i : ℕ) : H.coeff i=(N:ℂ)*(if d ≤ i then q.coeff (i-d) else 0)-v*q.coeff i := by
    simp only [H,g,sub_mul,mul_assoc,coeff_sub,coeff_C_mul,coeff_X_pow_mul']
  have low (i : ℕ) (h : i<d) : ‖H.coeff i‖^2≤1 := by
    rw [coeff,if_neg (by omega),mul_zero,zero_sub,norm_neg,norm_mul]
    simpa using pow_le_pow_left₀ (mul_nonneg (norm_nonneg v) (norm_nonneg _))
      (mul_le_one₀ nv (norm_nonneg _) (hc i)) 2
  have middle : ‖H.coeff d‖^2≤(N-1)^2 := by
    have middleEq : H.coeff d=((N:ℂ)-1)*q.coeff 0 := by
      rw [coeff,if_pos le_rfl,Nat.sub_self]
      dsimp [v]
      rw [mul_assoc,endpoint,mul_one,sub_mul,one_mul]
    rw [middleEq,norm_mul,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (by linarith)]
    have hh := mul_le_mul_of_nonneg_left (hc 0) (show 0≤N-1 by linarith)
    simp only [mul_one] at hh
    exact pow_le_pow_left₀ (mul_nonneg (by linarith) (norm_nonneg _)) hh 2
  have high (i : ℕ) (h : d < i) : ‖H.coeff i‖^2≤N^2 := by
    rw [coeff,if_pos h.le,(show q.coeff i=0 from coeff_eq_zero_of_natDegree_lt (by omega)),mul_zero,sub_zero,
      norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos np]
    apply pow_le_pow_left₀ (mul_nonneg np.le (norm_nonneg _))
    simpa using mul_le_mul_of_nonneg_left (hc (i-d)) np.le
  have support : H.support ⊆ range ((d+1)+d) := by
    intro i hi
    apply mem_range.mpr
    by_contra! h
    apply (mem_support_iff.mp hi)
    rw [coeff,if_pos (by omega),coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < i-d),
      coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < i)]
    ring
  have sumH : (∑ i ∈ H.support,‖H.coeff i‖^2) ≤ (d:ℝ)+(N-1)^2+d*N^2 := by
    refine (sum_le_sum_of_subset_of_nonneg support (fun i _ _ => sq_nonneg _)).trans ?_
    rw [sum_range_add,sum_range_succ]
    have lo := sum_le_sum (s:=range d) (fun i hi => low i (mem_range.mp hi))
    have up := sum_le_sum (s:=range d) (fun i _ => high (d+1+i) (by omega))
    simp only [sum_const,card_range,nsmul_eq_mul,mul_one] at lo up
    linarith
  have ml := H.mahlerMeasure_le_sqrt_sum_sq_norm_coeff
  have nonneg : 0≤∑ i ∈ H.support,‖H.coeff i‖^2 := sum_nonneg fun i hi => sq_nonneg _
  have sqle := (Real.le_sqrt (mahlerMeasure_nonneg H) nonneg).mp ml
  have mh : H.mahlerMeasure=N*q.mahlerMeasure := (mahlerMeasure_mul g q).trans (by rw [mg])
  rw [mh] at sqle
  have id : (d:ℝ)+(N-1)^2+d*N^2=N^2*(N-1/N) := by
    have hdN : (d:ℝ)=N-1 := by dsimp [N]; ring
    rw [hdN]
    field_simp
    ring
  rw [id] at sumH
  have ineq := sqle.trans sumH
  rw [mul_pow] at ineq
  exact (le_of_mul_le_mul_left ineq (sq_pos_of_pos np))

/-- A quantitative form of the second conjecture of A393039. -/
theorem ternary_upper {d : ℕ} (hd : 1≤d) :
    M d ≤ Real.sqrt ((d:ℝ)+1-1/((d:ℝ)+1)) ∧ M d < Real.sqrt ((d:ℝ)+1) := by
  classical
  have np : 0<(d:ℝ)+1 := by positivity
  have pos : 0≤(d:ℝ)+1-1/((d:ℝ)+1) := by
    have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
    have hdiv : 1/((d:ℝ)+1)≤1 := (div_le_iff₀ np).mpr (by linarith)
    linarith
  have bound : M d ≤ Real.sqrt ((d:ℝ)+1-1/((d:ℝ)+1)) := by
    unfold OMA.S_oeis_a393039.M
    apply csSup_le
    · refine ⟨mahler (X^d),X^d,?_,pow_ne_zero _ X_ne_zero,?_,rfl⟩
      · simp
      · intro i
        simp only [coeff_X_pow]
        split_ifs <;> simp
    · rintro r ⟨P,hp,nz,ternary,rfl⟩
      let q := P.map (Int.castRingHom ℂ)
      have dq : q.natDegree=d := by rw [Polynomial.natDegree_map_eq_of_injective (Int.castRingHom ℂ).injective_int,hp]
      have hc (i : ℕ) : ‖q.coeff i‖≤1 := by
        dsimp [q]
        rw [coeff_map]
        rcases ternary i with h|h|h <;> rw [h] <;> norm_num
      have e₀ : P.coeff d≠0 := by rw [←hp,coeff_natDegree]; exact leadingCoeff_ne_zero.mpr nz
      have endpt : q.coeff d*q.coeff d=1 := by
        dsimp [q]; rw [coeff_map]
        rcases ternary d with h|h|h
        · rw [h]; norm_num
        · exact (e₀ h).elim
        · rw [h]; norm_num
      rw [mahler_eq]
      exact (Real.le_sqrt q.mahlerMeasure_nonneg pos).mpr (energy_gap hd dq hc endpt)
  exact ⟨bound,bound.trans_lt (Real.sqrt_lt_sqrt pos (by linarith [one_div_pos.mpr np]))⟩

open Real
/-- The map on the unit circle induced by substitution covers the circle exactly
`n` times. Substitution and periodicity cancel these two factors of `n`. -/
theorem mahlerMeasure_expand (p : ℂ[X]) {n : ℕ} (hn : 0 < n) :
    (expand ℂ n p).mahlerMeasure = p.mahlerMeasure := by
  by_cases hp : p = 0
  · simp [hp]
  rw [mahlerMeasure_def_of_ne_zero ((expand_ne_zero hn).mpr hp),
    mahlerMeasure_def_of_ne_zero hp]
  congr 2
  let f (x : ℝ) := Real.log ‖p.eval (circleMap 0 1 x)‖
  have periodic : Function.Periodic f (2 * π) :=
    fun x => by simp [f, periodic_circleMap 0 1 x]
  have I := periodic.intervalIntegral_add_zsmul_eq (n:ℤ) 0
    (periodic.intervalIntegrable₀ (by positivity) p.intervalIntegrable_mahlerMeasure)
  simp only [zero_add, zsmul_eq_mul, Int.cast_natCast] at I
  simp_rw [expand_eval, circleMap_zero_pow, one_pow]
  change (∫ x in (0:ℝ)..2*π, f ((n:ℝ)*x)) = ∫ x in (0:ℝ)..2*π, f x
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn.ne' : (n:ℝ) ≠ 0)
  rw [intervalIntegral.mul_integral_comp_mul_left, mul_zero]
  exact I
theorem value_set_finite (d : ℕ) :
    {x : ℝ | ∃ p : ℤ[X], p.natDegree=d ∧ p≠0 ∧
      (∀ i,p.coeff i= -1 ∨ p.coeff i=0 ∨ p.coeff i=1) ∧ mahler p=x}.Finite := by
  classical
  let T : Finset ℤ := {-1,0,1}
  let build (f : Fin (d+1) → T) : ℤ[X] := ∑ i, C (f i).val*X^(i.val)
  apply (Set.finite_range (fun f => mahler (build f))).subset
  rintro r ⟨p,hp,_,ter,rfl⟩
  let f : Fin (d+1) → T := fun i => ⟨p.coeff i,by simpa [T] using ter i⟩
  refine ⟨f,congrArg mahler ?_⟩
  change (∑ i : Fin (d+1),C (p.coeff i)*X^(i.val))=p
  rw [Fin.sum_univ_eq_sum_range (fun i => C (p.coeff i)*X^i)]
  exact (p.as_sum_range_C_mul_X_pow' (show p.natDegree<d+1 by omega)).symm

theorem value_set_nonempty (d : ℕ) :
    {x : ℝ | ∃ p : ℤ[X], p.natDegree=d ∧ p≠0 ∧
      (∀ i,p.coeff i= -1 ∨ p.coeff i=0 ∨ p.coeff i=1) ∧ mahler p=x}.Nonempty := by
  refine ⟨mahler (X^d),X^d,by simp,pow_ne_zero _ X_ne_zero,?_,rfl⟩
  intro i
  simp only [coeff_X_pow]
  split_ifs <;> simp

theorem attains (d : ℕ) : ∃ p : ℤ[X], p.natDegree=d ∧ p≠0 ∧
    (∀ i,p.coeff i= -1 ∨ p.coeff i=0 ∨ p.coeff i=1) ∧ mahler p=M d :=
  (value_set_nonempty d).csSup_mem (value_set_finite d)

theorem le_max {d : ℕ} {p : ℤ[X]} (hp : p.natDegree=d) (nz : p≠0)
    (ter : ∀ i,p.coeff i= -1 ∨ p.coeff i=0 ∨ p.coeff i=1) : mahler p≤M d :=
  le_csSup (value_set_finite d).bddAbove (show ∃ P : ℤ[X], P.natDegree=d ∧ P≠0 ∧
    (∀ i,P.coeff i= -1 ∨ P.coeff i=0 ∨ P.coeff i=1) ∧ mahler P=mahler p from
    ⟨p,hp,nz,ter,rfl⟩)
theorem neg_comp_measure (p : ℂ[X]) : (p.comp (-X)).mahlerMeasure=p.mahlerMeasure := by
  rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots,mahlerMeasure_eq_leadingCoeff_mul_prod_roots p,
    roots_comp_neg_X,leadingCoeff_comp (by simp : (-X : ℂ[X]).natDegree ≠ 0),norm_mul,norm_pow]
  simp [Multiset.map_map]

theorem graeffe_step {p q : ℂ[X]} (h : expand ℂ 2 q=p*p.comp (-X)) :
    q.mahlerMeasure=p.mahlerMeasure^2 := by
  rw [←mahlerMeasure_expand q (by decide : 0<2),h,mahlerMeasure_mul,neg_comp_measure,pow_two]
theorem graeffe_int {p q : ℤ[X]} (h : expand ℤ 2 q=p*p.comp (-X)) :
    mahler q=(mahler p)^2 := by
  rw [mahler_eq,mahler_eq p]
  apply graeffe_step
  simpa [Polynomial.map_expand,Polynomial.map_comp] using congrArg (Polynomial.map (Int.castRingHom ℂ)) h


theorem graeffe_power (F : ℕ → ℤ[X]) (k : ℕ)
    (steps : ∀ j < k, expand ℤ 2 (F (j+1)) = F j * (F j).comp (-X)) :
    mahler (F k) = mahler (F 0) ^ (2^k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [graeffe_int (steps k (by omega)), ih (fun j hj => steps j (by omega)),
      pow_succ (a := 2), pow_mul]

theorem energy_upper (p : ℤ[X]) :
    (mahler p)^2 ≤ ((∑ i ∈ p.support, (p.coeff i)^2 : ℤ) : ℝ) := by
  let q := p.map (Int.castRingHom ℂ)
  have bound := q.mahlerMeasure_le_sqrt_sum_sq_norm_coeff
  have pos := q.mahlerMeasure_nonneg
  have sq := Real.sq_sqrt (show 0 ≤ ∑ i ∈ q.support, ‖q.coeff i‖^2 by positivity)
  have h : q.mahlerMeasure^2 ≤ ∑ i ∈ q.support, ‖q.coeff i‖^2 := by
    nlinarith [sq_le_sq' (show -Real.sqrt (∑ i ∈ q.support, ‖q.coeff i‖^2) ≤ q.mahlerMeasure by
      exact le_trans (neg_nonpos.mpr (Real.sqrt_nonneg _)) pos) bound]
  simpa [q, mahler_eq, support_map_of_injective _ (Int.castRingHom ℂ).injective_int,
    Complex.norm_intCast, sq_abs] using h

theorem certificate_upper (a b k : ℕ) (hb : 0 < b) (F : ℕ → ℤ[X])
    (steps : ∀ j < k, expand ℤ 2 (F (j+1)) = F j * (F j).comp (-X))
    (small : (∑ i ∈ (F k).support, ((F k).coeff i)^2) * (b : ℤ)^(2^k*2) ≤
      (a : ℤ)^(2^k*2)) : mahler (F 0) ≤ (a : ℝ)/b := by
  have eb := energy_upper (F k)
  rw [graeffe_power F k steps, ← pow_mul] at eb
  have realSmall : ((∑ i ∈ (F k).support, ((F k).coeff i)^2 : ℤ) : ℝ) *
      (b : ℝ)^(2^k*2) ≤ (a : ℝ)^(2^k*2) := by exact_mod_cast small
  have key := (mul_le_mul_of_nonneg_right eb (show 0 ≤ (b : ℝ)^(2^k*2) by positivity)).trans realSmall
  rw [← mul_pow] at key
  apply (le_div_iff₀ (by exact_mod_cast hb : (0 : ℝ) < b)).2
  by_contra! h
  exact (not_lt_of_ge key) (pow_lt_pow_left₀ h (Nat.cast_nonneg _) (by positivity))

theorem certificate_lower (a b k i : ℕ) (hb : 0 < b) (F : ℕ → ℤ[X])
    (steps : ∀ j < k, expand ℤ 2 (F (j+1)) = F j * (F j).comp (-X))
    (large : (((F k).natDegree.choose i : ℕ) : ℤ) * (a : ℤ)^(2^k) <
      |(F k).coeff i| * (b : ℤ)^(2^k)) : (a : ℝ)/b < mahler (F 0) := by
  let q := (F k).map (Int.castRingHom ℂ)
  have cb := norm_coeff_le_choose_mul_mahlerMeasure i q
  have bound : |((F k).coeff i : ℝ)| ≤ ((F k).natDegree.choose i : ℝ) * mahler (F k) := by
    simpa [q, mahler_eq, Polynomial.natDegree_map_eq_of_injective (Int.castRingHom ℂ).injective_int,
      Complex.norm_intCast] using cb
  rw [graeffe_power F k steps] at bound
  have realLarge : ((F k).natDegree.choose i : ℝ) * (a : ℝ)^(2^k) <
      |((F k).coeff i : ℝ)| * (b : ℝ)^(2^k) := by exact_mod_cast large
  have key := realLarge.trans_le (mul_le_mul_of_nonneg_right bound (show 0 ≤ (b : ℝ)^(2^k) by positivity))
  rw [mul_assoc, ← mul_pow] at key
  apply (div_lt_iff₀ (by exact_mod_cast hb : (0 : ℝ) < b)).2
  by_contra! h
  have pos : 0 ≤ mahler (F 0) := by rw [mahler_eq]; exact mahlerMeasure_nonneg _
  exact (not_le_of_gt key) (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg pos (Nat.cast_nonneg _)) h _) (Nat.cast_nonneg _))

-- Finite certificate verification. Each competitor may stop at its own depth.
def H1 : Prop := ∀ d : ℕ, 1 ≤ d → d ≤ 23 → ∃ a b : ℕ, 0 < b ∧
    (∀ p : ℤ[X], p.natDegree = d → (∀ i, p.coeff i = -1 ∨ p.coeff i = 0 ∨ p.coeff i = 1) →
      ∃ (F : ℕ → ℤ[X]) (k : ℕ), F 0 = p ∧
        (∀ j < k, expand ℤ 2 (F (j+1)) = F j * (F j).comp (-X)) ∧
        (∑ i ∈ (F k).support, ((F k).coeff i)^2) * (b : ℤ)^(2^k*2) ≤ (a : ℤ)^(2^k*2)) ∧
    ∃ (G : ℕ → ℤ[X]) (l i : ℕ), (G 0).natDegree = d+1 ∧
      (∀ j, (G 0).coeff j = -1 ∨ (G 0).coeff j = 0 ∨ (G 0).coeff j = 1) ∧
      (∀ j < l, expand ℤ 2 (G (j+1)) = G j * (G j).comp (-X)) ∧
      (((G l).natDegree.choose i : ℕ) : ℤ) * (a : ℤ)^(2^l) < |(G l).coeff i| * (b : ℤ)^(2^l)

-- Construct integer separators for the remaining, unbounded range.
def H2 : Prop := ∀ d : ℕ, 24 ≤ d → ∃ a b : ℕ, 0 < b ∧
    (∀ p : ℤ[X], p.natDegree = d → (∀ i, p.coeff i = -1 ∨ p.coeff i = 0 ∨ p.coeff i = 1) →
      ∃ (F : ℕ → ℤ[X]) (k : ℕ), F 0 = p ∧
        (∀ j < k, expand ℤ 2 (F (j+1)) = F j * (F j).comp (-X)) ∧
        (∑ i ∈ (F k).support, ((F k).coeff i)^2) * (b : ℤ)^(2^k*2) ≤ (a : ℤ)^(2^k*2)) ∧
    ∃ (G : ℕ → ℤ[X]) (l i : ℕ), (G 0).natDegree = d+1 ∧
      (∀ j, (G 0).coeff j = -1 ∨ (G 0).coeff j = 0 ∨ (G 0).coeff j = 1) ∧
      (∀ j < l, expand ℤ 2 (G (j+1)) = G j * (G j).comp (-X)) ∧
      (((G l).natDegree.choose i : ℕ) : ℤ) * (a : ℤ)^(2^l) < |(G l).coeff i| * (b : ℤ)^(2^l)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a393039.main := by
  intro small tail d hd
  obtain ⟨p, dp, _, ter, att⟩ := attains d
  have cert := if h : d ≤ 23 then small d hd h else tail d (by omega)
  obtain ⟨a, b, hb, upper, G, l, i, dg, tg, steps, large⟩ := cert
  obtain ⟨F, k, init, sf, size⟩ := upper p dp ter
  have low := certificate_upper a b k hb F sf size
  rw [init, att] at low
  have high := certificate_lower a b l i hb G steps large
  have nz : G 0 ≠ 0 := by intro h; rw [h, natDegree_zero] at dg; omega
  exact ⟨(low.trans_lt high).trans_le (le_max dg nz tg), (ternary_upper hd).2⟩

end OMA.R_oeis_a393039_R2
