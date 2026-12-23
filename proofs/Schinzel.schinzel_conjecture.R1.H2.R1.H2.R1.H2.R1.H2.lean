import OMAReductions.R_Schinzel_schinzel_conjecture_R1_H2_R1_H2_R1_H2_R1

/-
# Perfect powers of a nonconstant irreducible polynomial

Credit: @William7743 with OpenAI Codex.
The step and the finite root counting argument come from @zxcipo753
in https://github.com/lefttosolve2/open-math-agents/pull/289029.
For background on the determinant method, see
https://msp.org/ent/2025/4-2/ent-v4-n2-p03-s.pdf.

Write X = B^(2D+3). For every fixed r ≥ 2, the positive real rth
root of f on the tail has Dth derivative bounded by a constant times
x^(-D/2). In a block of width B² interpolate D integral points,
clearing denominators in the Newton construction. Repeated Rolle
bounds the resulting integral residual at every further point by
less than one in absolute value. Irreducibility prevents the
interpolant from being an identity, leaving at most D*r points
per block. This gives D*r*B^(2D+1), enough for the dyadic target.
-/

noncomputable section
open Polynomial Filter Finset
open scoped Topology ContDiff
namespace PowerValues

def vanish (s : Finset ℕ) : ℤ[X] := ∏ i ∈ s, (X-C (i:ℤ))

theorem vanish_monic (s : Finset ℕ) : (vanish s).Monic := monic_prod_X_sub_C _ _

theorem vanish_degree (s : Finset ℕ) : (vanish s).natDegree = s.card := by
  unfold vanish
  rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
  simp only [natDegree_X_sub_C,Finset.sum_const,smul_eq_mul,mul_one]

theorem vanish_root {s : Finset ℕ} {i : ℕ} (hi : i ∈ s) :
    (vanish s).eval (i:ℤ) = 0 := by
  rw [vanish,eval_prod]
  exact prod_eq_zero hi (by simp)

theorem vanish_ne {s : Finset ℕ} {i : ℕ} (hi : i ∉ s) :
    (vanish s).eval (i:ℤ) ≠ 0 := by
  rw [vanish,eval_prod,prod_ne_zero_iff]
  intro j hj
  simp only [eval_sub,eval_X,eval_C,sub_ne_zero,Ne,Int.ofNat_inj]
  exact fun e => hi (e ▸ hj)

theorem vanish_bound (s : Finset ℕ) (i : ℕ) {H : ℝ}
    (h : ∀ j ∈ s, |(i:ℝ) - j| ≤ H) :
    |(((vanish s).eval (i:ℤ) : ℤ) : ℝ)| ≤ H^s.card := by
  rw [vanish,eval_prod,Int.cast_prod,Finset.abs_prod]
  calc
    _ ≤ ∏ _j ∈ s, H := by
      apply Finset.prod_le_prod (fun j _ => abs_nonneg _)
      intro j hj
      simpa using h j hj
    _ = H^s.card := by simp

/-- Newton interpolation over the integers. The square of the common
denominator uses exactly two factors for every unordered pair. -/
theorem interpolate (b : ℕ → ℕ) (s : Finset ℕ) {H : ℝ}
    (width : ∀ i ∈ s, ∀ j ∈ s, |(i:ℝ)-j| ≤ H) :
    ∃ (R : ℤ) (Q : ℤ[X]), R ≠ 0 ∧ Q.natDegree ≤ s.card-1 ∧
      (R:ℝ)^2 ≤ H^(s.card*(s.card-1)) ∧
      (∀ i ∈ s, Q.eval (i:ℤ) = R*(b i:ℤ)) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,0,by simp⟩
  | @insert a s ha ih =>
    obtain ⟨R,Q,hR,hQ,bnd,vals⟩ := ih (fun i hi j hj =>
      width i (mem_insert_of_mem hi) j (mem_insert_of_mem hj))
    let A := (vanish s).eval (a:ℤ)
    let B := R*(b a:ℤ) - Q.eval (a:ℤ)
    refine ⟨A*R,C A*Q+C B*vanish s,mul_ne_zero (vanish_ne ha) hR,?_,?_,?_⟩
    · rw [card_insert_of_notMem ha,Nat.add_sub_cancel]
      refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact (natDegree_C_mul_le A Q).trans (hQ.trans (Nat.sub_le _ _))
      · exact (natDegree_C_mul_le B (vanish s)).trans_eq (vanish_degree s)
    · have ha' : |(A:ℝ)| ≤ H^s.card := vanish_bound s a
        (fun i hi => width a (mem_insert_self _ _) i (mem_insert_of_mem hi))
      have idn : (s.card+1)*s.card = s.card*2+s.card*(s.card-1) := by
        cases s.card <;> simp
        ring
      rw [card_insert_of_notMem ha,Nat.add_sub_cancel,idn,pow_add,pow_mul,Int.cast_mul,mul_pow]
      exact mul_le_mul (sq_le_sq.mpr (ha'.trans (le_abs_self _))) bnd
        (sq_nonneg _) (sq_nonneg _)
    · intro i hi
      simp only [eval_add,eval_mul,eval_C]
      rcases mem_insert.mp hi with rfl|mem
      · unfold A B
        ring
      · rw [vals i mem,vanish_root mem]
        ring

theorem nonidentity {f : ℤ[X]} (hf : Irreducible f) (hd : 1 ≤ f.natDegree)
    {r : ℕ} (hr : 2 ≤ r) {R : ℤ} (hR : R ≠ 0) (Q : ℤ[X]) :
    Q^r-C (R^r)*f ≠ 0 := by
  intro zero
  have eq := sub_eq_zero.mp zero
  have dvd : f ∣ Q := hf.prime.dvd_of_dvd_pow (eq.symm ▸ dvd_mul_left _ _ : f ∣ Q^r)
  obtain ⟨T,rfl⟩ := dvd
  have e : (f*T)^(r-1) * T = C (R^r) := by
    apply mul_right_cancel₀ hf.ne_zero
    rw [mul_assoc,mul_comm T f,← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ r)]
    exact eq
  have c : f ∣ C (R^r) := by
    rw [← e]
    exact dvd_mul_of_dvd_left ((dvd_mul_right _ _).trans (dvd_pow_self _ (by omega : r-1 ≠ 0))) _
  have neg := natDegree_le_of_dvd c (C_ne_zero.mpr (pow_ne_zero _ hR))
  rw [natDegree_C] at neg
  omega

/-- One zero of the derivative in every gap between successive zeros. -/
theorem rolle_step {a : ℝ} {F : ℝ → ℝ} {S : Finset ℝ}
    (f : ∀ x : ℝ, a ≤ x → ContinuousAt F x)
    (roots : ∀ x ∈ S, a ≤ x ∧ F x = 0) (nonempty : S.Nonempty) :
    ∃ T : Finset ℝ, T.card = S.card-1 ∧ ∀ x ∈ T, a ≤ x ∧ deriv F x = 0 := by
  classical
  let U := S.erase (S.max' nonempty)
  have step (u : ℝ) (hu : u ∈ U) : ∃ t, (u < t ∧ deriv F t = 0) ∧
      ∀ v ∈ S, u < v → t < v := by
    let V := S.filter fun v => u < v
    have vn : V.Nonempty :=
      ⟨S.max' nonempty, mem_filter.mpr ⟨max'_mem _ _,lt_max'_of_mem_erase_max' _ _ hu⟩⟩
    let v := V.min' vn
    have vv : v ∈ V := min'_mem _ _
    obtain ⟨vs,uv⟩ := mem_filter.mp vv
    have ru := roots u (mem_of_mem_erase hu)
    obtain ⟨t,ht,dt⟩ := exists_deriv_eq_zero (f:=F) uv
      (fun x hx => (f x (ru.1.trans hx.1)).continuousWithinAt)
      (ru.2.trans (roots v vs).2.symm)
    exact ⟨t,⟨ht.1,dt⟩,fun w hw h => lt_of_lt_of_le ht.2
      (min'_le V w (mem_filter.mpr ⟨hw,h⟩))⟩
  choose! g hg using step
  have inj : Set.InjOn g U := by
    intro x hx y hy eq
    rcases lt_trichotomy x y with l|e|l
    · have sub : g x < g y := ((hg x hx).2 y (mem_of_mem_erase hy) l).trans (hg y hy).1.1
      exact (sub.ne eq).elim
    · exact e
    · have sub : g y < g x := ((hg y hy).2 x (mem_of_mem_erase hx) l).trans (hg x hx).1.1
      exact (sub.ne eq.symm).elim
  refine ⟨U.image g,?_,?_⟩
  · rw [card_image_of_injOn inj]
    exact card_erase_of_mem (max'_mem _ _)
  intro x hx
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  exact ⟨(roots u (mem_of_mem_erase hu)).1.trans (hg u hu).1.1.le,(hg u hu).1.2⟩

theorem repeated_rolle (n : ℕ) {a : ℝ} (F : ℝ → ℝ) (S : Finset ℝ)
    (f : ∀ x : ℝ, a ≤ x → ContDiffAt ℝ (n:ℕ∞ω) F x)
    (roots : ∀ x ∈ S, a ≤ x ∧ F x = 0) (many : n < S.card) :
    ∃ x : ℝ, a ≤ x ∧ iteratedDeriv n F x = 0 := by
  induction n generalizing F S with
  | zero =>
    obtain ⟨x,hx⟩ := card_pos.mp many
    exact ⟨x, by simpa using roots x hx⟩
  | succ n ih =>
    obtain ⟨T,hT,rT⟩ := rolle_step (fun x hx => (f x hx).continuousAt)
      roots (card_pos.mp (by omega))
    rw [iteratedDeriv_succ']
    apply ih (deriv F) T _ rT (by omega)
    exact fun x hx => (f x hx).derivWithin (by simp)

theorem poly_smooth (P : ℝ[X]) (x : ℝ) (n : ℕ∞ω) :
    ContDiffAt ℝ n P.eval x := by
  exact (P.contDiff_aeval (𝕜:=ℝ) n).contDiffAt (x:=x)

theorem poly_deriv (P : ℝ[X]) (n : ℕ) :
    iteratedDeriv n P.eval = ((derivative^[n]) P).eval := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ,ih,Function.iterate_succ_apply']
    exact funext (fun _ => Polynomial.deriv _)

theorem poly_top (P : ℝ[X]) (n : ℕ) (mon : P.Monic) (deg : P.natDegree = n) (x : ℝ) :
    iteratedDeriv n P.eval x = n.factorial := by
  rw [poly_deriv,eq_C_of_natDegree_eq_zero (show (derivative^[n] P).natDegree = 0 from
    Nat.eq_zero_of_le_zero ((natDegree_iterate_derivative _ _).trans (by omega)))]
  simp only [eval_C,
    coeff_iterate_derivative,zero_add,Nat.descFactorial_self,← deg,coeff_natDegree,
    mon.leadingCoeff,nsmul_eq_mul,mul_one]

/-- Interpolation remainder, after clearing all denominators. -/
theorem remainder {a : ℝ} {n : ℕ} {F : ℝ → ℝ} {Q L : ℝ[X]} {c R w : ℝ}
    (S : Finset ℕ) (many : n < S.card)
    (hf : ∀ x : ℝ, a ≤ x → ContDiffAt ℝ (n:ℕ∞ω) F x)
    (low : Q.natDegree < n) (mon : L.Monic) (dg : L.natDegree = n)
    (roots : ∀ i ∈ S, a ≤ (i:ℝ) ∧ c * (R * F i - Q.eval (i:ℝ)) = w * L.eval (i:ℝ)) :
    ∃ x : ℝ, a ≤ x ∧ c * R * iteratedDeriv n F x = w * n.factorial := by
  let U := (fun x => R * F x) - Q.eval
  let V := (fun x => c * U x) - (fun x => w * L.eval x)
  have us (x : ℝ) (hx : a ≤ x) : ContDiffAt ℝ (n:ℕ∞ω) U x :=
    (contDiffAt_const.mul (hf x hx)).sub (poly_smooth _ _ _)
  have vs (x : ℝ) (hx : a ≤ x) : ContDiffAt ℝ (n:ℕ∞ω) V x :=
    (contDiffAt_const.mul (us x hx)).sub (contDiffAt_const.mul (poly_smooth _ _ _))
  let T := S.image (fun i : ℕ => (i:ℝ))
  have vt (x : ℝ) (hx : x ∈ T) : a ≤ x ∧ V x = 0 := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact ⟨(roots i hi).1,sub_eq_zero.mpr (roots i hi).2⟩
  have ct : T.card = S.card := card_image_of_injective _ Nat.cast_injective
  obtain ⟨x,hx,zero⟩ := repeated_rolle n V T vs vt (by omega)
  refine ⟨x,hx,?_⟩
  have hq : iteratedDeriv n Q.eval x = 0 := by
    rw [poly_deriv,iterate_derivative_eq_zero low]
    exact eval_zero
  have hul : iteratedDeriv n U x = R * iteratedDeriv n F x := by
    unfold U
    rw [iteratedDeriv_sub (contDiffAt_const.mul (hf x hx)) (poly_smooth Q x _),
      iteratedDeriv_const_mul R (hf x hx),hq,sub_zero]
  unfold V at zero
  rw [iteratedDeriv_sub (contDiffAt_const.mul (us x hx))
    (contDiffAt_const.mul (poly_smooth L x _)),iteratedDeriv_const_mul c (us x hx),
    iteratedDeriv_const_mul w (poly_smooth L x _),poly_top L n mon dg,hul,
    sub_eq_zero,← mul_assoc] at zero
  exact zero

theorem residual_zero {c R w : ℤ} {n : ℕ} {H d : ℝ}
    (hc : |(c:ℝ)| ≤ H^n) (hR : (R:ℝ)^2 ≤ H^(n*(n-1)))
    (small : H^(n*(n+1)) * d^2 < 1)
    (eq : (c:ℝ) * R * d = (w:ℝ) * n.factorial) : w = 0 := by
  by_contra ne
  have big : (1:ℝ) ≤ ((w:ℝ) * n.factorial)^2 := by
    have aux : (1:ℤ) ≤ (w * n.factorial)^2 := by
      have wn : (w * n.factorial : ℤ) ≠ 0 :=
        mul_ne_zero ne (by exact_mod_cast n.factorial_ne_zero)
      have h := sq_pos_of_ne_zero wn
      omega
    exact_mod_cast aux
  have cp : (c:ℝ)^2 ≤ H^(n*2) := by
    rw [pow_mul,← sq_abs (c:ℝ)]
    exact pow_le_pow_left₀ (abs_nonneg _) hc 2
  have e : n*2 + n*(n-1) = n*(n+1) := by
    by_cases zero : n = 0
    · simp [zero]
    rw [← Nat.mul_add]
    congr 1
    omega
  have sm : ((c:ℝ) * R * d)^2 < 1 := by
    rw [mul_pow,mul_pow]
    have u := mul_le_mul cp hR (sq_nonneg _) ((sq_nonneg _).trans cp)
    rw [← pow_add,e] at u
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right u (sq_nonneg _)) small
  exact sm.not_ge (eq.symm ▸ big)

def liftPoly (P : ℤ[X]) : ℝ[X] := P.map (Int.castRingHom ℝ)

theorem lift_degree (P : ℤ[X]) : (liftPoly P).natDegree = P.natDegree :=
  natDegree_map_eq_of_injective Int.cast_injective P

theorem lift_eval (P : ℤ[X]) (n : ℕ) :
    (liftPoly P).eval (n:ℝ) = ((P.eval (n:ℤ) : ℤ) : ℝ) := by
  simpa only [liftPoly,Int.coe_castRingHom,Int.cast_natCast] using
    (eval_map_apply (p:=P) (Int.castRingHom ℝ) (n:ℤ))

/-- Every integral point in the short interval must lie on the interpolant. -/
theorem on_curve {F : ℝ → ℝ} (b : ℕ → ℕ) {a H : ℝ} {D : ℕ} (d : 1 ≤ D)
    (smooth : ∀ x : ℝ, a ≤ x → ContDiffAt ℝ (D:ℕ∞ω) F x)
    (small : ∀ x : ℝ, a ≤ x → H^(D*(D+1)) * (iteratedDeriv D F x)^2 < 1)
    (t : Finset ℕ) (many : D ≤ t.card)
    (width : ∀ i ∈ t, ∀ j ∈ t, |(i:ℝ)-j| ≤ H)
    (roots : ∀ i ∈ t, a ≤ (i:ℝ) ∧ F i = b i) :
    ∃ (R : ℤ) (Q : ℤ[X]), R ≠ 0 ∧ Q.natDegree < D ∧
      ∀ i ∈ t, Q.eval (i:ℤ) = R * b i := by
  obtain ⟨s,sub,cs⟩ := exists_subset_card_eq many
  obtain ⟨R,Q,nz,deg,bd,fit⟩ := interpolate b s
    (fun i u j v => width i (sub u) j (sub v))
  rw [cs] at deg bd
  refine ⟨R,Q,nz,by omega,?_⟩
  intro i hi
  by_cases mem : i ∈ s
  · exact fit i mem
  let L := vanish s
  let c := L.eval (i:ℤ)
  let w := R * (b i:ℤ) - Q.eval (i:ℤ)
  have cb : |(c:ℝ)| ≤ H^D := by
    simpa only [cs] using vanish_bound s i (fun j h => width i hi j (sub h))
  have more : D < (insert i s).card := by rw [card_insert_of_notMem mem,cs];omega
  have interp (j : ℕ) (hj : j ∈ insert i s) :
      a ≤ (j:ℝ) ∧ (c:ℝ) * ((R:ℝ) * F j - (liftPoly Q).eval (j:ℝ)) =
        (w:ℝ) * (liftPoly L).eval (j:ℝ) := by
    have sub' : insert i s ⊆ t := insert_subset hi sub
    have point := roots j (sub' hj)
    refine ⟨point.1,?_⟩
    rw [point.2,lift_eval,lift_eval]
    rcases mem_insert.mp hj with rfl|h
    · unfold w c
      push_cast
      ring
    · rw [fit j h,show L.eval (j:ℤ) = 0 from vanish_root h]
      push_cast
      ring
  obtain ⟨x,hx,eq⟩ := remainder _ more smooth
    (show (liftPoly Q).natDegree < D by rw [lift_degree];omega)
    ((vanish_monic s).map (Int.castRingHom ℝ))
    (show (liftPoly L).natDegree = D by rw [lift_degree,vanish_degree,cs]) interp
  exact (sub_eq_zero.mp (residual_zero cb bd (small x hx) eq)).symm

def branch (P : ℝ[X]) (r : ℕ) (x : ℝ) : ℝ := P.eval x ^ ((r:ℝ)⁻¹)

theorem derivative_model (P : ℝ[X]) (α : ℝ) (hd : 1 ≤ P.natDegree) (n : ℕ) :
    ∃ Q : ℝ[X], Q.natDegree ≤ n * (P.natDegree-1) ∧
      ∀ x : ℝ, 0 < P.eval x →
        iteratedDeriv n (fun t => P.eval t ^ α) x =
          P.eval x ^ (α - (n:ℝ)) * Q.eval x := by
  induction n with
  | zero => exact ⟨1, by simp⟩
  | succ n ih =>
    obtain ⟨Q,hQ,eq⟩ := ih
    let c := α - (n:ℝ)
    refine ⟨C c * derivative P * Q + P * derivative Q,?_,?_⟩
    · rw [Nat.succ_mul]
      refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · apply (natDegree_mul_le).trans
        have dh := (natDegree_C_mul_le c (derivative P)).trans (natDegree_derivative_le P)
        omega
      by_cases h : Q.natDegree = 0
      · rw [derivative_of_natDegree_zero h,mul_zero,natDegree_zero]
        omega
      apply natDegree_mul_le.trans
      have := natDegree_derivative_le Q
      omega
    · intro x pos
      have local_eq : (iteratedDeriv n (fun t => P.eval t ^ α)) =ᶠ[𝓝 x]
          (fun t => P.eval t ^ c * Q.eval t) := by
        filter_upwards [P.continuous.continuousAt.eventually (lt_mem_nhds pos)] with t ht
        exact eq _ ht
      have h := ((P.hasDerivAt x).rpow_const (p:=c) (Or.inl pos.ne')).mul (Q.hasDerivAt x)
      rw [iteratedDeriv_succ,local_eq.deriv_eq]
      refine h.deriv.trans ?_
      rw [eval_add,eval_mul,eval_mul,eval_mul,eval_C]
      rw [Nat.cast_succ,show α - ((n:ℝ) + 1) = c - 1 by unfold c;ring,
        Real.rpow_sub_one pos.ne']
      field_simp

theorem eventually_big (P : ℝ[X]) (hd : 1 ≤ P.natDegree) (hl : 0 < P.leadingCoeff) :
    ∀ᶠ x : ℝ in atTop, 1 ≤ P.eval x :=
  (P.tendsto_atTop_of_leadingCoeff_nonneg
    (natDegree_pos_iff_degree_pos.mp hd) hl.le).eventually (eventually_ge_atTop 1)

theorem branch_square {a : ℝ} (ha : 1 ≤ a) {r : ℕ} (hr : 2 ≤ r) :
    (a ^ ((r:ℝ)⁻¹))^2 ≤ a := by
  have h : 2 ≤ (r:ℝ) := by exact_mod_cast hr
  rw [← Real.rpow_mul_natCast (by linarith : 0 ≤ a)]
  refine (Real.rpow_le_rpow_of_exponent_le ha ?_).trans_eq (Real.rpow_one a)
  rw [inv_mul_le_iff₀ (by linarith : (0:ℝ)<r)]
  norm_num
  exact hr

/-- The Dth derivative is O(x^(-D/2)). Squaring keeps the comparison
in the polynomial ring, including when the degree is a multiple of r. -/
theorem decay (P : ℝ[X]) (D r : ℕ) (hp : 1 ≤ P.natDegree)
    (hd : P.natDegree ≤ D) (hl : 0 < P.leadingCoeff) (hr : 2 ≤ r) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ x : ℝ in atTop,
      x^D * (iteratedDeriv D (branch P r) x)^2 ≤ K := by
  obtain ⟨Q,hQ,eq⟩ := derivative_model P ((r:ℝ)⁻¹) hp D
  have ne : P ≠ 0 := (leadingCoeff_ne_zero).mp hl.ne'
  have dg : ((X:ℝ[X])^D * Q^2 * P).degree ≤ ((P^D)^2).degree := by
    rw [degree_eq_natDegree (pow_ne_zero _ (pow_ne_zero _ ne))]
    apply degree_le_of_natDegree_le
    refine natDegree_mul_le.trans ((Nat.add_le_add_right natDegree_mul_le _).trans ?_)
    rw [natDegree_pow,natDegree_X,natDegree_pow,natDegree_pow,natDegree_pow,mul_one]
    have e : D*(P.natDegree-1)+D = D*P.natDegree := by
      rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel hp]
    omega
  obtain ⟨K,hK,bound⟩ := (isBigO_atTop_of_degree_le _ _ dg).exists_pos
  refine ⟨K,hK,?_⟩
  filter_upwards [bound.bound,eventually_big P hp hl,eventually_ge_atTop (1:ℝ)] with x b ph xh
  have pos : 0 < P.eval x := by linarith
  have xp : 0 ≤ x := by linarith
  have dn : 0 < (P.eval x ^ D)^2 := by positivity
  simp only [eval_mul,eval_X,eval_pow,Real.norm_eq_abs] at b
  rw [abs_of_nonneg (by positivity),abs_of_pos dn] at b
  change x^D * (iteratedDeriv D (fun t => P.eval t ^ ((r:ℝ)⁻¹)) x)^2 ≤ K
  rw [eq x pos,Real.rpow_sub pos,Real.rpow_natCast,mul_pow,div_pow]
  have sub := mul_le_mul_of_nonneg_left (branch_square ph hr)
    (show 0 ≤ x^D * Q.eval x ^2 by positivity)
  apply le_of_mul_le_mul_right _ dn
  calc
    _ = x^D * Q.eval x ^2 * (P.eval x ^ ((r:ℝ)⁻¹))^2 := by field_simp
    _ ≤ _ := sub.trans b

/-- For B large, the interval width B² leaves a factor B^D to absorb
the constant in the derivative estimate. -/
theorem scale_bound {x K B u : ℝ} {D : ℕ}
    (d : 1 ≤ D) (large : 1 ≤ B) (kb : K * 2^D < B)
    (hx : B^(2*D+3) / 2 ≤ x) (hu : x^D * u^2 ≤ K) :
    (B^2)^(D*(D+1)) * u^2 < 1 := by
  have bp : 0 < B := by linarith
  have xp : 0 < x := lt_of_lt_of_le (by positivity) hx
  have z : K * 2^D < B^D := kb.trans_le (le_self_pow₀ large (by omega))
  have comp : (B^2)^(D*(D+1)) * K < x^D := by
    refine lt_of_lt_of_le ?_ (pow_le_pow_left₀ (by positivity) hx D)
    rw [div_pow,lt_div_iff₀ (by positivity : (0:ℝ) < 2^D),mul_assoc]
    apply lt_of_lt_of_eq (mul_lt_mul_of_pos_left z (by positivity : 0 < (B^2)^(D*(D+1)))) _
    rw [← pow_mul,← pow_mul,← pow_add]
    ring_nf
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ x^D by positivity)
  rw [mul_one,mul_left_comm]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hu (by positivity)) comp

theorem short_estimate (P : ℝ[X]) (D r : ℕ) (hp : 1 ≤ P.natDegree)
    (hd : P.natDegree ≤ D) (hl : 0 < P.leadingCoeff) (hr : 2 ≤ r) :
    ∀ᶠ B : ℕ in atTop, ∀ x : ℝ, (B:ℝ)^(2*D+3)/2 ≤ x →
      1 ≤ P.eval x ∧ ((B:ℝ)^2)^(D*(D+1)) * (iteratedDeriv D (branch P r) x)^2 < 1 := by
  obtain ⟨K,_,bound⟩ := decay P D r hp hd hl hr
  obtain ⟨T,hT⟩ := eventually_atTop.mp ((eventually_big P hp hl).and bound)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (K * 2^D)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2 * T)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1:ℝ))] with B kb tb large
  intro x hx
  have h : T ≤ x := by
    have le : (B:ℝ) ≤ (B:ℝ)^(2*D+3) := le_self_pow₀ large (by omega)
    linarith
  exact ⟨(hT x h).1,scale_bound (hp.trans hd) large kb hx (hT x h).2⟩

/-- Count the intersections with the original curve by the roots of
a nonzero integer polynomial. -/
theorem short_count {f : ℤ[X]} {D r : ℕ} (hf : Irreducible f)
    (hp : 1 ≤ f.natDegree) (hd : f.natDegree ≤ D) (hr : 2 ≤ r)
    {a H : ℝ} (est : ∀ x : ℝ, a ≤ x → 1 ≤ (liftPoly f).eval x ∧
      H^(D*(D+1)) * (iteratedDeriv D (branch (liftPoly f) r) x)^2 < 1)
    (t : Finset ℕ) (width : ∀ i ∈ t, ∀ j ∈ t, |(i:ℝ)-j| ≤ H)
    (roots : ∀ i ∈ t, a ≤ (i:ℝ) ∧ ∃ b : ℕ, f.eval (i:ℤ) = (b:ℤ)^r) :
    t.card ≤ D*r := by
  by_cases many : D ≤ t.card
  · let F := branch (liftPoly f) r
    have smooth (x : ℝ) (hx : a ≤ x) : ContDiffAt ℝ (D:ℕ∞ω) F x :=
      (poly_smooth (liftPoly f) x _).rpow contDiffAt_const
        (lt_of_lt_of_le zero_lt_one (est x hx).1).ne'
    choose! b hb using fun i hi => (roots i hi).2
    have vals (i : ℕ) (hi : i ∈ t) : a ≤ (i:ℝ) ∧ F i = b i := by
      refine ⟨(roots i hi).1,?_⟩
      unfold F branch
      rw [lift_eval,hb i hi,Int.cast_pow,Int.cast_natCast]
      exact Real.pow_rpow_inv_natCast (by positivity) (by omega)
    obtain ⟨R,Q,nz,deg,fit⟩ := on_curve b (hp.trans hd) smooth
      (fun x hx => (est x hx).2) t many width vals
    let A := Q^r - C (R^r)*f
    have ne : A ≠ 0 := nonidentity hf hp hr nz Q
    calc
      _ ≤ A.roots.toFinset.card := by
        apply card_le_card_of_injOn (fun n : ℕ => (n : ℤ))
        · intro n hn
          rw [mem_coe,Multiset.mem_toFinset,mem_roots ne,IsRoot]
          unfold A
          rw [eval_sub,eval_pow,eval_mul,eval_C,fit n hn,hb n hn,mul_pow,sub_self]
        · exact Int.ofNat_injective.injOn
      _ ≤ A.roots.card := Multiset.toFinset_card_le _
      _ ≤ A.natDegree := card_roots' _
      _ ≤ D*r := by
        refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · rw [natDegree_pow,mul_comm]
          exact Nat.mul_le_mul_right r deg.le
        · exact (natDegree_C_mul_le _ _).trans
            (hd.trans (Nat.le_mul_of_pos_right _ (by omega)))
  exact (le_of_not_ge many).trans (Nat.le_mul_of_pos_right _ (by omega))

/-- A partition into consecutive integer blocks. -/
theorem cover {B M k : ℕ} (hb : 0 < B) (s : Finset ℕ)
    (bounds : ∀ i ∈ s, 0 < i ∧ i ≤ M*B)
    (local_bound : ∀ t ⊆ s, (∀ i ∈ t, ∀ j ∈ t, |(i:ℝ)-j| ≤ B) → t.card ≤ k) :
    s.card ≤ k*M := by
  let g (i : ℕ) := (i-1) / B
  have maps (i : ℕ) (hi : i ∈ s) : g i ∈ range M := by
    obtain ⟨p,q⟩ := bounds i hi
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hb).mpr (by omega))
  have span (j : ℕ) (i : ℕ) (hi : i ∈ s.filter (fun n => g n = j)) :
      (j:ℝ)*B < i ∧ (i:ℝ) ≤ j*B + (B:ℝ) := by
    obtain ⟨mem,ij⟩ := mem_filter.mp hi
    have p := (bounds i mem).1
    unfold g at ij
    have lo := Nat.div_mul_le_self (i-1) B
    have hol := (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self ((i-1)/B))
    rw [ij] at lo hol
    rw [Nat.succ_mul] at hol
    exact_mod_cast (show j*B < i ∧ i ≤ j*B+B by omega)
  suffices s.card ≤ k * (range M).card from by simpa using this
  apply card_le_mul_card_image_of_maps_to maps
  intro j _
  apply local_bound _ (filter_subset _ _)
  intro x hx y hy
  obtain ⟨xl,xu⟩ := span j x hx
  obtain ⟨yl,yu⟩ := span j y hy
  exact abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩

open scoped Classical

/-- For any exponent r ≥ 2, one has at most D*r times B^(2D+1)
solutions in the upper half of the block of length B^(2D+3). -/
theorem count (f : ℤ[X]) (D r : ℕ) (hf : Irreducible f) (hl : 0 < f.leadingCoeff)
    (hp : 1 ≤ f.natDegree) (hd : f.natDegree ≤ D) (hr : 2 ≤ r) :
    ∀ᶠ B : ℕ in atTop, ((Ioc (B^(2*D+3)/2) (B^(2*D+3))).filter fun (i : ℕ) =>
      ∃ b : ℕ, 2 ≤ b ∧ f.eval (i:ℤ) = (b:ℤ)^r).card ≤ D*r * B^(2*D+1) := by
  have pos : 0 < (liftPoly f).leadingCoeff := by
    rw [liftPoly,leadingCoeff_map_of_injective Int.cast_injective]
    exact Int.cast_pos.mpr hl
  have dp : 1 ≤ (liftPoly f).natDegree := by rwa [lift_degree]
  have dd : (liftPoly f).natDegree ≤ D := by rwa [lift_degree]
  filter_upwards [short_estimate (liftPoly f) D r dp dd pos hr,
    eventually_gt_atTop 0] with B est large
  apply cover (B:=B^2) (by positivity)
  · intro i hi
    obtain ⟨lo,hi'⟩ := mem_Ioc.mp (mem_filter.mp hi).1
    rw [← pow_add]
    exact ⟨lt_of_le_of_lt (Nat.zero_le _) lo,hi'⟩
  intro t sub width
  apply short_count hf hp hd hr est t
  · simpa only [Nat.cast_pow] using width
  intro i hi
  obtain ⟨mem,b,_,eq⟩ := mem_filter.mp (sub hi)
  refine ⟨?_,b,eq⟩
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  have lo := (mem_Ioc.mp mem).1
  exact_mod_cast (show B^(2*D+3) ≤ i * 2 by omega)

theorem dyadic (f : ℤ[X]) (D r : ℕ) (hf : Irreducible f) (hl : 0 < f.leadingCoeff)
    (hd : f.natDegree ≤ D) (hr : Nat.Prime r) (rd : r ≤ f.natDegree) :
    ∀ᶠ j : ℕ in atTop, ((Ioc (2 ^ ((2 * D + 3) * j) / 2)
        (2 ^ ((2 * D + 3) * j))).filter fun (n : ℕ) =>
      ∃ b : ℕ, 2 ≤ b ∧ f.eval (n : ℤ) = (b : ℤ) ^ r).card ≤ 2 ^ ((2 * D + 2) * j) := by
  have goes : Tendsto (fun j : ℕ => (2:ℕ)^j) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [goes.eventually (count f D r hf hl (hr.pos.trans_le rd) hd hr.two_le),
    goes.eventually (eventually_ge_atTop (D*r))] with j bound big
  rw [Nat.mul_comm (2*D+3),pow_mul,Nat.mul_comm (2*D+2) j,pow_mul]
  exact bound.trans (by
    rw [show 2*D+2 = (2*D+1)+1 from rfl,pow_succ,mul_comm (D*r)]
    exact Nat.mul_le_mul_left _ big)

end PowerValues

theorem OMA.solution : OMA.R_Schinzel_schinzel_conjecture_R1_H2_R1_H2_R1_H2_R1.H2 := by
  exact PowerValues.dyadic
