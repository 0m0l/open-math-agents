import OMAReductions.R_JacobianConjecture_jacobian_conjecture_two_variables_R1_H1_R3_H2_R1_H3_R1_H4_R1
-- Credit: @KOTATOYADA
noncomputable section
namespace Fiber382
open Polynomial
variable {K : Type} [Field K] [CharZero K]

def dx : Derivation K K[X][X] K[X][X] :=
  PolynomialModule.equivPolynomialSelf.compDer (@Polynomial.derivative' K _).mapCoeffs

omit [CharZero K] in
theorem dxcoeff (p : K[X][X]) (i : ℕ) : (dx p).coeff i = (p.coeff i).derivative := rfl

theorem commute (p : K[X][X]) : dx p.derivative = (dx p).derivative := by
  ext i : 1
  rw [dxcoeff,coeff_derivative,coeff_derivative,dxcoeff,derivative_mul]
  simp

omit [CharZero K] in
/-- The sharp degree bound makes the horizontal Euler component independent of Y. -/
theorem horizontal (p q : K[X][X]) (c : K) (r s : ℕ)
    (hr : 1 < r) (hs : 1 < s) (hp : 0 < p.natDegree) (hq : 0 < q.natDegree)
    (he : 0 < (q^r-C (C c)*p^s).natDegree)
    (hd : p.natDegree+(q^r-C (C c)*p^s).natDegree = 1+(r-1)*q.natDegree) :
    ∃ w : K[X], (r : K[X][X])*p*q.derivative - (s : K[X][X])*q*p.derivative = C w := by
  let h := q^r-C (C c)*p^s
  let W := (r : K[X][X])*p*q.derivative - (s : K[X][X])*q*p.derivative
  have eq : W*q^(r-1) = p*h.derivative - s*p.derivative*h := by
    dsimp only [W,h]
    rw [map_sub,derivative_mul,derivative_C,derivative_pow,derivative_pow]
    have qr : q^r = q*q^(r-1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have ps : p^s = p*p^(s-1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [qr,ps,map_natCast,map_natCast]
    ring
  refine ⟨W.coeff 0, eq_C_of_natDegree_eq_zero ?_⟩
  change W.natDegree = 0
  by_cases hw : W = 0
  · rw [hw,natDegree_zero]
  have bd := natDegree_sub_le (p*h.derivative) ((s : K[X][X])*p.derivative*h)
  rw [← eq,natDegree_mul hw (pow_ne_zero _ (ne_zero_of_natDegree_gt hq)),natDegree_pow] at bd
  have u := natDegree_mul_le (p := p) (q := h.derivative)
  have v := natDegree_mul_le (p := (s : K[X][X])*p.derivative) (q := h)
  have z := natDegree_mul_le (p := (s : K[X][X])) (q := p.derivative)
  rw [natDegree_natCast] at z
  have l := natDegree_derivative_lt hp.ne'
  have m := natDegree_derivative_lt (show 0 < h.natDegree from he).ne'
  change p.natDegree+h.natDegree = _ at hd
  omega

theorem vertical (p q : K[X][X]) (r s : ℕ) (d : K) (w : K[X])
    (hw : (r : K[X][X])*p*q.derivative - (s : K[X][X])*q*p.derivative = C w)
    (hj : dx p*q.derivative - p.derivative*dx q = C (C d)) :
    ∃ a b : K[X], w.derivative + a = C (((r : K)+s)*d) ∧
      (s : K[X][X])*q*dx p - (r : K[X][X])*p*dx q = C a * X + C b := by
  let V := (s : K[X][X])*q*dx p - (r : K[X][X])*p*dx q
  have dc : dx (C w) = C w.derivative := by
    ext i : 1
    rw [dxcoeff,coeff_C,coeff_C]
    split <;> simp
  have h := congrArg (fun z => dx z) hw
  rw [dc,map_sub,Derivation.leibniz,Derivation.leibniz,Derivation.leibniz,
    Derivation.leibniz,commute,commute] at h
  simp only [smul_eq_mul, Derivation.map_natCast,add_zero,mul_zero] at h
  let a := C (((r : K)+s)*d) - w.derivative
  have hv : (V - C a*X).derivative = 0 := by
    dsimp only [V,a]
    simp only [map_sub,derivative_mul,derivative_X,derivative_C,derivative_natCast,
      map_add,map_mul,map_natCast]
    linear_combination ((r : K[X][X])+s)*hj - h
  exact ⟨a,(V-C a*X).coeff 0,by dsimp [a];ring,
    sub_eq_iff_eq_add'.mp (eq_C_of_derivative_eq_zero hv)⟩

end Fiber382
end


noncomputable section
namespace Fiber382
open Polynomial
variable {K : Type} [Field K] [CharZero K]

theorem top (p : K[X][X]) (w a b : K[X]) (z : K)
    (h : C w * dx p + (C a * X + C b)*p.derivative = C (C z)*p) :
    w*p.leadingCoeff.derivative + a*((p.natDegree : K[X])*p.leadingCoeff) =
      C z*p.leadingCoeff := by
  have hb : (b * p.derivative.coeff p.natDegree) = 0 := by
    rw [coeff_derivative,coeff_eq_zero_of_natDegree_lt (by omega),zero_mul,mul_zero]
  rw [add_mul,mul_assoc] at h
  have hh := congrArg (fun f : K[X][X] => f.coeff p.natDegree) h
  have eu (i : ℕ) : (X*p.derivative).coeff i = (i : K[X])*p.coeff i := by
    cases i with
    | zero => simp
    | succ i => rw [coeff_X_mul,coeff_derivative]; push_cast; ring
  rw [coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,coeff_C_mul,coeff_C_mul,
      dxcoeff,eu,hb,add_zero,coeff_natDegree] at hh
  exact hh

omit [CharZero K] in
theorem low (f g : K[X]) (n : ℕ) (h : ∀ i < n, g.coeff i = 0) :
    (f*g).coeff n = f.coeff 0 * g.coeff n := by
  rw [coeff_mul,Finset.sum_eq_single_of_mem (0,n)
    (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add n))]
  · rintro ⟨i,j⟩ hij hn
    have hh := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    simp only [ne_eq, Prod.mk.injEq] at hn
    change i+j=n at hh
    change f.coeff i * g.coeff j = 0
    rw [h j (by omega),mul_zero]

theorem weights (P w a : K[X]) (z : K) (n : ℕ)
    (hn : 0 < P.natTrailingDegree) (hP : P ≠ 0)
    (eq : w*P.derivative + a*((n : K[X])*P) = C z*P) :
    w.coeff 0 = 0 ∧
    w.coeff 1 * P.natTrailingDegree + a.coeff 0 * (n : K) = z := by
  let N := P.natTrailingDegree
  have nz : P.coeff N ≠ 0 := trailingCoeff_nonzero_iff_nonzero.mpr hP
  have small (i : ℕ) (hi : i < N) : P.coeff i = 0 :=
    coeff_eq_zero_of_lt_natTrailingDegree hi
  rw [← mul_assoc a] at eq
  have e : w*P.derivative = (C z - a*(n : K[X]))*P := by
    rw [sub_mul];exact eq_sub_iff_add_eq.mpr eq
  have eq1 := congrArg (fun f : K[X] => f.coeff (N-1)) e
  change 0 < N at hn
  rw [low _ _ _ (fun i hi => by rw [coeff_derivative,small _ (by omega),zero_mul]),
    low _ _ _ (fun i hi => small i (by omega)),small _ (by omega),mul_zero,
    coeff_derivative,← Nat.cast_succ,Nat.sub_add_cancel hn] at eq1
  have hw := (mul_eq_zero.mp eq1).resolve_right (mul_ne_zero nz (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)))
  refine ⟨hw,?_⟩
  have ee : ∃ u : K[X], w = X*u := X_dvd_iff.mpr hw
  obtain ⟨u,hu⟩ := ee
  rw [hu,mul_comm X,mul_assoc] at e
  have eu (i : ℕ) : (X*P.derivative).coeff i = (i : K)*P.coeff i := by
    cases i with
    | zero => simp
    | succ i => rw [coeff_X_mul,coeff_derivative];push_cast;ring
  have eq2 := congrArg (fun f : K[X] => f.coeff N) e
  rw [low _ _ _ (fun i hi => by rw [eu,small _ hi,mul_zero]),eu,low _ _ _ small,
    coeff_sub,coeff_C_zero,← map_natCast (C : K →+* K[X]) n,coeff_mul_C] at eq2
  rw [hu,coeff_X_mul]
  apply mul_right_cancel₀ nz
  change (u.coeff 0 * (N : K) + a.coeff 0 * (n : K)) * P.coeff N = _
  linear_combination eq2

end Fiber382
end


noncomputable section
namespace Fiber382
open Polynomial
variable {K : Type} [Field K] [CharZero K]

theorem impossible (d u v : K) (r s t T z n : ℕ)
    (hd : d ≠ 0) (hu : u+v = ((r : K)+s)*d)
    (hv : u*T+v*t = d) (hz : v*n = (z : K)*d)
    (ht : t < T) (hle : z+2 ≤ r+s) (hn : 0 < n) : False := by
  have eq : ((r : K)+s)*T*n + z*t = (n : K)+z*T := by
    apply mul_right_cancel₀ hd
    linear_combination -(T : K)*n*hu + (n : K)*hv + ((T : K)-t)*hz
  have bad : (r+s)*T*n + z*t = n+z*T := by exact_mod_cast eq
  have lt : z*T+1 < (r+s)*T := by
    nlinarith only [Nat.mul_le_mul_right T hle,show 0 < T by omega]
  have haux := Nat.mul_le_mul_left (z*T) hn
  nlinarith only [Nat.mul_lt_mul_of_pos_right lt hn,haux,bad,Nat.zero_le (z*t)]

theorem special (p : K[X][X]) (w a b : K[X]) (d : K) (r s t T z : ℕ)
    (hd : d ≠ 0) (hu : w.coeff 1+a.coeff 0 = ((r : K)+s)*d)
    (hv : w.coeff 1*T+a.coeff 0*t = d) (hw : w.coeff 0 = 0)
    (ht : t < T) (hle : z+2 ≤ r+s)
    (h : C w * dx p + (C a * X + C b)*p.derivative = C (C ((z : K)*d))*p) :
    p.derivative.map (constantCoeff : K[X] →+* K) = 0 := by
  let f : K[X] →+* K := constantCoeff
  have he := congrArg (fun g : K[X][X] => g.map f) h
  have wf : f w = 0 := hw
  simp only [Polynomial.map_add,Polynomial.map_mul,map_C,map_X,wf,C_0,zero_mul,zero_add,
    ← derivative_map,show f (C ((z : K)*d)) = (z : K)*d from coeff_C_zero] at he
  let P := p.map f
  rw [← derivative_map]
  apply derivative_eq_zero.mpr
  change P.natDegree = 0
  by_contra hn
  have hne := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (Nat.pos_of_ne_zero hn))
  change (C (f a)*X+C (f b))*P.derivative = C ((z : K)*d)*P at he
  rw [add_mul,mul_assoc] at he
  have e := congrArg (fun g : K[X] => g.coeff P.natDegree) he
  have eu (i : ℕ) : (X*P.derivative).coeff i = (i : K)*P.coeff i := by
    cases i with
    | zero => simp
    | succ i => rw [coeff_X_mul,coeff_derivative];push_cast;ring
  rw [coeff_add,coeff_C_mul,coeff_C_mul,coeff_C_mul,eu,coeff_derivative,
    coeff_eq_zero_of_natDegree_lt (show P.natDegree < P.natDegree+1 by omega),
    zero_mul,mul_zero,add_zero,coeff_natDegree,← mul_assoc] at e
  exact impossible d _ _ r s t T z P.natDegree hd hu hv (mul_right_cancel₀ hne e) ht hle
    (Nat.pos_of_ne_zero hn)

end Fiber382
end

open Polynomial Fiber382
theorem OMA.solution : OMA.R_JacobianConjecture_jacobian_conjecture_two_variables_R1_H1_R3_H2_R1_H3_R1_H4_R1.H1 := by
  intro K _ _ _ δ W p q d r s t T A B m D u v i j k l γ x
    hr hs hcop hp hq hpT hqT hpbox hqbox hAB hm hB hcopAB hAD huv hji hiu hi
    hut hvT htT hgcd hdt hdT hk hku hlv hD hγ hw hgap hu4 hsum hx hedge hroot
    c hc htop h e B' he he' hdeg horder hbr hd hj
  change dx p*q.derivative - p.derivative*dx q = C (C d) at hj
  have ht : 0 < t := by omega
  have hr0 : 0 < r := by omega
  have pn : 0 < p.natDegree := hp.symm ▸ Nat.mul_pos hr0 ht
  have qn : 0 < q.natDegree := hq.symm ▸ Nat.mul_pos (by omega) ht
  obtain ⟨w,wdef⟩ := horizontal p q c r s hr hs pn qn he hdeg
  obtain ⟨a,b,div,vdef⟩ := vertical p q r s d w wdef hj
  have ep : C w * dx p + (C a * X + C b)*p.derivative = C (C ((r : K)*d))*p := by
    rw [← wdef,← vdef,map_mul,map_natCast,map_mul,map_natCast]
    linear_combination (r : K[X][X])*p*hj
  have eq : C w * dx q + (C a * X + C b)*q.derivative = C (C ((s : K)*d))*q := by
    rw [← wdef,← vdef,map_mul,map_natCast,map_mul,map_natCast]
    linear_combination (s : K[X][X])*q*hj
  have hn : 0 < p.leadingCoeff.natTrailingDegree := by
    rw [hpT];exact Nat.mul_pos hr0 (by omega)
  obtain ⟨w0,weight⟩ := weights _ _ _ _ _ hn
    (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt pn)) (top p w a b _ ep)
  rw [hpT,hp,Nat.cast_mul,Nat.cast_mul] at weight
  have hv : w.coeff 1*T+a.coeff 0*t = d := by
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hr0.ne' : (r : K) ≠ 0)
    linear_combination weight
  have du := congrArg (fun g : K[X] => g.coeff 0) div
  rw [coeff_add,coeff_derivative,coeff_C_zero] at du
  simp only [Nat.cast_zero,zero_add,mul_one] at du
  have sp := special p w a b d r s t T r hd du hv w0 htT (by omega) ep
  have sq := special q w a b d r s t T s hd du hv w0 htT (by omega) eq
  have last := congrArg (fun g : K[X][X] => g.map (constantCoeff : K[X] →+* K)) hj
  simp only [Polynomial.map_sub,Polynomial.map_mul,sp,sq,zero_mul,mul_zero,sub_zero,map_C,
    show constantCoeff (C d) = d from coeff_C_zero] at last
  exact C_ne_zero.mpr hd last.symm

