import OMAReductions.R_oeis_a227864_R1_H2_R1_H3_R1
import Mathlib

/-! The Pell equation for a square complementary norm when the smaller norm is three. -/

namespace A227864.MixedThree

open Pell Pell.Solution₁

def unit : Solution₁ 6 := .mk 5 2 (by decide)

/-- The coefficients at odd index 2j+1 of (√3+√2)^(2j+1). -/
def P (j : ℤ) : ℤ := (unit^j).x+2*(unit^j).y
def Q (j : ℤ) : ℤ := (unit^j).x+3*(unit^j).y

theorem next (j : ℤ) : P (j+1)=5*P j+4*Q j ∧ Q (j+1)=6*P j+5*Q j := by
  unfold P Q
  simp only [zpow_add_one,x_mul,y_mul,unit,x_mk,y_mk]
  constructor <;> ring

theorem reflect (j : ℤ) : P (-j-1)=P j ∧ Q (-j-1)= -Q j := by
  unfold P Q
  rw [show -j-1= -(j+1) by omega,zpow_neg,zpow_add_one,x_inv,y_inv,x_mul,y_mul]
  simp only [unit,x_mk,y_mk]
  constructor <;> ring

private theorem fundamental : IsFundamental unit := by
  refine ⟨by decide,by decide,?_⟩
  intro a ha
  change 5≤a.x
  by_contra! bad
  have eq:=a.prop
  interval_cases a.x <;> omega

theorem represents {x y : ℕ} (yp : 0<y) (eq : 3*y^2=2*x^2+1) :
    ∃ j : ℕ, P j=y ∧ Q j=x := by
  have eqZ : 3*(y:ℤ)^2=2*(x:ℤ)^2+1 := by exact_mod_cast eq
  have ypos : 0<(y:ℤ) := by exact_mod_cast yp
  have xge : (y:ℤ)≤x := by
    by_contra! less
    have sep:=mul_nonneg (show 0≤(y:ℤ)-x-1 by omega) (show 0≤(y:ℤ)+x+1 by positivity)
    nlinarith only [eqZ,sep,ypos]
  have xpos : 0<3*(y:ℤ)-2*x := by
    by_contra! neg
    have bound:=mul_nonneg (show 0≤2*(x:ℤ)-3*y by omega) (show 0≤2*(x:ℤ)+3*y by positivity)
    nlinarith only [eqZ,bound,sq_nonneg (y:ℤ)]
  let a : Solution₁ 6 := .mk (3*(y:ℤ)-2*x) ((x:ℤ)-y) (by linear_combination eqZ)
  obtain ⟨j,hj⟩:=fundamental.eq_pow_of_nonneg (a₁:=unit) (a:=a)
    (show 0<a.x from xpos) (show 0≤a.y by change 0≤(x:ℤ)-y; omega)
  refine ⟨j,?_⟩
  unfold P Q
  rw [zpow_natCast,←hj]
  change 3*(y:ℤ)-2*x+2*((x:ℤ)-y)=y ∧ 3*(y:ℤ)-2*x+3*((x:ℤ)-y)=x
  constructor <;> ring

theorem coordinate_norm (j : ℤ) : 3*(P j)^2-2*(Q j)^2=1 := by
  unfold P Q
  linear_combination (unit^j).prop

end A227864.MixedThree

/-! Fast per-prime square-residue sieve (Section 2.1 of Walsh, arXiv:2603.05809) using the 9 active primes. -/

namespace A227864.MixedThree

open Pell Pell.Solution₁
open scoped QuadraticAlgebra

private def powModAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, b, e, m =>
    if e = 0 then 1 % m
    else
      let h := powModAux fuel (b * b % m) (e / 2) m
      if e % 2 = 1 then b * h % m else h

private theorem powModAux_cast (m : ℕ) :
    ∀ fuel b e : ℕ, e < 2 ^ fuel → (powModAux fuel b e m : ZMod m) = (b : ZMod m) ^ e := by
  intro fuel
  induction fuel with
  | zero =>
    intro b e he
    have he0 : e = 0 := by omega
    subst he0; simp [powModAux, ZMod.natCast_mod]
  | succ fuel ih =>
    intro b e he
    simp only [powModAux]
    split_ifs with he0 hodd
    · subst he0; simp [ZMod.natCast_mod]
    · have hdiv : e / 2 < 2 ^ fuel := by rw [pow_succ'] at he; omega
      have hcast := ih (b * b % m) (e / 2) hdiv
      have hsq : ((b * b % m : ℕ) : ZMod m) = (b : ZMod m) ^ 2 := by
        rw [ZMod.natCast_mod]; push_cast; ring
      rw [ZMod.natCast_mod, Nat.cast_mul, hcast, hsq, ← pow_mul, ← pow_succ']
      congr 1; omega
    · have hdiv : e / 2 < 2 ^ fuel := by rw [pow_succ'] at he; omega
      have hcast := ih (b * b % m) (e / 2) hdiv
      have hsq : ((b * b % m : ℕ) : ZMod m) = (b : ZMod m) ^ 2 := by
        rw [ZMod.natCast_mod]; push_cast; ring
      rw [hcast, hsq, ← pow_mul]
      congr 1; omega

private theorem powModAux_lt {m : ℕ} (hm : 0 < m) :
    ∀ fuel b e : ℕ, powModAux fuel b e m < m := by
  intro fuel
  induction fuel with
  | zero => intro b e; exact Nat.mod_lt _ hm
  | succ fuel ih =>
    intro b e
    simp only [powModAux]
    split_ifs
    · exact Nat.mod_lt _ hm
    · exact Nat.mod_lt _ hm
    · exact ih _ _

private def badNat (v q : ℕ) : Bool :=
  let z := powModAux 10 (v % q) ((q - 1) / 2) q
  z != 0 && z != 1

private def pStep (q : ℕ) (v : ℕ × ℕ) : ℕ × ℕ :=
  ((5 * v.1 + 12 * v.2) % q, (2 * v.1 + 5 * v.2) % q)

private def pState (q : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1 % q, 0)
  | n + 1 => pStep q (pState q n)

private def redQ (q : ℕ) : Solution₁ 6 →* QuadraticAlgebra (ZMod q) 6 0 where
  toFun z := ⟨z.x, z.y⟩
  map_one' := by ext <;> simp
  map_mul' := by intro a b; ext <;> simp [x_mul, y_mul]; ring

private theorem pState_eq (q n : ℕ) :
    redQ q (unit ^ n) = ⟨(pState q n).1, (pState q n).2⟩ := by
  induction n with
  | zero =>
    ext <;> simp [redQ, pState, ZMod.natCast_mod]
  | succ n ih =>
    rw [pow_succ, map_mul, ih]
    ext <;> simp [redQ, pState, pStep, unit, ZMod.natCast_mod] <;> ring

private theorem pState_add_period {q L : ℕ} (hper : pState q L = (1 % q, 0)) :
    ∀ k, pState q (L + k) = pState q k
  | 0 => hper
  | k + 1 => by
    change pStep q (pState q (L + k)) = pStep q (pState q k)
    rw [pState_add_period hper k]

private theorem pState_mod {q L : ℕ} (hper : pState q L = (1 % q, 0)) (n : ℕ) :
    pState q n = pState q (n % L) := by
  have hmul : ∀ m r, pState q (L * m + r) = pState q r := by
    intro m
    induction m with
    | zero => intro r; simp
    | succ m ih =>
      intro r
      rw [show L * (m + 1) + r = L + (L * m + r) by ring, pState_add_period hper, ih]
  have := hmul (n / L) (n % L)
  rwa [Nat.div_add_mod] at this

private def checkWalk (q : ℕ) (badR : List ℕ) : ℕ → ℕ × ℕ → ℕ → Bool
  | 0, v, _ => v == (1 % q, 0)
  | k + 1, v, idx =>
      (!badR.contains idx || badNat (v.1 + 2 * v.2) q) &&
      checkWalk q badR k (pStep q v) (idx + 1)

private theorem checkWalk_spec {q : ℕ} {badR : List ℕ} :
    ∀ k idx, checkWalk q badR k (pState q idx) idx = true →
      pState q (idx + k) = (1 % q, 0) ∧
      ∀ r, idx ≤ r → r < idx + k → badR.contains r = true →
        badNat ((pState q r).1 + 2 * (pState q r).2) q = true := by
  intro k
  induction k with
  | zero =>
    intro idx h
    simp only [checkWalk, beq_iff_eq] at h
    exact ⟨by simpa using h, fun r h1 h2 _ => by omega⟩
  | succ k ih =>
    intro idx h
    simp only [checkWalk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    have ⟨hper, hall⟩ := ih (idx + 1) h.2
    refine ⟨by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hper, ?_⟩
    intro r hlo hhi hmem
    by_cases heq : r = idx
    · subst heq
      rcases h.1 with hno | hbad
      · rw [hmem] at hno; cases hno
      · exact hbad
    · exact hall r (by omega) (by omega) hmem

private def specs : List (ℕ × ℕ × List ℕ) := [
  (13, 7, [2, 4]),
  (29, 28, [3, 6, 7, 10, 17, 20, 21, 24]),
  (41, 42, [5, 8, 12, 14, 15, 26, 27, 29, 33, 36]),
  (43, 42, [13, 19, 22, 28]),
  (59, 30, [6, 10, 13, 16, 19, 23]),
  (71, 35, [6, 7, 15, 19, 27, 28]),
  (211, 70, [12, 57]),
  (241, 120, [5, 24, 28, 31, 35, 54, 65, 84, 88, 91, 95, 114]),
  (337, 168, [41, 42, 125, 126])
]

private theorem specs_valid :
    specs.all (fun s =>
      decide (s.1 % 2 = 1 ∧ s.1 < 1024 ∧ 0 < s.2.1 ∧ 840 % s.2.1 = 0) &&
      checkWalk s.1 s.2.2 s.2.1 (1 % s.1, 0) 0) = true := by decide +kernel

private theorem specs_primes : ∀ s ∈ specs, Nat.Prime s.1 := by
  intro s hs
  simp only [specs, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private def rowOk (i : ℕ) : Bool :=
  [1, 3, 837, 839].contains ((2 * i + 1) % 840) ||
  specs.any (fun s => s.2.2.contains (i % s.2.1))

private def checkCover : ℕ → Bool
  | 0 => true
  | k + 1 => rowOk k && checkCover k

private theorem checkCover_spec : ∀ n, checkCover n = true → ∀ i < n, rowOk i = true := by
  intro n
  induction n with
  | zero => intro _ i hi; omega
  | succ n ih =>
    intro h i hi
    simp only [checkCover, Bool.and_eq_true] at h
    by_cases heq : i = n
    · subst heq; exact h.1
    · exact ih h.2 i (by omega)

private theorem cover_840 : checkCover 840 = true := by decide +kernel

private theorem bad_contradiction {j q L : ℕ} {badR : List ℕ} {v : ℤ}
    (square : P j = v ^ 2) (hmem : (q, L, badR) ∈ specs)
    (hr : badR.contains ((j % 840) % L) = true) : False := by
  have qp : Nat.Prime q := specs_primes (q, L, badR) hmem
  have hv := List.all_eq_true.mp specs_valid (q, L, badR) hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨⟨hodd, hqlt, hL, hdiv⟩, hwalk⟩ := hv
  have ⟨hper, hall⟩ := checkWalk_spec L 0 hwalk
  simp only [Nat.zero_add] at hper hall
  have hmod : (j % 840) % L = j % L := Nat.mod_mod_of_dvd j (Nat.dvd_of_mod_eq_zero hdiv)
  rw [hmod] at hr
  have hbad := hall (j % L) (Nat.zero_le _) (Nat.mod_lt j hL) hr
  let _ : Fact q.Prime := ⟨qp⟩
  have hpZ : (P j : ZMod q) = (((pState q (j % L)).1 + 2 * (pState q (j % L)).2 : ℕ) : ZMod q) := by
    have hre := congrArg QuadraticAlgebra.re (pState_eq q j)
    have him := congrArg QuadraticAlgebra.im (pState_eq q j)
    rw [pState_mod hper j] at hre him
    simp only [P, zpow_natCast, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    simp only [redQ, MonoidHom.coe_mk, OneHom.coe_mk] at hre him
    rw [hre, him]; push_cast; ring
  rw [square, Int.cast_pow] at hpZ
  set val := (pState q (j % L)).1 + 2 * (pState q (j % L)).2
  set z := powModAux 10 (val % q) ((q - 1) / 2) q
  simp only [badNat, Bool.and_eq_true, bne_iff_ne] at hbad
  have hz_cast : (z : ZMod q) = (v : ZMod q) ^ (q - 1) := by
    have h1 : (z : ZMod q) = ((val % q : ℕ) : ZMod q) ^ ((q - 1) / 2) :=
      powModAux_cast q 10 _ _ (by omega)
    have h2 : ((val % q : ℕ) : ZMod q) = (v : ZMod q) ^ 2 := by
      rw [ZMod.natCast_mod, ← hpZ]
    rw [h1, h2, ← pow_mul]
    congr 1; omega
  have hz_lt : z < q := powModAux_lt qp.pos 10 _ _
  by_cases hzero : (v : ZMod q) = 0
  · rw [hzero, zero_pow (by have := qp.two_le; omega : q - 1 ≠ 0)] at hz_cast
    have : z % q = 0 := by
      have := congrArg ZMod.val hz_cast
      simpa [ZMod.val_natCast] using this
    rw [Nat.mod_eq_of_lt hz_lt] at this
    exact hbad.1 this
  · rw [ZMod.pow_card_sub_one_eq_one hzero] at hz_cast
    have : z % q = 1 := by
      have := congrArg ZMod.val hz_cast
      simpa [ZMod.val_natCast, ZMod.val_one] using this
    rw [Nat.mod_eq_of_lt hz_lt] at this
    exact hbad.2 this

theorem square_index {j : ℕ} {v : ℤ} (square : P j = v ^ 2) :
    (2 * j + 1) % 840 ∈ ([1, 3, 837, 839] : List ℕ) := by
  have row := checkCover_spec 840 cover_840 (j % 840) (Nat.mod_lt _ (by decide))
  simp only [rowOk, Bool.or_eq_true] at row
  rcases row with ok | hit
  · have eq : (2 * (j % 840) + 1) % 840 = (2 * j + 1) % 840 := by omega
    simpa [eq] using ok
  · obtain ⟨⟨q, L, badR⟩, hmem, hr⟩ := List.any_eq_true.mp hit
    exact (bad_contradiction square hmem hr).elim

end A227864.MixedThree


/-! A period dividing six times an odd index, modulo twice its real coefficient plus one. -/

namespace A227864.MixedThree

open Pell Pell.Solution₁
open scoped QuadraticAlgebra

private def reduce (D : ℕ) : Solution₁ 6 →* QuadraticAlgebra (ZMod D) 6 0 where
  toFun z:=⟨z.x,z.y⟩
  map_one':=by ext <;> simp
  map_mul':=by intro a b; ext <;> simp [x_mul,y_mul]; ring

theorem odd_power (k : ℕ) :
    (unit^(2*k+1)).x=6*(P k)^2-1 ∧ (unit^(2*k+1)).y=2*P k*Q k := by
  have norm:=(unit^k).prop
  unfold P Q
  rw [show 2*k+1=k+k+1 by omega,pow_succ,pow_add,zpow_natCast]
  simp only [x_mul,y_mul,unit,x_mk,y_mk] at norm ⊢
  constructor
  · linear_combination -norm
  · ring

theorem double_coords (r : ℕ) :
    P ((2*r:ℕ):ℤ)=2*(unit^r).x^2-1+4*(unit^r).x*(unit^r).y ∧
    Q ((2*r:ℕ):ℤ)=2*(unit^r).x^2-1+6*(unit^r).x*(unit^r).y := by
  have norm:=(unit^r).prop
  unfold P Q
  rw [zpow_natCast,show 2*r=r+r by omega,pow_add,x_mul,y_mul]
  constructor <;> linear_combination -norm

theorem index_transfer {k D j : ℕ} (dval : (D:ℤ)=2*P k+1)
    (h : j ≡ 2*(2*k+1) [MOD 6*(2*k+1)] ∨ j+1 ≡ 4*(2*k+1) [MOD 6*(2*k+1)]) :
    P j ≡ P k-2*Q k [ZMOD D] := by
  let b:=2*k+1
  let S:=reduce D
  let z:=S (unit^b)
  let R:=(P k:ZMod D)
  let I:=(Q k:ZMod D)
  have zero : 2*R+1=0 := by
    have dv:=congrArg (fun t:ℤ => (t:ZMod D)) dval
    simpa [R] using dv.symm
  have xr : z.re=6*R^2-1 := by
    change (((unit^(2*k+1)).x:ℤ):ZMod D)=_
    rw [(odd_power k).1]; push_cast; rfl
  have yi : z.im=2*R*I := by
    change (((unit^(2*k+1)).y:ℤ):ZMod D)=_
    rw [(odd_power k).2]; push_cast; rfl
  have trace : 2*z.re=1 := by rw [xr]; linear_combination (6*R-3)*zero
  have norm : z.re^2-6*z.im^2=1 := by
    have eq:=congrArg (fun t:ℤ => (t:ZMod D)) (unit^b).prop
    push_cast at eq
    exact eq
  have sq : z^2=z-1 := by
    apply QuadraticAlgebra.ext
    · simp [pow_two]; linear_combination z.re*trace-norm
    · simp [pow_two]; linear_combination z.im*trace
  have cube : z^3= -1 := by linear_combination (z+1)*sq
  have fourth : z^4= -z := by linear_combination z*cube
  have cycle : (S unit)^(6*b)=1 := by
    rw [Nat.mul_comm,pow_mul,←map_pow]
    change z^6=1
    rw [show 6=3*2 by decide,pow_mul,cube]; norm_num
  apply (ZMod.intCast_eq_intCast_iff ..).mp
  push_cast
  change ((P j:ℤ):ZMod D)=R-2*I
  rcases h with plus|minus
  · have atj : S (unit^j)=z^2 := by
      rw [map_pow]; apply (pow_eq_pow_of_modEq plus cycle).trans
      rw [Nat.mul_comm,pow_mul,←map_pow]
    have result:=congrArg (fun t => t.re+2*t.im) (atj.trans sq)
    change ((unit^j).x:ZMod D)+2*((unit^j).y:ZMod D)=_ at result
    simp only [QuadraticAlgebra.re_sub,QuadraticAlgebra.im_sub,QuadraticAlgebra.re_one,
      QuadraticAlgebra.im_one,sub_zero,xr,yi] at result
    unfold P; rw [zpow_natCast]; push_cast
    linear_combination result+(3*R-2+2*I)*zero
  · have atj : S (unit^(j+1))=z^4 := by
      rw [map_pow]; apply (pow_eq_pow_of_modEq minus cycle).trans
      rw [Nat.mul_comm,pow_mul,←map_pow]
    have result:=congrArg (fun t => t.re-2*t.im) (atj.trans fourth)
    change ((unit^(j+1)).x:ZMod D)-2*((unit^(j+1)).y:ZMod D)=_ at result
    simp only [QuadraticAlgebra.re_neg,QuadraticAlgebra.im_neg,xr,yi] at result
    rw [pow_succ,x_mul,y_mul] at result
    simp only [unit,x_mk,y_mk] at result
    unfold P unit; rw [zpow_natCast]; push_cast at result ⊢
    linear_combination result+(-3*R+1+2*I)*zero

end A227864.MixedThree

/-! The reciprocity calculation in Walsh's proof of Bumby's equation. -/

namespace A227864.MixedThree

/-- The form E=8AB−1 cannot be minus twice a square modulo D=4A²+E
when D is three modulo eight. -/
theorem jacobi_obstruction {A B D E : ℕ} {w : ℤ} (form : D=(2*A)^2+E)
    (back : E+1=(2*A)*(4*B)) (cls : D%8=3)
    (square : (E:ℤ) ≡ -2*w^2 [ZMOD D]) : False := by
  have e4 : E%4=3 := by rw [show (2*A)*(4*B)=8*(A*B) by ring] at back; omega
  have d4 : D%4=3 := by omega
  have d2 : D%2=1 := by omega
  have cop : (2*(A:ℤ)).gcd E=1 := by
    let G:=(2*(A:ℤ)).gcd E
    have left : (G:ℤ)∣2*(A:ℤ):=Int.gcd_dvd_left .. 
    have right : (G:ℤ)∣(E:ℤ):=Int.gcd_dvd_right ..
    have h:=dvd_sub (dvd_mul_of_dvd_left left (4*(B:ℤ))) right
    have lift : (E:ℤ)+1=(2*(A:ℤ))*(4*B) := by exact_mod_cast back
    have eq : (2*(A:ℤ))*(4*B)-E=1 := by omega
    rw [eq] at h
    exact Nat.dvd_one.mp (by exact_mod_cast h)
  have de : (D:ℤ) ≡ (2*(A:ℤ))^2 [ZMOD E] := by
    apply Int.modEq_iff_dvd.mpr
    exact ⟨-1,by rw [form]; push_cast; ring⟩
  have pos : jacobiSym D E=1 := (jacobiSym.mod_left' de).trans (jacobiSym.sq_one' cop)
  have neg : jacobiSym E D= -1 := by
    rw [jacobiSym.quadratic_reciprocity_three_mod_four e4 d4,pos]
  have unit : jacobiSym (-2) D=1 := by
    rw [jacobiSym.at_neg_two (Nat.odd_iff.mpr d2),ZMod.χ₈'_nat_eq_if_mod_eight]
    simp [cls,d2]
  have witness:=jacobiSym.mod_left' square
  rw [neg,jacobiSym.mul_left,unit,jacobiSym.pow_left,one_mul] at witness
  nlinarith only [witness,sq_nonneg (jacobiSym w D)]

end A227864.MixedThree

/-! Choose the positive modulus parameter used for either sign of the surviving index. -/

namespace A227864.MixedThree

private theorem choose_from {n b c a : ℕ} (form : n=b*(5*c)) (lb : 1<b)
    (res : b%4=1) (even : c%2=0) (three : c%3≠0) (target : a=2 ∨ a=4) :
    ∃ r : ℕ, 0<r ∧ n ≡ a*(4*r+1) [MOD 6*(4*r+1)] := by
  have build {B C : ℕ} (f : n=B*C) (bp : 1<B) (br : B%4=1)
      (cr : C%6=a) : ∃ r : ℕ, 0<r ∧ n ≡ a*(4*r+1) [MOD 6*(4*r+1)] := by
    refine ⟨B/4,by omega,?_⟩
    rw [show 4*(B/4)+1=B by omega,f,Nat.mul_comm B C]
    have rel : C ≡ a [MOD 6] := by change C%6=a%6; omega
    exact rel.mul_right' B
  by_cases h : c%6=a
  · exact build (B:=5*b) (C:=c) (by rw [form]; ring) (by omega) (by omega) h
  · have even' : c%6%2=0 := by rwa [Nat.mod_mod_of_dvd _ (by decide : 2∣6)]
    have three' : c%6%3≠0 := by rwa [Nat.mod_mod_of_dvd _ (by decide : 3∣6)]
    have cr : c%6=2 ∨ c%6=4 := by omega
    apply build form lb res
    rw [Nat.mul_mod]
    rcases cr with h₂|h₄ <;> rcases target with rfl|rfl <;> omega

theorem choose_index (t : ℕ) (pos : 0<t) {a : ℕ} (target : a=2 ∨ a=4) :
    ∃ r : ℕ, 0<r ∧ 420*t ≡ a*(4*r+1) [MOD 6*(4*r+1)] := by
  obtain ⟨v,m,off,eq⟩:=Nat.exists_eq_pow_mul_and_not_dvd pos.ne' 3 (by decide)
  let h:=3*3^v
  have odd : Odd h := (by decide : Odd 3).mul ((by decide : Odd 3).pow)
  have odd' := Nat.odd_iff.mp odd
  have large : 1<h := by
    have hp : 0<(3:ℕ)^v := by positivity
    dsimp [h]; omega
  by_cases one : h%4=1
  · apply choose_from (b:=h) (c:=28*m) _ large one (by omega) (by omega) target
    rw [eq]; dsimp [h]; ring
  · apply choose_from (b:=7*h) (c:=4*m) _ (by omega) (by omega) (by omega) (by omega) target
    rw [eq]; dsimp [h]; ring

end A227864.MixedThree

/-! Exclude the two infinite index classes congruent to either sign of one. -/

namespace A227864.MixedThree

open Pell Pell.Solution₁

theorem exclude_at_period {r j : ℕ} (rp : 0<r)
    (idx : j ≡ 2*(4*r+1) [MOD 6*(4*r+1)] ∨ j+1 ≡ 4*(4*r+1) [MOD 6*(4*r+1)]) :
    ∀ w : ℤ, P j≠w^2 := by
  intro w sq
  let A:=(unit^r).x.toNat
  let B:=(unit^r).y.toNat
  have xp:=x_pow_pos (a:=unit) (by decide) r
  have yp : 0<(unit^r).y := by
    obtain ⟨i,hi⟩:=Nat.exists_eq_succ_of_ne_zero rp.ne'
    rw [hi]; exact y_pow_succ_pos (a:=unit) (by decide) (by decide) _
  have ax : (A:ℤ)=(unit^r).x:=Int.toNat_of_nonneg xp.le
  have by' : (B:ℤ)=(unit^r).y:=Int.toNat_of_nonneg yp.le
  have ap : 0<A := by dsimp [A]; omega
  have bp : 0<B := by dsimp [B]; omega
  have norm:=(unit^r).prop
  rw [←ax,←by'] at norm
  have aodd : Odd A := by
    by_contra! even
    have am : A%2≠1 := fun h => even (Nat.odd_iff.mpr h)
    have e : A=2*(A/2) := by omega
    rw [e] at norm; push_cast at norm; ring_nf at norm; omega
  obtain ⟨v,formA⟩:=aodd
  let E:=8*A*B-1
  let D:=(2*A)^2+E
  have back : E+1=(2*A)*(4*B) := by
    have pos : 0<8*A*B := by positivity
    dsimp [E]; rw [Nat.sub_add_cancel (by omega : 1≤8*A*B)]; ring
  have backZ : (E:ℤ)+1=(2*(A:ℤ))*(4*B) := by exact_mod_cast back
  have defD : (D:ℤ)=(2*(A:ℤ))^2+E := by simp [D]
  have cls : D%8=3 := by
    have am : (2*A)^2=16*v^2+16*v+4 := by rw [formA]; ring
    have em : E+1=8*(A*B) := by rw [back]; ring
    dsimp [D]; rw [am]; omega
  obtain ⟨pk,qk⟩:=double_coords r
  rw [←ax,←by'] at pk qk
  have dval : (D:ℤ)=2*P ((2*r:ℕ):ℤ)+1 := by
    rw [pk]; linear_combination defD+backZ
  have id : 2*(2*r)+1=4*r+1 := by omega
  have tr:=index_transfer (k:=2*r) dval (by simpa only [id] using idx)
  have before : (E:ℤ) ≡ -2*(P ((2*r:ℕ):ℤ)-2*Q ((2*r:ℕ):ℤ)) [ZMOD D] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨1,?_⟩
    rw [pk,qk]
    linear_combination -defD-2*backZ
  rw [sq] at tr
  exact jacobi_obstruction (A:=A) (B:=B) rfl back cls (before.trans (tr.symm.mul_left (-2)))

theorem exclude_one_classes {j : ℕ} (jp : 0<j)
    (res : (2*j+1)%840=1 ∨ (2*j+1)%840=839) : ∀ w : ℤ, P j≠w^2 := by
  rcases res with plus|minus
  · have id : 420*(j/420)=j := by omega
    obtain ⟨r,rp,mod⟩:=choose_index (j/420) (by omega) (a:=2) (Or.inl rfl)
    rw [id] at mod
    exact exclude_at_period rp (Or.inl mod)
  · have id : 420*((j+1)/420)=j+1 := by omega
    obtain ⟨r,rp,mod⟩:=choose_index ((j+1)/420) (by omega) (a:=4) (Or.inr rfl)
    rw [id] at mod
    exact exclude_at_period rp (Or.inr mod)

end A227864.MixedThree

/-! The odd-index triple formula and its descent for square values. -/

namespace A227864.MixedThree

open Pell Pell.Solution₁

theorem P_pos (j : ℕ) : 0<P j := by
  have x:=x_pow_pos (a:=unit) (by decide) j
  have y : 0≤(unit^j).y := by
    cases j with
    | zero => simp
    | succ i => exact (y_pow_succ_pos (a:=unit) (by decide) (by decide) i).le
  unfold P; rw [zpow_natCast]; omega

theorem triple (j : ℕ) : P ((3*j+1:ℕ):ℤ)=3*P j*(4*(P j)^2-1) := by
  calc
    P ((3*j+1:ℕ):ℤ)=(unit^(2*j+1)).x*P j+2*(unit^(2*j+1)).y*Q j := by
      unfold P Q; rw [zpow_natCast,zpow_natCast,show 3*j+1=(2*j+1)+j by omega,
        pow_add,x_mul,y_mul]; ring
    _ = _ := by
      rw [(odd_power j).1,(odd_power j).2]
      linear_combination -2*P (j:ℤ)*coordinate_norm (j:ℤ)

private theorem part {a b w : ℕ} (cop : a.Coprime b) (eq : a*b=w^2) :
    ∃ t : ℕ, a=t^2 := by
  apply exists_eq_pow_of_mul_eq_pow _ eq
  simp [gcd_eq_nat_gcd,cop.gcd_eq_one]

theorem triple_square {j : ℕ} {w : ℤ} (sq : P ((3*j+1:ℕ):ℤ)=w^2) :
    ∃ v : ℤ, P j=v^2 := by
  let A:=(P j).toNat
  have pp:=P_pos j
  have ax : (A:ℤ)=P j:=Int.toNat_of_nonneg pp.le
  have pos : 0<A := by dsimp [A]; omega
  let K:=(2*A)^2-1
  have kp : K+1=(2*A)^2 := by
    have hp : 0<(2*A)^2 := by positivity
    exact Nat.sub_add_cancel (by omega)
  have kl : (K:ℤ)+1=(2*(A:ℤ))^2 := by exact_mod_cast kp
  rw [triple,←ax] at sq
  have prodZ : 3*(A:ℤ)*K=w^2 := by linear_combination sq+3*(A:ℤ)*kl
  have prodN : 3*A*K=w.natAbs^2 := by
    simpa [Int.natAbs_mul,Int.natAbs_pow] using congrArg Int.natAbs prodZ
  have cop : A.Coprime K := by
    apply Nat.dvd_one.mp
    have d : A.gcd K∣K+1 := by
      rw [kp]; exact dvd_trans (Nat.gcd_dvd_left ..) ⟨4*A,by ring⟩
    simpa using Nat.dvd_sub d (Nat.gcd_dvd_right A K)
  by_cases three : 3∣A
  · have miss : ¬3∣K := by
      obtain ⟨v,h⟩:=three; rw [h] at kp; ring_nf at kp; omega
    have ck : K.Coprime (3*A) :=
      ((Nat.prime_three.coprime_iff_not_dvd.mpr miss).symm).mul_right cop.symm
    obtain ⟨t,tq⟩:=part ck ((Nat.mul_comm ..).trans prodN)
    rw [tq] at kp
    have lt : t<2*A := by
      by_contra! le
      have:=Nat.pow_le_pow_left le 2; omega
    have lower:=Nat.pow_le_pow_left (show t+1≤2*A by omega) 2
    have tz : t=0 := by nlinarith only [kp,lower]
    rw [tz] at kp
    have min:=Nat.pow_le_pow_left (show 2≤2*A by omega) 2
    omega
  · have c:=((Nat.prime_three.coprime_iff_not_dvd.mpr three).symm).mul_right cop
    obtain ⟨v,h⟩:=part c (show A*(3*K)=w.natAbs^2 by rw [←prodN]; ring)
    exact ⟨v,ax.symm.trans (by exact_mod_cast h)⟩

end A227864.MixedThree

/-! Bumby's theorem on 3v⁴−2x²=1 and its consequence for prime-square reversals. -/

namespace A227864.MixedThree

theorem only_square_indices {j : ℕ} {v : ℤ} (sq : P j=v^2) : j=0 ∨ j=1 := by
  by_cases first : j=0
  · exact Or.inl first
  have res:=square_index sq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at res
  have miss:=fun h => exclude_one_classes (Nat.pos_of_ne_zero first) h v sq
  have three : (2*j+1)%840=3 ∨ (2*j+1)%840=837 := by tauto
  let i:=j/3
  have ji : j=3*i+1 := by dsimp [i]; omega
  obtain ⟨w,small⟩:=triple_square (j:=i) (show P ((3*i+1:ℕ):ℤ)=v^2 by rwa [←ji])
  have sr:=square_index small
  simp only [List.mem_cons,List.not_mem_nil,or_false] at sr
  have sgn : (2*i+1)%840=1 ∨ (2*i+1)%840=839 := by omega
  by_cases iz : i=0
  · right; omega
  · exact (exclude_one_classes (Nat.pos_of_ne_zero iz) sgn w small).elim

/-- The positive solutions of the quartic first classified by Richard T. Bumby in 1967. -/
theorem bumby {v x : ℕ} (eq : 3*v^4=2*x^2+1) :
    (v=1 ∧ x=1) ∨ (v=3 ∧ x=11) := by
  have pos : 0<v := by
    by_contra! h
    have zero : v=0 := by omega
    simp [zero] at eq
  obtain ⟨j,hp,hq⟩:=represents (x:=x) (y:=v^2) (by positivity)
    (by convert eq using 1; ring)
  have hpZ : P j=(v:ℤ)^2 := by simpa using hp
  rcases only_square_indices hpZ with rfl|rfl
  · have pbase : P (0:ℕ)=1 := by decide
    have qbase : Q (0:ℕ)=1 := by decide
    rw [pbase] at hpZ
    rw [qbase] at hq
    left
    exact ⟨Nat.pow_left_injective (by decide : 2≠0) (by exact_mod_cast hpZ.symm),by omega⟩
  · have pbase : P (1:ℕ)=9 := by decide
    have qbase : Q (1:ℕ)=11 := by decide
    rw [pbase] at hpZ
    rw [qbase] at hq
    right
    exact ⟨Nat.pow_left_injective (by decide : 2≠0) (by exact_mod_cast hpZ.symm),by omega⟩

/-- Above the site's cutoff, the complementary norm to three is never a fourth power. -/
theorem no_fourth_complement {x v : ℕ} (large : 2000<2*x+1) :
    2*x^2+1≠3*v^4 := by
  intro eq
  rcases bumby eq.symm with h|h <;> omega

theorem no_fourth_in_mixed {z w : Zsqrtd (-2)} (real : (z*w).re=1)
    (imag : 0<(z*w).im) (small : z.norm.natAbs=3)
    (large : 2000<2*(z*w).im.toNat+1) (v : ℕ) : w.norm.natAbs≠v^4 := by
  intro fourth
  let x:=(z*w).im.toNat
  have xi : (x:ℤ)=(z*w).im:=Int.toNat_of_nonneg imag.le
  have norm : (z*w).norm=((2*x^2+1:ℕ):ℤ) := by
    rw [Zsqrtd.norm_def,real,←xi]; push_cast; ring
  have n:=congrArg Int.natAbs norm
  rw [Zsqrtd.norm_mul,Int.natAbs_mul,small,fourth,Int.natAbs_natCast] at n
  exact no_fourth_complement large n.symm

end A227864.MixedThree
theorem OMA.solution : OMA.R_oeis_a227864_R1_H2_R1_H3_R1.H2 := by
  intro x v eq
  exact A227864.MixedThree.bumby eq
