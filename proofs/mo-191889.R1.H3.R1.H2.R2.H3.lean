import OMAReductions.R_mo_191889_R1_H3_R1_H2_R2
import Mathlib.NumberTheory.LucasPrimality

/-! Bounded primitive solutions with five or more admissible prime divisors.
Choose five increasing divisors a,b,c,d,e. Their product divides the squarefree
part, so the first four have product D with D*d at most 30071232849. The
enumeration below gives 358 possible D. For each D, roots of -1 modulo D³
give Euclidean reconstructions of all bounded primitive vectors. Seven
remaining vectors below the height and target bounds have a prime occurring
to exponent one, which excludes a number of the form b³k². The lattice method
follows Elkies and Goel, ANTS XV. Credit: @Oceanswave. -/

namespace PowerfulLattice

/-- Two primitive positive points in the same slope class agree when the
determinant modulus exceeds the square of the search height. -/
theorem unique_short {M t h x y u v : ℕ} (large : h*h < M)
    (xy : x ≤ h ∧ y ≤ h) (uv : u ≤ h ∧ v ≤ h) (hy : 0<y) (hv : 0<v)
    (p : x.Coprime y) (q : u.Coprime v)
    (c : x ≡ t*y [MOD M]) (d : u ≡ t*v [MOD M]) : x=u ∧ y=v := by
  have congr : x*v ≡ u*y [MOD M] := by
    calc
      x*v ≡ (t*y)*v [MOD M] := c.mul_right v
      _ = (t*v)*y := by ring
      _ ≡ u*y [MOD M] := d.symm.mul_right y
  have cross : x*v=u*y := by
    change (x*v)%M=(u*y)%M at congr
    rwa [Nat.mod_eq_of_lt ((Nat.mul_le_mul xy.1 uv.2).trans_lt large),
      Nat.mod_eq_of_lt ((Nat.mul_le_mul uv.1 xy.2).trans_lt large)] at congr
  have a : y ∣ v := p.symm.dvd_mul_left.mp (cross ▸ dvd_mul_left y u)
  have b : v ∣ y := q.symm.dvd_mul_left.mp (cross.symm ▸ dvd_mul_left v x)
  have yy := Nat.dvd_antisymm a b
  subst v
  exact ⟨Nat.eq_of_mul_eq_mul_right hy cross,rfl⟩


/-- In a primitive solution, the denominator is invertible and determines a
fourth root of minus one modulo the cube of the squarefree part. -/
theorem fourth_root_slope {M x y : ℕ} (pos : 0<M) (cop : x.Coprime y)
    (div : M ∣ x^4+y^4) : ∃ t : ℕ, t<M ∧ M ∣ t^4+1 ∧ x ≡ t*y [MOD M] := by
  have invert : y.Coprime M := by
    apply Nat.coprime_of_dvd
    intro p prime py pm
    have ys : p ∣ y^4 := dvd_pow py (by decide)
    have xs : p ∣ x^4 := (Nat.dvd_add_iff_left ys).mpr (pm.trans div)
    exact (Nat.not_coprime_of_dvd_of_dvd prime.one_lt (prime.dvd_of_dvd_pow xs) py) cop
  letI : NeZero M := ⟨pos.ne'⟩
  let w : ZMod M := (x:ZMod M)*(y:ZMod M)⁻¹
  have inv := ZMod.coe_mul_inv_eq_one y invert
  have line : w*(y:ZMod M)=x := by
    dsimp [w];rw [mul_assoc,mul_comm _ (y:ZMod M),inv,mul_one]
  have base : (x:ZMod M)^4+(y:ZMod M)^4=0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr div
  have root : w^4+1=0 := calc
    _ = ((x:ZMod M)^4+(y:ZMod M)^4)*((y:ZMod M)⁻¹)^4 := by
      dsimp [w]
      rw [mul_pow,add_mul,← mul_pow (y:ZMod M) ((y:ZMod M)⁻¹),inv,one_pow]
    _ = _ := by rw [base,zero_mul]
  refine ⟨w.val,w.val_lt,(ZMod.natCast_eq_zero_iff _ _).mp ?_,
    (ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
  · simpa only [Nat.cast_add,Nat.cast_pow,Nat.cast_one,ZMod.natCast_zmod_val] using root
  · simpa only [Nat.cast_mul,ZMod.natCast_zmod_val] using line.symm


/-- A pair of extended Euclidean remainders with determinant equal to
the modulus generates all vectors in the congruence class. -/
theorem basis_covers {M t a b u v x y i j k : ℤ} (nz : M≠0)
    (first : a=t*u+M*i) (second : b= -t*v+M*j) (point : x=t*y+M*k)
    (det : a*v+b*u=M) :
    ∃ m n : ℤ, x=m*a+n*b ∧ y=m*u-n*v := by
  let m := k*v+j*y
  let n := u*k-i*y
  have mx : M*m=x*v+b*y := by dsimp [m];rw [point,second];ring
  have nx : M*n=u*x-a*y := by dsimp [n];rw [point,first];ring
  refine ⟨m,n,?_,?_⟩
  · apply (mul_right_inj' nz).mp
    calc M*x = x*(a*v+b*u) := by rw [det,mul_comm]
         _ = (M*m)*a+(M*n)*b := by rw [mx,nx];ring
         _ = M*(m*a+n*b) := by ring
  · apply (mul_right_inj' nz).mp
    calc M*y = y*(a*v+b*u) := by rw [det,mul_comm]
         _ = (M*m)*u-(M*n)*v := by rw [mx,nx];ring
         _ = M*(m*u-n*v) := by ring

/-- If the previous remainder and the new denominator both exceed the
height, the basis cell certifies that its box contains no positive point. -/
theorem no_short_of_straddle {a b u v H m n x y : ℤ}
    (ha : 0≤a) (hb : H<b) (hu : H<u) (hv : 0≤v) (hH : 0≤H)
    (hx : 0<x ∧ x≤H) (hy : -H≤y ∧ y≤H)
    (ex : x=m*a+n*b) (ey : y=m*u-n*v) : False := by
  by_cases mm : 0 ≤ m
  · by_cases nn : 0<n
    · have bpos : b ≤ n*b := by nlinarith [mul_nonneg (show 0 ≤ n-1 by omega) (show 0≤b by omega)]
      linarith [mul_nonneg mm ha,hx.2]
    · have mp : 0 < m := by
        by_contra! h
        have zero : m=0 := by omega
        rw [zero,zero_mul,zero_add] at ex
        linarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt nn) (show 0≤b by omega),hx.1]
      have up : u ≤ m*u := by nlinarith [mul_nonneg (show 0 ≤ m-1 by omega) (show 0≤u by omega)]
      linarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt nn) hv,hy.2]
  · have nn : 0<n := by
      by_contra! h
      linarith [mul_nonpos_of_nonpos_of_nonneg (le_of_lt (lt_of_not_ge mm)) ha,
        mul_nonpos_of_nonpos_of_nonneg h (show 0≤b by omega),hx.1]
    have up : m*u≤ -u := by nlinarith [mul_nonneg (show 0≤ -m-1 by omega) (show 0≤u by omega)]
    linarith [mul_nonneg nn.le hv,hy.1]

end PowerfulLattice

namespace PowerfulHensel

/-- The four residues generated by a single fourth root of -1 exhaust the
roots in any field. This factorization also identifies the branch to lift. -/
theorem four_roots {F : Type*} [Field F] {u r : F}
    (ur : u^4= -1) (rr : r^4= -1) :
    u=r ∨ u= -r ∨ u=r^3 ∨ u= -(r^3) := by
  have factor : (u-r)*(u+r)*(u-r^3)*(u+r^3)=0 := by
    linear_combination ur + (r^4-1-r^2*u^2)*rr
  rcases mul_eq_zero.mp factor with f|f
  · rcases mul_eq_zero.mp f with g|g
    · rcases mul_eq_zero.mp g with h|h
      · exact Or.inl (sub_eq_zero.mp h)
      · right;left;linear_combination h
    · right;right;left;exact sub_eq_zero.mp g
  · right;right;right;linear_combination f

/-- Reduction modulo p distinguishes fourth roots modulo p^e for odd p.
The cofactor in the fourth-power difference is a unit on each simple root. -/
theorem lift_unique {p e x y : ℕ} (prime : p.Prime) (odd : p≠2)
    (unit : ¬p∣y) (agree : x ≡ y [MOD p])
    (four : x^4 ≡ y^4 [MOD p^e]) : x ≡ y [MOD p^e] := by
  letI : Fact p.Prime := ⟨prime⟩
  have same := (ZMod.natCast_eq_natCast_iff _ _ _).mpr agree
  have yn : (y:ZMod p)≠0 := fun h => unit ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have two : (2:ZMod p)≠0 := by
    intro z
    have dv := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast z)
    exact odd ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp dv)
  have add_n : ¬p∣x+y := by
    intro d
    have z := (ZMod.natCast_eq_zero_iff _ _).mpr d
    push_cast at z
    rw [same,← two_mul] at z
    exact mul_ne_zero two yn z
  have square_n : ¬p∣x^2+y^2 := by
    intro d
    have z := (ZMod.natCast_eq_zero_iff _ _).mpr d
    push_cast at z
    rw [same,← two_mul] at z
    exact mul_ne_zero two (pow_ne_zero 2 yn) z
  have inv (a : ℕ) (h : ¬p∣a) : IsUnit (a:ZMod (p^e)) :=
    (ZMod.isUnit_iff_coprime _ _).mpr ((prime.coprime_iff_not_dvd.mpr h).symm.pow_right _)
  have u : IsUnit ((x:ZMod (p^e))+y) := by simpa only [Nat.cast_add] using inv _ add_n
  have v : IsUnit ((x:ZMod (p^e))^2+y^2) := by
    simpa only [Nat.cast_add,Nat.cast_pow] using inv _ square_n
  have eq := (ZMod.natCast_eq_natCast_iff _ _ _).mpr four
  push_cast at eq
  have diff : ((x:ZMod (p^e))-y)*(x+y)*(x^2+(y:ZMod (p^e))^2)=0 := by
    linear_combination eq
  have zero := v.mul_left_eq_zero.mp diff
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (sub_eq_zero.mp (u.mul_left_eq_zero.mp zero))


/-- A single exhibited root supplies the entire certificate of roots modulo
an odd prime power. In particular testing its two signs and the two signs
of its cube accounts for every slope modulo p³. -/
theorem four_roots_prime_power {p e : ℕ} (prime : p.Prime) (odd : p≠2) (ep : 0<e)
    {u r : ZMod (p^e)} (ur : u^4= -1) (rr : r^4= -1) :
    u=r ∨ u= -r ∨ u=r^3 ∨ u= -(r^3) := by
  letI : Fact p.Prime := ⟨prime⟩
  letI : NeZero (p^e) := ⟨pow_ne_zero _ prime.ne_zero⟩
  let f : ZMod (p^e) →+* ZMod p := ZMod.castHom (dvd_pow (dvd_refl p) ep.ne') _
  have down (z : ZMod (p^e)) : (z.val : ZMod p)=f z := by
    calc
      (z.val : ZMod p)=f (z.val : ZMod (p^e)) := (map_natCast f z.val).symm
      _ = f z := by rw [ZMod.natCast_zmod_val]
  have reduce {v : ZMod (p^e)} (h : v^4= -1) : (f v)^4= -1 := by
    simpa only [map_pow,map_neg,map_one] using congrArg f h
  have lift {v : ZMod (p^e)} (powv : v^4= -1) (same : f u=f v) : u=v := by
    have inv : ¬p∣v.val := by
      intro div
      have vn := (ZMod.natCast_eq_zero_iff _ _).mpr div
      rw [down] at vn
      have h := reduce powv
      rw [vn] at h
      simpa using h
    have modp : u.val ≡ v.val [MOD p] :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mp ((down _).trans (same.trans (down _).symm))
    have four : u.val^4 ≡ v.val^4 [MOD p^e] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (by
      simp only [Nat.cast_pow,ZMod.natCast_zmod_val,ur,powv])
    have eq := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (lift_unique prime odd inv modp four)
    simpa only [ZMod.natCast_zmod_val] using eq
  have cube : (r^3)^4= -1 := by rw [← pow_mul,show 3*4=4*3 by decide,pow_mul,rr];ring
  have negative (a : ZMod (p^e)) (eq : a^4= -1) : (-a)^4= -1 := by rw [show (-a)^4=a^4 by ring,eq]
  rcases four_roots (reduce ur) (reduce rr) with a|b|c|d
  · exact Or.inl (lift rr a)
  · exact Or.inr (Or.inl (lift (negative r rr) (by simpa only [map_neg] using b)))
  · exact Or.inr (Or.inr (Or.inl (lift cube (by simpa only [map_pow] using c))))
  · exact Or.inr (Or.inr (Or.inr (lift (negative _ cube) (by simpa only [map_neg,map_pow] using d))))

end PowerfulHensel

namespace PowerfulCRT

/-- A complete residue list may be composed without retesting every integer
up to the product modulus. Values are canonical nonnegative residues. -/
def Covers (m : ℕ) (rs : List ℕ) : Prop :=
  ∀ x : ℕ, m ∣ x^4+1 → x%m ∈ rs

theorem base : Covers 1 [0] := by simp [Covers,Nat.mod_one]

def combine (m n : ℕ) (co : m.Coprime n) (as bs : List ℕ) :=
  as.flatMap fun a => bs.map fun b => (Nat.chineseRemainder co a b).val

theorem product {m n : ℕ} {as bs : List ℕ} (hm : 0 < m) (hn : 0 < n)
    (co : m.Coprime n) (A : Covers m as) (B : Covers n bs) :
    Covers (m*n) (combine m n co as bs) := by
  intro x root
  have a := A x ((dvd_mul_right m n).trans root)
  have b := B x ((dvd_mul_left n m).trans root)
  have eq := Nat.chineseRemainder_modEq_unique co (Nat.mod_modEq x m).symm (Nat.mod_modEq x n).symm
  have lt := Nat.chineseRemainder_lt_mul co (x%m) (x%n) hm.ne' hn.ne'
  change x%(m*n)=_%(m*n) at eq
  rw [Nat.mod_eq_of_lt lt] at eq
  exact List.mem_flatMap.mpr ⟨_,a,List.mem_map.mpr ⟨_,b,eq.symm⟩⟩

def signs {m : ℕ} (r : ZMod m) : List ℕ :=
  [r.val,(-r).val,(r^3).val, (-(r^3)).val]

theorem primeCube {p : ℕ} (prime : p.Prime) (odd : p≠2) (r : ZMod (p^3))
    (valid : r^4= -1) : Covers (p^3) (signs r) := by
  letI : NeZero (p^3) := ⟨pow_ne_zero _ prime.ne_zero⟩
  intro x hx
  have zero := (ZMod.natCast_eq_zero_iff (x^4+1) (p^3)).mpr hx
  push_cast at zero
  have root : (x:ZMod (p^3))^4= -1 := by linear_combination zero
  rcases PowerfulHensel.four_roots_prime_power prime odd (by decide) root valid with h|h|h|h <;>
    have e := congrArg ZMod.val h <;> rw [ZMod.val_natCast] at e <;> simp [signs,e]

end PowerfulCRT

namespace PowerfulLattice

/-- With modulus larger than twice the squared height, the first Euclidean
remainder within the bound is the only possible primitive vector. -/
theorem only_candidate {M H a b u v x z m n : ℤ} (big : 2*H^2<M)
    (rem : 0≤a ∧ a≤H) (prev : H<b) (den : 0<u) (other : 0≤v)
    (det : a*v+b*u=M) (hx : 0<x ∧ x≤H) (hz : -H≤z ∧ z≤H)
    (cx : x=m*a+n*b) (cz : z=m*u-n*v) (cop : IsCoprime x z) : x=a ∧ z=u := by
  by_cases exceeds : H<u
  · exact (no_short_of_straddle rem.1 prev exceeds other (by omega) hx hz cx cz).elim
  have cross : M*n=u*x-a*z := by rw [←det,cx,cz];ring
  have high : u*x-a*z≤2*H^2 := by
    have ux := mul_le_mul (le_of_not_gt exceeds) hx.2 hx.1.le (show 0≤H by omega)
    have az := mul_le_mul_of_nonneg_left hz.1 rem.1
    have ah := mul_le_mul_of_nonneg_right rem.2 (show 0≤H by omega)
    nlinarith
  have low : -(2*H^2)≤u*x-a*z := by
    have az := mul_le_mul_of_nonneg_left hz.2 rem.1
    have ah := mul_le_mul_of_nonneg_right rem.2 (show 0≤H by omega)
    nlinarith [mul_nonneg den.le hx.1.le,sq_nonneg H]
  have pos : 0<M := by nlinarith [sq_nonneg H]
  have zero : n=0 := by
    by_contra! ne
    rcases (lt_or_gt_of_ne ne) with neg|posn
    · nlinarith [mul_nonneg (show 0≤ -n-1 by omega) pos.le]
    · nlinarith [mul_nonneg (show 0≤ n-1 by omega) pos.le]
  subst n
  simp only [zero_mul,add_zero,sub_zero] at cx cz
  have unit := cop.isUnit_of_dvd' (show m∣x from ⟨a,cx⟩) (show m∣z from ⟨u,cz⟩)
  obtain one|minus := Int.isUnit_iff.mp unit
  · simpa [one] using And.intro cx cz
  · rw [minus,neg_one_mul] at cx
    omega

/-- The exact coefficient bounds for all lattice vectors at smaller moduli.
The signed denominator coordinate can use either orientation of the basis. -/
theorem box_limits {M a b u v x z m n H L R : ℤ} (pos : 0<M)
    (a0 : 0<a) (u0 : 0<u) (det : a*v+b*u=M)
    (cx : x=m*a+n*b) (cz : z=m*u-n*v) (hx : 1≤x ∧ x≤H) (hz : L≤z ∧ z≤R) :
    u-a*R ≤ n*M ∧ n*M≤u*H-a*L ∧
    1-b*n ≤ m*a ∧ m*a ≤ H-b*n ∧ L+v*n ≤ m*u ∧ m*u ≤ R+v*n := by
  have cross : n*M=u*x-a*z := by rw [←det,cx,cz];ring
  rw [cross]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hx.1 u0.le, mul_le_mul_of_nonneg_left hz.2 a0.le]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hx.2 u0.le, mul_le_mul_of_nonneg_left hz.1 a0.le]
  exact ⟨by nlinarith [hx.1],by nlinarith [hx.2],by nlinarith [hz.1],by nlinarith [hz.2]⟩

end PowerfulLattice

namespace PowerfulEuclid

structure Frame where
  b : ℕ
  a : ℕ
  u : ℕ
  v : ℕ
  s : ℤ
  deriving Repr, DecidableEq

def step (f : Frame) : Frame :=
  ⟨f.a,f.b%f.a,f.v+(f.b/f.a)*f.u,f.u,-f.s⟩

def stop (h : ℕ) (f : Frame) : Frame :=
  if again : h<f.a then stop h (step f) else f
termination_by f.a
decreasing_by exact Nat.mod_lt _ (by omega)

structure Valid (H M t : ℕ) (f : Frame) : Prop where
  descending : f.a<f.b
  above : H<f.b
  positive : 0<f.u
  sign : f.s=1 ∨ f.s= -1
  determinant : f.a*f.v+f.b*f.u=M
  lineA : ∃ i : ℤ, (f.a:ℤ)=(t:ℤ)*f.s*f.u+(M:ℤ)*i
  lineB : ∃ j : ℤ, (f.b:ℤ)= -(t:ℤ)*f.s*f.v+(M:ℤ)*j

theorem start {H M t : ℕ} (large : H<M) (small : t<M) :
    Valid H M t ⟨M,t,1,0,1⟩ :=
  ⟨small,large,Nat.zero_lt_one,Or.inl rfl,by simp,⟨0,by simp⟩,⟨1,by simp⟩⟩

theorem step_valid {H M t : ℕ} {f : Frame} (inv : Valid H M t f)
    (again : H<f.a) : Valid H M t (step f) := by
  have gcdstep := Nat.div_add_mod f.b f.a
  have divided : 0<f.b/f.a := Nat.div_pos inv.descending.le (by omega)
  obtain ⟨i,hi⟩ := inv.lineA
  obtain ⟨j,hj⟩ := inv.lineB
  have integral : (f.a:ℤ)*(f.b/f.a:ℕ)+(f.b%f.a:ℕ)=f.b := by exact_mod_cast gcdstep
  refine ⟨Nat.mod_lt _ (by omega),again,?_,?_,?_,?_,?_⟩
  · dsimp [step]
    have := Nat.mul_pos divided inv.positive
    omega
  · dsimp [step];rcases inv.sign with a|a <;> simp [a]
  · dsimp [step]
    calc _ = f.a*f.v+(f.a*(f.b/f.a)+f.b%f.a)*f.u := by ring
         _ = M := by rw [gcdstep,inv.determinant]
  · refine ⟨j-(f.b/f.a:ℕ)*i,?_⟩
    dsimp [step]
    try simp only [Nat.cast_add,Nat.cast_mul]
    linear_combination (norm := (push_cast; ring)) integral + hj - ((f.b/f.a:ℕ):ℤ)*hi
  · refine ⟨i,?_⟩
    dsimp [step];linear_combination hi

theorem stop_valid {H M t : ℕ} (f : Frame) (inv : Valid H M t f) :
    Valid H M t (stop H f) ∧ (stop H f).a≤H := by
  rw [stop]
  split
  next again => exact stop_valid (step f) (step_valid inv again)
  next done => exact ⟨inv,by omega⟩
termination_by f.a
decreasing_by exact Nat.mod_lt _ (by omega)

/-- The extended Euclidean algorithm constructs the required bounded
remainder basis from the modulus and a canonical modular slope. -/
theorem finite_basis {H M t : ℕ} (large : H<M) (small : t<M) :
    let f := stop H ⟨M,t,1,0,1⟩
    Valid H M t f ∧ f.a≤H := stop_valid _ (start large small)

end PowerfulEuclid

namespace PowerfulEuclid

/-- A canonical modulus slope and the terminal Euclidean basis cover every
positive primitive solution of bounded height. -/
theorem frame_for_point {M H t x y : ℕ} {f : Frame} (inv : Valid H M t f)
    (point : x ≡ t*y [MOD M]) :
    ∃ m n : ℤ, (x:ℤ)=m*f.a+n*f.b ∧ f.s*y=m*f.u-n*f.v := by
  obtain ⟨i,hi⟩ := inv.lineA
  obtain ⟨j,hj⟩ := inv.lineB
  have con := Int.natCast_modEq_iff.mpr point.symm
  obtain ⟨k,hk⟩ := Int.modEq_iff_add_fac.mp con
  push_cast at hk
  have pt : (x:ℤ)=(t*f.s)*(f.s*y)+M*k := by
    rcases inv.sign with h|h <;> simpa [h] using hk
  have nz : (M:ℤ)≠0 := by
    have pos := Nat.mul_pos (lt_of_le_of_lt (Nat.zero_le _) inv.above) inv.positive
    have det := inv.determinant
    exact_mod_cast (show M≠0 by omega)
  exact PowerfulLattice.basis_covers nz hi (by simpa [neg_mul] using hj) pt
    (by exact_mod_cast inv.determinant)

theorem large_point {M H t x y : ℕ} (large : H<M) (big : 2*H^2<M) (small : t<M)
    (point : x ≡ t*y [MOD M]) (cop : x.Coprime y) (hx : 0<x ∧ x≤H) (hy : 0<y ∧ y≤H) :
    let f:=stop H ⟨M,t,1,0,1⟩
    f.s=1 ∧ x=f.a ∧ y=f.u := by
  let f:=stop H ⟨M,t,1,0,1⟩
  have h : Valid H M t f ∧ f.a≤H := finite_basis large small
  obtain ⟨m,n,cx,cz⟩ := frame_for_point h.1 point
  have hz : -(H:ℤ)≤f.s*y ∧ f.s*y≤H := by
    rcases h.1.sign with s|s <;> rw [s] <;> simp only [one_mul,neg_one_mul] <;> omega
  have intcop : IsCoprime (x:ℤ) (f.s*y) := by
    apply Int.isCoprime_iff_nat_coprime.mpr
    rcases h.1.sign with s|s <;> simpa [s] using cop
  have ⟨a,z⟩ := PowerfulLattice.only_candidate (M:=(M:ℤ)) (H:=(H:ℤ))
    (by exact_mod_cast big) (show (0:ℤ)≤f.a ∧ (f.a:ℤ)≤H by exact_mod_cast And.intro (Nat.zero_le _) h.2)
    (by exact_mod_cast h.1.above) (by exact_mod_cast h.1.positive) (Int.natCast_nonneg f.v)
    (by exact_mod_cast h.1.determinant) (by exact_mod_cast hx) hz cx cz intcop
  have plus : f.s=1 := h.1.sign.resolve_right (fun bad => by
    rw [bad,neg_one_mul] at z
    have := h.1.positive
    omega)
  rw [plus,one_mul] at z
  exact ⟨plus,by exact_mod_cast a,by exact_mod_cast z⟩

/-- It suffices to test the Euclidean candidate once per enumerated root. -/
theorem all_large {M H x y : ℕ} (large : H<M) (big : 2*H^2<M)
    {rs : List ℕ} (complete : PowerfulCRT.Covers M rs) (div : M∣x^4+y^4)
    (cop : x.Coprime y) (hx : 0<x ∧ x≤H) (hy : 0<y ∧ y≤H) :
    ∃ t∈rs, let f:=stop H ⟨M,t,1,0,1⟩; f.s=1 ∧ x=f.a ∧ y=f.u := by
  obtain ⟨t,lt,root,line⟩ := PowerfulLattice.fourth_root_slope
    (lt_of_le_of_lt (Nat.zero_le _) large) cop div
  have listed := complete t root
  rw [Nat.mod_eq_of_lt lt] at listed
  exact ⟨t,listed,large_point large big lt line cop hx hy⟩

end PowerfulEuclid

namespace PowerfulEuclid

def hasSimple (bad : List ℕ) (z : ℕ) : Bool :=
  bad.any fun p => decide (p∣z ∧ ¬p^2∣z)

theorem noSimple (b k : ℕ) {bad : List ℕ} (primes : ∀ p∈bad,p.Prime) :
    hasSimple bad (b^3*k^2)=false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨p,hp,e⟩ := List.any_eq_true.mp yes
  obtain ⟨dv,no⟩ := of_decide_eq_true e
  have pr := primes p hp
  rcases pr.dvd_mul.mp dv with a|a
  · have bp := pr.dvd_of_dvd_pow a
    exact no (((pow_dvd_pow_of_dvd bp 2).trans (pow_dvd_pow b (by decide : 2≤3))).trans (dvd_mul_right _ _))
  · exact no ((pow_dvd_pow_of_dvd (pr.dvd_of_dvd_pow a) 2).trans (dvd_mul_left _ _))

def maybePowerful (D H cap : ℕ) (bad : List ℕ) (t : ℕ) : Bool :=
  let f:=stop H ⟨D^3,t,1,0,1⟩
  let z:=f.a^4+f.u^4
  decide (f.s=1 ∧ 0<f.a ∧ f.a<f.u ∧ f.u≤H ∧ f.a.Coprime f.u ∧ z<cap) && !hasSimple bad z

def ExcludesDivisor (D : ℕ) : Prop :=
  ∀ b k x y : ℕ, D∣b → 0<x → x<y → y≤1325648472 → x.Coprime y →
    x^4+y^4=b^3*k^2 → x^4+y^4<3088257489493360278725196965477359217 → False

theorem exclude_divisor {D : ℕ} {roots bad : List ℕ} (large : 1325648472<D^3)
    (big : 2*1325648472^2<D^3) (primes : ∀ p∈bad,p.Prime)
    (complete : PowerfulCRT.Covers (D^3) roots)
    (check : roots.any (maybePowerful D 1325648472 3088257489493360278725196965477359217 bad)=false) :
    ExcludesDivisor D := by
  intro b k x y Dvd xp xy yp cop eq cap
  have div : D^3∣x^4+y^4 := eq ▸ (pow_dvd_pow_of_dvd Dvd 3).trans (dvd_mul_right _ _)
  obtain ⟨t,ht,sign,ax,uy⟩ := all_large large big complete div cop
    ⟨xp,xy.le.trans yp⟩ ⟨lt_trans xp xy,yp⟩
  have clear := noSimple b k primes
  rw [←eq] at clear
  have yes : maybePowerful D 1325648472 3088257489493360278725196965477359217 bad t=true := by
    simp only [maybePowerful,←ax,←uy,clear,Bool.not_false,Bool.and_true,decide_eq_true_eq]
    exact ⟨sign,xp,xy,yp,cop,cap⟩
  have pos := List.any_eq_true.mpr ⟨t,ht,yes⟩
  rw [check] at pos
  contradiction

end PowerfulEuclid

namespace PowerfulEuclid
private theorem binary (a : ZMod 362403613095889) (n : ℕ) : npowBinRec n a=a^n := by
  induction n with
  | zero => simp [npowBinRec_zero]
  | succ n ih => rw [npowBinRec_succ,ih,pow_succ]

private theorem factor_list {q : ℕ} (qp : q.Prime) (xs : List ℕ) (allp : ∀ p∈xs,p.Prime)
    (dv : q∣xs.prod) : q∈xs := by
  induction xs with
  | nil => exact False.elim (qp.not_dvd_one (by simpa using dv))
  | cons p xs ih =>
    rw [List.prod_cons] at dv
    rcases qp.dvd_mul.mp dv with first|rest
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq qp (allp p (by simp))).mp first))
    · exact List.mem_cons.mpr (Or.inr (ih (fun r h => allp r (by simp [h])) rest))

theorem largeWitness : Nat.Prime 362403613095889 := by
  let fs : List ℕ := [2,2,2,2,3,7,13,23,9923,363529]
  have primes : ∀ p∈fs,p.Prime := by
    intro p hp
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with h|h|h|h|h|h|h|h|h|h <;> subst p <;> norm_num
  apply lucas_primality _ (17:ZMod 362403613095889)
  · rw [←binary]
    decide +kernel
  · intro q qp div
    have member := factor_list qp fs primes (show q∣fs.prod from div)
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at member
    rw [←binary]
    rcases member with h|h|h|h|h|h|h|h|h|h <;> subst q <;> decide +kernel
end PowerfulEuclid

namespace PowerfulEuclid.Five
open Finset
def Good (p : ℕ) : Prop := p.Prime ∧ p%8=1

private theorem five_list (l : List ℕ) (h : l.length=5) : ∃ a b c d e,l=[a,b,c,d,e] := by
  rcases l with _|⟨a,l⟩
  · simp at h
  rcases l with _|⟨b,l⟩
  · simp at h
  rcases l with _|⟨c,l⟩
  · simp at h
  rcases l with _|⟨d,l⟩
  · simp at h
  rcases l with _|⟨e,l⟩
  · simp at h
  rcases l with _|⟨f,l⟩
  · exact ⟨a,b,c,d,e,rfl⟩
  · simp at h

theorem pick {b : ℕ} (many : 5≤b.primeFactors.card) (allp : ∀ p∈b.primeFactors,p%8=1) :
    ∃ a c d e f, Good a ∧ Good c ∧ Good d ∧ Good e ∧
      a<c ∧ c<d ∧ d<e ∧ e<f ∧ a*c*d*e*f∣b := by
  obtain ⟨s,sub,size⟩ := Finset.exists_subset_card_eq many
  let l:=s.sort (·≤·)
  have len : l.length=5 := by simpa [l] using size
  obtain ⟨a,c,d,e,f,split⟩ := five_list l len
  have ordered : l.Pairwise (·≤·) := s.pairwise_sort _
  have unique : l.Nodup := s.sort_nodup _
  have lt : l.Pairwise (·<·) := by
    have pair := ordered.and unique
    exact pair.imp (fun w => lt_of_le_of_ne w.1 w.2)
  rw [split] at lt
  have ga (v : ℕ) (hv : v∈[a,c,d,e,f]) : Good v := by
    have vv : v∈s := by simpa [l] using (show v∈l from split ▸ hv)
    exact ⟨Nat.prime_of_mem_primeFactors (sub vv),allp v (sub vv)⟩
  have subdv : (∏ p∈s,p)∣b := (Finset.prod_dvd_prod_of_subset _ _ id sub).trans (Nat.prod_primeFactors_dvd b)
  have eq : (∏ p∈s,p)=l.prod := by
    have n := List.prod_toFinset id unique
    simpa [l] using n
  rw [eq,split] at subdv
  simp only [List.prod_cons,List.prod_nil,mul_one] at subdv
  simp only [List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,
    forall_eq, and_true,List.Pairwise.nil] at lt
  refine ⟨a,c,d,e,f,ga a (by simp),ga c (by simp),ga d (by simp),ga e (by simp),?_,?_,?_,?_,?_⟩
  · tauto
  · tauto
  · tauto
  · tauto
  · simpa [Nat.mul_assoc] using subdv

private theorem early (i : Fin 73) (g : Good i.val) : i.val=17 ∨ i.val=41 := by
  have h : ∀ x : Fin 73,x.val.Prime → x.val%8=1 → x.val=17 ∨ x.val=41 := by decide +kernel
  exact h i g.1 g.2

theorem bound {b a c d e f : ℕ} (pos : 0<b) (bound : b≤30071232849)
    (ha : Good a) (hc : Good c) (hd : Good d) (ac : a<c) (cd : c<d) (de : d<e) (ef : e<f)
    (dv : a*c*d*e*f∣b) : e≤800 ∧ a*c*d*e*e≤30071232849 := by
  have amin : 17≤a := by
    by_contra! tiny
    obtain h|h := early ⟨a,by omega⟩ ha <;> change a=_ at h <;> omega
  have cmin : 41≤c := by
    by_contra! tiny
    obtain h|h := early ⟨c,by omega⟩ hc <;> change c=_ at h <;> omega
  have dmin : 73≤d := by
    by_contra! tiny
    obtain h|h := early ⟨d,by omega⟩ hd <;> change d=_ at h <;> omega
  have max := (Nat.le_of_dvd pos dv).trans bound
  refine ⟨?_,(Nat.mul_le_mul_left _ ef.le).trans max⟩
  by_contra! bad
  have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul amin cmin) dmin)
    (show 801≤e by omega)) (show 801≤f by omega)
  omega
end PowerfulEuclid.Five

namespace PowerfulEuclid.Five
def candidates : List ℕ := [17, 41, 73, 89, 97, 113, 137, 193, 233, 241, 257, 281, 313, 337, 353, 401, 409, 433, 449, 457, 521, 569, 577, 593, 601, 617, 641, 673, 761, 769]
def divs (xs : List ℕ) (cap : ℕ) : List ℕ := xs.flatMap fun a =>
  if a*a*a*a*a>cap then [] else xs.flatMap fun b =>
    if a≥b || a*b*b*b*b>cap then [] else xs.flatMap fun c =>
      if b≥c || a*b*c*c*c>cap then [] else xs.filterMap fun d =>
        if c<d ∧ a*b*c*d*d≤cap then some (a*b*c*d) else none

theorem contains {a b c d cap : ℕ} {xs : List ℕ}
    (aa : a∈xs) (bb : b∈xs) (cc : c∈xs) (dd : d∈xs)
    (ab : a<b) (bc : b<c) (cd : c<d) (bound : a*b*c*d*d≤cap) : a*b*c*d∈divs xs cap := by
  have mono {v w x y z : ℕ} (h1 : v≤a) (h2 : w≤b) (h3 : x≤c) (h4 : y≤d) (h5 : z≤d) :
      v*w*x*y*z≤cap := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4) h5).trans bound
  have one := mono (le_refl a) ab.le (ab.trans bc).le (ab.trans (bc.trans cd)).le (ab.trans (bc.trans cd)).le
  have two := mono (le_refl a) (le_refl b) bc.le (bc.trans cd).le (bc.trans cd).le
  have three := mono (le_refl a) (le_refl b) (le_refl c) cd.le cd.le
  apply List.mem_flatMap.mpr
  refine ⟨a,aa,?_⟩
  simp only [not_lt_of_ge one,if_false]
  apply List.mem_flatMap.mpr
  refine ⟨b,bb,?_⟩
  simp only [not_le.mpr ab,not_lt_of_ge two,decide_false,Bool.false_or,Bool.false_eq_true,if_false]
  apply List.mem_flatMap.mpr
  refine ⟨c,cc,?_⟩
  simp only [not_le.mpr bc,not_lt_of_ge three,decide_false,Bool.false_or,Bool.false_eq_true,if_false]
  exact List.mem_filterMap.mpr ⟨d,dd,by simp [cd,bound]⟩

private theorem block0 : ∀ x : Fin 64, (64*0+x.val).Prime → (64*0+x.val)%8=1 → 64*0+x.val≤800 → 64*0+x.val∈candidates := by decide +kernel
private theorem block1 : ∀ x : Fin 64, (64*1+x.val).Prime → (64*1+x.val)%8=1 → 64*1+x.val≤800 → 64*1+x.val∈candidates := by decide +kernel
private theorem block2 : ∀ x : Fin 64, (64*2+x.val).Prime → (64*2+x.val)%8=1 → 64*2+x.val≤800 → 64*2+x.val∈candidates := by decide +kernel
private theorem block3 : ∀ x : Fin 64, (64*3+x.val).Prime → (64*3+x.val)%8=1 → 64*3+x.val≤800 → 64*3+x.val∈candidates := by decide +kernel
private theorem block4 : ∀ x : Fin 64, (64*4+x.val).Prime → (64*4+x.val)%8=1 → 64*4+x.val≤800 → 64*4+x.val∈candidates := by decide +kernel
private theorem block5 : ∀ x : Fin 64, (64*5+x.val).Prime → (64*5+x.val)%8=1 → 64*5+x.val≤800 → 64*5+x.val∈candidates := by decide +kernel
private theorem block6 : ∀ x : Fin 64, (64*6+x.val).Prime → (64*6+x.val)%8=1 → 64*6+x.val≤800 → 64*6+x.val∈candidates := by decide +kernel
private theorem block7 : ∀ x : Fin 64, (64*7+x.val).Prime → (64*7+x.val)%8=1 → 64*7+x.val≤800 → 64*7+x.val∈candidates := by decide +kernel
private theorem block8 : ∀ x : Fin 64, (64*8+x.val).Prime → (64*8+x.val)%8=1 → 64*8+x.val≤800 → 64*8+x.val∈candidates := by decide +kernel
private theorem block9 : ∀ x : Fin 64, (64*9+x.val).Prime → (64*9+x.val)%8=1 → 64*9+x.val≤800 → 64*9+x.val∈candidates := by decide +kernel
private theorem block10 : ∀ x : Fin 64, (64*10+x.val).Prime → (64*10+x.val)%8=1 → 64*10+x.val≤800 → 64*10+x.val∈candidates := by decide +kernel
private theorem block11 : ∀ x : Fin 64, (64*11+x.val).Prime → (64*11+x.val)%8=1 → 64*11+x.val≤800 → 64*11+x.val∈candidates := by decide +kernel
private theorem block12 : ∀ x : Fin 64, (64*12+x.val).Prime → (64*12+x.val)%8=1 → 64*12+x.val≤800 → 64*12+x.val∈candidates := by decide +kernel
theorem listed {p : ℕ} (g : Good p) (bound : p≤800) : p∈candidates := by
  let b : Fin 13 := ⟨p/64,by omega⟩
  let j : Fin 64 := ⟨p%64,by omega⟩
  have all : ∀ i : Fin 13, ∀ x : Fin 64, (64*i.val+x.val).Prime → (64*i.val+x.val)%8=1 →
      64*i.val+x.val≤800 → 64*i.val+x.val∈candidates := by
    intro i
    fin_cases i
    · exact block0
    · exact block1
    · exact block2
    · exact block3
    · exact block4
    · exact block5
    · exact block6
    · exact block7
    · exact block8
    · exact block9
    · exact block10
    · exact block11
    · exact block12
  have e : 64*b.val+j.val=p := Nat.div_add_mod _ _
  exact e ▸ all b j (e ▸ g.1) (e ▸ g.2) (e ▸ bound)
def divisors : List ℕ := [4528409, 4935457, 5749553, 6970697, 9820033, 11855273, 12262321, 13076417, 14297561, 15925753, 17146897, 17960993, 20403281, 20810329, 22031473, 22845569, 23252617, 26509001, 28951289, 29358337, 30172433, 30579481, 31393577, 32614721, 34242913, 38720441, 6017201, 7009729, 8498521, 11972369, 14453689, 14949953, 15942481, 17431273, 19416329, 20905121, 21897649, 24875233, 25371497, 26860289, 27852817, 28349081, 32319193, 35296777, 35793041, 36785569, 37281833, 38274361, 39763153, 41748209, 7639817, 9262433, 13048537, 15752897, 16293769, 17375513, 18998129, 21161617, 22784233, 23865977, 27111209, 27652081, 29274697, 30356441, 30897313, 35224289, 38469521, 39010393, 40092137, 40633009, 41714753, 43337369, 10790257, 15200873, 18351313, 18981401, 20241577, 22131841, 24652193, 26542457, 27802633, 31583161, 32213249, 34103513, 35363689, 35993777, 41034481, 44815009, 45445097, 46705273, 47335361, 48595537, 18429377, 22248937, 23012849, 24540673, 26832409, 29888057, 32179793, 33707617, 38291089, 39055001, 41346737, 42874561, 43638473, 49749769, 31343393, 32419561, 34571897, 37800401, 42105073, 45333577, 47485913, 53942921, 55019089, 58247593, 60399929, 61476097, 39138641, 41737057, 45634681, 50831513, 54729137, 57327553, 65122801, 66422009, 43170089, 47201537, 52576801, 56608249, 59295881, 67358777, 68702593, 50335249, 56067377, 60366473, 63232537, 71830729, 73263761, 61303241, 66003809, 69137521, 73520257, 77010833, 82915817, 10713553, 12480737, 15131513, 21316657, 25734617, 26618209, 28385393, 31036169, 34570537, 37221313, 38988497, 44290049, 45173641, 47824417, 49591601, 50475193, 57543929, 13602601, 16491649, 23232761, 28047841, 29010857, 30936889, 33825937, 37678001, 40567049, 42493081, 48271177, 49234193, 52123241, 54049273, 55012289, 19211921, 27064969, 32674289, 33796153, 36039881, 39405473, 43892929, 47258521, 49502249, 56233433, 57355297, 60720889, 62964617, 64086481, 32813281, 39613961, 40974097, 43694369, 47774777, 53215321, 57295729, 60016001, 68176817, 69536953, 55806529, 57722633, 61554841, 67303153, 74967569, 80715881, 84548089, 69685873, 74312321, 81251993, 90504889, 76863817, 84041761, 93612353, 89621297, 16583993, 20106257, 28324873, 34195313, 35369401, 37717577, 41239841, 45936193, 49458457, 51806633, 58851161, 60025249, 63547513, 65895689, 23422753, 32997017, 39835777, 41203529, 43939033, 48042289, 53513297, 57616553, 60352057, 68558569, 69926321, 40005233, 48296473, 49954721, 53271217, 58245961, 64878953, 69853697, 73170193, 68038097, 70374169, 75046313, 82054529, 91398817, 84959489, 90599953, 99060649, 93710681, 102461873, 25528169, 35963041, 43416521, 44907217, 47888609, 52360697, 58323481, 62795569, 65776961, 74721137, 43601209, 52637729, 54445033, 58059641, 63481553, 70710769, 76132681, 79747289, 74153881, 76699937, 81792049, 89430217, 92596297, 98743769, 102134113, 50793161, 61320241, 63425657, 67636489, 73952737, 82374401, 88690649, 86385449, 89351473, 95283521, 104181593, 107869913, 115031401, 104732801, 108328777, 115520729, 25838569, 30100601, 36493649, 51410761, 62065841, 64196857, 68458889, 74851937, 83376001, 32806273, 39773977, 56031953, 67644793, 69967361, 74612497, 81580201, 90870473, 46334633, 65274337, 78802697, 81508369, 86919713, 95036729, 79137913, 95539553, 98819881, 105380537, 39996689, 48491561, 68312929, 82471049, 85302673, 90965921, 99460793, 56490169, 79581041, 96074521, 99373217, 105970609, 96483209, 116479729, 120479033, 61567937, 86734393, 104710433, 108305641, 115496057, 105155857, 126949817, 122501153, 71213617, 86338633, 121630337, 100580057, 141693073, 109620961, 154429529, 133647473]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem table : divs candidates 30071232849=divisors := by decide +kernel
theorem chosen {b : ℕ} (many : 5≤b.primeFactors.card) (pos : 0<b) (top : b≤30071232849)
    (primes : ∀ p∈b.primeFactors,p%8=1) : ∃ D∈divisors,D∣b := by
  obtain ⟨a,c,d,e,f,ha,hc,hd,he,ac,cd,de,ef,dv⟩ := pick many primes
  obtain ⟨ecap,wcap⟩ := bound pos top ha hc hd ac cd de ef dv
  have hit := contains (listed ha (by omega)) (listed hc (by omega)) (listed hd (by omega)) (listed he ecap) ac cd de wcap
  exact ⟨_,table ▸ hit,(dvd_mul_right _ _).trans dv⟩
end PowerfulEuclid.Five

namespace PowerfulEuclid.Divisors
open PowerfulCRT
def rs17 : List ℕ := [399, 4514, 1022, 3891]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr17 : Covers (17^3) rs17 := by
  have h := PowerfulCRT.primeCube (p:=17) (by norm_num) (by decide) (399 : ZMod (17^3)) (by decide +kernel)
  exact (show PowerfulCRT.signs (399 : ZMod (17^3))=rs17 by decide +kernel) ▸ h
def rs41 : List ℕ := [22629, 46292, 42859, 26062]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr41 : Covers (41^3) rs41 := by
  have h := PowerfulCRT.primeCube (p:=41) (by norm_num) (by decide) (22629 : ZMod (41^3)) (by decide +kernel)
  exact (show PowerfulCRT.signs (22629 : ZMod (41^3))=rs41 by decide +kernel) ▸ h
def rs73 : List ℕ := [78453, 310564, 91625, 297392]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr73 : Covers (73^3) rs73 := by
  have h := PowerfulCRT.primeCube (p:=73) (by norm_num) (by decide) (78453 : ZMod (73^3)) (by decide +kernel)
  exact (show PowerfulCRT.signs (78453 : ZMod (73^3))=rs73 by decide +kernel) ▸ h
def rs89 : List ℕ := [40750, 664219, 434728, 270241]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr89 : Covers (89^3) rs89 := by
  have h := PowerfulCRT.primeCube (p:=89) (by norm_num) (by decide) (40750 : ZMod (89^3)) (by decide +kernel)
  exact (show PowerfulCRT.signs (40750 : ZMod (89^3))=rs89 by decide +kernel) ▸ h
def rs97 : List ℕ := [341293, 571380, 520729, 391944]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr97 : Covers (97^3) rs97 := by
  have h := PowerfulCRT.primeCube (p:=97) (by norm_num) (by decide) (341293 : ZMod (97^3)) (by decide +kernel)
  exact (show PowerfulCRT.signs (341293 : ZMod (97^3))=rs97 by decide +kernel) ▸ h
def rs113 : List ℕ := [576595, 866302, 823562, 619335]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr113 : Covers (113^3) rs113 := by
  have h := PowerfulCRT.primeCube (p:=113) (by norm_num) (by decide) (576595 : ZMod (113^3)) (by decide +kernel)
  exact (show PowerfulCRT.signs (576595 : ZMod (113^3))=rs113 by decide +kernel) ▸ h
def rs137 : List ℕ := [578698, 1992655, 913831, 1657522]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr137 : Covers (137^3) rs137 := by
  have h := PowerfulCRT.primeCube (p:=137) (by norm_num) (by decide) (578698 : ZMod (137^3)) (by decide +kernel)
  exact (show PowerfulCRT.signs (578698 : ZMod (137^3))=rs137 by decide +kernel) ▸ h
def rs193 : List ℕ := [1048998, 6140059, 5032466, 2156591]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr193 : Covers (193^3) rs193 := by
  have h := PowerfulCRT.primeCube (p:=193) (by norm_num) (by decide) (1048998 : ZMod (193^3)) (by decide +kernel)
  exact (show PowerfulCRT.signs (1048998 : ZMod (193^3))=rs193 by decide +kernel) ▸ h
def rs233 : List ℕ := [1620736, 11028601, 9388172, 3261165]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr233 : Covers (233^3) rs233 := by
  have h := PowerfulCRT.primeCube (p:=233) (by norm_num) (by decide) (1620736 : ZMod (233^3)) (by decide +kernel)
  exact (show PowerfulCRT.signs (1620736 : ZMod (233^3))=rs233 by decide +kernel) ▸ h
def rs241 : List ℕ := [470221, 13527300, 3493062, 10504459]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr241 : Covers (241^3) rs241 := by
  have h := PowerfulCRT.primeCube (p:=241) (by norm_num) (by decide) (470221 : ZMod (241^3)) (by decide +kernel)
  exact (show PowerfulCRT.signs (470221 : ZMod (241^3))=rs241 by decide +kernel) ▸ h
def rs257 : List ℕ := [2786458, 14188135, 6407014, 10567579]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr257 : Covers (257^3) rs257 := by
  have h := PowerfulCRT.primeCube (p:=257) (by norm_num) (by decide) (2786458 : ZMod (257^3)) (by decide +kernel)
  exact (show PowerfulCRT.signs (2786458 : ZMod (257^3))=rs257 by decide +kernel) ▸ h
def rs281 : List ℕ := [1340430, 20847611, 18216017, 3972024]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr281 : Covers (281^3) rs281 := by
  have h := PowerfulCRT.primeCube (p:=281) (by norm_num) (by decide) (1340430 : ZMod (281^3)) (by decide +kernel)
  exact (show PowerfulCRT.signs (1340430 : ZMod (281^3))=rs281 by decide +kernel) ▸ h
def rs313 : List ℕ := [11806052, 18858245, 13039705, 17624592]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr313 : Covers (313^3) rs313 := by
  have h := PowerfulCRT.primeCube (p:=313) (by norm_num) (by decide) (11806052 : ZMod (313^3)) (by decide +kernel)
  exact (show PowerfulCRT.signs (11806052 : ZMod (313^3))=rs313 by decide +kernel) ▸ h
def rs337 : List ℕ := [2293200, 35979553, 29894822, 8377931]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr337 : Covers (337^3) rs337 := by
  have h := PowerfulCRT.primeCube (p:=337) (by norm_num) (by decide) (2293200 : ZMod (337^3)) (by decide +kernel)
  exact (show PowerfulCRT.signs (2293200 : ZMod (337^3))=rs337 by decide +kernel) ▸ h
def rs353 : List ℕ := [3907241, 40079736, 31706530, 12280447]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr353 : Covers (353^3) rs353 := by
  have h := PowerfulCRT.primeCube (p:=353) (by norm_num) (by decide) (3907241 : ZMod (353^3)) (by decide +kernel)
  exact (show PowerfulCRT.signs (3907241 : ZMod (353^3))=rs353 by decide +kernel) ▸ h
def rs401 : List ℕ := [1622749, 62858452, 26630365, 37850836]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr401 : Covers (401^3) rs401 := by
  have h := PowerfulCRT.primeCube (p:=401) (by norm_num) (by decide) (1622749 : ZMod (401^3)) (by decide +kernel)
  exact (show PowerfulCRT.signs (1622749 : ZMod (401^3))=rs401 by decide +kernel) ▸ h
def rs409 : List ℕ := [4229909, 64188020, 61375292, 7042637]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr409 : Covers (409^3) rs409 := by
  have h := PowerfulCRT.primeCube (p:=409) (by norm_num) (by decide) (4229909 : ZMod (409^3)) (by decide +kernel)
  exact (show PowerfulCRT.signs (4229909 : ZMod (409^3))=rs409 by decide +kernel) ▸ h
def rs433 : List ℕ := [30967875, 50214862, 37219735, 43963002]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr433 : Covers (433^3) rs433 := by
  have h := PowerfulCRT.primeCube (p:=433) (by norm_num) (by decide) (30967875 : ZMod (433^3)) (by decide +kernel)
  exact (show PowerfulCRT.signs (30967875 : ZMod (433^3))=rs433 by decide +kernel) ▸ h
def rs449 : List ℕ := [5424277, 85094572, 25792683, 64726166]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr449 : Covers (449^3) rs449 := by
  have h := PowerfulCRT.primeCube (p:=449) (by norm_num) (by decide) (5424277 : ZMod (449^3)) (by decide +kernel)
  exact (show PowerfulCRT.signs (5424277 : ZMod (449^3))=rs449 by decide +kernel) ▸ h
def rs457 : List ℕ := [30275086, 65168907, 50823257, 44620736]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr457 : Covers (457^3) rs457 := by
  have h := PowerfulCRT.primeCube (p:=457) (by norm_num) (by decide) (30275086 : ZMod (457^3)) (by decide +kernel)
  exact (show PowerfulCRT.signs (30275086 : ZMod (457^3))=rs457 by decide +kernel) ▸ h
def rs521 : List ℕ := [7970573, 133450188, 25215922, 116204839]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr521 : Covers (521^3) rs521 := by
  have h := PowerfulCRT.primeCube (p:=521) (by norm_num) (by decide) (7970573 : ZMod (521^3)) (by decide +kernel)
  exact (show PowerfulCRT.signs (7970573 : ZMod (521^3))=rs521 by decide +kernel) ▸ h
def rs569 : List ℕ := [9022709, 175197300, 117638182, 66581827]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr569 : Covers (569^3) rs569 := by
  have h := PowerfulCRT.primeCube (p:=569) (by norm_num) (by decide) (9022709 : ZMod (569^3)) (by decide +kernel)
  exact (show PowerfulCRT.signs (9022709 : ZMod (569^3))=rs569 by decide +kernel) ▸ h
def rs577 : List ℕ := [41787885, 150312148, 94047963, 98052070]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr577 : Covers (577^3) rs577 := by
  have h := PowerfulCRT.primeCube (p:=577) (by norm_num) (by decide) (41787885 : ZMod (577^3)) (by decide +kernel)
  exact (show PowerfulCRT.signs (41787885 : ZMod (577^3))=rs577 by decide +kernel) ▸ h
def rs593 : List ℕ := [43158148, 165369709, 106115630, 102412227]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr593 : Covers (593^3) rs593 := by
  have h := PowerfulCRT.primeCube (p:=593) (by norm_num) (by decide) (43158148 : ZMod (593^3)) (by decide +kernel)
  exact (show PowerfulCRT.signs (43158148 : ZMod (593^3))=rs593 by decide +kernel) ▸ h
def rs601 : List ℕ := [35876153, 181205648, 125299322, 91782479]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr601 : Covers (601^3) rs601 := by
  have h := PowerfulCRT.primeCube (p:=601) (by norm_num) (by decide) (35876153 : ZMod (601^3)) (by decide +kernel)
  exact (show PowerfulCRT.signs (35876153 : ZMod (601^3))=rs601 by decide +kernel) ▸ h
def rs617 : List ℕ := [9929816, 224955297, 42299808, 192585305]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr617 : Covers (617^3) rs617 := by
  have h := PowerfulCRT.primeCube (p:=617) (by norm_num) (by decide) (9929816 : ZMod (617^3)) (by decide +kernel)
  exact (show PowerfulCRT.signs (9929816 : ZMod (617^3))=rs617 by decide +kernel) ▸ h
def rs641 : List ℕ := [114825217, 148549504, 128356660, 135018061]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr641 : Covers (641^3) rs641 := by
  have h := PowerfulCRT.primeCube (p:=641) (by norm_num) (by decide) (114825217 : ZMod (641^3)) (by decide +kernel)
  exact (show PowerfulCRT.signs (114825217 : ZMod (641^3))=rs641 by decide +kernel) ▸ h
def rs673 : List ℕ := [2986427, 301834790, 143276925, 161544292]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr673 : Covers (673^3) rs673 := by
  have h := PowerfulCRT.primeCube (p:=673) (by norm_num) (by decide) (2986427 : ZMod (673^3)) (by decide +kernel)
  exact (show PowerfulCRT.signs (2986427 : ZMod (673^3))=rs673 by decide +kernel) ▸ h
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co697 : (17^3).Coprime (41^3) := by decide +kernel
def rs697 : List ℕ := combine (17^3) (41^3) co697 rs17 rs41
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr697 : Covers (697^3) rs697 := PowerfulCRT.product (m:=17^3) (n:=41^3) (by decide) (by decide) co697 rr17 rr41
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co50881 : (697^3).Coprime (73^3) := by decide +kernel
def rs50881 : List ℕ := combine (697^3) (73^3) co50881 rs697 rs73
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr50881 : Covers (50881^3) rs50881 := PowerfulCRT.product (m:=697^3) (n:=73^3) (by decide) (by decide) co50881 rr697 rr73
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co4528409 : (50881^3).Coprime (89^3) := by decide +kernel
def rs4528409 : List ℕ := combine (50881^3) (89^3) co4528409 rs50881 rs89
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr4528409 : Covers (4528409^3) rs4528409 := PowerfulCRT.product (m:=50881^3) (n:=89^3) (by decide) (by decide) co4528409 rr50881 rr89
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co4935457 : (50881^3).Coprime (97^3) := by decide +kernel
def rs4935457 : List ℕ := combine (50881^3) (97^3) co4935457 rs50881 rs97
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr4935457 : Covers (4935457^3) rs4935457 := PowerfulCRT.product (m:=50881^3) (n:=97^3) (by decide) (by decide) co4935457 rr50881 rr97
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co5749553 : (50881^3).Coprime (113^3) := by decide +kernel
def rs5749553 : List ℕ := combine (50881^3) (113^3) co5749553 rs50881 rs113
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr5749553 : Covers (5749553^3) rs5749553 := PowerfulCRT.product (m:=50881^3) (n:=113^3) (by decide) (by decide) co5749553 rr50881 rr113
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co6970697 : (50881^3).Coprime (137^3) := by decide +kernel
def rs6970697 : List ℕ := combine (50881^3) (137^3) co6970697 rs50881 rs137
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr6970697 : Covers (6970697^3) rs6970697 := PowerfulCRT.product (m:=50881^3) (n:=137^3) (by decide) (by decide) co6970697 rr50881 rr137
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co9820033 : (50881^3).Coprime (193^3) := by decide +kernel
def rs9820033 : List ℕ := combine (50881^3) (193^3) co9820033 rs50881 rs193
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr9820033 : Covers (9820033^3) rs9820033 := PowerfulCRT.product (m:=50881^3) (n:=193^3) (by decide) (by decide) co9820033 rr50881 rr193
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co11855273 : (50881^3).Coprime (233^3) := by decide +kernel
def rs11855273 : List ℕ := combine (50881^3) (233^3) co11855273 rs50881 rs233
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr11855273 : Covers (11855273^3) rs11855273 := PowerfulCRT.product (m:=50881^3) (n:=233^3) (by decide) (by decide) co11855273 rr50881 rr233
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co12262321 : (50881^3).Coprime (241^3) := by decide +kernel
def rs12262321 : List ℕ := combine (50881^3) (241^3) co12262321 rs50881 rs241
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr12262321 : Covers (12262321^3) rs12262321 := PowerfulCRT.product (m:=50881^3) (n:=241^3) (by decide) (by decide) co12262321 rr50881 rr241
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co13076417 : (50881^3).Coprime (257^3) := by decide +kernel
def rs13076417 : List ℕ := combine (50881^3) (257^3) co13076417 rs50881 rs257
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr13076417 : Covers (13076417^3) rs13076417 := PowerfulCRT.product (m:=50881^3) (n:=257^3) (by decide) (by decide) co13076417 rr50881 rr257
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co14297561 : (50881^3).Coprime (281^3) := by decide +kernel
def rs14297561 : List ℕ := combine (50881^3) (281^3) co14297561 rs50881 rs281
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr14297561 : Covers (14297561^3) rs14297561 := PowerfulCRT.product (m:=50881^3) (n:=281^3) (by decide) (by decide) co14297561 rr50881 rr281
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co15925753 : (50881^3).Coprime (313^3) := by decide +kernel
def rs15925753 : List ℕ := combine (50881^3) (313^3) co15925753 rs50881 rs313
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr15925753 : Covers (15925753^3) rs15925753 := PowerfulCRT.product (m:=50881^3) (n:=313^3) (by decide) (by decide) co15925753 rr50881 rr313
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co17146897 : (50881^3).Coprime (337^3) := by decide +kernel
def rs17146897 : List ℕ := combine (50881^3) (337^3) co17146897 rs50881 rs337
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr17146897 : Covers (17146897^3) rs17146897 := PowerfulCRT.product (m:=50881^3) (n:=337^3) (by decide) (by decide) co17146897 rr50881 rr337
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co17960993 : (50881^3).Coprime (353^3) := by decide +kernel
def rs17960993 : List ℕ := combine (50881^3) (353^3) co17960993 rs50881 rs353
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr17960993 : Covers (17960993^3) rs17960993 := PowerfulCRT.product (m:=50881^3) (n:=353^3) (by decide) (by decide) co17960993 rr50881 rr353
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co20403281 : (50881^3).Coprime (401^3) := by decide +kernel
def rs20403281 : List ℕ := combine (50881^3) (401^3) co20403281 rs50881 rs401
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr20403281 : Covers (20403281^3) rs20403281 := PowerfulCRT.product (m:=50881^3) (n:=401^3) (by decide) (by decide) co20403281 rr50881 rr401
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co20810329 : (50881^3).Coprime (409^3) := by decide +kernel
def rs20810329 : List ℕ := combine (50881^3) (409^3) co20810329 rs50881 rs409
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr20810329 : Covers (20810329^3) rs20810329 := PowerfulCRT.product (m:=50881^3) (n:=409^3) (by decide) (by decide) co20810329 rr50881 rr409
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co22031473 : (50881^3).Coprime (433^3) := by decide +kernel
def rs22031473 : List ℕ := combine (50881^3) (433^3) co22031473 rs50881 rs433
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr22031473 : Covers (22031473^3) rs22031473 := PowerfulCRT.product (m:=50881^3) (n:=433^3) (by decide) (by decide) co22031473 rr50881 rr433
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co22845569 : (50881^3).Coprime (449^3) := by decide +kernel
def rs22845569 : List ℕ := combine (50881^3) (449^3) co22845569 rs50881 rs449
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr22845569 : Covers (22845569^3) rs22845569 := PowerfulCRT.product (m:=50881^3) (n:=449^3) (by decide) (by decide) co22845569 rr50881 rr449
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co23252617 : (50881^3).Coprime (457^3) := by decide +kernel
def rs23252617 : List ℕ := combine (50881^3) (457^3) co23252617 rs50881 rs457
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr23252617 : Covers (23252617^3) rs23252617 := PowerfulCRT.product (m:=50881^3) (n:=457^3) (by decide) (by decide) co23252617 rr50881 rr457
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co26509001 : (50881^3).Coprime (521^3) := by decide +kernel
def rs26509001 : List ℕ := combine (50881^3) (521^3) co26509001 rs50881 rs521
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr26509001 : Covers (26509001^3) rs26509001 := PowerfulCRT.product (m:=50881^3) (n:=521^3) (by decide) (by decide) co26509001 rr50881 rr521
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co28951289 : (50881^3).Coprime (569^3) := by decide +kernel
def rs28951289 : List ℕ := combine (50881^3) (569^3) co28951289 rs50881 rs569
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr28951289 : Covers (28951289^3) rs28951289 := PowerfulCRT.product (m:=50881^3) (n:=569^3) (by decide) (by decide) co28951289 rr50881 rr569
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co29358337 : (50881^3).Coprime (577^3) := by decide +kernel
def rs29358337 : List ℕ := combine (50881^3) (577^3) co29358337 rs50881 rs577
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr29358337 : Covers (29358337^3) rs29358337 := PowerfulCRT.product (m:=50881^3) (n:=577^3) (by decide) (by decide) co29358337 rr50881 rr577
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co30172433 : (50881^3).Coprime (593^3) := by decide +kernel
def rs30172433 : List ℕ := combine (50881^3) (593^3) co30172433 rs50881 rs593
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr30172433 : Covers (30172433^3) rs30172433 := PowerfulCRT.product (m:=50881^3) (n:=593^3) (by decide) (by decide) co30172433 rr50881 rr593
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co30579481 : (50881^3).Coprime (601^3) := by decide +kernel
def rs30579481 : List ℕ := combine (50881^3) (601^3) co30579481 rs50881 rs601
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr30579481 : Covers (30579481^3) rs30579481 := PowerfulCRT.product (m:=50881^3) (n:=601^3) (by decide) (by decide) co30579481 rr50881 rr601
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co31393577 : (50881^3).Coprime (617^3) := by decide +kernel
def rs31393577 : List ℕ := combine (50881^3) (617^3) co31393577 rs50881 rs617
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr31393577 : Covers (31393577^3) rs31393577 := PowerfulCRT.product (m:=50881^3) (n:=617^3) (by decide) (by decide) co31393577 rr50881 rr617
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co32614721 : (50881^3).Coprime (641^3) := by decide +kernel
def rs32614721 : List ℕ := combine (50881^3) (641^3) co32614721 rs50881 rs641
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr32614721 : Covers (32614721^3) rs32614721 := PowerfulCRT.product (m:=50881^3) (n:=641^3) (by decide) (by decide) co32614721 rr50881 rr641
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co34242913 : (50881^3).Coprime (673^3) := by decide +kernel
def rs34242913 : List ℕ := combine (50881^3) (673^3) co34242913 rs50881 rs673
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr34242913 : Covers (34242913^3) rs34242913 := PowerfulCRT.product (m:=50881^3) (n:=673^3) (by decide) (by decide) co34242913 rr50881 rr673
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co62033 : (697^3).Coprime (89^3) := by decide +kernel
def rs62033 : List ℕ := combine (697^3) (89^3) co62033 rs697 rs89
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr62033 : Covers (62033^3) rs62033 := PowerfulCRT.product (m:=697^3) (n:=89^3) (by decide) (by decide) co62033 rr697 rr89
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co6017201 : (62033^3).Coprime (97^3) := by decide +kernel
def rs6017201 : List ℕ := combine (62033^3) (97^3) co6017201 rs62033 rs97
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr6017201 : Covers (6017201^3) rs6017201 := PowerfulCRT.product (m:=62033^3) (n:=97^3) (by decide) (by decide) co6017201 rr62033 rr97
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co7009729 : (62033^3).Coprime (113^3) := by decide +kernel
def rs7009729 : List ℕ := combine (62033^3) (113^3) co7009729 rs62033 rs113
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr7009729 : Covers (7009729^3) rs7009729 := PowerfulCRT.product (m:=62033^3) (n:=113^3) (by decide) (by decide) co7009729 rr62033 rr113
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co8498521 : (62033^3).Coprime (137^3) := by decide +kernel
def rs8498521 : List ℕ := combine (62033^3) (137^3) co8498521 rs62033 rs137
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr8498521 : Covers (8498521^3) rs8498521 := PowerfulCRT.product (m:=62033^3) (n:=137^3) (by decide) (by decide) co8498521 rr62033 rr137
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co11972369 : (62033^3).Coprime (193^3) := by decide +kernel
def rs11972369 : List ℕ := combine (62033^3) (193^3) co11972369 rs62033 rs193
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr11972369 : Covers (11972369^3) rs11972369 := PowerfulCRT.product (m:=62033^3) (n:=193^3) (by decide) (by decide) co11972369 rr62033 rr193
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co14453689 : (62033^3).Coprime (233^3) := by decide +kernel
def rs14453689 : List ℕ := combine (62033^3) (233^3) co14453689 rs62033 rs233
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr14453689 : Covers (14453689^3) rs14453689 := PowerfulCRT.product (m:=62033^3) (n:=233^3) (by decide) (by decide) co14453689 rr62033 rr233
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co14949953 : (62033^3).Coprime (241^3) := by decide +kernel
def rs14949953 : List ℕ := combine (62033^3) (241^3) co14949953 rs62033 rs241
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr14949953 : Covers (14949953^3) rs14949953 := PowerfulCRT.product (m:=62033^3) (n:=241^3) (by decide) (by decide) co14949953 rr62033 rr241
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co15942481 : (62033^3).Coprime (257^3) := by decide +kernel
def rs15942481 : List ℕ := combine (62033^3) (257^3) co15942481 rs62033 rs257
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr15942481 : Covers (15942481^3) rs15942481 := PowerfulCRT.product (m:=62033^3) (n:=257^3) (by decide) (by decide) co15942481 rr62033 rr257
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co17431273 : (62033^3).Coprime (281^3) := by decide +kernel
def rs17431273 : List ℕ := combine (62033^3) (281^3) co17431273 rs62033 rs281
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr17431273 : Covers (17431273^3) rs17431273 := PowerfulCRT.product (m:=62033^3) (n:=281^3) (by decide) (by decide) co17431273 rr62033 rr281
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co19416329 : (62033^3).Coprime (313^3) := by decide +kernel
def rs19416329 : List ℕ := combine (62033^3) (313^3) co19416329 rs62033 rs313
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr19416329 : Covers (19416329^3) rs19416329 := PowerfulCRT.product (m:=62033^3) (n:=313^3) (by decide) (by decide) co19416329 rr62033 rr313
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co20905121 : (62033^3).Coprime (337^3) := by decide +kernel
def rs20905121 : List ℕ := combine (62033^3) (337^3) co20905121 rs62033 rs337
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr20905121 : Covers (20905121^3) rs20905121 := PowerfulCRT.product (m:=62033^3) (n:=337^3) (by decide) (by decide) co20905121 rr62033 rr337
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co21897649 : (62033^3).Coprime (353^3) := by decide +kernel
def rs21897649 : List ℕ := combine (62033^3) (353^3) co21897649 rs62033 rs353
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr21897649 : Covers (21897649^3) rs21897649 := PowerfulCRT.product (m:=62033^3) (n:=353^3) (by decide) (by decide) co21897649 rr62033 rr353
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co24875233 : (62033^3).Coprime (401^3) := by decide +kernel
def rs24875233 : List ℕ := combine (62033^3) (401^3) co24875233 rs62033 rs401
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr24875233 : Covers (24875233^3) rs24875233 := PowerfulCRT.product (m:=62033^3) (n:=401^3) (by decide) (by decide) co24875233 rr62033 rr401
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co25371497 : (62033^3).Coprime (409^3) := by decide +kernel
def rs25371497 : List ℕ := combine (62033^3) (409^3) co25371497 rs62033 rs409
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr25371497 : Covers (25371497^3) rs25371497 := PowerfulCRT.product (m:=62033^3) (n:=409^3) (by decide) (by decide) co25371497 rr62033 rr409
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co26860289 : (62033^3).Coprime (433^3) := by decide +kernel
def rs26860289 : List ℕ := combine (62033^3) (433^3) co26860289 rs62033 rs433
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr26860289 : Covers (26860289^3) rs26860289 := PowerfulCRT.product (m:=62033^3) (n:=433^3) (by decide) (by decide) co26860289 rr62033 rr433
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co27852817 : (62033^3).Coprime (449^3) := by decide +kernel
def rs27852817 : List ℕ := combine (62033^3) (449^3) co27852817 rs62033 rs449
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr27852817 : Covers (27852817^3) rs27852817 := PowerfulCRT.product (m:=62033^3) (n:=449^3) (by decide) (by decide) co27852817 rr62033 rr449
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co28349081 : (62033^3).Coprime (457^3) := by decide +kernel
def rs28349081 : List ℕ := combine (62033^3) (457^3) co28349081 rs62033 rs457
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr28349081 : Covers (28349081^3) rs28349081 := PowerfulCRT.product (m:=62033^3) (n:=457^3) (by decide) (by decide) co28349081 rr62033 rr457
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co32319193 : (62033^3).Coprime (521^3) := by decide +kernel
def rs32319193 : List ℕ := combine (62033^3) (521^3) co32319193 rs62033 rs521
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr32319193 : Covers (32319193^3) rs32319193 := PowerfulCRT.product (m:=62033^3) (n:=521^3) (by decide) (by decide) co32319193 rr62033 rr521
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co35296777 : (62033^3).Coprime (569^3) := by decide +kernel
def rs35296777 : List ℕ := combine (62033^3) (569^3) co35296777 rs62033 rs569
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr35296777 : Covers (35296777^3) rs35296777 := PowerfulCRT.product (m:=62033^3) (n:=569^3) (by decide) (by decide) co35296777 rr62033 rr569
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co35793041 : (62033^3).Coprime (577^3) := by decide +kernel
def rs35793041 : List ℕ := combine (62033^3) (577^3) co35793041 rs62033 rs577
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr35793041 : Covers (35793041^3) rs35793041 := PowerfulCRT.product (m:=62033^3) (n:=577^3) (by decide) (by decide) co35793041 rr62033 rr577
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co36785569 : (62033^3).Coprime (593^3) := by decide +kernel
def rs36785569 : List ℕ := combine (62033^3) (593^3) co36785569 rs62033 rs593
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr36785569 : Covers (36785569^3) rs36785569 := PowerfulCRT.product (m:=62033^3) (n:=593^3) (by decide) (by decide) co36785569 rr62033 rr593
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co37281833 : (62033^3).Coprime (601^3) := by decide +kernel
def rs37281833 : List ℕ := combine (62033^3) (601^3) co37281833 rs62033 rs601
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr37281833 : Covers (37281833^3) rs37281833 := PowerfulCRT.product (m:=62033^3) (n:=601^3) (by decide) (by decide) co37281833 rr62033 rr601
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co38274361 : (62033^3).Coprime (617^3) := by decide +kernel
def rs38274361 : List ℕ := combine (62033^3) (617^3) co38274361 rs62033 rs617
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr38274361 : Covers (38274361^3) rs38274361 := PowerfulCRT.product (m:=62033^3) (n:=617^3) (by decide) (by decide) co38274361 rr62033 rr617
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co39763153 : (62033^3).Coprime (641^3) := by decide +kernel
def rs39763153 : List ℕ := combine (62033^3) (641^3) co39763153 rs62033 rs641
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr39763153 : Covers (39763153^3) rs39763153 := PowerfulCRT.product (m:=62033^3) (n:=641^3) (by decide) (by decide) co39763153 rr62033 rr641
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co41748209 : (62033^3).Coprime (673^3) := by decide +kernel
def rs41748209 : List ℕ := combine (62033^3) (673^3) co41748209 rs62033 rs673
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr41748209 : Covers (41748209^3) rs41748209 := PowerfulCRT.product (m:=62033^3) (n:=673^3) (by decide) (by decide) co41748209 rr62033 rr673
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co67609 : (697^3).Coprime (97^3) := by decide +kernel
def rs67609 : List ℕ := combine (697^3) (97^3) co67609 rs697 rs97
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr67609 : Covers (67609^3) rs67609 := PowerfulCRT.product (m:=697^3) (n:=97^3) (by decide) (by decide) co67609 rr697 rr97
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co7639817 : (67609^3).Coprime (113^3) := by decide +kernel
def rs7639817 : List ℕ := combine (67609^3) (113^3) co7639817 rs67609 rs113
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr7639817 : Covers (7639817^3) rs7639817 := PowerfulCRT.product (m:=67609^3) (n:=113^3) (by decide) (by decide) co7639817 rr67609 rr113
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co9262433 : (67609^3).Coprime (137^3) := by decide +kernel
def rs9262433 : List ℕ := combine (67609^3) (137^3) co9262433 rs67609 rs137
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr9262433 : Covers (9262433^3) rs9262433 := PowerfulCRT.product (m:=67609^3) (n:=137^3) (by decide) (by decide) co9262433 rr67609 rr137
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co13048537 : (67609^3).Coprime (193^3) := by decide +kernel
def rs13048537 : List ℕ := combine (67609^3) (193^3) co13048537 rs67609 rs193
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr13048537 : Covers (13048537^3) rs13048537 := PowerfulCRT.product (m:=67609^3) (n:=193^3) (by decide) (by decide) co13048537 rr67609 rr193
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co15752897 : (67609^3).Coprime (233^3) := by decide +kernel
def rs15752897 : List ℕ := combine (67609^3) (233^3) co15752897 rs67609 rs233
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr15752897 : Covers (15752897^3) rs15752897 := PowerfulCRT.product (m:=67609^3) (n:=233^3) (by decide) (by decide) co15752897 rr67609 rr233
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co16293769 : (67609^3).Coprime (241^3) := by decide +kernel
def rs16293769 : List ℕ := combine (67609^3) (241^3) co16293769 rs67609 rs241
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr16293769 : Covers (16293769^3) rs16293769 := PowerfulCRT.product (m:=67609^3) (n:=241^3) (by decide) (by decide) co16293769 rr67609 rr241
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co17375513 : (67609^3).Coprime (257^3) := by decide +kernel
def rs17375513 : List ℕ := combine (67609^3) (257^3) co17375513 rs67609 rs257
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr17375513 : Covers (17375513^3) rs17375513 := PowerfulCRT.product (m:=67609^3) (n:=257^3) (by decide) (by decide) co17375513 rr67609 rr257
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co18998129 : (67609^3).Coprime (281^3) := by decide +kernel
def rs18998129 : List ℕ := combine (67609^3) (281^3) co18998129 rs67609 rs281
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr18998129 : Covers (18998129^3) rs18998129 := PowerfulCRT.product (m:=67609^3) (n:=281^3) (by decide) (by decide) co18998129 rr67609 rr281
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co21161617 : (67609^3).Coprime (313^3) := by decide +kernel
def rs21161617 : List ℕ := combine (67609^3) (313^3) co21161617 rs67609 rs313
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr21161617 : Covers (21161617^3) rs21161617 := PowerfulCRT.product (m:=67609^3) (n:=313^3) (by decide) (by decide) co21161617 rr67609 rr313
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co22784233 : (67609^3).Coprime (337^3) := by decide +kernel
def rs22784233 : List ℕ := combine (67609^3) (337^3) co22784233 rs67609 rs337
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr22784233 : Covers (22784233^3) rs22784233 := PowerfulCRT.product (m:=67609^3) (n:=337^3) (by decide) (by decide) co22784233 rr67609 rr337
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co23865977 : (67609^3).Coprime (353^3) := by decide +kernel
def rs23865977 : List ℕ := combine (67609^3) (353^3) co23865977 rs67609 rs353
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr23865977 : Covers (23865977^3) rs23865977 := PowerfulCRT.product (m:=67609^3) (n:=353^3) (by decide) (by decide) co23865977 rr67609 rr353
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co27111209 : (67609^3).Coprime (401^3) := by decide +kernel
def rs27111209 : List ℕ := combine (67609^3) (401^3) co27111209 rs67609 rs401
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr27111209 : Covers (27111209^3) rs27111209 := PowerfulCRT.product (m:=67609^3) (n:=401^3) (by decide) (by decide) co27111209 rr67609 rr401
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co27652081 : (67609^3).Coprime (409^3) := by decide +kernel
def rs27652081 : List ℕ := combine (67609^3) (409^3) co27652081 rs67609 rs409
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr27652081 : Covers (27652081^3) rs27652081 := PowerfulCRT.product (m:=67609^3) (n:=409^3) (by decide) (by decide) co27652081 rr67609 rr409
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co29274697 : (67609^3).Coprime (433^3) := by decide +kernel
def rs29274697 : List ℕ := combine (67609^3) (433^3) co29274697 rs67609 rs433
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr29274697 : Covers (29274697^3) rs29274697 := PowerfulCRT.product (m:=67609^3) (n:=433^3) (by decide) (by decide) co29274697 rr67609 rr433
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co30356441 : (67609^3).Coprime (449^3) := by decide +kernel
def rs30356441 : List ℕ := combine (67609^3) (449^3) co30356441 rs67609 rs449
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr30356441 : Covers (30356441^3) rs30356441 := PowerfulCRT.product (m:=67609^3) (n:=449^3) (by decide) (by decide) co30356441 rr67609 rr449
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co30897313 : (67609^3).Coprime (457^3) := by decide +kernel
def rs30897313 : List ℕ := combine (67609^3) (457^3) co30897313 rs67609 rs457
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr30897313 : Covers (30897313^3) rs30897313 := PowerfulCRT.product (m:=67609^3) (n:=457^3) (by decide) (by decide) co30897313 rr67609 rr457
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co35224289 : (67609^3).Coprime (521^3) := by decide +kernel
def rs35224289 : List ℕ := combine (67609^3) (521^3) co35224289 rs67609 rs521
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr35224289 : Covers (35224289^3) rs35224289 := PowerfulCRT.product (m:=67609^3) (n:=521^3) (by decide) (by decide) co35224289 rr67609 rr521
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co38469521 : (67609^3).Coprime (569^3) := by decide +kernel
def rs38469521 : List ℕ := combine (67609^3) (569^3) co38469521 rs67609 rs569
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr38469521 : Covers (38469521^3) rs38469521 := PowerfulCRT.product (m:=67609^3) (n:=569^3) (by decide) (by decide) co38469521 rr67609 rr569
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co39010393 : (67609^3).Coprime (577^3) := by decide +kernel
def rs39010393 : List ℕ := combine (67609^3) (577^3) co39010393 rs67609 rs577
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr39010393 : Covers (39010393^3) rs39010393 := PowerfulCRT.product (m:=67609^3) (n:=577^3) (by decide) (by decide) co39010393 rr67609 rr577
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co40092137 : (67609^3).Coprime (593^3) := by decide +kernel
def rs40092137 : List ℕ := combine (67609^3) (593^3) co40092137 rs67609 rs593
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr40092137 : Covers (40092137^3) rs40092137 := PowerfulCRT.product (m:=67609^3) (n:=593^3) (by decide) (by decide) co40092137 rr67609 rr593
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co40633009 : (67609^3).Coprime (601^3) := by decide +kernel
def rs40633009 : List ℕ := combine (67609^3) (601^3) co40633009 rs67609 rs601
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr40633009 : Covers (40633009^3) rs40633009 := PowerfulCRT.product (m:=67609^3) (n:=601^3) (by decide) (by decide) co40633009 rr67609 rr601
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co41714753 : (67609^3).Coprime (617^3) := by decide +kernel
def rs41714753 : List ℕ := combine (67609^3) (617^3) co41714753 rs67609 rs617
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr41714753 : Covers (41714753^3) rs41714753 := PowerfulCRT.product (m:=67609^3) (n:=617^3) (by decide) (by decide) co41714753 rr67609 rr617
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co43337369 : (67609^3).Coprime (641^3) := by decide +kernel
def rs43337369 : List ℕ := combine (67609^3) (641^3) co43337369 rs67609 rs641
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr43337369 : Covers (43337369^3) rs43337369 := PowerfulCRT.product (m:=67609^3) (n:=641^3) (by decide) (by decide) co43337369 rr67609 rr641
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co78761 : (697^3).Coprime (113^3) := by decide +kernel
def rs78761 : List ℕ := combine (697^3) (113^3) co78761 rs697 rs113
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr78761 : Covers (78761^3) rs78761 := PowerfulCRT.product (m:=697^3) (n:=113^3) (by decide) (by decide) co78761 rr697 rr113
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co10790257 : (78761^3).Coprime (137^3) := by decide +kernel
def rs10790257 : List ℕ := combine (78761^3) (137^3) co10790257 rs78761 rs137
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr10790257 : Covers (10790257^3) rs10790257 := PowerfulCRT.product (m:=78761^3) (n:=137^3) (by decide) (by decide) co10790257 rr78761 rr137
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co15200873 : (78761^3).Coprime (193^3) := by decide +kernel
def rs15200873 : List ℕ := combine (78761^3) (193^3) co15200873 rs78761 rs193
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr15200873 : Covers (15200873^3) rs15200873 := PowerfulCRT.product (m:=78761^3) (n:=193^3) (by decide) (by decide) co15200873 rr78761 rr193
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co18351313 : (78761^3).Coprime (233^3) := by decide +kernel
def rs18351313 : List ℕ := combine (78761^3) (233^3) co18351313 rs78761 rs233
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr18351313 : Covers (18351313^3) rs18351313 := PowerfulCRT.product (m:=78761^3) (n:=233^3) (by decide) (by decide) co18351313 rr78761 rr233
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co18981401 : (78761^3).Coprime (241^3) := by decide +kernel
def rs18981401 : List ℕ := combine (78761^3) (241^3) co18981401 rs78761 rs241
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr18981401 : Covers (18981401^3) rs18981401 := PowerfulCRT.product (m:=78761^3) (n:=241^3) (by decide) (by decide) co18981401 rr78761 rr241
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co20241577 : (78761^3).Coprime (257^3) := by decide +kernel
def rs20241577 : List ℕ := combine (78761^3) (257^3) co20241577 rs78761 rs257
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr20241577 : Covers (20241577^3) rs20241577 := PowerfulCRT.product (m:=78761^3) (n:=257^3) (by decide) (by decide) co20241577 rr78761 rr257
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co22131841 : (78761^3).Coprime (281^3) := by decide +kernel
def rs22131841 : List ℕ := combine (78761^3) (281^3) co22131841 rs78761 rs281
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr22131841 : Covers (22131841^3) rs22131841 := PowerfulCRT.product (m:=78761^3) (n:=281^3) (by decide) (by decide) co22131841 rr78761 rr281
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co24652193 : (78761^3).Coprime (313^3) := by decide +kernel
def rs24652193 : List ℕ := combine (78761^3) (313^3) co24652193 rs78761 rs313
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr24652193 : Covers (24652193^3) rs24652193 := PowerfulCRT.product (m:=78761^3) (n:=313^3) (by decide) (by decide) co24652193 rr78761 rr313
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co26542457 : (78761^3).Coprime (337^3) := by decide +kernel
def rs26542457 : List ℕ := combine (78761^3) (337^3) co26542457 rs78761 rs337
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr26542457 : Covers (26542457^3) rs26542457 := PowerfulCRT.product (m:=78761^3) (n:=337^3) (by decide) (by decide) co26542457 rr78761 rr337
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co27802633 : (78761^3).Coprime (353^3) := by decide +kernel
def rs27802633 : List ℕ := combine (78761^3) (353^3) co27802633 rs78761 rs353
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr27802633 : Covers (27802633^3) rs27802633 := PowerfulCRT.product (m:=78761^3) (n:=353^3) (by decide) (by decide) co27802633 rr78761 rr353
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co31583161 : (78761^3).Coprime (401^3) := by decide +kernel
def rs31583161 : List ℕ := combine (78761^3) (401^3) co31583161 rs78761 rs401
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr31583161 : Covers (31583161^3) rs31583161 := PowerfulCRT.product (m:=78761^3) (n:=401^3) (by decide) (by decide) co31583161 rr78761 rr401
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co32213249 : (78761^3).Coprime (409^3) := by decide +kernel
def rs32213249 : List ℕ := combine (78761^3) (409^3) co32213249 rs78761 rs409
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr32213249 : Covers (32213249^3) rs32213249 := PowerfulCRT.product (m:=78761^3) (n:=409^3) (by decide) (by decide) co32213249 rr78761 rr409
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co34103513 : (78761^3).Coprime (433^3) := by decide +kernel
def rs34103513 : List ℕ := combine (78761^3) (433^3) co34103513 rs78761 rs433
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr34103513 : Covers (34103513^3) rs34103513 := PowerfulCRT.product (m:=78761^3) (n:=433^3) (by decide) (by decide) co34103513 rr78761 rr433
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co35363689 : (78761^3).Coprime (449^3) := by decide +kernel
def rs35363689 : List ℕ := combine (78761^3) (449^3) co35363689 rs78761 rs449
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr35363689 : Covers (35363689^3) rs35363689 := PowerfulCRT.product (m:=78761^3) (n:=449^3) (by decide) (by decide) co35363689 rr78761 rr449
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co35993777 : (78761^3).Coprime (457^3) := by decide +kernel
def rs35993777 : List ℕ := combine (78761^3) (457^3) co35993777 rs78761 rs457
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr35993777 : Covers (35993777^3) rs35993777 := PowerfulCRT.product (m:=78761^3) (n:=457^3) (by decide) (by decide) co35993777 rr78761 rr457
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co41034481 : (78761^3).Coprime (521^3) := by decide +kernel
def rs41034481 : List ℕ := combine (78761^3) (521^3) co41034481 rs78761 rs521
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr41034481 : Covers (41034481^3) rs41034481 := PowerfulCRT.product (m:=78761^3) (n:=521^3) (by decide) (by decide) co41034481 rr78761 rr521
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co44815009 : (78761^3).Coprime (569^3) := by decide +kernel
def rs44815009 : List ℕ := combine (78761^3) (569^3) co44815009 rs78761 rs569
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr44815009 : Covers (44815009^3) rs44815009 := PowerfulCRT.product (m:=78761^3) (n:=569^3) (by decide) (by decide) co44815009 rr78761 rr569
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co45445097 : (78761^3).Coprime (577^3) := by decide +kernel
def rs45445097 : List ℕ := combine (78761^3) (577^3) co45445097 rs78761 rs577
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr45445097 : Covers (45445097^3) rs45445097 := PowerfulCRT.product (m:=78761^3) (n:=577^3) (by decide) (by decide) co45445097 rr78761 rr577
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co46705273 : (78761^3).Coprime (593^3) := by decide +kernel
def rs46705273 : List ℕ := combine (78761^3) (593^3) co46705273 rs78761 rs593
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr46705273 : Covers (46705273^3) rs46705273 := PowerfulCRT.product (m:=78761^3) (n:=593^3) (by decide) (by decide) co46705273 rr78761 rr593
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co47335361 : (78761^3).Coprime (601^3) := by decide +kernel
def rs47335361 : List ℕ := combine (78761^3) (601^3) co47335361 rs78761 rs601
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr47335361 : Covers (47335361^3) rs47335361 := PowerfulCRT.product (m:=78761^3) (n:=601^3) (by decide) (by decide) co47335361 rr78761 rr601
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co95489 : (697^3).Coprime (137^3) := by decide +kernel
def rs95489 : List ℕ := combine (697^3) (137^3) co95489 rs697 rs137
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr95489 : Covers (95489^3) rs95489 := PowerfulCRT.product (m:=697^3) (n:=137^3) (by decide) (by decide) co95489 rr697 rr137
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co18429377 : (95489^3).Coprime (193^3) := by decide +kernel
def rs18429377 : List ℕ := combine (95489^3) (193^3) co18429377 rs95489 rs193
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr18429377 : Covers (18429377^3) rs18429377 := PowerfulCRT.product (m:=95489^3) (n:=193^3) (by decide) (by decide) co18429377 rr95489 rr193
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co22248937 : (95489^3).Coprime (233^3) := by decide +kernel
def rs22248937 : List ℕ := combine (95489^3) (233^3) co22248937 rs95489 rs233
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr22248937 : Covers (22248937^3) rs22248937 := PowerfulCRT.product (m:=95489^3) (n:=233^3) (by decide) (by decide) co22248937 rr95489 rr233
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co23012849 : (95489^3).Coprime (241^3) := by decide +kernel
def rs23012849 : List ℕ := combine (95489^3) (241^3) co23012849 rs95489 rs241
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr23012849 : Covers (23012849^3) rs23012849 := PowerfulCRT.product (m:=95489^3) (n:=241^3) (by decide) (by decide) co23012849 rr95489 rr241
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co24540673 : (95489^3).Coprime (257^3) := by decide +kernel
def rs24540673 : List ℕ := combine (95489^3) (257^3) co24540673 rs95489 rs257
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr24540673 : Covers (24540673^3) rs24540673 := PowerfulCRT.product (m:=95489^3) (n:=257^3) (by decide) (by decide) co24540673 rr95489 rr257
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co26832409 : (95489^3).Coprime (281^3) := by decide +kernel
def rs26832409 : List ℕ := combine (95489^3) (281^3) co26832409 rs95489 rs281
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr26832409 : Covers (26832409^3) rs26832409 := PowerfulCRT.product (m:=95489^3) (n:=281^3) (by decide) (by decide) co26832409 rr95489 rr281
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co29888057 : (95489^3).Coprime (313^3) := by decide +kernel
def rs29888057 : List ℕ := combine (95489^3) (313^3) co29888057 rs95489 rs313
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr29888057 : Covers (29888057^3) rs29888057 := PowerfulCRT.product (m:=95489^3) (n:=313^3) (by decide) (by decide) co29888057 rr95489 rr313
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co32179793 : (95489^3).Coprime (337^3) := by decide +kernel
def rs32179793 : List ℕ := combine (95489^3) (337^3) co32179793 rs95489 rs337
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr32179793 : Covers (32179793^3) rs32179793 := PowerfulCRT.product (m:=95489^3) (n:=337^3) (by decide) (by decide) co32179793 rr95489 rr337
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co33707617 : (95489^3).Coprime (353^3) := by decide +kernel
def rs33707617 : List ℕ := combine (95489^3) (353^3) co33707617 rs95489 rs353
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr33707617 : Covers (33707617^3) rs33707617 := PowerfulCRT.product (m:=95489^3) (n:=353^3) (by decide) (by decide) co33707617 rr95489 rr353
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co38291089 : (95489^3).Coprime (401^3) := by decide +kernel
def rs38291089 : List ℕ := combine (95489^3) (401^3) co38291089 rs95489 rs401
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr38291089 : Covers (38291089^3) rs38291089 := PowerfulCRT.product (m:=95489^3) (n:=401^3) (by decide) (by decide) co38291089 rr95489 rr401
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co39055001 : (95489^3).Coprime (409^3) := by decide +kernel
def rs39055001 : List ℕ := combine (95489^3) (409^3) co39055001 rs95489 rs409
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr39055001 : Covers (39055001^3) rs39055001 := PowerfulCRT.product (m:=95489^3) (n:=409^3) (by decide) (by decide) co39055001 rr95489 rr409
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co41346737 : (95489^3).Coprime (433^3) := by decide +kernel
def rs41346737 : List ℕ := combine (95489^3) (433^3) co41346737 rs95489 rs433
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr41346737 : Covers (41346737^3) rs41346737 := PowerfulCRT.product (m:=95489^3) (n:=433^3) (by decide) (by decide) co41346737 rr95489 rr433
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co42874561 : (95489^3).Coprime (449^3) := by decide +kernel
def rs42874561 : List ℕ := combine (95489^3) (449^3) co42874561 rs95489 rs449
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr42874561 : Covers (42874561^3) rs42874561 := PowerfulCRT.product (m:=95489^3) (n:=449^3) (by decide) (by decide) co42874561 rr95489 rr449
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co43638473 : (95489^3).Coprime (457^3) := by decide +kernel
def rs43638473 : List ℕ := combine (95489^3) (457^3) co43638473 rs95489 rs457
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr43638473 : Covers (43638473^3) rs43638473 := PowerfulCRT.product (m:=95489^3) (n:=457^3) (by decide) (by decide) co43638473 rr95489 rr457
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co49749769 : (95489^3).Coprime (521^3) := by decide +kernel
def rs49749769 : List ℕ := combine (95489^3) (521^3) co49749769 rs95489 rs521
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr49749769 : Covers (49749769^3) rs49749769 := PowerfulCRT.product (m:=95489^3) (n:=521^3) (by decide) (by decide) co49749769 rr95489 rr521
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co134521 : (697^3).Coprime (193^3) := by decide +kernel
def rs134521 : List ℕ := combine (697^3) (193^3) co134521 rs697 rs193
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr134521 : Covers (134521^3) rs134521 := PowerfulCRT.product (m:=697^3) (n:=193^3) (by decide) (by decide) co134521 rr697 rr193
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co31343393 : (134521^3).Coprime (233^3) := by decide +kernel
def rs31343393 : List ℕ := combine (134521^3) (233^3) co31343393 rs134521 rs233
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr31343393 : Covers (31343393^3) rs31343393 := PowerfulCRT.product (m:=134521^3) (n:=233^3) (by decide) (by decide) co31343393 rr134521 rr233
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co32419561 : (134521^3).Coprime (241^3) := by decide +kernel
def rs32419561 : List ℕ := combine (134521^3) (241^3) co32419561 rs134521 rs241
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr32419561 : Covers (32419561^3) rs32419561 := PowerfulCRT.product (m:=134521^3) (n:=241^3) (by decide) (by decide) co32419561 rr134521 rr241
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co34571897 : (134521^3).Coprime (257^3) := by decide +kernel
def rs34571897 : List ℕ := combine (134521^3) (257^3) co34571897 rs134521 rs257
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr34571897 : Covers (34571897^3) rs34571897 := PowerfulCRT.product (m:=134521^3) (n:=257^3) (by decide) (by decide) co34571897 rr134521 rr257
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co37800401 : (134521^3).Coprime (281^3) := by decide +kernel
def rs37800401 : List ℕ := combine (134521^3) (281^3) co37800401 rs134521 rs281
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr37800401 : Covers (37800401^3) rs37800401 := PowerfulCRT.product (m:=134521^3) (n:=281^3) (by decide) (by decide) co37800401 rr134521 rr281
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co42105073 : (134521^3).Coprime (313^3) := by decide +kernel
def rs42105073 : List ℕ := combine (134521^3) (313^3) co42105073 rs134521 rs313
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr42105073 : Covers (42105073^3) rs42105073 := PowerfulCRT.product (m:=134521^3) (n:=313^3) (by decide) (by decide) co42105073 rr134521 rr313
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co45333577 : (134521^3).Coprime (337^3) := by decide +kernel
def rs45333577 : List ℕ := combine (134521^3) (337^3) co45333577 rs134521 rs337
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr45333577 : Covers (45333577^3) rs45333577 := PowerfulCRT.product (m:=134521^3) (n:=337^3) (by decide) (by decide) co45333577 rr134521 rr337
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co47485913 : (134521^3).Coprime (353^3) := by decide +kernel
def rs47485913 : List ℕ := combine (134521^3) (353^3) co47485913 rs134521 rs353
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr47485913 : Covers (47485913^3) rs47485913 := PowerfulCRT.product (m:=134521^3) (n:=353^3) (by decide) (by decide) co47485913 rr134521 rr353
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co53942921 : (134521^3).Coprime (401^3) := by decide +kernel
def rs53942921 : List ℕ := combine (134521^3) (401^3) co53942921 rs134521 rs401
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr53942921 : Covers (53942921^3) rs53942921 := PowerfulCRT.product (m:=134521^3) (n:=401^3) (by decide) (by decide) co53942921 rr134521 rr401
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co55019089 : (134521^3).Coprime (409^3) := by decide +kernel
def rs55019089 : List ℕ := combine (134521^3) (409^3) co55019089 rs134521 rs409
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr55019089 : Covers (55019089^3) rs55019089 := PowerfulCRT.product (m:=134521^3) (n:=409^3) (by decide) (by decide) co55019089 rr134521 rr409
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co58247593 : (134521^3).Coprime (433^3) := by decide +kernel
def rs58247593 : List ℕ := combine (134521^3) (433^3) co58247593 rs134521 rs433
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr58247593 : Covers (58247593^3) rs58247593 := PowerfulCRT.product (m:=134521^3) (n:=433^3) (by decide) (by decide) co58247593 rr134521 rr433
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co60399929 : (134521^3).Coprime (449^3) := by decide +kernel
def rs60399929 : List ℕ := combine (134521^3) (449^3) co60399929 rs134521 rs449
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr60399929 : Covers (60399929^3) rs60399929 := PowerfulCRT.product (m:=134521^3) (n:=449^3) (by decide) (by decide) co60399929 rr134521 rr449
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co61476097 : (134521^3).Coprime (457^3) := by decide +kernel
def rs61476097 : List ℕ := combine (134521^3) (457^3) co61476097 rs134521 rs457
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr61476097 : Covers (61476097^3) rs61476097 := PowerfulCRT.product (m:=134521^3) (n:=457^3) (by decide) (by decide) co61476097 rr134521 rr457
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co162401 : (697^3).Coprime (233^3) := by decide +kernel
def rs162401 : List ℕ := combine (697^3) (233^3) co162401 rs697 rs233
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr162401 : Covers (162401^3) rs162401 := PowerfulCRT.product (m:=697^3) (n:=233^3) (by decide) (by decide) co162401 rr697 rr233
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co39138641 : (162401^3).Coprime (241^3) := by decide +kernel
def rs39138641 : List ℕ := combine (162401^3) (241^3) co39138641 rs162401 rs241
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr39138641 : Covers (39138641^3) rs39138641 := PowerfulCRT.product (m:=162401^3) (n:=241^3) (by decide) (by decide) co39138641 rr162401 rr241
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co41737057 : (162401^3).Coprime (257^3) := by decide +kernel
def rs41737057 : List ℕ := combine (162401^3) (257^3) co41737057 rs162401 rs257
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr41737057 : Covers (41737057^3) rs41737057 := PowerfulCRT.product (m:=162401^3) (n:=257^3) (by decide) (by decide) co41737057 rr162401 rr257
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co45634681 : (162401^3).Coprime (281^3) := by decide +kernel
def rs45634681 : List ℕ := combine (162401^3) (281^3) co45634681 rs162401 rs281
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr45634681 : Covers (45634681^3) rs45634681 := PowerfulCRT.product (m:=162401^3) (n:=281^3) (by decide) (by decide) co45634681 rr162401 rr281
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co50831513 : (162401^3).Coprime (313^3) := by decide +kernel
def rs50831513 : List ℕ := combine (162401^3) (313^3) co50831513 rs162401 rs313
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr50831513 : Covers (50831513^3) rs50831513 := PowerfulCRT.product (m:=162401^3) (n:=313^3) (by decide) (by decide) co50831513 rr162401 rr313
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co54729137 : (162401^3).Coprime (337^3) := by decide +kernel
def rs54729137 : List ℕ := combine (162401^3) (337^3) co54729137 rs162401 rs337
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr54729137 : Covers (54729137^3) rs54729137 := PowerfulCRT.product (m:=162401^3) (n:=337^3) (by decide) (by decide) co54729137 rr162401 rr337
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co57327553 : (162401^3).Coprime (353^3) := by decide +kernel
def rs57327553 : List ℕ := combine (162401^3) (353^3) co57327553 rs162401 rs353
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr57327553 : Covers (57327553^3) rs57327553 := PowerfulCRT.product (m:=162401^3) (n:=353^3) (by decide) (by decide) co57327553 rr162401 rr353
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co65122801 : (162401^3).Coprime (401^3) := by decide +kernel
def rs65122801 : List ℕ := combine (162401^3) (401^3) co65122801 rs162401 rs401
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr65122801 : Covers (65122801^3) rs65122801 := PowerfulCRT.product (m:=162401^3) (n:=401^3) (by decide) (by decide) co65122801 rr162401 rr401
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co66422009 : (162401^3).Coprime (409^3) := by decide +kernel
def rs66422009 : List ℕ := combine (162401^3) (409^3) co66422009 rs162401 rs409
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr66422009 : Covers (66422009^3) rs66422009 := PowerfulCRT.product (m:=162401^3) (n:=409^3) (by decide) (by decide) co66422009 rr162401 rr409
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co167977 : (697^3).Coprime (241^3) := by decide +kernel
def rs167977 : List ℕ := combine (697^3) (241^3) co167977 rs697 rs241
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr167977 : Covers (167977^3) rs167977 := PowerfulCRT.product (m:=697^3) (n:=241^3) (by decide) (by decide) co167977 rr697 rr241
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co43170089 : (167977^3).Coprime (257^3) := by decide +kernel
def rs43170089 : List ℕ := combine (167977^3) (257^3) co43170089 rs167977 rs257
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr43170089 : Covers (43170089^3) rs43170089 := PowerfulCRT.product (m:=167977^3) (n:=257^3) (by decide) (by decide) co43170089 rr167977 rr257
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co47201537 : (167977^3).Coprime (281^3) := by decide +kernel
def rs47201537 : List ℕ := combine (167977^3) (281^3) co47201537 rs167977 rs281
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr47201537 : Covers (47201537^3) rs47201537 := PowerfulCRT.product (m:=167977^3) (n:=281^3) (by decide) (by decide) co47201537 rr167977 rr281
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co52576801 : (167977^3).Coprime (313^3) := by decide +kernel
def rs52576801 : List ℕ := combine (167977^3) (313^3) co52576801 rs167977 rs313
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr52576801 : Covers (52576801^3) rs52576801 := PowerfulCRT.product (m:=167977^3) (n:=313^3) (by decide) (by decide) co52576801 rr167977 rr313
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co56608249 : (167977^3).Coprime (337^3) := by decide +kernel
def rs56608249 : List ℕ := combine (167977^3) (337^3) co56608249 rs167977 rs337
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr56608249 : Covers (56608249^3) rs56608249 := PowerfulCRT.product (m:=167977^3) (n:=337^3) (by decide) (by decide) co56608249 rr167977 rr337
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co59295881 : (167977^3).Coprime (353^3) := by decide +kernel
def rs59295881 : List ℕ := combine (167977^3) (353^3) co59295881 rs167977 rs353
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr59295881 : Covers (59295881^3) rs59295881 := PowerfulCRT.product (m:=167977^3) (n:=353^3) (by decide) (by decide) co59295881 rr167977 rr353
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co67358777 : (167977^3).Coprime (401^3) := by decide +kernel
def rs67358777 : List ℕ := combine (167977^3) (401^3) co67358777 rs167977 rs401
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr67358777 : Covers (67358777^3) rs67358777 := PowerfulCRT.product (m:=167977^3) (n:=401^3) (by decide) (by decide) co67358777 rr167977 rr401
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co68702593 : (167977^3).Coprime (409^3) := by decide +kernel
def rs68702593 : List ℕ := combine (167977^3) (409^3) co68702593 rs167977 rs409
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr68702593 : Covers (68702593^3) rs68702593 := PowerfulCRT.product (m:=167977^3) (n:=409^3) (by decide) (by decide) co68702593 rr167977 rr409
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co179129 : (697^3).Coprime (257^3) := by decide +kernel
def rs179129 : List ℕ := combine (697^3) (257^3) co179129 rs697 rs257
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr179129 : Covers (179129^3) rs179129 := PowerfulCRT.product (m:=697^3) (n:=257^3) (by decide) (by decide) co179129 rr697 rr257
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co50335249 : (179129^3).Coprime (281^3) := by decide +kernel
def rs50335249 : List ℕ := combine (179129^3) (281^3) co50335249 rs179129 rs281
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr50335249 : Covers (50335249^3) rs50335249 := PowerfulCRT.product (m:=179129^3) (n:=281^3) (by decide) (by decide) co50335249 rr179129 rr281
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co56067377 : (179129^3).Coprime (313^3) := by decide +kernel
def rs56067377 : List ℕ := combine (179129^3) (313^3) co56067377 rs179129 rs313
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr56067377 : Covers (56067377^3) rs56067377 := PowerfulCRT.product (m:=179129^3) (n:=313^3) (by decide) (by decide) co56067377 rr179129 rr313
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co60366473 : (179129^3).Coprime (337^3) := by decide +kernel
def rs60366473 : List ℕ := combine (179129^3) (337^3) co60366473 rs179129 rs337
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr60366473 : Covers (60366473^3) rs60366473 := PowerfulCRT.product (m:=179129^3) (n:=337^3) (by decide) (by decide) co60366473 rr179129 rr337
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co63232537 : (179129^3).Coprime (353^3) := by decide +kernel
def rs63232537 : List ℕ := combine (179129^3) (353^3) co63232537 rs179129 rs353
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr63232537 : Covers (63232537^3) rs63232537 := PowerfulCRT.product (m:=179129^3) (n:=353^3) (by decide) (by decide) co63232537 rr179129 rr353
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co71830729 : (179129^3).Coprime (401^3) := by decide +kernel
def rs71830729 : List ℕ := combine (179129^3) (401^3) co71830729 rs179129 rs401
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr71830729 : Covers (71830729^3) rs71830729 := PowerfulCRT.product (m:=179129^3) (n:=401^3) (by decide) (by decide) co71830729 rr179129 rr401
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co195857 : (697^3).Coprime (281^3) := by decide +kernel
def rs195857 : List ℕ := combine (697^3) (281^3) co195857 rs697 rs281
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr195857 : Covers (195857^3) rs195857 := PowerfulCRT.product (m:=697^3) (n:=281^3) (by decide) (by decide) co195857 rr697 rr281
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co61303241 : (195857^3).Coprime (313^3) := by decide +kernel
def rs61303241 : List ℕ := combine (195857^3) (313^3) co61303241 rs195857 rs313
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr61303241 : Covers (61303241^3) rs61303241 := PowerfulCRT.product (m:=195857^3) (n:=313^3) (by decide) (by decide) co61303241 rr195857 rr313
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co66003809 : (195857^3).Coprime (337^3) := by decide +kernel
def rs66003809 : List ℕ := combine (195857^3) (337^3) co66003809 rs195857 rs337
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr66003809 : Covers (66003809^3) rs66003809 := PowerfulCRT.product (m:=195857^3) (n:=337^3) (by decide) (by decide) co66003809 rr195857 rr337
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co69137521 : (195857^3).Coprime (353^3) := by decide +kernel
def rs69137521 : List ℕ := combine (195857^3) (353^3) co69137521 rs195857 rs353
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr69137521 : Covers (69137521^3) rs69137521 := PowerfulCRT.product (m:=195857^3) (n:=353^3) (by decide) (by decide) co69137521 rr195857 rr353
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co218161 : (697^3).Coprime (313^3) := by decide +kernel
def rs218161 : List ℕ := combine (697^3) (313^3) co218161 rs697 rs313
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr218161 : Covers (218161^3) rs218161 := PowerfulCRT.product (m:=697^3) (n:=313^3) (by decide) (by decide) co218161 rr697 rr313
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co73520257 : (218161^3).Coprime (337^3) := by decide +kernel
def rs73520257 : List ℕ := combine (218161^3) (337^3) co73520257 rs218161 rs337
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr73520257 : Covers (73520257^3) rs73520257 := PowerfulCRT.product (m:=218161^3) (n:=337^3) (by decide) (by decide) co73520257 rr218161 rr337
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co77010833 : (218161^3).Coprime (353^3) := by decide +kernel
def rs77010833 : List ℕ := combine (218161^3) (353^3) co77010833 rs218161 rs353
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr77010833 : Covers (77010833^3) rs77010833 := PowerfulCRT.product (m:=218161^3) (n:=353^3) (by decide) (by decide) co77010833 rr218161 rr353
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co1241 : (17^3).Coprime (73^3) := by decide +kernel
def rs1241 : List ℕ := combine (17^3) (73^3) co1241 rs17 rs73
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr1241 : Covers (1241^3) rs1241 := PowerfulCRT.product (m:=17^3) (n:=73^3) (by decide) (by decide) co1241 rr17 rr73
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co110449 : (1241^3).Coprime (89^3) := by decide +kernel
def rs110449 : List ℕ := combine (1241^3) (89^3) co110449 rs1241 rs89
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr110449 : Covers (110449^3) rs110449 := PowerfulCRT.product (m:=1241^3) (n:=89^3) (by decide) (by decide) co110449 rr1241 rr89
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co10713553 : (110449^3).Coprime (97^3) := by decide +kernel
def rs10713553 : List ℕ := combine (110449^3) (97^3) co10713553 rs110449 rs97
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr10713553 : Covers (10713553^3) rs10713553 := PowerfulCRT.product (m:=110449^3) (n:=97^3) (by decide) (by decide) co10713553 rr110449 rr97
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co12480737 : (110449^3).Coprime (113^3) := by decide +kernel
def rs12480737 : List ℕ := combine (110449^3) (113^3) co12480737 rs110449 rs113
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr12480737 : Covers (12480737^3) rs12480737 := PowerfulCRT.product (m:=110449^3) (n:=113^3) (by decide) (by decide) co12480737 rr110449 rr113
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co15131513 : (110449^3).Coprime (137^3) := by decide +kernel
def rs15131513 : List ℕ := combine (110449^3) (137^3) co15131513 rs110449 rs137
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr15131513 : Covers (15131513^3) rs15131513 := PowerfulCRT.product (m:=110449^3) (n:=137^3) (by decide) (by decide) co15131513 rr110449 rr137
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co21316657 : (110449^3).Coprime (193^3) := by decide +kernel
def rs21316657 : List ℕ := combine (110449^3) (193^3) co21316657 rs110449 rs193
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr21316657 : Covers (21316657^3) rs21316657 := PowerfulCRT.product (m:=110449^3) (n:=193^3) (by decide) (by decide) co21316657 rr110449 rr193
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co25734617 : (110449^3).Coprime (233^3) := by decide +kernel
def rs25734617 : List ℕ := combine (110449^3) (233^3) co25734617 rs110449 rs233
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr25734617 : Covers (25734617^3) rs25734617 := PowerfulCRT.product (m:=110449^3) (n:=233^3) (by decide) (by decide) co25734617 rr110449 rr233
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co26618209 : (110449^3).Coprime (241^3) := by decide +kernel
def rs26618209 : List ℕ := combine (110449^3) (241^3) co26618209 rs110449 rs241
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr26618209 : Covers (26618209^3) rs26618209 := PowerfulCRT.product (m:=110449^3) (n:=241^3) (by decide) (by decide) co26618209 rr110449 rr241
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co28385393 : (110449^3).Coprime (257^3) := by decide +kernel
def rs28385393 : List ℕ := combine (110449^3) (257^3) co28385393 rs110449 rs257
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr28385393 : Covers (28385393^3) rs28385393 := PowerfulCRT.product (m:=110449^3) (n:=257^3) (by decide) (by decide) co28385393 rr110449 rr257
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co31036169 : (110449^3).Coprime (281^3) := by decide +kernel
def rs31036169 : List ℕ := combine (110449^3) (281^3) co31036169 rs110449 rs281
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr31036169 : Covers (31036169^3) rs31036169 := PowerfulCRT.product (m:=110449^3) (n:=281^3) (by decide) (by decide) co31036169 rr110449 rr281
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co34570537 : (110449^3).Coprime (313^3) := by decide +kernel
def rs34570537 : List ℕ := combine (110449^3) (313^3) co34570537 rs110449 rs313
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr34570537 : Covers (34570537^3) rs34570537 := PowerfulCRT.product (m:=110449^3) (n:=313^3) (by decide) (by decide) co34570537 rr110449 rr313
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co37221313 : (110449^3).Coprime (337^3) := by decide +kernel
def rs37221313 : List ℕ := combine (110449^3) (337^3) co37221313 rs110449 rs337
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr37221313 : Covers (37221313^3) rs37221313 := PowerfulCRT.product (m:=110449^3) (n:=337^3) (by decide) (by decide) co37221313 rr110449 rr337
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co38988497 : (110449^3).Coprime (353^3) := by decide +kernel
def rs38988497 : List ℕ := combine (110449^3) (353^3) co38988497 rs110449 rs353
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr38988497 : Covers (38988497^3) rs38988497 := PowerfulCRT.product (m:=110449^3) (n:=353^3) (by decide) (by decide) co38988497 rr110449 rr353
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co44290049 : (110449^3).Coprime (401^3) := by decide +kernel
def rs44290049 : List ℕ := combine (110449^3) (401^3) co44290049 rs110449 rs401
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr44290049 : Covers (44290049^3) rs44290049 := PowerfulCRT.product (m:=110449^3) (n:=401^3) (by decide) (by decide) co44290049 rr110449 rr401
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co45173641 : (110449^3).Coprime (409^3) := by decide +kernel
def rs45173641 : List ℕ := combine (110449^3) (409^3) co45173641 rs110449 rs409
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr45173641 : Covers (45173641^3) rs45173641 := PowerfulCRT.product (m:=110449^3) (n:=409^3) (by decide) (by decide) co45173641 rr110449 rr409
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co47824417 : (110449^3).Coprime (433^3) := by decide +kernel
def rs47824417 : List ℕ := combine (110449^3) (433^3) co47824417 rs110449 rs433
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr47824417 : Covers (47824417^3) rs47824417 := PowerfulCRT.product (m:=110449^3) (n:=433^3) (by decide) (by decide) co47824417 rr110449 rr433
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co49591601 : (110449^3).Coprime (449^3) := by decide +kernel
def rs49591601 : List ℕ := combine (110449^3) (449^3) co49591601 rs110449 rs449
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr49591601 : Covers (49591601^3) rs49591601 := PowerfulCRT.product (m:=110449^3) (n:=449^3) (by decide) (by decide) co49591601 rr110449 rr449
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co50475193 : (110449^3).Coprime (457^3) := by decide +kernel
def rs50475193 : List ℕ := combine (110449^3) (457^3) co50475193 rs110449 rs457
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr50475193 : Covers (50475193^3) rs50475193 := PowerfulCRT.product (m:=110449^3) (n:=457^3) (by decide) (by decide) co50475193 rr110449 rr457
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co120377 : (1241^3).Coprime (97^3) := by decide +kernel
def rs120377 : List ℕ := combine (1241^3) (97^3) co120377 rs1241 rs97
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr120377 : Covers (120377^3) rs120377 := PowerfulCRT.product (m:=1241^3) (n:=97^3) (by decide) (by decide) co120377 rr1241 rr97
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co13602601 : (120377^3).Coprime (113^3) := by decide +kernel
def rs13602601 : List ℕ := combine (120377^3) (113^3) co13602601 rs120377 rs113
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr13602601 : Covers (13602601^3) rs13602601 := PowerfulCRT.product (m:=120377^3) (n:=113^3) (by decide) (by decide) co13602601 rr120377 rr113
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co16491649 : (120377^3).Coprime (137^3) := by decide +kernel
def rs16491649 : List ℕ := combine (120377^3) (137^3) co16491649 rs120377 rs137
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr16491649 : Covers (16491649^3) rs16491649 := PowerfulCRT.product (m:=120377^3) (n:=137^3) (by decide) (by decide) co16491649 rr120377 rr137
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co23232761 : (120377^3).Coprime (193^3) := by decide +kernel
def rs23232761 : List ℕ := combine (120377^3) (193^3) co23232761 rs120377 rs193
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr23232761 : Covers (23232761^3) rs23232761 := PowerfulCRT.product (m:=120377^3) (n:=193^3) (by decide) (by decide) co23232761 rr120377 rr193
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co28047841 : (120377^3).Coprime (233^3) := by decide +kernel
def rs28047841 : List ℕ := combine (120377^3) (233^3) co28047841 rs120377 rs233
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr28047841 : Covers (28047841^3) rs28047841 := PowerfulCRT.product (m:=120377^3) (n:=233^3) (by decide) (by decide) co28047841 rr120377 rr233
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co29010857 : (120377^3).Coprime (241^3) := by decide +kernel
def rs29010857 : List ℕ := combine (120377^3) (241^3) co29010857 rs120377 rs241
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr29010857 : Covers (29010857^3) rs29010857 := PowerfulCRT.product (m:=120377^3) (n:=241^3) (by decide) (by decide) co29010857 rr120377 rr241
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co30936889 : (120377^3).Coprime (257^3) := by decide +kernel
def rs30936889 : List ℕ := combine (120377^3) (257^3) co30936889 rs120377 rs257
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr30936889 : Covers (30936889^3) rs30936889 := PowerfulCRT.product (m:=120377^3) (n:=257^3) (by decide) (by decide) co30936889 rr120377 rr257
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co33825937 : (120377^3).Coprime (281^3) := by decide +kernel
def rs33825937 : List ℕ := combine (120377^3) (281^3) co33825937 rs120377 rs281
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr33825937 : Covers (33825937^3) rs33825937 := PowerfulCRT.product (m:=120377^3) (n:=281^3) (by decide) (by decide) co33825937 rr120377 rr281
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co37678001 : (120377^3).Coprime (313^3) := by decide +kernel
def rs37678001 : List ℕ := combine (120377^3) (313^3) co37678001 rs120377 rs313
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr37678001 : Covers (37678001^3) rs37678001 := PowerfulCRT.product (m:=120377^3) (n:=313^3) (by decide) (by decide) co37678001 rr120377 rr313
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co40567049 : (120377^3).Coprime (337^3) := by decide +kernel
def rs40567049 : List ℕ := combine (120377^3) (337^3) co40567049 rs120377 rs337
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr40567049 : Covers (40567049^3) rs40567049 := PowerfulCRT.product (m:=120377^3) (n:=337^3) (by decide) (by decide) co40567049 rr120377 rr337
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co42493081 : (120377^3).Coprime (353^3) := by decide +kernel
def rs42493081 : List ℕ := combine (120377^3) (353^3) co42493081 rs120377 rs353
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr42493081 : Covers (42493081^3) rs42493081 := PowerfulCRT.product (m:=120377^3) (n:=353^3) (by decide) (by decide) co42493081 rr120377 rr353
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co48271177 : (120377^3).Coprime (401^3) := by decide +kernel
def rs48271177 : List ℕ := combine (120377^3) (401^3) co48271177 rs120377 rs401
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr48271177 : Covers (48271177^3) rs48271177 := PowerfulCRT.product (m:=120377^3) (n:=401^3) (by decide) (by decide) co48271177 rr120377 rr401
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co49234193 : (120377^3).Coprime (409^3) := by decide +kernel
def rs49234193 : List ℕ := combine (120377^3) (409^3) co49234193 rs120377 rs409
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr49234193 : Covers (49234193^3) rs49234193 := PowerfulCRT.product (m:=120377^3) (n:=409^3) (by decide) (by decide) co49234193 rr120377 rr409
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co52123241 : (120377^3).Coprime (433^3) := by decide +kernel
def rs52123241 : List ℕ := combine (120377^3) (433^3) co52123241 rs120377 rs433
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr52123241 : Covers (52123241^3) rs52123241 := PowerfulCRT.product (m:=120377^3) (n:=433^3) (by decide) (by decide) co52123241 rr120377 rr433
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co54049273 : (120377^3).Coprime (449^3) := by decide +kernel
def rs54049273 : List ℕ := combine (120377^3) (449^3) co54049273 rs120377 rs449
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr54049273 : Covers (54049273^3) rs54049273 := PowerfulCRT.product (m:=120377^3) (n:=449^3) (by decide) (by decide) co54049273 rr120377 rr449
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co55012289 : (120377^3).Coprime (457^3) := by decide +kernel
def rs55012289 : List ℕ := combine (120377^3) (457^3) co55012289 rs120377 rs457
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr55012289 : Covers (55012289^3) rs55012289 := PowerfulCRT.product (m:=120377^3) (n:=457^3) (by decide) (by decide) co55012289 rr120377 rr457
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co140233 : (1241^3).Coprime (113^3) := by decide +kernel
def rs140233 : List ℕ := combine (1241^3) (113^3) co140233 rs1241 rs113
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr140233 : Covers (140233^3) rs140233 := PowerfulCRT.product (m:=1241^3) (n:=113^3) (by decide) (by decide) co140233 rr1241 rr113
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co19211921 : (140233^3).Coprime (137^3) := by decide +kernel
def rs19211921 : List ℕ := combine (140233^3) (137^3) co19211921 rs140233 rs137
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr19211921 : Covers (19211921^3) rs19211921 := PowerfulCRT.product (m:=140233^3) (n:=137^3) (by decide) (by decide) co19211921 rr140233 rr137
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co27064969 : (140233^3).Coprime (193^3) := by decide +kernel
def rs27064969 : List ℕ := combine (140233^3) (193^3) co27064969 rs140233 rs193
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr27064969 : Covers (27064969^3) rs27064969 := PowerfulCRT.product (m:=140233^3) (n:=193^3) (by decide) (by decide) co27064969 rr140233 rr193
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co32674289 : (140233^3).Coprime (233^3) := by decide +kernel
def rs32674289 : List ℕ := combine (140233^3) (233^3) co32674289 rs140233 rs233
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr32674289 : Covers (32674289^3) rs32674289 := PowerfulCRT.product (m:=140233^3) (n:=233^3) (by decide) (by decide) co32674289 rr140233 rr233
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co33796153 : (140233^3).Coprime (241^3) := by decide +kernel
def rs33796153 : List ℕ := combine (140233^3) (241^3) co33796153 rs140233 rs241
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr33796153 : Covers (33796153^3) rs33796153 := PowerfulCRT.product (m:=140233^3) (n:=241^3) (by decide) (by decide) co33796153 rr140233 rr241
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co36039881 : (140233^3).Coprime (257^3) := by decide +kernel
def rs36039881 : List ℕ := combine (140233^3) (257^3) co36039881 rs140233 rs257
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr36039881 : Covers (36039881^3) rs36039881 := PowerfulCRT.product (m:=140233^3) (n:=257^3) (by decide) (by decide) co36039881 rr140233 rr257
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co39405473 : (140233^3).Coprime (281^3) := by decide +kernel
def rs39405473 : List ℕ := combine (140233^3) (281^3) co39405473 rs140233 rs281
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr39405473 : Covers (39405473^3) rs39405473 := PowerfulCRT.product (m:=140233^3) (n:=281^3) (by decide) (by decide) co39405473 rr140233 rr281
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co43892929 : (140233^3).Coprime (313^3) := by decide +kernel
def rs43892929 : List ℕ := combine (140233^3) (313^3) co43892929 rs140233 rs313
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr43892929 : Covers (43892929^3) rs43892929 := PowerfulCRT.product (m:=140233^3) (n:=313^3) (by decide) (by decide) co43892929 rr140233 rr313
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co47258521 : (140233^3).Coprime (337^3) := by decide +kernel
def rs47258521 : List ℕ := combine (140233^3) (337^3) co47258521 rs140233 rs337
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr47258521 : Covers (47258521^3) rs47258521 := PowerfulCRT.product (m:=140233^3) (n:=337^3) (by decide) (by decide) co47258521 rr140233 rr337
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co49502249 : (140233^3).Coprime (353^3) := by decide +kernel
def rs49502249 : List ℕ := combine (140233^3) (353^3) co49502249 rs140233 rs353
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr49502249 : Covers (49502249^3) rs49502249 := PowerfulCRT.product (m:=140233^3) (n:=353^3) (by decide) (by decide) co49502249 rr140233 rr353
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co56233433 : (140233^3).Coprime (401^3) := by decide +kernel
def rs56233433 : List ℕ := combine (140233^3) (401^3) co56233433 rs140233 rs401
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr56233433 : Covers (56233433^3) rs56233433 := PowerfulCRT.product (m:=140233^3) (n:=401^3) (by decide) (by decide) co56233433 rr140233 rr401
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co57355297 : (140233^3).Coprime (409^3) := by decide +kernel
def rs57355297 : List ℕ := combine (140233^3) (409^3) co57355297 rs140233 rs409
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr57355297 : Covers (57355297^3) rs57355297 := PowerfulCRT.product (m:=140233^3) (n:=409^3) (by decide) (by decide) co57355297 rr140233 rr409
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co60720889 : (140233^3).Coprime (433^3) := by decide +kernel
def rs60720889 : List ℕ := combine (140233^3) (433^3) co60720889 rs140233 rs433
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr60720889 : Covers (60720889^3) rs60720889 := PowerfulCRT.product (m:=140233^3) (n:=433^3) (by decide) (by decide) co60720889 rr140233 rr433
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co62964617 : (140233^3).Coprime (449^3) := by decide +kernel
def rs62964617 : List ℕ := combine (140233^3) (449^3) co62964617 rs140233 rs449
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr62964617 : Covers (62964617^3) rs62964617 := PowerfulCRT.product (m:=140233^3) (n:=449^3) (by decide) (by decide) co62964617 rr140233 rr449
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co170017 : (1241^3).Coprime (137^3) := by decide +kernel
def rs170017 : List ℕ := combine (1241^3) (137^3) co170017 rs1241 rs137
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr170017 : Covers (170017^3) rs170017 := PowerfulCRT.product (m:=1241^3) (n:=137^3) (by decide) (by decide) co170017 rr1241 rr137
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co32813281 : (170017^3).Coprime (193^3) := by decide +kernel
def rs32813281 : List ℕ := combine (170017^3) (193^3) co32813281 rs170017 rs193
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr32813281 : Covers (32813281^3) rs32813281 := PowerfulCRT.product (m:=170017^3) (n:=193^3) (by decide) (by decide) co32813281 rr170017 rr193
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co39613961 : (170017^3).Coprime (233^3) := by decide +kernel
def rs39613961 : List ℕ := combine (170017^3) (233^3) co39613961 rs170017 rs233
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr39613961 : Covers (39613961^3) rs39613961 := PowerfulCRT.product (m:=170017^3) (n:=233^3) (by decide) (by decide) co39613961 rr170017 rr233
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co40974097 : (170017^3).Coprime (241^3) := by decide +kernel
def rs40974097 : List ℕ := combine (170017^3) (241^3) co40974097 rs170017 rs241
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr40974097 : Covers (40974097^3) rs40974097 := PowerfulCRT.product (m:=170017^3) (n:=241^3) (by decide) (by decide) co40974097 rr170017 rr241
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co43694369 : (170017^3).Coprime (257^3) := by decide +kernel
def rs43694369 : List ℕ := combine (170017^3) (257^3) co43694369 rs170017 rs257
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr43694369 : Covers (43694369^3) rs43694369 := PowerfulCRT.product (m:=170017^3) (n:=257^3) (by decide) (by decide) co43694369 rr170017 rr257
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co47774777 : (170017^3).Coprime (281^3) := by decide +kernel
def rs47774777 : List ℕ := combine (170017^3) (281^3) co47774777 rs170017 rs281
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr47774777 : Covers (47774777^3) rs47774777 := PowerfulCRT.product (m:=170017^3) (n:=281^3) (by decide) (by decide) co47774777 rr170017 rr281
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co53215321 : (170017^3).Coprime (313^3) := by decide +kernel
def rs53215321 : List ℕ := combine (170017^3) (313^3) co53215321 rs170017 rs313
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr53215321 : Covers (53215321^3) rs53215321 := PowerfulCRT.product (m:=170017^3) (n:=313^3) (by decide) (by decide) co53215321 rr170017 rr313
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co57295729 : (170017^3).Coprime (337^3) := by decide +kernel
def rs57295729 : List ℕ := combine (170017^3) (337^3) co57295729 rs170017 rs337
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr57295729 : Covers (57295729^3) rs57295729 := PowerfulCRT.product (m:=170017^3) (n:=337^3) (by decide) (by decide) co57295729 rr170017 rr337
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co60016001 : (170017^3).Coprime (353^3) := by decide +kernel
def rs60016001 : List ℕ := combine (170017^3) (353^3) co60016001 rs170017 rs353
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr60016001 : Covers (60016001^3) rs60016001 := PowerfulCRT.product (m:=170017^3) (n:=353^3) (by decide) (by decide) co60016001 rr170017 rr353
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co68176817 : (170017^3).Coprime (401^3) := by decide +kernel
def rs68176817 : List ℕ := combine (170017^3) (401^3) co68176817 rs170017 rs401
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr68176817 : Covers (68176817^3) rs68176817 := PowerfulCRT.product (m:=170017^3) (n:=401^3) (by decide) (by decide) co68176817 rr170017 rr401
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co69536953 : (170017^3).Coprime (409^3) := by decide +kernel
def rs69536953 : List ℕ := combine (170017^3) (409^3) co69536953 rs170017 rs409
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr69536953 : Covers (69536953^3) rs69536953 := PowerfulCRT.product (m:=170017^3) (n:=409^3) (by decide) (by decide) co69536953 rr170017 rr409
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co239513 : (1241^3).Coprime (193^3) := by decide +kernel
def rs239513 : List ℕ := combine (1241^3) (193^3) co239513 rs1241 rs193
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr239513 : Covers (239513^3) rs239513 := PowerfulCRT.product (m:=1241^3) (n:=193^3) (by decide) (by decide) co239513 rr1241 rr193
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co55806529 : (239513^3).Coprime (233^3) := by decide +kernel
def rs55806529 : List ℕ := combine (239513^3) (233^3) co55806529 rs239513 rs233
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr55806529 : Covers (55806529^3) rs55806529 := PowerfulCRT.product (m:=239513^3) (n:=233^3) (by decide) (by decide) co55806529 rr239513 rr233
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co57722633 : (239513^3).Coprime (241^3) := by decide +kernel
def rs57722633 : List ℕ := combine (239513^3) (241^3) co57722633 rs239513 rs241
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr57722633 : Covers (57722633^3) rs57722633 := PowerfulCRT.product (m:=239513^3) (n:=241^3) (by decide) (by decide) co57722633 rr239513 rr241
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co61554841 : (239513^3).Coprime (257^3) := by decide +kernel
def rs61554841 : List ℕ := combine (239513^3) (257^3) co61554841 rs239513 rs257
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr61554841 : Covers (61554841^3) rs61554841 := PowerfulCRT.product (m:=239513^3) (n:=257^3) (by decide) (by decide) co61554841 rr239513 rr257
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co67303153 : (239513^3).Coprime (281^3) := by decide +kernel
def rs67303153 : List ℕ := combine (239513^3) (281^3) co67303153 rs239513 rs281
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr67303153 : Covers (67303153^3) rs67303153 := PowerfulCRT.product (m:=239513^3) (n:=281^3) (by decide) (by decide) co67303153 rr239513 rr281
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co74967569 : (239513^3).Coprime (313^3) := by decide +kernel
def rs74967569 : List ℕ := combine (239513^3) (313^3) co74967569 rs239513 rs313
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr74967569 : Covers (74967569^3) rs74967569 := PowerfulCRT.product (m:=239513^3) (n:=313^3) (by decide) (by decide) co74967569 rr239513 rr313
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co80715881 : (239513^3).Coprime (337^3) := by decide +kernel
def rs80715881 : List ℕ := combine (239513^3) (337^3) co80715881 rs239513 rs337
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr80715881 : Covers (80715881^3) rs80715881 := PowerfulCRT.product (m:=239513^3) (n:=337^3) (by decide) (by decide) co80715881 rr239513 rr337
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co289153 : (1241^3).Coprime (233^3) := by decide +kernel
def rs289153 : List ℕ := combine (1241^3) (233^3) co289153 rs1241 rs233
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr289153 : Covers (289153^3) rs289153 := PowerfulCRT.product (m:=1241^3) (n:=233^3) (by decide) (by decide) co289153 rr1241 rr233
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co69685873 : (289153^3).Coprime (241^3) := by decide +kernel
def rs69685873 : List ℕ := combine (289153^3) (241^3) co69685873 rs289153 rs241
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr69685873 : Covers (69685873^3) rs69685873 := PowerfulCRT.product (m:=289153^3) (n:=241^3) (by decide) (by decide) co69685873 rr289153 rr241
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co74312321 : (289153^3).Coprime (257^3) := by decide +kernel
def rs74312321 : List ℕ := combine (289153^3) (257^3) co74312321 rs289153 rs257
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr74312321 : Covers (74312321^3) rs74312321 := PowerfulCRT.product (m:=289153^3) (n:=257^3) (by decide) (by decide) co74312321 rr289153 rr257
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co81251993 : (289153^3).Coprime (281^3) := by decide +kernel
def rs81251993 : List ℕ := combine (289153^3) (281^3) co81251993 rs289153 rs281
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr81251993 : Covers (81251993^3) rs81251993 := PowerfulCRT.product (m:=289153^3) (n:=281^3) (by decide) (by decide) co81251993 rr289153 rr281
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co90504889 : (289153^3).Coprime (313^3) := by decide +kernel
def rs90504889 : List ℕ := combine (289153^3) (313^3) co90504889 rs289153 rs313
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr90504889 : Covers (90504889^3) rs90504889 := PowerfulCRT.product (m:=289153^3) (n:=313^3) (by decide) (by decide) co90504889 rr289153 rr313
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co299081 : (1241^3).Coprime (241^3) := by decide +kernel
def rs299081 : List ℕ := combine (1241^3) (241^3) co299081 rs1241 rs241
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr299081 : Covers (299081^3) rs299081 := PowerfulCRT.product (m:=1241^3) (n:=241^3) (by decide) (by decide) co299081 rr1241 rr241
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co76863817 : (299081^3).Coprime (257^3) := by decide +kernel
def rs76863817 : List ℕ := combine (299081^3) (257^3) co76863817 rs299081 rs257
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr76863817 : Covers (76863817^3) rs76863817 := PowerfulCRT.product (m:=299081^3) (n:=257^3) (by decide) (by decide) co76863817 rr299081 rr257
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co84041761 : (299081^3).Coprime (281^3) := by decide +kernel
def rs84041761 : List ℕ := combine (299081^3) (281^3) co84041761 rs299081 rs281
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr84041761 : Covers (84041761^3) rs84041761 := PowerfulCRT.product (m:=299081^3) (n:=281^3) (by decide) (by decide) co84041761 rr299081 rr281
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co318937 : (1241^3).Coprime (257^3) := by decide +kernel
def rs318937 : List ℕ := combine (1241^3) (257^3) co318937 rs1241 rs257
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr318937 : Covers (318937^3) rs318937 := PowerfulCRT.product (m:=1241^3) (n:=257^3) (by decide) (by decide) co318937 rr1241 rr257
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co89621297 : (318937^3).Coprime (281^3) := by decide +kernel
def rs89621297 : List ℕ := combine (318937^3) (281^3) co89621297 rs318937 rs281
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr89621297 : Covers (89621297^3) rs89621297 := PowerfulCRT.product (m:=318937^3) (n:=281^3) (by decide) (by decide) co89621297 rr318937 rr281
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co1513 : (17^3).Coprime (89^3) := by decide +kernel
def rs1513 : List ℕ := combine (17^3) (89^3) co1513 rs17 rs89
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr1513 : Covers (1513^3) rs1513 := PowerfulCRT.product (m:=17^3) (n:=89^3) (by decide) (by decide) co1513 rr17 rr89
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co146761 : (1513^3).Coprime (97^3) := by decide +kernel
def rs146761 : List ℕ := combine (1513^3) (97^3) co146761 rs1513 rs97
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr146761 : Covers (146761^3) rs146761 := PowerfulCRT.product (m:=1513^3) (n:=97^3) (by decide) (by decide) co146761 rr1513 rr97
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co16583993 : (146761^3).Coprime (113^3) := by decide +kernel
def rs16583993 : List ℕ := combine (146761^3) (113^3) co16583993 rs146761 rs113
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr16583993 : Covers (16583993^3) rs16583993 := PowerfulCRT.product (m:=146761^3) (n:=113^3) (by decide) (by decide) co16583993 rr146761 rr113
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co20106257 : (146761^3).Coprime (137^3) := by decide +kernel
def rs20106257 : List ℕ := combine (146761^3) (137^3) co20106257 rs146761 rs137
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr20106257 : Covers (20106257^3) rs20106257 := PowerfulCRT.product (m:=146761^3) (n:=137^3) (by decide) (by decide) co20106257 rr146761 rr137
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co28324873 : (146761^3).Coprime (193^3) := by decide +kernel
def rs28324873 : List ℕ := combine (146761^3) (193^3) co28324873 rs146761 rs193
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr28324873 : Covers (28324873^3) rs28324873 := PowerfulCRT.product (m:=146761^3) (n:=193^3) (by decide) (by decide) co28324873 rr146761 rr193
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co34195313 : (146761^3).Coprime (233^3) := by decide +kernel
def rs34195313 : List ℕ := combine (146761^3) (233^3) co34195313 rs146761 rs233
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr34195313 : Covers (34195313^3) rs34195313 := PowerfulCRT.product (m:=146761^3) (n:=233^3) (by decide) (by decide) co34195313 rr146761 rr233
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co35369401 : (146761^3).Coprime (241^3) := by decide +kernel
def rs35369401 : List ℕ := combine (146761^3) (241^3) co35369401 rs146761 rs241
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr35369401 : Covers (35369401^3) rs35369401 := PowerfulCRT.product (m:=146761^3) (n:=241^3) (by decide) (by decide) co35369401 rr146761 rr241
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co37717577 : (146761^3).Coprime (257^3) := by decide +kernel
def rs37717577 : List ℕ := combine (146761^3) (257^3) co37717577 rs146761 rs257
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr37717577 : Covers (37717577^3) rs37717577 := PowerfulCRT.product (m:=146761^3) (n:=257^3) (by decide) (by decide) co37717577 rr146761 rr257
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co41239841 : (146761^3).Coprime (281^3) := by decide +kernel
def rs41239841 : List ℕ := combine (146761^3) (281^3) co41239841 rs146761 rs281
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr41239841 : Covers (41239841^3) rs41239841 := PowerfulCRT.product (m:=146761^3) (n:=281^3) (by decide) (by decide) co41239841 rr146761 rr281
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co45936193 : (146761^3).Coprime (313^3) := by decide +kernel
def rs45936193 : List ℕ := combine (146761^3) (313^3) co45936193 rs146761 rs313
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr45936193 : Covers (45936193^3) rs45936193 := PowerfulCRT.product (m:=146761^3) (n:=313^3) (by decide) (by decide) co45936193 rr146761 rr313
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co49458457 : (146761^3).Coprime (337^3) := by decide +kernel
def rs49458457 : List ℕ := combine (146761^3) (337^3) co49458457 rs146761 rs337
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr49458457 : Covers (49458457^3) rs49458457 := PowerfulCRT.product (m:=146761^3) (n:=337^3) (by decide) (by decide) co49458457 rr146761 rr337
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co51806633 : (146761^3).Coprime (353^3) := by decide +kernel
def rs51806633 : List ℕ := combine (146761^3) (353^3) co51806633 rs146761 rs353
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr51806633 : Covers (51806633^3) rs51806633 := PowerfulCRT.product (m:=146761^3) (n:=353^3) (by decide) (by decide) co51806633 rr146761 rr353
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co58851161 : (146761^3).Coprime (401^3) := by decide +kernel
def rs58851161 : List ℕ := combine (146761^3) (401^3) co58851161 rs146761 rs401
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr58851161 : Covers (58851161^3) rs58851161 := PowerfulCRT.product (m:=146761^3) (n:=401^3) (by decide) (by decide) co58851161 rr146761 rr401
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co60025249 : (146761^3).Coprime (409^3) := by decide +kernel
def rs60025249 : List ℕ := combine (146761^3) (409^3) co60025249 rs146761 rs409
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr60025249 : Covers (60025249^3) rs60025249 := PowerfulCRT.product (m:=146761^3) (n:=409^3) (by decide) (by decide) co60025249 rr146761 rr409
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co63547513 : (146761^3).Coprime (433^3) := by decide +kernel
def rs63547513 : List ℕ := combine (146761^3) (433^3) co63547513 rs146761 rs433
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr63547513 : Covers (63547513^3) rs63547513 := PowerfulCRT.product (m:=146761^3) (n:=433^3) (by decide) (by decide) co63547513 rr146761 rr433
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co170969 : (1513^3).Coprime (113^3) := by decide +kernel
def rs170969 : List ℕ := combine (1513^3) (113^3) co170969 rs1513 rs113
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr170969 : Covers (170969^3) rs170969 := PowerfulCRT.product (m:=1513^3) (n:=113^3) (by decide) (by decide) co170969 rr1513 rr113
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co23422753 : (170969^3).Coprime (137^3) := by decide +kernel
def rs23422753 : List ℕ := combine (170969^3) (137^3) co23422753 rs170969 rs137
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr23422753 : Covers (23422753^3) rs23422753 := PowerfulCRT.product (m:=170969^3) (n:=137^3) (by decide) (by decide) co23422753 rr170969 rr137
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co32997017 : (170969^3).Coprime (193^3) := by decide +kernel
def rs32997017 : List ℕ := combine (170969^3) (193^3) co32997017 rs170969 rs193
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr32997017 : Covers (32997017^3) rs32997017 := PowerfulCRT.product (m:=170969^3) (n:=193^3) (by decide) (by decide) co32997017 rr170969 rr193
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co39835777 : (170969^3).Coprime (233^3) := by decide +kernel
def rs39835777 : List ℕ := combine (170969^3) (233^3) co39835777 rs170969 rs233
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr39835777 : Covers (39835777^3) rs39835777 := PowerfulCRT.product (m:=170969^3) (n:=233^3) (by decide) (by decide) co39835777 rr170969 rr233
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co41203529 : (170969^3).Coprime (241^3) := by decide +kernel
def rs41203529 : List ℕ := combine (170969^3) (241^3) co41203529 rs170969 rs241
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr41203529 : Covers (41203529^3) rs41203529 := PowerfulCRT.product (m:=170969^3) (n:=241^3) (by decide) (by decide) co41203529 rr170969 rr241
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co43939033 : (170969^3).Coprime (257^3) := by decide +kernel
def rs43939033 : List ℕ := combine (170969^3) (257^3) co43939033 rs170969 rs257
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr43939033 : Covers (43939033^3) rs43939033 := PowerfulCRT.product (m:=170969^3) (n:=257^3) (by decide) (by decide) co43939033 rr170969 rr257
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co48042289 : (170969^3).Coprime (281^3) := by decide +kernel
def rs48042289 : List ℕ := combine (170969^3) (281^3) co48042289 rs170969 rs281
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr48042289 : Covers (48042289^3) rs48042289 := PowerfulCRT.product (m:=170969^3) (n:=281^3) (by decide) (by decide) co48042289 rr170969 rr281
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co53513297 : (170969^3).Coprime (313^3) := by decide +kernel
def rs53513297 : List ℕ := combine (170969^3) (313^3) co53513297 rs170969 rs313
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr53513297 : Covers (53513297^3) rs53513297 := PowerfulCRT.product (m:=170969^3) (n:=313^3) (by decide) (by decide) co53513297 rr170969 rr313
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co57616553 : (170969^3).Coprime (337^3) := by decide +kernel
def rs57616553 : List ℕ := combine (170969^3) (337^3) co57616553 rs170969 rs337
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr57616553 : Covers (57616553^3) rs57616553 := PowerfulCRT.product (m:=170969^3) (n:=337^3) (by decide) (by decide) co57616553 rr170969 rr337
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co60352057 : (170969^3).Coprime (353^3) := by decide +kernel
def rs60352057 : List ℕ := combine (170969^3) (353^3) co60352057 rs170969 rs353
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr60352057 : Covers (60352057^3) rs60352057 := PowerfulCRT.product (m:=170969^3) (n:=353^3) (by decide) (by decide) co60352057 rr170969 rr353
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co68558569 : (170969^3).Coprime (401^3) := by decide +kernel
def rs68558569 : List ℕ := combine (170969^3) (401^3) co68558569 rs170969 rs401
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr68558569 : Covers (68558569^3) rs68558569 := PowerfulCRT.product (m:=170969^3) (n:=401^3) (by decide) (by decide) co68558569 rr170969 rr401
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co69926321 : (170969^3).Coprime (409^3) := by decide +kernel
def rs69926321 : List ℕ := combine (170969^3) (409^3) co69926321 rs170969 rs409
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr69926321 : Covers (69926321^3) rs69926321 := PowerfulCRT.product (m:=170969^3) (n:=409^3) (by decide) (by decide) co69926321 rr170969 rr409
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co207281 : (1513^3).Coprime (137^3) := by decide +kernel
def rs207281 : List ℕ := combine (1513^3) (137^3) co207281 rs1513 rs137
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr207281 : Covers (207281^3) rs207281 := PowerfulCRT.product (m:=1513^3) (n:=137^3) (by decide) (by decide) co207281 rr1513 rr137
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co40005233 : (207281^3).Coprime (193^3) := by decide +kernel
def rs40005233 : List ℕ := combine (207281^3) (193^3) co40005233 rs207281 rs193
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr40005233 : Covers (40005233^3) rs40005233 := PowerfulCRT.product (m:=207281^3) (n:=193^3) (by decide) (by decide) co40005233 rr207281 rr193
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co48296473 : (207281^3).Coprime (233^3) := by decide +kernel
def rs48296473 : List ℕ := combine (207281^3) (233^3) co48296473 rs207281 rs233
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr48296473 : Covers (48296473^3) rs48296473 := PowerfulCRT.product (m:=207281^3) (n:=233^3) (by decide) (by decide) co48296473 rr207281 rr233
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co49954721 : (207281^3).Coprime (241^3) := by decide +kernel
def rs49954721 : List ℕ := combine (207281^3) (241^3) co49954721 rs207281 rs241
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr49954721 : Covers (49954721^3) rs49954721 := PowerfulCRT.product (m:=207281^3) (n:=241^3) (by decide) (by decide) co49954721 rr207281 rr241
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co53271217 : (207281^3).Coprime (257^3) := by decide +kernel
def rs53271217 : List ℕ := combine (207281^3) (257^3) co53271217 rs207281 rs257
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr53271217 : Covers (53271217^3) rs53271217 := PowerfulCRT.product (m:=207281^3) (n:=257^3) (by decide) (by decide) co53271217 rr207281 rr257
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co58245961 : (207281^3).Coprime (281^3) := by decide +kernel
def rs58245961 : List ℕ := combine (207281^3) (281^3) co58245961 rs207281 rs281
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr58245961 : Covers (58245961^3) rs58245961 := PowerfulCRT.product (m:=207281^3) (n:=281^3) (by decide) (by decide) co58245961 rr207281 rr281
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co64878953 : (207281^3).Coprime (313^3) := by decide +kernel
def rs64878953 : List ℕ := combine (207281^3) (313^3) co64878953 rs207281 rs313
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr64878953 : Covers (64878953^3) rs64878953 := PowerfulCRT.product (m:=207281^3) (n:=313^3) (by decide) (by decide) co64878953 rr207281 rr313
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co69853697 : (207281^3).Coprime (337^3) := by decide +kernel
def rs69853697 : List ℕ := combine (207281^3) (337^3) co69853697 rs207281 rs337
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr69853697 : Covers (69853697^3) rs69853697 := PowerfulCRT.product (m:=207281^3) (n:=337^3) (by decide) (by decide) co69853697 rr207281 rr337
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co73170193 : (207281^3).Coprime (353^3) := by decide +kernel
def rs73170193 : List ℕ := combine (207281^3) (353^3) co73170193 rs207281 rs353
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr73170193 : Covers (73170193^3) rs73170193 := PowerfulCRT.product (m:=207281^3) (n:=353^3) (by decide) (by decide) co73170193 rr207281 rr353
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co292009 : (1513^3).Coprime (193^3) := by decide +kernel
def rs292009 : List ℕ := combine (1513^3) (193^3) co292009 rs1513 rs193
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr292009 : Covers (292009^3) rs292009 := PowerfulCRT.product (m:=1513^3) (n:=193^3) (by decide) (by decide) co292009 rr1513 rr193
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co68038097 : (292009^3).Coprime (233^3) := by decide +kernel
def rs68038097 : List ℕ := combine (292009^3) (233^3) co68038097 rs292009 rs233
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr68038097 : Covers (68038097^3) rs68038097 := PowerfulCRT.product (m:=292009^3) (n:=233^3) (by decide) (by decide) co68038097 rr292009 rr233
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co70374169 : (292009^3).Coprime (241^3) := by decide +kernel
def rs70374169 : List ℕ := combine (292009^3) (241^3) co70374169 rs292009 rs241
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr70374169 : Covers (70374169^3) rs70374169 := PowerfulCRT.product (m:=292009^3) (n:=241^3) (by decide) (by decide) co70374169 rr292009 rr241
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co75046313 : (292009^3).Coprime (257^3) := by decide +kernel
def rs75046313 : List ℕ := combine (292009^3) (257^3) co75046313 rs292009 rs257
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr75046313 : Covers (75046313^3) rs75046313 := PowerfulCRT.product (m:=292009^3) (n:=257^3) (by decide) (by decide) co75046313 rr292009 rr257
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co82054529 : (292009^3).Coprime (281^3) := by decide +kernel
def rs82054529 : List ℕ := combine (292009^3) (281^3) co82054529 rs292009 rs281
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr82054529 : Covers (82054529^3) rs82054529 := PowerfulCRT.product (m:=292009^3) (n:=281^3) (by decide) (by decide) co82054529 rr292009 rr281
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co91398817 : (292009^3).Coprime (313^3) := by decide +kernel
def rs91398817 : List ℕ := combine (292009^3) (313^3) co91398817 rs292009 rs313
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr91398817 : Covers (91398817^3) rs91398817 := PowerfulCRT.product (m:=292009^3) (n:=313^3) (by decide) (by decide) co91398817 rr292009 rr313
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co352529 : (1513^3).Coprime (233^3) := by decide +kernel
def rs352529 : List ℕ := combine (1513^3) (233^3) co352529 rs1513 rs233
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr352529 : Covers (352529^3) rs352529 := PowerfulCRT.product (m:=1513^3) (n:=233^3) (by decide) (by decide) co352529 rr1513 rr233
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co84959489 : (352529^3).Coprime (241^3) := by decide +kernel
def rs84959489 : List ℕ := combine (352529^3) (241^3) co84959489 rs352529 rs241
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr84959489 : Covers (84959489^3) rs84959489 := PowerfulCRT.product (m:=352529^3) (n:=241^3) (by decide) (by decide) co84959489 rr352529 rr241
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co90599953 : (352529^3).Coprime (257^3) := by decide +kernel
def rs90599953 : List ℕ := combine (352529^3) (257^3) co90599953 rs352529 rs257
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr90599953 : Covers (90599953^3) rs90599953 := PowerfulCRT.product (m:=352529^3) (n:=257^3) (by decide) (by decide) co90599953 rr352529 rr257
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co99060649 : (352529^3).Coprime (281^3) := by decide +kernel
def rs99060649 : List ℕ := combine (352529^3) (281^3) co99060649 rs352529 rs281
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr99060649 : Covers (99060649^3) rs99060649 := PowerfulCRT.product (m:=352529^3) (n:=281^3) (by decide) (by decide) co99060649 rr352529 rr281
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co364633 : (1513^3).Coprime (241^3) := by decide +kernel
def rs364633 : List ℕ := combine (1513^3) (241^3) co364633 rs1513 rs241
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr364633 : Covers (364633^3) rs364633 := PowerfulCRT.product (m:=1513^3) (n:=241^3) (by decide) (by decide) co364633 rr1513 rr241
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co93710681 : (364633^3).Coprime (257^3) := by decide +kernel
def rs93710681 : List ℕ := combine (364633^3) (257^3) co93710681 rs364633 rs257
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr93710681 : Covers (93710681^3) rs93710681 := PowerfulCRT.product (m:=364633^3) (n:=257^3) (by decide) (by decide) co93710681 rr364633 rr257
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co102461873 : (364633^3).Coprime (281^3) := by decide +kernel
def rs102461873 : List ℕ := combine (364633^3) (281^3) co102461873 rs364633 rs281
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr102461873 : Covers (102461873^3) rs102461873 := PowerfulCRT.product (m:=364633^3) (n:=281^3) (by decide) (by decide) co102461873 rr364633 rr281
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co1649 : (17^3).Coprime (97^3) := by decide +kernel
def rs1649 : List ℕ := combine (17^3) (97^3) co1649 rs17 rs97
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr1649 : Covers (1649^3) rs1649 := PowerfulCRT.product (m:=17^3) (n:=97^3) (by decide) (by decide) co1649 rr17 rr97
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co186337 : (1649^3).Coprime (113^3) := by decide +kernel
def rs186337 : List ℕ := combine (1649^3) (113^3) co186337 rs1649 rs113
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr186337 : Covers (186337^3) rs186337 := PowerfulCRT.product (m:=1649^3) (n:=113^3) (by decide) (by decide) co186337 rr1649 rr113
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co25528169 : (186337^3).Coprime (137^3) := by decide +kernel
def rs25528169 : List ℕ := combine (186337^3) (137^3) co25528169 rs186337 rs137
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr25528169 : Covers (25528169^3) rs25528169 := PowerfulCRT.product (m:=186337^3) (n:=137^3) (by decide) (by decide) co25528169 rr186337 rr137
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co35963041 : (186337^3).Coprime (193^3) := by decide +kernel
def rs35963041 : List ℕ := combine (186337^3) (193^3) co35963041 rs186337 rs193
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr35963041 : Covers (35963041^3) rs35963041 := PowerfulCRT.product (m:=186337^3) (n:=193^3) (by decide) (by decide) co35963041 rr186337 rr193
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co43416521 : (186337^3).Coprime (233^3) := by decide +kernel
def rs43416521 : List ℕ := combine (186337^3) (233^3) co43416521 rs186337 rs233
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr43416521 : Covers (43416521^3) rs43416521 := PowerfulCRT.product (m:=186337^3) (n:=233^3) (by decide) (by decide) co43416521 rr186337 rr233
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co44907217 : (186337^3).Coprime (241^3) := by decide +kernel
def rs44907217 : List ℕ := combine (186337^3) (241^3) co44907217 rs186337 rs241
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr44907217 : Covers (44907217^3) rs44907217 := PowerfulCRT.product (m:=186337^3) (n:=241^3) (by decide) (by decide) co44907217 rr186337 rr241
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co47888609 : (186337^3).Coprime (257^3) := by decide +kernel
def rs47888609 : List ℕ := combine (186337^3) (257^3) co47888609 rs186337 rs257
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr47888609 : Covers (47888609^3) rs47888609 := PowerfulCRT.product (m:=186337^3) (n:=257^3) (by decide) (by decide) co47888609 rr186337 rr257
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co52360697 : (186337^3).Coprime (281^3) := by decide +kernel
def rs52360697 : List ℕ := combine (186337^3) (281^3) co52360697 rs186337 rs281
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr52360697 : Covers (52360697^3) rs52360697 := PowerfulCRT.product (m:=186337^3) (n:=281^3) (by decide) (by decide) co52360697 rr186337 rr281
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co58323481 : (186337^3).Coprime (313^3) := by decide +kernel
def rs58323481 : List ℕ := combine (186337^3) (313^3) co58323481 rs186337 rs313
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr58323481 : Covers (58323481^3) rs58323481 := PowerfulCRT.product (m:=186337^3) (n:=313^3) (by decide) (by decide) co58323481 rr186337 rr313
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co62795569 : (186337^3).Coprime (337^3) := by decide +kernel
def rs62795569 : List ℕ := combine (186337^3) (337^3) co62795569 rs186337 rs337
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr62795569 : Covers (62795569^3) rs62795569 := PowerfulCRT.product (m:=186337^3) (n:=337^3) (by decide) (by decide) co62795569 rr186337 rr337
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co65776961 : (186337^3).Coprime (353^3) := by decide +kernel
def rs65776961 : List ℕ := combine (186337^3) (353^3) co65776961 rs186337 rs353
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr65776961 : Covers (65776961^3) rs65776961 := PowerfulCRT.product (m:=186337^3) (n:=353^3) (by decide) (by decide) co65776961 rr186337 rr353
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co225913 : (1649^3).Coprime (137^3) := by decide +kernel
def rs225913 : List ℕ := combine (1649^3) (137^3) co225913 rs1649 rs137
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr225913 : Covers (225913^3) rs225913 := PowerfulCRT.product (m:=1649^3) (n:=137^3) (by decide) (by decide) co225913 rr1649 rr137
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co43601209 : (225913^3).Coprime (193^3) := by decide +kernel
def rs43601209 : List ℕ := combine (225913^3) (193^3) co43601209 rs225913 rs193
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr43601209 : Covers (43601209^3) rs43601209 := PowerfulCRT.product (m:=225913^3) (n:=193^3) (by decide) (by decide) co43601209 rr225913 rr193
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co52637729 : (225913^3).Coprime (233^3) := by decide +kernel
def rs52637729 : List ℕ := combine (225913^3) (233^3) co52637729 rs225913 rs233
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr52637729 : Covers (52637729^3) rs52637729 := PowerfulCRT.product (m:=225913^3) (n:=233^3) (by decide) (by decide) co52637729 rr225913 rr233
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co54445033 : (225913^3).Coprime (241^3) := by decide +kernel
def rs54445033 : List ℕ := combine (225913^3) (241^3) co54445033 rs225913 rs241
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr54445033 : Covers (54445033^3) rs54445033 := PowerfulCRT.product (m:=225913^3) (n:=241^3) (by decide) (by decide) co54445033 rr225913 rr241
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co58059641 : (225913^3).Coprime (257^3) := by decide +kernel
def rs58059641 : List ℕ := combine (225913^3) (257^3) co58059641 rs225913 rs257
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr58059641 : Covers (58059641^3) rs58059641 := PowerfulCRT.product (m:=225913^3) (n:=257^3) (by decide) (by decide) co58059641 rr225913 rr257
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co63481553 : (225913^3).Coprime (281^3) := by decide +kernel
def rs63481553 : List ℕ := combine (225913^3) (281^3) co63481553 rs225913 rs281
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr63481553 : Covers (63481553^3) rs63481553 := PowerfulCRT.product (m:=225913^3) (n:=281^3) (by decide) (by decide) co63481553 rr225913 rr281
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co70710769 : (225913^3).Coprime (313^3) := by decide +kernel
def rs70710769 : List ℕ := combine (225913^3) (313^3) co70710769 rs225913 rs313
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr70710769 : Covers (70710769^3) rs70710769 := PowerfulCRT.product (m:=225913^3) (n:=313^3) (by decide) (by decide) co70710769 rr225913 rr313
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co76132681 : (225913^3).Coprime (337^3) := by decide +kernel
def rs76132681 : List ℕ := combine (225913^3) (337^3) co76132681 rs225913 rs337
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr76132681 : Covers (76132681^3) rs76132681 := PowerfulCRT.product (m:=225913^3) (n:=337^3) (by decide) (by decide) co76132681 rr225913 rr337
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co79747289 : (225913^3).Coprime (353^3) := by decide +kernel
def rs79747289 : List ℕ := combine (225913^3) (353^3) co79747289 rs225913 rs353
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr79747289 : Covers (79747289^3) rs79747289 := PowerfulCRT.product (m:=225913^3) (n:=353^3) (by decide) (by decide) co79747289 rr225913 rr353
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co318257 : (1649^3).Coprime (193^3) := by decide +kernel
def rs318257 : List ℕ := combine (1649^3) (193^3) co318257 rs1649 rs193
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr318257 : Covers (318257^3) rs318257 := PowerfulCRT.product (m:=1649^3) (n:=193^3) (by decide) (by decide) co318257 rr1649 rr193
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co74153881 : (318257^3).Coprime (233^3) := by decide +kernel
def rs74153881 : List ℕ := combine (318257^3) (233^3) co74153881 rs318257 rs233
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr74153881 : Covers (74153881^3) rs74153881 := PowerfulCRT.product (m:=318257^3) (n:=233^3) (by decide) (by decide) co74153881 rr318257 rr233
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co76699937 : (318257^3).Coprime (241^3) := by decide +kernel
def rs76699937 : List ℕ := combine (318257^3) (241^3) co76699937 rs318257 rs241
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr76699937 : Covers (76699937^3) rs76699937 := PowerfulCRT.product (m:=318257^3) (n:=241^3) (by decide) (by decide) co76699937 rr318257 rr241
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co81792049 : (318257^3).Coprime (257^3) := by decide +kernel
def rs81792049 : List ℕ := combine (318257^3) (257^3) co81792049 rs318257 rs257
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr81792049 : Covers (81792049^3) rs81792049 := PowerfulCRT.product (m:=318257^3) (n:=257^3) (by decide) (by decide) co81792049 rr318257 rr257
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co89430217 : (318257^3).Coprime (281^3) := by decide +kernel
def rs89430217 : List ℕ := combine (318257^3) (281^3) co89430217 rs318257 rs281
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr89430217 : Covers (89430217^3) rs89430217 := PowerfulCRT.product (m:=318257^3) (n:=281^3) (by decide) (by decide) co89430217 rr318257 rr281
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co384217 : (1649^3).Coprime (233^3) := by decide +kernel
def rs384217 : List ℕ := combine (1649^3) (233^3) co384217 rs1649 rs233
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr384217 : Covers (384217^3) rs384217 := PowerfulCRT.product (m:=1649^3) (n:=233^3) (by decide) (by decide) co384217 rr1649 rr233
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co92596297 : (384217^3).Coprime (241^3) := by decide +kernel
def rs92596297 : List ℕ := combine (384217^3) (241^3) co92596297 rs384217 rs241
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr92596297 : Covers (92596297^3) rs92596297 := PowerfulCRT.product (m:=384217^3) (n:=241^3) (by decide) (by decide) co92596297 rr384217 rr241
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co98743769 : (384217^3).Coprime (257^3) := by decide +kernel
def rs98743769 : List ℕ := combine (384217^3) (257^3) co98743769 rs384217 rs257
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr98743769 : Covers (98743769^3) rs98743769 := PowerfulCRT.product (m:=384217^3) (n:=257^3) (by decide) (by decide) co98743769 rr384217 rr257
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co397409 : (1649^3).Coprime (241^3) := by decide +kernel
def rs397409 : List ℕ := combine (1649^3) (241^3) co397409 rs1649 rs241
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr397409 : Covers (397409^3) rs397409 := PowerfulCRT.product (m:=1649^3) (n:=241^3) (by decide) (by decide) co397409 rr1649 rr241
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co102134113 : (397409^3).Coprime (257^3) := by decide +kernel
def rs102134113 : List ℕ := combine (397409^3) (257^3) co102134113 rs397409 rs257
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr102134113 : Covers (102134113^3) rs102134113 := PowerfulCRT.product (m:=397409^3) (n:=257^3) (by decide) (by decide) co102134113 rr397409 rr257
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co1921 : (17^3).Coprime (113^3) := by decide +kernel
def rs1921 : List ℕ := combine (17^3) (113^3) co1921 rs17 rs113
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr1921 : Covers (1921^3) rs1921 := PowerfulCRT.product (m:=17^3) (n:=113^3) (by decide) (by decide) co1921 rr17 rr113
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co263177 : (1921^3).Coprime (137^3) := by decide +kernel
def rs263177 : List ℕ := combine (1921^3) (137^3) co263177 rs1921 rs137
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr263177 : Covers (263177^3) rs263177 := PowerfulCRT.product (m:=1921^3) (n:=137^3) (by decide) (by decide) co263177 rr1921 rr137
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co50793161 : (263177^3).Coprime (193^3) := by decide +kernel
def rs50793161 : List ℕ := combine (263177^3) (193^3) co50793161 rs263177 rs193
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr50793161 : Covers (50793161^3) rs50793161 := PowerfulCRT.product (m:=263177^3) (n:=193^3) (by decide) (by decide) co50793161 rr263177 rr193
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co61320241 : (263177^3).Coprime (233^3) := by decide +kernel
def rs61320241 : List ℕ := combine (263177^3) (233^3) co61320241 rs263177 rs233
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr61320241 : Covers (61320241^3) rs61320241 := PowerfulCRT.product (m:=263177^3) (n:=233^3) (by decide) (by decide) co61320241 rr263177 rr233
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co63425657 : (263177^3).Coprime (241^3) := by decide +kernel
def rs63425657 : List ℕ := combine (263177^3) (241^3) co63425657 rs263177 rs241
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr63425657 : Covers (63425657^3) rs63425657 := PowerfulCRT.product (m:=263177^3) (n:=241^3) (by decide) (by decide) co63425657 rr263177 rr241
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co67636489 : (263177^3).Coprime (257^3) := by decide +kernel
def rs67636489 : List ℕ := combine (263177^3) (257^3) co67636489 rs263177 rs257
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr67636489 : Covers (67636489^3) rs67636489 := PowerfulCRT.product (m:=263177^3) (n:=257^3) (by decide) (by decide) co67636489 rr263177 rr257
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co73952737 : (263177^3).Coprime (281^3) := by decide +kernel
def rs73952737 : List ℕ := combine (263177^3) (281^3) co73952737 rs263177 rs281
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr73952737 : Covers (73952737^3) rs73952737 := PowerfulCRT.product (m:=263177^3) (n:=281^3) (by decide) (by decide) co73952737 rr263177 rr281
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co82374401 : (263177^3).Coprime (313^3) := by decide +kernel
def rs82374401 : List ℕ := combine (263177^3) (313^3) co82374401 rs263177 rs313
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr82374401 : Covers (82374401^3) rs82374401 := PowerfulCRT.product (m:=263177^3) (n:=313^3) (by decide) (by decide) co82374401 rr263177 rr313
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co370753 : (1921^3).Coprime (193^3) := by decide +kernel
def rs370753 : List ℕ := combine (1921^3) (193^3) co370753 rs1921 rs193
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr370753 : Covers (370753^3) rs370753 := PowerfulCRT.product (m:=1921^3) (n:=193^3) (by decide) (by decide) co370753 rr1921 rr193
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co86385449 : (370753^3).Coprime (233^3) := by decide +kernel
def rs86385449 : List ℕ := combine (370753^3) (233^3) co86385449 rs370753 rs233
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr86385449 : Covers (86385449^3) rs86385449 := PowerfulCRT.product (m:=370753^3) (n:=233^3) (by decide) (by decide) co86385449 rr370753 rr233
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co89351473 : (370753^3).Coprime (241^3) := by decide +kernel
def rs89351473 : List ℕ := combine (370753^3) (241^3) co89351473 rs370753 rs241
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr89351473 : Covers (89351473^3) rs89351473 := PowerfulCRT.product (m:=370753^3) (n:=241^3) (by decide) (by decide) co89351473 rr370753 rr241
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co95283521 : (370753^3).Coprime (257^3) := by decide +kernel
def rs95283521 : List ℕ := combine (370753^3) (257^3) co95283521 rs370753 rs257
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr95283521 : Covers (95283521^3) rs95283521 := PowerfulCRT.product (m:=370753^3) (n:=257^3) (by decide) (by decide) co95283521 rr370753 rr257
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co447593 : (1921^3).Coprime (233^3) := by decide +kernel
def rs447593 : List ℕ := combine (1921^3) (233^3) co447593 rs1921 rs233
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr447593 : Covers (447593^3) rs447593 := PowerfulCRT.product (m:=1921^3) (n:=233^3) (by decide) (by decide) co447593 rr1921 rr233
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co107869913 : (447593^3).Coprime (241^3) := by decide +kernel
def rs107869913 : List ℕ := combine (447593^3) (241^3) co107869913 rs447593 rs241
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr107869913 : Covers (107869913^3) rs107869913 := PowerfulCRT.product (m:=447593^3) (n:=241^3) (by decide) (by decide) co107869913 rr447593 rr241
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co2329 : (17^3).Coprime (137^3) := by decide +kernel
def rs2329 : List ℕ := combine (17^3) (137^3) co2329 rs17 rs137
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr2329 : Covers (2329^3) rs2329 := PowerfulCRT.product (m:=17^3) (n:=137^3) (by decide) (by decide) co2329 rr17 rr137
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co449497 : (2329^3).Coprime (193^3) := by decide +kernel
def rs449497 : List ℕ := combine (2329^3) (193^3) co449497 rs2329 rs193
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr449497 : Covers (449497^3) rs449497 := PowerfulCRT.product (m:=2329^3) (n:=193^3) (by decide) (by decide) co449497 rr2329 rr193
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co104732801 : (449497^3).Coprime (233^3) := by decide +kernel
def rs104732801 : List ℕ := combine (449497^3) (233^3) co104732801 rs449497 rs233
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr104732801 : Covers (104732801^3) rs104732801 := PowerfulCRT.product (m:=449497^3) (n:=233^3) (by decide) (by decide) co104732801 rr449497 rr233
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co108328777 : (449497^3).Coprime (241^3) := by decide +kernel
def rs108328777 : List ℕ := combine (449497^3) (241^3) co108328777 rs449497 rs241
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr108328777 : Covers (108328777^3) rs108328777 := PowerfulCRT.product (m:=449497^3) (n:=241^3) (by decide) (by decide) co108328777 rr449497 rr241
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co2993 : (41^3).Coprime (73^3) := by decide +kernel
def rs2993 : List ℕ := combine (41^3) (73^3) co2993 rs41 rs73
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr2993 : Covers (2993^3) rs2993 := PowerfulCRT.product (m:=41^3) (n:=73^3) (by decide) (by decide) co2993 rr41 rr73
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co266377 : (2993^3).Coprime (89^3) := by decide +kernel
def rs266377 : List ℕ := combine (2993^3) (89^3) co266377 rs2993 rs89
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr266377 : Covers (266377^3) rs266377 := PowerfulCRT.product (m:=2993^3) (n:=89^3) (by decide) (by decide) co266377 rr2993 rr89
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co25838569 : (266377^3).Coprime (97^3) := by decide +kernel
def rs25838569 : List ℕ := combine (266377^3) (97^3) co25838569 rs266377 rs97
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr25838569 : Covers (25838569^3) rs25838569 := PowerfulCRT.product (m:=266377^3) (n:=97^3) (by decide) (by decide) co25838569 rr266377 rr97
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co30100601 : (266377^3).Coprime (113^3) := by decide +kernel
def rs30100601 : List ℕ := combine (266377^3) (113^3) co30100601 rs266377 rs113
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr30100601 : Covers (30100601^3) rs30100601 := PowerfulCRT.product (m:=266377^3) (n:=113^3) (by decide) (by decide) co30100601 rr266377 rr113
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co36493649 : (266377^3).Coprime (137^3) := by decide +kernel
def rs36493649 : List ℕ := combine (266377^3) (137^3) co36493649 rs266377 rs137
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr36493649 : Covers (36493649^3) rs36493649 := PowerfulCRT.product (m:=266377^3) (n:=137^3) (by decide) (by decide) co36493649 rr266377 rr137
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co51410761 : (266377^3).Coprime (193^3) := by decide +kernel
def rs51410761 : List ℕ := combine (266377^3) (193^3) co51410761 rs266377 rs193
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr51410761 : Covers (51410761^3) rs51410761 := PowerfulCRT.product (m:=266377^3) (n:=193^3) (by decide) (by decide) co51410761 rr266377 rr193
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co62065841 : (266377^3).Coprime (233^3) := by decide +kernel
def rs62065841 : List ℕ := combine (266377^3) (233^3) co62065841 rs266377 rs233
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr62065841 : Covers (62065841^3) rs62065841 := PowerfulCRT.product (m:=266377^3) (n:=233^3) (by decide) (by decide) co62065841 rr266377 rr233
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co64196857 : (266377^3).Coprime (241^3) := by decide +kernel
def rs64196857 : List ℕ := combine (266377^3) (241^3) co64196857 rs266377 rs241
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr64196857 : Covers (64196857^3) rs64196857 := PowerfulCRT.product (m:=266377^3) (n:=241^3) (by decide) (by decide) co64196857 rr266377 rr241
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co68458889 : (266377^3).Coprime (257^3) := by decide +kernel
def rs68458889 : List ℕ := combine (266377^3) (257^3) co68458889 rs266377 rs257
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr68458889 : Covers (68458889^3) rs68458889 := PowerfulCRT.product (m:=266377^3) (n:=257^3) (by decide) (by decide) co68458889 rr266377 rr257
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co74851937 : (266377^3).Coprime (281^3) := by decide +kernel
def rs74851937 : List ℕ := combine (266377^3) (281^3) co74851937 rs266377 rs281
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr74851937 : Covers (74851937^3) rs74851937 := PowerfulCRT.product (m:=266377^3) (n:=281^3) (by decide) (by decide) co74851937 rr266377 rr281
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co83376001 : (266377^3).Coprime (313^3) := by decide +kernel
def rs83376001 : List ℕ := combine (266377^3) (313^3) co83376001 rs266377 rs313
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr83376001 : Covers (83376001^3) rs83376001 := PowerfulCRT.product (m:=266377^3) (n:=313^3) (by decide) (by decide) co83376001 rr266377 rr313
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co290321 : (2993^3).Coprime (97^3) := by decide +kernel
def rs290321 : List ℕ := combine (2993^3) (97^3) co290321 rs2993 rs97
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr290321 : Covers (290321^3) rs290321 := PowerfulCRT.product (m:=2993^3) (n:=97^3) (by decide) (by decide) co290321 rr2993 rr97
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co32806273 : (290321^3).Coprime (113^3) := by decide +kernel
def rs32806273 : List ℕ := combine (290321^3) (113^3) co32806273 rs290321 rs113
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr32806273 : Covers (32806273^3) rs32806273 := PowerfulCRT.product (m:=290321^3) (n:=113^3) (by decide) (by decide) co32806273 rr290321 rr113
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co39773977 : (290321^3).Coprime (137^3) := by decide +kernel
def rs39773977 : List ℕ := combine (290321^3) (137^3) co39773977 rs290321 rs137
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr39773977 : Covers (39773977^3) rs39773977 := PowerfulCRT.product (m:=290321^3) (n:=137^3) (by decide) (by decide) co39773977 rr290321 rr137
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co56031953 : (290321^3).Coprime (193^3) := by decide +kernel
def rs56031953 : List ℕ := combine (290321^3) (193^3) co56031953 rs290321 rs193
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr56031953 : Covers (56031953^3) rs56031953 := PowerfulCRT.product (m:=290321^3) (n:=193^3) (by decide) (by decide) co56031953 rr290321 rr193
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co67644793 : (290321^3).Coprime (233^3) := by decide +kernel
def rs67644793 : List ℕ := combine (290321^3) (233^3) co67644793 rs290321 rs233
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr67644793 : Covers (67644793^3) rs67644793 := PowerfulCRT.product (m:=290321^3) (n:=233^3) (by decide) (by decide) co67644793 rr290321 rr233
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co69967361 : (290321^3).Coprime (241^3) := by decide +kernel
def rs69967361 : List ℕ := combine (290321^3) (241^3) co69967361 rs290321 rs241
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr69967361 : Covers (69967361^3) rs69967361 := PowerfulCRT.product (m:=290321^3) (n:=241^3) (by decide) (by decide) co69967361 rr290321 rr241
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co74612497 : (290321^3).Coprime (257^3) := by decide +kernel
def rs74612497 : List ℕ := combine (290321^3) (257^3) co74612497 rs290321 rs257
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr74612497 : Covers (74612497^3) rs74612497 := PowerfulCRT.product (m:=290321^3) (n:=257^3) (by decide) (by decide) co74612497 rr290321 rr257
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co81580201 : (290321^3).Coprime (281^3) := by decide +kernel
def rs81580201 : List ℕ := combine (290321^3) (281^3) co81580201 rs290321 rs281
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr81580201 : Covers (81580201^3) rs81580201 := PowerfulCRT.product (m:=290321^3) (n:=281^3) (by decide) (by decide) co81580201 rr290321 rr281
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co90870473 : (290321^3).Coprime (313^3) := by decide +kernel
def rs90870473 : List ℕ := combine (290321^3) (313^3) co90870473 rs290321 rs313
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr90870473 : Covers (90870473^3) rs90870473 := PowerfulCRT.product (m:=290321^3) (n:=313^3) (by decide) (by decide) co90870473 rr290321 rr313
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co338209 : (2993^3).Coprime (113^3) := by decide +kernel
def rs338209 : List ℕ := combine (2993^3) (113^3) co338209 rs2993 rs113
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr338209 : Covers (338209^3) rs338209 := PowerfulCRT.product (m:=2993^3) (n:=113^3) (by decide) (by decide) co338209 rr2993 rr113
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co46334633 : (338209^3).Coprime (137^3) := by decide +kernel
def rs46334633 : List ℕ := combine (338209^3) (137^3) co46334633 rs338209 rs137
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr46334633 : Covers (46334633^3) rs46334633 := PowerfulCRT.product (m:=338209^3) (n:=137^3) (by decide) (by decide) co46334633 rr338209 rr137
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co65274337 : (338209^3).Coprime (193^3) := by decide +kernel
def rs65274337 : List ℕ := combine (338209^3) (193^3) co65274337 rs338209 rs193
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr65274337 : Covers (65274337^3) rs65274337 := PowerfulCRT.product (m:=338209^3) (n:=193^3) (by decide) (by decide) co65274337 rr338209 rr193
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co78802697 : (338209^3).Coprime (233^3) := by decide +kernel
def rs78802697 : List ℕ := combine (338209^3) (233^3) co78802697 rs338209 rs233
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr78802697 : Covers (78802697^3) rs78802697 := PowerfulCRT.product (m:=338209^3) (n:=233^3) (by decide) (by decide) co78802697 rr338209 rr233
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co81508369 : (338209^3).Coprime (241^3) := by decide +kernel
def rs81508369 : List ℕ := combine (338209^3) (241^3) co81508369 rs338209 rs241
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr81508369 : Covers (81508369^3) rs81508369 := PowerfulCRT.product (m:=338209^3) (n:=241^3) (by decide) (by decide) co81508369 rr338209 rr241
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co86919713 : (338209^3).Coprime (257^3) := by decide +kernel
def rs86919713 : List ℕ := combine (338209^3) (257^3) co86919713 rs338209 rs257
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr86919713 : Covers (86919713^3) rs86919713 := PowerfulCRT.product (m:=338209^3) (n:=257^3) (by decide) (by decide) co86919713 rr338209 rr257
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co95036729 : (338209^3).Coprime (281^3) := by decide +kernel
def rs95036729 : List ℕ := combine (338209^3) (281^3) co95036729 rs338209 rs281
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr95036729 : Covers (95036729^3) rs95036729 := PowerfulCRT.product (m:=338209^3) (n:=281^3) (by decide) (by decide) co95036729 rr338209 rr281
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co410041 : (2993^3).Coprime (137^3) := by decide +kernel
def rs410041 : List ℕ := combine (2993^3) (137^3) co410041 rs2993 rs137
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr410041 : Covers (410041^3) rs410041 := PowerfulCRT.product (m:=2993^3) (n:=137^3) (by decide) (by decide) co410041 rr2993 rr137
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co79137913 : (410041^3).Coprime (193^3) := by decide +kernel
def rs79137913 : List ℕ := combine (410041^3) (193^3) co79137913 rs410041 rs193
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr79137913 : Covers (79137913^3) rs79137913 := PowerfulCRT.product (m:=410041^3) (n:=193^3) (by decide) (by decide) co79137913 rr410041 rr193
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co95539553 : (410041^3).Coprime (233^3) := by decide +kernel
def rs95539553 : List ℕ := combine (410041^3) (233^3) co95539553 rs410041 rs233
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr95539553 : Covers (95539553^3) rs95539553 := PowerfulCRT.product (m:=410041^3) (n:=233^3) (by decide) (by decide) co95539553 rr410041 rr233
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co98819881 : (410041^3).Coprime (241^3) := by decide +kernel
def rs98819881 : List ℕ := combine (410041^3) (241^3) co98819881 rs410041 rs241
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr98819881 : Covers (98819881^3) rs98819881 := PowerfulCRT.product (m:=410041^3) (n:=241^3) (by decide) (by decide) co98819881 rr410041 rr241
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co105380537 : (410041^3).Coprime (257^3) := by decide +kernel
def rs105380537 : List ℕ := combine (410041^3) (257^3) co105380537 rs410041 rs257
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr105380537 : Covers (105380537^3) rs105380537 := PowerfulCRT.product (m:=410041^3) (n:=257^3) (by decide) (by decide) co105380537 rr410041 rr257
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co3649 : (41^3).Coprime (89^3) := by decide +kernel
def rs3649 : List ℕ := combine (41^3) (89^3) co3649 rs41 rs89
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr3649 : Covers (3649^3) rs3649 := PowerfulCRT.product (m:=41^3) (n:=89^3) (by decide) (by decide) co3649 rr41 rr89
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co353953 : (3649^3).Coprime (97^3) := by decide +kernel
def rs353953 : List ℕ := combine (3649^3) (97^3) co353953 rs3649 rs97
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr353953 : Covers (353953^3) rs353953 := PowerfulCRT.product (m:=3649^3) (n:=97^3) (by decide) (by decide) co353953 rr3649 rr97
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co39996689 : (353953^3).Coprime (113^3) := by decide +kernel
def rs39996689 : List ℕ := combine (353953^3) (113^3) co39996689 rs353953 rs113
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr39996689 : Covers (39996689^3) rs39996689 := PowerfulCRT.product (m:=353953^3) (n:=113^3) (by decide) (by decide) co39996689 rr353953 rr113
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co48491561 : (353953^3).Coprime (137^3) := by decide +kernel
def rs48491561 : List ℕ := combine (353953^3) (137^3) co48491561 rs353953 rs137
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr48491561 : Covers (48491561^3) rs48491561 := PowerfulCRT.product (m:=353953^3) (n:=137^3) (by decide) (by decide) co48491561 rr353953 rr137
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co68312929 : (353953^3).Coprime (193^3) := by decide +kernel
def rs68312929 : List ℕ := combine (353953^3) (193^3) co68312929 rs353953 rs193
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr68312929 : Covers (68312929^3) rs68312929 := PowerfulCRT.product (m:=353953^3) (n:=193^3) (by decide) (by decide) co68312929 rr353953 rr193
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co82471049 : (353953^3).Coprime (233^3) := by decide +kernel
def rs82471049 : List ℕ := combine (353953^3) (233^3) co82471049 rs353953 rs233
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr82471049 : Covers (82471049^3) rs82471049 := PowerfulCRT.product (m:=353953^3) (n:=233^3) (by decide) (by decide) co82471049 rr353953 rr233
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co85302673 : (353953^3).Coprime (241^3) := by decide +kernel
def rs85302673 : List ℕ := combine (353953^3) (241^3) co85302673 rs353953 rs241
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr85302673 : Covers (85302673^3) rs85302673 := PowerfulCRT.product (m:=353953^3) (n:=241^3) (by decide) (by decide) co85302673 rr353953 rr241
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co90965921 : (353953^3).Coprime (257^3) := by decide +kernel
def rs90965921 : List ℕ := combine (353953^3) (257^3) co90965921 rs353953 rs257
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr90965921 : Covers (90965921^3) rs90965921 := PowerfulCRT.product (m:=353953^3) (n:=257^3) (by decide) (by decide) co90965921 rr353953 rr257
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co99460793 : (353953^3).Coprime (281^3) := by decide +kernel
def rs99460793 : List ℕ := combine (353953^3) (281^3) co99460793 rs353953 rs281
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr99460793 : Covers (99460793^3) rs99460793 := PowerfulCRT.product (m:=353953^3) (n:=281^3) (by decide) (by decide) co99460793 rr353953 rr281
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co412337 : (3649^3).Coprime (113^3) := by decide +kernel
def rs412337 : List ℕ := combine (3649^3) (113^3) co412337 rs3649 rs113
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr412337 : Covers (412337^3) rs412337 := PowerfulCRT.product (m:=3649^3) (n:=113^3) (by decide) (by decide) co412337 rr3649 rr113
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co56490169 : (412337^3).Coprime (137^3) := by decide +kernel
def rs56490169 : List ℕ := combine (412337^3) (137^3) co56490169 rs412337 rs137
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr56490169 : Covers (56490169^3) rs56490169 := PowerfulCRT.product (m:=412337^3) (n:=137^3) (by decide) (by decide) co56490169 rr412337 rr137
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co79581041 : (412337^3).Coprime (193^3) := by decide +kernel
def rs79581041 : List ℕ := combine (412337^3) (193^3) co79581041 rs412337 rs193
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr79581041 : Covers (79581041^3) rs79581041 := PowerfulCRT.product (m:=412337^3) (n:=193^3) (by decide) (by decide) co79581041 rr412337 rr193
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co96074521 : (412337^3).Coprime (233^3) := by decide +kernel
def rs96074521 : List ℕ := combine (412337^3) (233^3) co96074521 rs412337 rs233
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr96074521 : Covers (96074521^3) rs96074521 := PowerfulCRT.product (m:=412337^3) (n:=233^3) (by decide) (by decide) co96074521 rr412337 rr233
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co99373217 : (412337^3).Coprime (241^3) := by decide +kernel
def rs99373217 : List ℕ := combine (412337^3) (241^3) co99373217 rs412337 rs241
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr99373217 : Covers (99373217^3) rs99373217 := PowerfulCRT.product (m:=412337^3) (n:=241^3) (by decide) (by decide) co99373217 rr412337 rr241
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co105970609 : (412337^3).Coprime (257^3) := by decide +kernel
def rs105970609 : List ℕ := combine (412337^3) (257^3) co105970609 rs412337 rs257
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr105970609 : Covers (105970609^3) rs105970609 := PowerfulCRT.product (m:=412337^3) (n:=257^3) (by decide) (by decide) co105970609 rr412337 rr257
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co499913 : (3649^3).Coprime (137^3) := by decide +kernel
def rs499913 : List ℕ := combine (3649^3) (137^3) co499913 rs3649 rs137
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr499913 : Covers (499913^3) rs499913 := PowerfulCRT.product (m:=3649^3) (n:=137^3) (by decide) (by decide) co499913 rr3649 rr137
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co96483209 : (499913^3).Coprime (193^3) := by decide +kernel
def rs96483209 : List ℕ := combine (499913^3) (193^3) co96483209 rs499913 rs193
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr96483209 : Covers (96483209^3) rs96483209 := PowerfulCRT.product (m:=499913^3) (n:=193^3) (by decide) (by decide) co96483209 rr499913 rr193
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co116479729 : (499913^3).Coprime (233^3) := by decide +kernel
def rs116479729 : List ℕ := combine (499913^3) (233^3) co116479729 rs499913 rs233
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr116479729 : Covers (116479729^3) rs116479729 := PowerfulCRT.product (m:=499913^3) (n:=233^3) (by decide) (by decide) co116479729 rr499913 rr233
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co120479033 : (499913^3).Coprime (241^3) := by decide +kernel
def rs120479033 : List ℕ := combine (499913^3) (241^3) co120479033 rs499913 rs241
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr120479033 : Covers (120479033^3) rs120479033 := PowerfulCRT.product (m:=499913^3) (n:=241^3) (by decide) (by decide) co120479033 rr499913 rr241
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co3977 : (41^3).Coprime (97^3) := by decide +kernel
def rs3977 : List ℕ := combine (41^3) (97^3) co3977 rs41 rs97
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr3977 : Covers (3977^3) rs3977 := PowerfulCRT.product (m:=41^3) (n:=97^3) (by decide) (by decide) co3977 rr41 rr97
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co449401 : (3977^3).Coprime (113^3) := by decide +kernel
def rs449401 : List ℕ := combine (3977^3) (113^3) co449401 rs3977 rs113
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr449401 : Covers (449401^3) rs449401 := PowerfulCRT.product (m:=3977^3) (n:=113^3) (by decide) (by decide) co449401 rr3977 rr113
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co61567937 : (449401^3).Coprime (137^3) := by decide +kernel
def rs61567937 : List ℕ := combine (449401^3) (137^3) co61567937 rs449401 rs137
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr61567937 : Covers (61567937^3) rs61567937 := PowerfulCRT.product (m:=449401^3) (n:=137^3) (by decide) (by decide) co61567937 rr449401 rr137
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co86734393 : (449401^3).Coprime (193^3) := by decide +kernel
def rs86734393 : List ℕ := combine (449401^3) (193^3) co86734393 rs449401 rs193
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr86734393 : Covers (86734393^3) rs86734393 := PowerfulCRT.product (m:=449401^3) (n:=193^3) (by decide) (by decide) co86734393 rr449401 rr193
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co104710433 : (449401^3).Coprime (233^3) := by decide +kernel
def rs104710433 : List ℕ := combine (449401^3) (233^3) co104710433 rs449401 rs233
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr104710433 : Covers (104710433^3) rs104710433 := PowerfulCRT.product (m:=449401^3) (n:=233^3) (by decide) (by decide) co104710433 rr449401 rr233
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co108305641 : (449401^3).Coprime (241^3) := by decide +kernel
def rs108305641 : List ℕ := combine (449401^3) (241^3) co108305641 rs449401 rs241
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr108305641 : Covers (108305641^3) rs108305641 := PowerfulCRT.product (m:=449401^3) (n:=241^3) (by decide) (by decide) co108305641 rr449401 rr241
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co544849 : (3977^3).Coprime (137^3) := by decide +kernel
def rs544849 : List ℕ := combine (3977^3) (137^3) co544849 rs3977 rs137
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr544849 : Covers (544849^3) rs544849 := PowerfulCRT.product (m:=3977^3) (n:=137^3) (by decide) (by decide) co544849 rr3977 rr137
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co105155857 : (544849^3).Coprime (193^3) := by decide +kernel
def rs105155857 : List ℕ := combine (544849^3) (193^3) co105155857 rs544849 rs193
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr105155857 : Covers (105155857^3) rs105155857 := PowerfulCRT.product (m:=544849^3) (n:=193^3) (by decide) (by decide) co105155857 rr544849 rr193
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co4633 : (41^3).Coprime (113^3) := by decide +kernel
def rs4633 : List ℕ := combine (41^3) (113^3) co4633 rs41 rs113
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr4633 : Covers (4633^3) rs4633 := PowerfulCRT.product (m:=41^3) (n:=113^3) (by decide) (by decide) co4633 rr41 rr113
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co634721 : (4633^3).Coprime (137^3) := by decide +kernel
def rs634721 : List ℕ := combine (4633^3) (137^3) co634721 rs4633 rs137
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr634721 : Covers (634721^3) rs634721 := PowerfulCRT.product (m:=4633^3) (n:=137^3) (by decide) (by decide) co634721 rr4633 rr137
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co122501153 : (634721^3).Coprime (193^3) := by decide +kernel
def rs122501153 : List ℕ := combine (634721^3) (193^3) co122501153 rs634721 rs193
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr122501153 : Covers (122501153^3) rs122501153 := PowerfulCRT.product (m:=634721^3) (n:=193^3) (by decide) (by decide) co122501153 rr634721 rr193
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co6497 : (73^3).Coprime (89^3) := by decide +kernel
def rs6497 : List ℕ := combine (73^3) (89^3) co6497 rs73 rs89
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr6497 : Covers (6497^3) rs6497 := PowerfulCRT.product (m:=73^3) (n:=89^3) (by decide) (by decide) co6497 rr73 rr89
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co630209 : (6497^3).Coprime (97^3) := by decide +kernel
def rs630209 : List ℕ := combine (6497^3) (97^3) co630209 rs6497 rs97
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr630209 : Covers (630209^3) rs630209 := PowerfulCRT.product (m:=6497^3) (n:=97^3) (by decide) (by decide) co630209 rr6497 rr97
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co71213617 : (630209^3).Coprime (113^3) := by decide +kernel
def rs71213617 : List ℕ := combine (630209^3) (113^3) co71213617 rs630209 rs113
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr71213617 : Covers (71213617^3) rs71213617 := PowerfulCRT.product (m:=630209^3) (n:=113^3) (by decide) (by decide) co71213617 rr630209 rr113
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co86338633 : (630209^3).Coprime (137^3) := by decide +kernel
def rs86338633 : List ℕ := combine (630209^3) (137^3) co86338633 rs630209 rs137
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr86338633 : Covers (86338633^3) rs86338633 := PowerfulCRT.product (m:=630209^3) (n:=137^3) (by decide) (by decide) co86338633 rr630209 rr137
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co121630337 : (630209^3).Coprime (193^3) := by decide +kernel
def rs121630337 : List ℕ := combine (630209^3) (193^3) co121630337 rs630209 rs193
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr121630337 : Covers (121630337^3) rs121630337 := PowerfulCRT.product (m:=630209^3) (n:=193^3) (by decide) (by decide) co121630337 rr630209 rr193
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co734161 : (6497^3).Coprime (113^3) := by decide +kernel
def rs734161 : List ℕ := combine (6497^3) (113^3) co734161 rs6497 rs113
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr734161 : Covers (734161^3) rs734161 := PowerfulCRT.product (m:=6497^3) (n:=113^3) (by decide) (by decide) co734161 rr6497 rr113
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co100580057 : (734161^3).Coprime (137^3) := by decide +kernel
def rs100580057 : List ℕ := combine (734161^3) (137^3) co100580057 rs734161 rs137
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr100580057 : Covers (100580057^3) rs100580057 := PowerfulCRT.product (m:=734161^3) (n:=137^3) (by decide) (by decide) co100580057 rr734161 rr137
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co141693073 : (734161^3).Coprime (193^3) := by decide +kernel
def rs141693073 : List ℕ := combine (734161^3) (193^3) co141693073 rs734161 rs193
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr141693073 : Covers (141693073^3) rs141693073 := PowerfulCRT.product (m:=734161^3) (n:=193^3) (by decide) (by decide) co141693073 rr734161 rr193
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co7081 : (73^3).Coprime (97^3) := by decide +kernel
def rs7081 : List ℕ := combine (73^3) (97^3) co7081 rs73 rs97
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr7081 : Covers (7081^3) rs7081 := PowerfulCRT.product (m:=73^3) (n:=97^3) (by decide) (by decide) co7081 rr73 rr97
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co800153 : (7081^3).Coprime (113^3) := by decide +kernel
def rs800153 : List ℕ := combine (7081^3) (113^3) co800153 rs7081 rs113
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr800153 : Covers (800153^3) rs800153 := PowerfulCRT.product (m:=7081^3) (n:=113^3) (by decide) (by decide) co800153 rr7081 rr113
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co109620961 : (800153^3).Coprime (137^3) := by decide +kernel
def rs109620961 : List ℕ := combine (800153^3) (137^3) co109620961 rs800153 rs137
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr109620961 : Covers (109620961^3) rs109620961 := PowerfulCRT.product (m:=800153^3) (n:=137^3) (by decide) (by decide) co109620961 rr800153 rr137
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co8633 : (89^3).Coprime (97^3) := by decide +kernel
def rs8633 : List ℕ := combine (89^3) (97^3) co8633 rs89 rs97
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr8633 : Covers (8633^3) rs8633 := PowerfulCRT.product (m:=89^3) (n:=97^3) (by decide) (by decide) co8633 rr89 rr97
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co975529 : (8633^3).Coprime (113^3) := by decide +kernel
def rs975529 : List ℕ := combine (8633^3) (113^3) co975529 rs8633 rs113
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr975529 : Covers (975529^3) rs975529 := PowerfulCRT.product (m:=8633^3) (n:=113^3) (by decide) (by decide) co975529 rr8633 rr113
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co133647473 : (975529^3).Coprime (137^3) := by decide +kernel
def rs133647473 : List ℕ := combine (975529^3) (137^3) co133647473 rs975529 rs137
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr133647473 : Covers (133647473^3) rs133647473 := PowerfulCRT.product (m:=975529^3) (n:=137^3) (by decide) (by decide) co133647473 rr975529 rr137
end PowerfulEuclid.Divisors

namespace PowerfulEuclid.Divisors
open PowerfulCRT
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no4528409 : ExcludesDivisor 4528409 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr4528409 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no4935457 : ExcludesDivisor 4935457 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr4935457 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no5749553 : ExcludesDivisor 5749553 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr5749553 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no6970697 : ExcludesDivisor 6970697 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr6970697 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no9820033 : ExcludesDivisor 9820033 := by
  refine exclude_divisor (bad:=[521]) (by decide) (by decide) ?_ rr9820033 ?_
  · intro p h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    subst p
    norm_num
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no11855273 : ExcludesDivisor 11855273 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr11855273 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no12262321 : ExcludesDivisor 12262321 := by
  refine exclude_divisor (bad:=[1129]) (by decide) (by decide) ?_ rr12262321 ?_
  · intro p h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    subst p
    norm_num
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no13076417 : ExcludesDivisor 13076417 := by
  refine exclude_divisor (bad:=[508513, 362403613095889]) (by decide) (by decide) ?_ rr13076417 ?_
  · intro p h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h|h <;> subst p <;> first | exact largeWitness | norm_num
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no14297561 : ExcludesDivisor 14297561 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr14297561 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no15925753 : ExcludesDivisor 15925753 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr15925753 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no17146897 : ExcludesDivisor 17146897 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr17146897 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no17960993 : ExcludesDivisor 17960993 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr17960993 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no20403281 : ExcludesDivisor 20403281 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr20403281 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no20810329 : ExcludesDivisor 20810329 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr20810329 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no22031473 : ExcludesDivisor 22031473 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr22031473 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no22845569 : ExcludesDivisor 22845569 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr22845569 ?_
  · simp
  · decide +kernel
def group0 : List ℕ := [4528409, 4935457, 5749553, 6970697, 9820033, 11855273, 12262321, 13076417, 14297561, 15925753, 17146897, 17960993, 20403281, 20810329, 22031473, 22845569]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem all0 : ∀ d∈group0,ExcludesDivisor d := by
  intro d h
  simp only [group0,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact h ▸ no4528409
  · exact h ▸ no4935457
  · exact h ▸ no5749553
  · exact h ▸ no6970697
  · exact h ▸ no9820033
  · exact h ▸ no11855273
  · exact h ▸ no12262321
  · exact h ▸ no13076417
  · exact h ▸ no14297561
  · exact h ▸ no15925753
  · exact h ▸ no17146897
  · exact h ▸ no17960993
  · exact h ▸ no20403281
  · exact h ▸ no20810329
  · exact h ▸ no22031473
  · exact h ▸ no22845569
end PowerfulEuclid.Divisors

namespace PowerfulEuclid.Divisors
open PowerfulCRT
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no23252617 : ExcludesDivisor 23252617 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr23252617 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no26509001 : ExcludesDivisor 26509001 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr26509001 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no28951289 : ExcludesDivisor 28951289 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr28951289 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no29358337 : ExcludesDivisor 29358337 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr29358337 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no30172433 : ExcludesDivisor 30172433 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr30172433 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no30579481 : ExcludesDivisor 30579481 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr30579481 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no31393577 : ExcludesDivisor 31393577 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr31393577 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no32614721 : ExcludesDivisor 32614721 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr32614721 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no34242913 : ExcludesDivisor 34242913 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr34242913 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no6017201 : ExcludesDivisor 6017201 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr6017201 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no7009729 : ExcludesDivisor 7009729 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr7009729 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no8498521 : ExcludesDivisor 8498521 := by
  refine exclude_divisor (bad:=[2]) (by decide) (by decide) ?_ rr8498521 ?_
  · intro p h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    subst p
    norm_num
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no11972369 : ExcludesDivisor 11972369 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr11972369 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no14453689 : ExcludesDivisor 14453689 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr14453689 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no14949953 : ExcludesDivisor 14949953 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr14949953 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no15942481 : ExcludesDivisor 15942481 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr15942481 ?_
  · simp
  · decide +kernel
def group1 : List ℕ := [23252617, 26509001, 28951289, 29358337, 30172433, 30579481, 31393577, 32614721, 34242913, 6017201, 7009729, 8498521, 11972369, 14453689, 14949953, 15942481]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem all1 : ∀ d∈group1,ExcludesDivisor d := by
  intro d h
  simp only [group1,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact h ▸ no23252617
  · exact h ▸ no26509001
  · exact h ▸ no28951289
  · exact h ▸ no29358337
  · exact h ▸ no30172433
  · exact h ▸ no30579481
  · exact h ▸ no31393577
  · exact h ▸ no32614721
  · exact h ▸ no34242913
  · exact h ▸ no6017201
  · exact h ▸ no7009729
  · exact h ▸ no8498521
  · exact h ▸ no11972369
  · exact h ▸ no14453689
  · exact h ▸ no14949953
  · exact h ▸ no15942481
end PowerfulEuclid.Divisors

namespace PowerfulEuclid.Divisors
open PowerfulCRT
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no17431273 : ExcludesDivisor 17431273 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr17431273 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no19416329 : ExcludesDivisor 19416329 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr19416329 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no20905121 : ExcludesDivisor 20905121 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr20905121 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no21897649 : ExcludesDivisor 21897649 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr21897649 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no24875233 : ExcludesDivisor 24875233 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr24875233 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no25371497 : ExcludesDivisor 25371497 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr25371497 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no26860289 : ExcludesDivisor 26860289 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr26860289 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no27852817 : ExcludesDivisor 27852817 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr27852817 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no28349081 : ExcludesDivisor 28349081 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr28349081 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no32319193 : ExcludesDivisor 32319193 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr32319193 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no35296777 : ExcludesDivisor 35296777 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr35296777 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no35793041 : ExcludesDivisor 35793041 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr35793041 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no36785569 : ExcludesDivisor 36785569 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr36785569 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no37281833 : ExcludesDivisor 37281833 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr37281833 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no38274361 : ExcludesDivisor 38274361 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr38274361 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no39763153 : ExcludesDivisor 39763153 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr39763153 ?_
  · simp
  · decide +kernel
def group2 : List ℕ := [17431273, 19416329, 20905121, 21897649, 24875233, 25371497, 26860289, 27852817, 28349081, 32319193, 35296777, 35793041, 36785569, 37281833, 38274361, 39763153]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem all2 : ∀ d∈group2,ExcludesDivisor d := by
  intro d h
  simp only [group2,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact h ▸ no17431273
  · exact h ▸ no19416329
  · exact h ▸ no20905121
  · exact h ▸ no21897649
  · exact h ▸ no24875233
  · exact h ▸ no25371497
  · exact h ▸ no26860289
  · exact h ▸ no27852817
  · exact h ▸ no28349081
  · exact h ▸ no32319193
  · exact h ▸ no35296777
  · exact h ▸ no35793041
  · exact h ▸ no36785569
  · exact h ▸ no37281833
  · exact h ▸ no38274361
  · exact h ▸ no39763153
end PowerfulEuclid.Divisors

namespace PowerfulEuclid.Divisors
open PowerfulCRT
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no41748209 : ExcludesDivisor 41748209 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr41748209 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no7639817 : ExcludesDivisor 7639817 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr7639817 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no9262433 : ExcludesDivisor 9262433 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr9262433 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no13048537 : ExcludesDivisor 13048537 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr13048537 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no15752897 : ExcludesDivisor 15752897 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr15752897 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no16293769 : ExcludesDivisor 16293769 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr16293769 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no17375513 : ExcludesDivisor 17375513 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr17375513 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no18998129 : ExcludesDivisor 18998129 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr18998129 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no21161617 : ExcludesDivisor 21161617 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr21161617 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no22784233 : ExcludesDivisor 22784233 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr22784233 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no23865977 : ExcludesDivisor 23865977 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr23865977 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no27111209 : ExcludesDivisor 27111209 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr27111209 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no27652081 : ExcludesDivisor 27652081 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr27652081 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no29274697 : ExcludesDivisor 29274697 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr29274697 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no30356441 : ExcludesDivisor 30356441 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr30356441 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no30897313 : ExcludesDivisor 30897313 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr30897313 ?_
  · simp
  · decide +kernel
def group3 : List ℕ := [41748209, 7639817, 9262433, 13048537, 15752897, 16293769, 17375513, 18998129, 21161617, 22784233, 23865977, 27111209, 27652081, 29274697, 30356441, 30897313]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem all3 : ∀ d∈group3,ExcludesDivisor d := by
  intro d h
  simp only [group3,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact h ▸ no41748209
  · exact h ▸ no7639817
  · exact h ▸ no9262433
  · exact h ▸ no13048537
  · exact h ▸ no15752897
  · exact h ▸ no16293769
  · exact h ▸ no17375513
  · exact h ▸ no18998129
  · exact h ▸ no21161617
  · exact h ▸ no22784233
  · exact h ▸ no23865977
  · exact h ▸ no27111209
  · exact h ▸ no27652081
  · exact h ▸ no29274697
  · exact h ▸ no30356441
  · exact h ▸ no30897313
end PowerfulEuclid.Divisors

namespace PowerfulEuclid.Divisors
open PowerfulCRT
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no35224289 : ExcludesDivisor 35224289 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr35224289 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no38469521 : ExcludesDivisor 38469521 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr38469521 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no39010393 : ExcludesDivisor 39010393 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr39010393 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no40092137 : ExcludesDivisor 40092137 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr40092137 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no40633009 : ExcludesDivisor 40633009 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr40633009 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no41714753 : ExcludesDivisor 41714753 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr41714753 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no43337369 : ExcludesDivisor 43337369 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr43337369 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no10790257 : ExcludesDivisor 10790257 := by
  refine exclude_divisor (bad:=[622129]) (by decide) (by decide) ?_ rr10790257 ?_
  · intro p h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    subst p
    norm_num
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no15200873 : ExcludesDivisor 15200873 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr15200873 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no18351313 : ExcludesDivisor 18351313 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr18351313 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no18981401 : ExcludesDivisor 18981401 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr18981401 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no20241577 : ExcludesDivisor 20241577 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr20241577 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no22131841 : ExcludesDivisor 22131841 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr22131841 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no24652193 : ExcludesDivisor 24652193 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr24652193 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no26542457 : ExcludesDivisor 26542457 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr26542457 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no27802633 : ExcludesDivisor 27802633 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr27802633 ?_
  · simp
  · decide +kernel
def group4 : List ℕ := [35224289, 38469521, 39010393, 40092137, 40633009, 41714753, 43337369, 10790257, 15200873, 18351313, 18981401, 20241577, 22131841, 24652193, 26542457, 27802633]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem all4 : ∀ d∈group4,ExcludesDivisor d := by
  intro d h
  simp only [group4,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact h ▸ no35224289
  · exact h ▸ no38469521
  · exact h ▸ no39010393
  · exact h ▸ no40092137
  · exact h ▸ no40633009
  · exact h ▸ no41714753
  · exact h ▸ no43337369
  · exact h ▸ no10790257
  · exact h ▸ no15200873
  · exact h ▸ no18351313
  · exact h ▸ no18981401
  · exact h ▸ no20241577
  · exact h ▸ no22131841
  · exact h ▸ no24652193
  · exact h ▸ no26542457
  · exact h ▸ no27802633
end PowerfulEuclid.Divisors

namespace PowerfulEuclid.Divisors
open PowerfulCRT
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no31583161 : ExcludesDivisor 31583161 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr31583161 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no32213249 : ExcludesDivisor 32213249 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr32213249 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no34103513 : ExcludesDivisor 34103513 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr34103513 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no35363689 : ExcludesDivisor 35363689 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr35363689 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no35993777 : ExcludesDivisor 35993777 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr35993777 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no41034481 : ExcludesDivisor 41034481 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr41034481 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no44815009 : ExcludesDivisor 44815009 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr44815009 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no45445097 : ExcludesDivisor 45445097 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr45445097 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no46705273 : ExcludesDivisor 46705273 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr46705273 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no47335361 : ExcludesDivisor 47335361 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr47335361 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no18429377 : ExcludesDivisor 18429377 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr18429377 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no22248937 : ExcludesDivisor 22248937 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr22248937 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no23012849 : ExcludesDivisor 23012849 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr23012849 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no24540673 : ExcludesDivisor 24540673 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr24540673 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no26832409 : ExcludesDivisor 26832409 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr26832409 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no29888057 : ExcludesDivisor 29888057 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr29888057 ?_
  · simp
  · decide +kernel
def group5 : List ℕ := [31583161, 32213249, 34103513, 35363689, 35993777, 41034481, 44815009, 45445097, 46705273, 47335361, 18429377, 22248937, 23012849, 24540673, 26832409, 29888057]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem all5 : ∀ d∈group5,ExcludesDivisor d := by
  intro d h
  simp only [group5,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact h ▸ no31583161
  · exact h ▸ no32213249
  · exact h ▸ no34103513
  · exact h ▸ no35363689
  · exact h ▸ no35993777
  · exact h ▸ no41034481
  · exact h ▸ no44815009
  · exact h ▸ no45445097
  · exact h ▸ no46705273
  · exact h ▸ no47335361
  · exact h ▸ no18429377
  · exact h ▸ no22248937
  · exact h ▸ no23012849
  · exact h ▸ no24540673
  · exact h ▸ no26832409
  · exact h ▸ no29888057
end PowerfulEuclid.Divisors

namespace PowerfulEuclid.Divisors
open PowerfulCRT
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no32179793 : ExcludesDivisor 32179793 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr32179793 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no33707617 : ExcludesDivisor 33707617 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr33707617 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no38291089 : ExcludesDivisor 38291089 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr38291089 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no39055001 : ExcludesDivisor 39055001 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr39055001 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no41346737 : ExcludesDivisor 41346737 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr41346737 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no42874561 : ExcludesDivisor 42874561 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr42874561 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no43638473 : ExcludesDivisor 43638473 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr43638473 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no49749769 : ExcludesDivisor 49749769 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr49749769 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no31343393 : ExcludesDivisor 31343393 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr31343393 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no32419561 : ExcludesDivisor 32419561 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr32419561 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no34571897 : ExcludesDivisor 34571897 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr34571897 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no37800401 : ExcludesDivisor 37800401 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr37800401 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no42105073 : ExcludesDivisor 42105073 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr42105073 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no45333577 : ExcludesDivisor 45333577 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr45333577 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no47485913 : ExcludesDivisor 47485913 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr47485913 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no53942921 : ExcludesDivisor 53942921 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr53942921 ?_
  · simp
  · decide +kernel
def group6 : List ℕ := [32179793, 33707617, 38291089, 39055001, 41346737, 42874561, 43638473, 49749769, 31343393, 32419561, 34571897, 37800401, 42105073, 45333577, 47485913, 53942921]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem all6 : ∀ d∈group6,ExcludesDivisor d := by
  intro d h
  simp only [group6,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact h ▸ no32179793
  · exact h ▸ no33707617
  · exact h ▸ no38291089
  · exact h ▸ no39055001
  · exact h ▸ no41346737
  · exact h ▸ no42874561
  · exact h ▸ no43638473
  · exact h ▸ no49749769
  · exact h ▸ no31343393
  · exact h ▸ no32419561
  · exact h ▸ no34571897
  · exact h ▸ no37800401
  · exact h ▸ no42105073
  · exact h ▸ no45333577
  · exact h ▸ no47485913
  · exact h ▸ no53942921
end PowerfulEuclid.Divisors

namespace PowerfulEuclid.Divisors
open PowerfulCRT
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no55019089 : ExcludesDivisor 55019089 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr55019089 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no58247593 : ExcludesDivisor 58247593 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr58247593 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no60399929 : ExcludesDivisor 60399929 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr60399929 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no61476097 : ExcludesDivisor 61476097 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr61476097 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no39138641 : ExcludesDivisor 39138641 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr39138641 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no41737057 : ExcludesDivisor 41737057 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr41737057 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no45634681 : ExcludesDivisor 45634681 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr45634681 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no50831513 : ExcludesDivisor 50831513 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr50831513 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no54729137 : ExcludesDivisor 54729137 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr54729137 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no57327553 : ExcludesDivisor 57327553 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr57327553 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no65122801 : ExcludesDivisor 65122801 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr65122801 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no66422009 : ExcludesDivisor 66422009 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr66422009 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no43170089 : ExcludesDivisor 43170089 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr43170089 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no47201537 : ExcludesDivisor 47201537 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr47201537 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no52576801 : ExcludesDivisor 52576801 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr52576801 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no56608249 : ExcludesDivisor 56608249 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr56608249 ?_
  · simp
  · decide +kernel
def group7 : List ℕ := [55019089, 58247593, 60399929, 61476097, 39138641, 41737057, 45634681, 50831513, 54729137, 57327553, 65122801, 66422009, 43170089, 47201537, 52576801, 56608249]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem all7 : ∀ d∈group7,ExcludesDivisor d := by
  intro d h
  simp only [group7,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact h ▸ no55019089
  · exact h ▸ no58247593
  · exact h ▸ no60399929
  · exact h ▸ no61476097
  · exact h ▸ no39138641
  · exact h ▸ no41737057
  · exact h ▸ no45634681
  · exact h ▸ no50831513
  · exact h ▸ no54729137
  · exact h ▸ no57327553
  · exact h ▸ no65122801
  · exact h ▸ no66422009
  · exact h ▸ no43170089
  · exact h ▸ no47201537
  · exact h ▸ no52576801
  · exact h ▸ no56608249
end PowerfulEuclid.Divisors

namespace PowerfulEuclid.Divisors
open PowerfulCRT
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no59295881 : ExcludesDivisor 59295881 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr59295881 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no67358777 : ExcludesDivisor 67358777 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr67358777 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no68702593 : ExcludesDivisor 68702593 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr68702593 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no50335249 : ExcludesDivisor 50335249 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr50335249 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no56067377 : ExcludesDivisor 56067377 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr56067377 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no60366473 : ExcludesDivisor 60366473 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr60366473 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no63232537 : ExcludesDivisor 63232537 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr63232537 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no71830729 : ExcludesDivisor 71830729 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr71830729 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no61303241 : ExcludesDivisor 61303241 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr61303241 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no66003809 : ExcludesDivisor 66003809 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr66003809 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no69137521 : ExcludesDivisor 69137521 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr69137521 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no73520257 : ExcludesDivisor 73520257 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr73520257 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no77010833 : ExcludesDivisor 77010833 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr77010833 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no10713553 : ExcludesDivisor 10713553 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr10713553 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no12480737 : ExcludesDivisor 12480737 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr12480737 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no15131513 : ExcludesDivisor 15131513 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr15131513 ?_
  · simp
  · decide +kernel
def group8 : List ℕ := [59295881, 67358777, 68702593, 50335249, 56067377, 60366473, 63232537, 71830729, 61303241, 66003809, 69137521, 73520257, 77010833, 10713553, 12480737, 15131513]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem all8 : ∀ d∈group8,ExcludesDivisor d := by
  intro d h
  simp only [group8,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact h ▸ no59295881
  · exact h ▸ no67358777
  · exact h ▸ no68702593
  · exact h ▸ no50335249
  · exact h ▸ no56067377
  · exact h ▸ no60366473
  · exact h ▸ no63232537
  · exact h ▸ no71830729
  · exact h ▸ no61303241
  · exact h ▸ no66003809
  · exact h ▸ no69137521
  · exact h ▸ no73520257
  · exact h ▸ no77010833
  · exact h ▸ no10713553
  · exact h ▸ no12480737
  · exact h ▸ no15131513
end PowerfulEuclid.Divisors

namespace PowerfulEuclid.Divisors
open PowerfulCRT
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no21316657 : ExcludesDivisor 21316657 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr21316657 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no25734617 : ExcludesDivisor 25734617 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr25734617 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no26618209 : ExcludesDivisor 26618209 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr26618209 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no28385393 : ExcludesDivisor 28385393 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr28385393 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no31036169 : ExcludesDivisor 31036169 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr31036169 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no34570537 : ExcludesDivisor 34570537 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr34570537 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no37221313 : ExcludesDivisor 37221313 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr37221313 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no38988497 : ExcludesDivisor 38988497 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr38988497 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no44290049 : ExcludesDivisor 44290049 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr44290049 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no45173641 : ExcludesDivisor 45173641 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr45173641 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no47824417 : ExcludesDivisor 47824417 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr47824417 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no49591601 : ExcludesDivisor 49591601 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr49591601 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no50475193 : ExcludesDivisor 50475193 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr50475193 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no13602601 : ExcludesDivisor 13602601 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr13602601 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no16491649 : ExcludesDivisor 16491649 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr16491649 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no23232761 : ExcludesDivisor 23232761 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr23232761 ?_
  · simp
  · decide +kernel
def group9 : List ℕ := [21316657, 25734617, 26618209, 28385393, 31036169, 34570537, 37221313, 38988497, 44290049, 45173641, 47824417, 49591601, 50475193, 13602601, 16491649, 23232761]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem all9 : ∀ d∈group9,ExcludesDivisor d := by
  intro d h
  simp only [group9,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact h ▸ no21316657
  · exact h ▸ no25734617
  · exact h ▸ no26618209
  · exact h ▸ no28385393
  · exact h ▸ no31036169
  · exact h ▸ no34570537
  · exact h ▸ no37221313
  · exact h ▸ no38988497
  · exact h ▸ no44290049
  · exact h ▸ no45173641
  · exact h ▸ no47824417
  · exact h ▸ no49591601
  · exact h ▸ no50475193
  · exact h ▸ no13602601
  · exact h ▸ no16491649
  · exact h ▸ no23232761
end PowerfulEuclid.Divisors

namespace PowerfulEuclid.Divisors
open PowerfulCRT
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no28047841 : ExcludesDivisor 28047841 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr28047841 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no29010857 : ExcludesDivisor 29010857 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr29010857 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no30936889 : ExcludesDivisor 30936889 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr30936889 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no33825937 : ExcludesDivisor 33825937 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr33825937 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no37678001 : ExcludesDivisor 37678001 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr37678001 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no40567049 : ExcludesDivisor 40567049 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr40567049 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no42493081 : ExcludesDivisor 42493081 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr42493081 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no48271177 : ExcludesDivisor 48271177 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr48271177 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no49234193 : ExcludesDivisor 49234193 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr49234193 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no52123241 : ExcludesDivisor 52123241 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr52123241 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no54049273 : ExcludesDivisor 54049273 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr54049273 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no55012289 : ExcludesDivisor 55012289 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr55012289 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no19211921 : ExcludesDivisor 19211921 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr19211921 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no27064969 : ExcludesDivisor 27064969 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr27064969 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no32674289 : ExcludesDivisor 32674289 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr32674289 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no33796153 : ExcludesDivisor 33796153 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr33796153 ?_
  · simp
  · decide +kernel
def group10 : List ℕ := [28047841, 29010857, 30936889, 33825937, 37678001, 40567049, 42493081, 48271177, 49234193, 52123241, 54049273, 55012289, 19211921, 27064969, 32674289, 33796153]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem all10 : ∀ d∈group10,ExcludesDivisor d := by
  intro d h
  simp only [group10,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact h ▸ no28047841
  · exact h ▸ no29010857
  · exact h ▸ no30936889
  · exact h ▸ no33825937
  · exact h ▸ no37678001
  · exact h ▸ no40567049
  · exact h ▸ no42493081
  · exact h ▸ no48271177
  · exact h ▸ no49234193
  · exact h ▸ no52123241
  · exact h ▸ no54049273
  · exact h ▸ no55012289
  · exact h ▸ no19211921
  · exact h ▸ no27064969
  · exact h ▸ no32674289
  · exact h ▸ no33796153
end PowerfulEuclid.Divisors

namespace PowerfulEuclid.Divisors
open PowerfulCRT
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no36039881 : ExcludesDivisor 36039881 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr36039881 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no39405473 : ExcludesDivisor 39405473 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr39405473 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no43892929 : ExcludesDivisor 43892929 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr43892929 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no47258521 : ExcludesDivisor 47258521 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr47258521 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no49502249 : ExcludesDivisor 49502249 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr49502249 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no56233433 : ExcludesDivisor 56233433 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr56233433 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no57355297 : ExcludesDivisor 57355297 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr57355297 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no60720889 : ExcludesDivisor 60720889 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr60720889 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no62964617 : ExcludesDivisor 62964617 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr62964617 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no32813281 : ExcludesDivisor 32813281 := by
  refine exclude_divisor (bad:=[2]) (by decide) (by decide) ?_ rr32813281 ?_
  · intro p h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    subst p
    norm_num
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no39613961 : ExcludesDivisor 39613961 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr39613961 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no40974097 : ExcludesDivisor 40974097 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr40974097 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no43694369 : ExcludesDivisor 43694369 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr43694369 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no47774777 : ExcludesDivisor 47774777 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr47774777 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no53215321 : ExcludesDivisor 53215321 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr53215321 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no57295729 : ExcludesDivisor 57295729 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr57295729 ?_
  · simp
  · decide +kernel
def group11 : List ℕ := [36039881, 39405473, 43892929, 47258521, 49502249, 56233433, 57355297, 60720889, 62964617, 32813281, 39613961, 40974097, 43694369, 47774777, 53215321, 57295729]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem all11 : ∀ d∈group11,ExcludesDivisor d := by
  intro d h
  simp only [group11,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact h ▸ no36039881
  · exact h ▸ no39405473
  · exact h ▸ no43892929
  · exact h ▸ no47258521
  · exact h ▸ no49502249
  · exact h ▸ no56233433
  · exact h ▸ no57355297
  · exact h ▸ no60720889
  · exact h ▸ no62964617
  · exact h ▸ no32813281
  · exact h ▸ no39613961
  · exact h ▸ no40974097
  · exact h ▸ no43694369
  · exact h ▸ no47774777
  · exact h ▸ no53215321
  · exact h ▸ no57295729
end PowerfulEuclid.Divisors

namespace PowerfulEuclid.Divisors
open PowerfulCRT
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no60016001 : ExcludesDivisor 60016001 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr60016001 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no68176817 : ExcludesDivisor 68176817 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr68176817 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no69536953 : ExcludesDivisor 69536953 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr69536953 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no55806529 : ExcludesDivisor 55806529 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr55806529 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no57722633 : ExcludesDivisor 57722633 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr57722633 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no61554841 : ExcludesDivisor 61554841 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr61554841 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no67303153 : ExcludesDivisor 67303153 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr67303153 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no74967569 : ExcludesDivisor 74967569 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr74967569 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no80715881 : ExcludesDivisor 80715881 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr80715881 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no69685873 : ExcludesDivisor 69685873 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr69685873 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no74312321 : ExcludesDivisor 74312321 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr74312321 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no81251993 : ExcludesDivisor 81251993 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr81251993 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no90504889 : ExcludesDivisor 90504889 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr90504889 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no76863817 : ExcludesDivisor 76863817 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr76863817 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no84041761 : ExcludesDivisor 84041761 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr84041761 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no89621297 : ExcludesDivisor 89621297 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr89621297 ?_
  · simp
  · decide +kernel
def group12 : List ℕ := [60016001, 68176817, 69536953, 55806529, 57722633, 61554841, 67303153, 74967569, 80715881, 69685873, 74312321, 81251993, 90504889, 76863817, 84041761, 89621297]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem all12 : ∀ d∈group12,ExcludesDivisor d := by
  intro d h
  simp only [group12,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact h ▸ no60016001
  · exact h ▸ no68176817
  · exact h ▸ no69536953
  · exact h ▸ no55806529
  · exact h ▸ no57722633
  · exact h ▸ no61554841
  · exact h ▸ no67303153
  · exact h ▸ no74967569
  · exact h ▸ no80715881
  · exact h ▸ no69685873
  · exact h ▸ no74312321
  · exact h ▸ no81251993
  · exact h ▸ no90504889
  · exact h ▸ no76863817
  · exact h ▸ no84041761
  · exact h ▸ no89621297
end PowerfulEuclid.Divisors

namespace PowerfulEuclid.Divisors
open PowerfulCRT
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no16583993 : ExcludesDivisor 16583993 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr16583993 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no20106257 : ExcludesDivisor 20106257 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr20106257 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no28324873 : ExcludesDivisor 28324873 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr28324873 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no34195313 : ExcludesDivisor 34195313 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr34195313 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no35369401 : ExcludesDivisor 35369401 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr35369401 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no37717577 : ExcludesDivisor 37717577 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr37717577 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no41239841 : ExcludesDivisor 41239841 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr41239841 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no45936193 : ExcludesDivisor 45936193 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr45936193 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no49458457 : ExcludesDivisor 49458457 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr49458457 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no51806633 : ExcludesDivisor 51806633 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr51806633 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no58851161 : ExcludesDivisor 58851161 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr58851161 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no60025249 : ExcludesDivisor 60025249 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr60025249 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no63547513 : ExcludesDivisor 63547513 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr63547513 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no23422753 : ExcludesDivisor 23422753 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr23422753 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no32997017 : ExcludesDivisor 32997017 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr32997017 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no39835777 : ExcludesDivisor 39835777 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr39835777 ?_
  · simp
  · decide +kernel
def group13 : List ℕ := [16583993, 20106257, 28324873, 34195313, 35369401, 37717577, 41239841, 45936193, 49458457, 51806633, 58851161, 60025249, 63547513, 23422753, 32997017, 39835777]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem all13 : ∀ d∈group13,ExcludesDivisor d := by
  intro d h
  simp only [group13,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact h ▸ no16583993
  · exact h ▸ no20106257
  · exact h ▸ no28324873
  · exact h ▸ no34195313
  · exact h ▸ no35369401
  · exact h ▸ no37717577
  · exact h ▸ no41239841
  · exact h ▸ no45936193
  · exact h ▸ no49458457
  · exact h ▸ no51806633
  · exact h ▸ no58851161
  · exact h ▸ no60025249
  · exact h ▸ no63547513
  · exact h ▸ no23422753
  · exact h ▸ no32997017
  · exact h ▸ no39835777
end PowerfulEuclid.Divisors

namespace PowerfulEuclid.Divisors
open PowerfulCRT
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no41203529 : ExcludesDivisor 41203529 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr41203529 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no43939033 : ExcludesDivisor 43939033 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr43939033 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no48042289 : ExcludesDivisor 48042289 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr48042289 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no53513297 : ExcludesDivisor 53513297 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr53513297 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no57616553 : ExcludesDivisor 57616553 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr57616553 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no60352057 : ExcludesDivisor 60352057 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr60352057 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no68558569 : ExcludesDivisor 68558569 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr68558569 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no69926321 : ExcludesDivisor 69926321 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr69926321 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no40005233 : ExcludesDivisor 40005233 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr40005233 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no48296473 : ExcludesDivisor 48296473 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr48296473 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no49954721 : ExcludesDivisor 49954721 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr49954721 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no53271217 : ExcludesDivisor 53271217 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr53271217 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no58245961 : ExcludesDivisor 58245961 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr58245961 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no64878953 : ExcludesDivisor 64878953 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr64878953 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no69853697 : ExcludesDivisor 69853697 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr69853697 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no73170193 : ExcludesDivisor 73170193 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr73170193 ?_
  · simp
  · decide +kernel
def group14 : List ℕ := [41203529, 43939033, 48042289, 53513297, 57616553, 60352057, 68558569, 69926321, 40005233, 48296473, 49954721, 53271217, 58245961, 64878953, 69853697, 73170193]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem all14 : ∀ d∈group14,ExcludesDivisor d := by
  intro d h
  simp only [group14,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact h ▸ no41203529
  · exact h ▸ no43939033
  · exact h ▸ no48042289
  · exact h ▸ no53513297
  · exact h ▸ no57616553
  · exact h ▸ no60352057
  · exact h ▸ no68558569
  · exact h ▸ no69926321
  · exact h ▸ no40005233
  · exact h ▸ no48296473
  · exact h ▸ no49954721
  · exact h ▸ no53271217
  · exact h ▸ no58245961
  · exact h ▸ no64878953
  · exact h ▸ no69853697
  · exact h ▸ no73170193
end PowerfulEuclid.Divisors

namespace PowerfulEuclid.Divisors
open PowerfulCRT
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no68038097 : ExcludesDivisor 68038097 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr68038097 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no70374169 : ExcludesDivisor 70374169 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr70374169 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no75046313 : ExcludesDivisor 75046313 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr75046313 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no82054529 : ExcludesDivisor 82054529 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr82054529 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no91398817 : ExcludesDivisor 91398817 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr91398817 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no84959489 : ExcludesDivisor 84959489 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr84959489 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no90599953 : ExcludesDivisor 90599953 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr90599953 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no99060649 : ExcludesDivisor 99060649 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr99060649 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no93710681 : ExcludesDivisor 93710681 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr93710681 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no102461873 : ExcludesDivisor 102461873 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr102461873 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no25528169 : ExcludesDivisor 25528169 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr25528169 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no35963041 : ExcludesDivisor 35963041 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr35963041 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no43416521 : ExcludesDivisor 43416521 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr43416521 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no44907217 : ExcludesDivisor 44907217 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr44907217 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no47888609 : ExcludesDivisor 47888609 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr47888609 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no52360697 : ExcludesDivisor 52360697 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr52360697 ?_
  · simp
  · decide +kernel
def group15 : List ℕ := [68038097, 70374169, 75046313, 82054529, 91398817, 84959489, 90599953, 99060649, 93710681, 102461873, 25528169, 35963041, 43416521, 44907217, 47888609, 52360697]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem all15 : ∀ d∈group15,ExcludesDivisor d := by
  intro d h
  simp only [group15,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact h ▸ no68038097
  · exact h ▸ no70374169
  · exact h ▸ no75046313
  · exact h ▸ no82054529
  · exact h ▸ no91398817
  · exact h ▸ no84959489
  · exact h ▸ no90599953
  · exact h ▸ no99060649
  · exact h ▸ no93710681
  · exact h ▸ no102461873
  · exact h ▸ no25528169
  · exact h ▸ no35963041
  · exact h ▸ no43416521
  · exact h ▸ no44907217
  · exact h ▸ no47888609
  · exact h ▸ no52360697
end PowerfulEuclid.Divisors

namespace PowerfulEuclid.Divisors
open PowerfulCRT
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no58323481 : ExcludesDivisor 58323481 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr58323481 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no62795569 : ExcludesDivisor 62795569 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr62795569 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no65776961 : ExcludesDivisor 65776961 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr65776961 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no43601209 : ExcludesDivisor 43601209 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr43601209 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no52637729 : ExcludesDivisor 52637729 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr52637729 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no54445033 : ExcludesDivisor 54445033 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr54445033 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no58059641 : ExcludesDivisor 58059641 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr58059641 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no63481553 : ExcludesDivisor 63481553 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr63481553 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no70710769 : ExcludesDivisor 70710769 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr70710769 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no76132681 : ExcludesDivisor 76132681 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr76132681 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no79747289 : ExcludesDivisor 79747289 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr79747289 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no74153881 : ExcludesDivisor 74153881 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr74153881 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no76699937 : ExcludesDivisor 76699937 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr76699937 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no81792049 : ExcludesDivisor 81792049 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr81792049 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no89430217 : ExcludesDivisor 89430217 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr89430217 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no92596297 : ExcludesDivisor 92596297 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr92596297 ?_
  · simp
  · decide +kernel
def group16 : List ℕ := [58323481, 62795569, 65776961, 43601209, 52637729, 54445033, 58059641, 63481553, 70710769, 76132681, 79747289, 74153881, 76699937, 81792049, 89430217, 92596297]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem all16 : ∀ d∈group16,ExcludesDivisor d := by
  intro d h
  simp only [group16,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact h ▸ no58323481
  · exact h ▸ no62795569
  · exact h ▸ no65776961
  · exact h ▸ no43601209
  · exact h ▸ no52637729
  · exact h ▸ no54445033
  · exact h ▸ no58059641
  · exact h ▸ no63481553
  · exact h ▸ no70710769
  · exact h ▸ no76132681
  · exact h ▸ no79747289
  · exact h ▸ no74153881
  · exact h ▸ no76699937
  · exact h ▸ no81792049
  · exact h ▸ no89430217
  · exact h ▸ no92596297
end PowerfulEuclid.Divisors

namespace PowerfulEuclid.Divisors
open PowerfulCRT
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no98743769 : ExcludesDivisor 98743769 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr98743769 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no102134113 : ExcludesDivisor 102134113 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr102134113 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no50793161 : ExcludesDivisor 50793161 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr50793161 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no61320241 : ExcludesDivisor 61320241 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr61320241 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no63425657 : ExcludesDivisor 63425657 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr63425657 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no67636489 : ExcludesDivisor 67636489 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr67636489 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no73952737 : ExcludesDivisor 73952737 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr73952737 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no82374401 : ExcludesDivisor 82374401 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr82374401 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no86385449 : ExcludesDivisor 86385449 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr86385449 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no89351473 : ExcludesDivisor 89351473 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr89351473 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no95283521 : ExcludesDivisor 95283521 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr95283521 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no107869913 : ExcludesDivisor 107869913 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr107869913 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no104732801 : ExcludesDivisor 104732801 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr104732801 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no108328777 : ExcludesDivisor 108328777 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr108328777 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no25838569 : ExcludesDivisor 25838569 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr25838569 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no30100601 : ExcludesDivisor 30100601 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr30100601 ?_
  · simp
  · decide +kernel
def group17 : List ℕ := [98743769, 102134113, 50793161, 61320241, 63425657, 67636489, 73952737, 82374401, 86385449, 89351473, 95283521, 107869913, 104732801, 108328777, 25838569, 30100601]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem all17 : ∀ d∈group17,ExcludesDivisor d := by
  intro d h
  simp only [group17,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact h ▸ no98743769
  · exact h ▸ no102134113
  · exact h ▸ no50793161
  · exact h ▸ no61320241
  · exact h ▸ no63425657
  · exact h ▸ no67636489
  · exact h ▸ no73952737
  · exact h ▸ no82374401
  · exact h ▸ no86385449
  · exact h ▸ no89351473
  · exact h ▸ no95283521
  · exact h ▸ no107869913
  · exact h ▸ no104732801
  · exact h ▸ no108328777
  · exact h ▸ no25838569
  · exact h ▸ no30100601
end PowerfulEuclid.Divisors

namespace PowerfulEuclid.Divisors
open PowerfulCRT
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no36493649 : ExcludesDivisor 36493649 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr36493649 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no51410761 : ExcludesDivisor 51410761 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr51410761 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no62065841 : ExcludesDivisor 62065841 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr62065841 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no64196857 : ExcludesDivisor 64196857 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr64196857 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no68458889 : ExcludesDivisor 68458889 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr68458889 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no74851937 : ExcludesDivisor 74851937 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr74851937 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no83376001 : ExcludesDivisor 83376001 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr83376001 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no32806273 : ExcludesDivisor 32806273 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr32806273 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no39773977 : ExcludesDivisor 39773977 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr39773977 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no56031953 : ExcludesDivisor 56031953 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr56031953 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no67644793 : ExcludesDivisor 67644793 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr67644793 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no69967361 : ExcludesDivisor 69967361 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr69967361 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no74612497 : ExcludesDivisor 74612497 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr74612497 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no81580201 : ExcludesDivisor 81580201 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr81580201 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no90870473 : ExcludesDivisor 90870473 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr90870473 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no46334633 : ExcludesDivisor 46334633 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr46334633 ?_
  · simp
  · decide +kernel
def group18 : List ℕ := [36493649, 51410761, 62065841, 64196857, 68458889, 74851937, 83376001, 32806273, 39773977, 56031953, 67644793, 69967361, 74612497, 81580201, 90870473, 46334633]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem all18 : ∀ d∈group18,ExcludesDivisor d := by
  intro d h
  simp only [group18,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact h ▸ no36493649
  · exact h ▸ no51410761
  · exact h ▸ no62065841
  · exact h ▸ no64196857
  · exact h ▸ no68458889
  · exact h ▸ no74851937
  · exact h ▸ no83376001
  · exact h ▸ no32806273
  · exact h ▸ no39773977
  · exact h ▸ no56031953
  · exact h ▸ no67644793
  · exact h ▸ no69967361
  · exact h ▸ no74612497
  · exact h ▸ no81580201
  · exact h ▸ no90870473
  · exact h ▸ no46334633
end PowerfulEuclid.Divisors

namespace PowerfulEuclid.Divisors
open PowerfulCRT
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no65274337 : ExcludesDivisor 65274337 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr65274337 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no78802697 : ExcludesDivisor 78802697 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr78802697 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no81508369 : ExcludesDivisor 81508369 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr81508369 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no86919713 : ExcludesDivisor 86919713 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr86919713 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no95036729 : ExcludesDivisor 95036729 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr95036729 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no79137913 : ExcludesDivisor 79137913 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr79137913 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no95539553 : ExcludesDivisor 95539553 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr95539553 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no98819881 : ExcludesDivisor 98819881 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr98819881 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no105380537 : ExcludesDivisor 105380537 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr105380537 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no39996689 : ExcludesDivisor 39996689 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr39996689 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no48491561 : ExcludesDivisor 48491561 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr48491561 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no68312929 : ExcludesDivisor 68312929 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr68312929 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no82471049 : ExcludesDivisor 82471049 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr82471049 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no85302673 : ExcludesDivisor 85302673 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr85302673 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no90965921 : ExcludesDivisor 90965921 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr90965921 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no99460793 : ExcludesDivisor 99460793 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr99460793 ?_
  · simp
  · decide +kernel
def group19 : List ℕ := [65274337, 78802697, 81508369, 86919713, 95036729, 79137913, 95539553, 98819881, 105380537, 39996689, 48491561, 68312929, 82471049, 85302673, 90965921, 99460793]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem all19 : ∀ d∈group19,ExcludesDivisor d := by
  intro d h
  simp only [group19,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact h ▸ no65274337
  · exact h ▸ no78802697
  · exact h ▸ no81508369
  · exact h ▸ no86919713
  · exact h ▸ no95036729
  · exact h ▸ no79137913
  · exact h ▸ no95539553
  · exact h ▸ no98819881
  · exact h ▸ no105380537
  · exact h ▸ no39996689
  · exact h ▸ no48491561
  · exact h ▸ no68312929
  · exact h ▸ no82471049
  · exact h ▸ no85302673
  · exact h ▸ no90965921
  · exact h ▸ no99460793
end PowerfulEuclid.Divisors

namespace PowerfulEuclid.Divisors
open PowerfulCRT
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no56490169 : ExcludesDivisor 56490169 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr56490169 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no79581041 : ExcludesDivisor 79581041 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr79581041 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no96074521 : ExcludesDivisor 96074521 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr96074521 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no99373217 : ExcludesDivisor 99373217 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr99373217 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no105970609 : ExcludesDivisor 105970609 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr105970609 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no96483209 : ExcludesDivisor 96483209 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr96483209 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no116479729 : ExcludesDivisor 116479729 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr116479729 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no120479033 : ExcludesDivisor 120479033 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr120479033 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no61567937 : ExcludesDivisor 61567937 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr61567937 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no86734393 : ExcludesDivisor 86734393 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr86734393 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no104710433 : ExcludesDivisor 104710433 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr104710433 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no108305641 : ExcludesDivisor 108305641 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr108305641 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no105155857 : ExcludesDivisor 105155857 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr105155857 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no122501153 : ExcludesDivisor 122501153 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr122501153 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no71213617 : ExcludesDivisor 71213617 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr71213617 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no86338633 : ExcludesDivisor 86338633 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr86338633 ?_
  · simp
  · decide +kernel
def group20 : List ℕ := [56490169, 79581041, 96074521, 99373217, 105970609, 96483209, 116479729, 120479033, 61567937, 86734393, 104710433, 108305641, 105155857, 122501153, 71213617, 86338633]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem all20 : ∀ d∈group20,ExcludesDivisor d := by
  intro d h
  simp only [group20,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact h ▸ no56490169
  · exact h ▸ no79581041
  · exact h ▸ no96074521
  · exact h ▸ no99373217
  · exact h ▸ no105970609
  · exact h ▸ no96483209
  · exact h ▸ no116479729
  · exact h ▸ no120479033
  · exact h ▸ no61567937
  · exact h ▸ no86734393
  · exact h ▸ no104710433
  · exact h ▸ no108305641
  · exact h ▸ no105155857
  · exact h ▸ no122501153
  · exact h ▸ no71213617
  · exact h ▸ no86338633
end PowerfulEuclid.Divisors

namespace PowerfulEuclid.Divisors
open PowerfulCRT
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no121630337 : ExcludesDivisor 121630337 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr121630337 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no100580057 : ExcludesDivisor 100580057 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr100580057 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no141693073 : ExcludesDivisor 141693073 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr141693073 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no109620961 : ExcludesDivisor 109620961 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr109620961 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no133647473 : ExcludesDivisor 133647473 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr133647473 ?_
  · simp
  · decide +kernel
def group21 : List ℕ := [121630337, 100580057, 141693073, 109620961, 133647473]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem all21 : ∀ d∈group21,ExcludesDivisor d := by
  intro d h
  simp only [group21,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h
  · exact h ▸ no121630337
  · exact h ▸ no100580057
  · exact h ▸ no141693073
  · exact h ▸ no109620961
  · exact h ▸ no133647473
end PowerfulEuclid.Divisors

namespace PowerfulEuclid.MoreDivisors
open PowerfulCRT
def rs17 : List ℕ := [399, 4514, 1022, 3891]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr17 : Covers (17^3) rs17 := by
  have h := PowerfulCRT.primeCube (p:=17) (by norm_num) (by decide) (399 : ZMod (17^3)) (by decide +kernel)
  exact (show PowerfulCRT.signs (399 : ZMod (17^3))=rs17 by decide +kernel) ▸ h
def rs41 : List ℕ := [22629, 46292, 42859, 26062]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr41 : Covers (41^3) rs41 := by
  have h := PowerfulCRT.primeCube (p:=41) (by norm_num) (by decide) (22629 : ZMod (41^3)) (by decide +kernel)
  exact (show PowerfulCRT.signs (22629 : ZMod (41^3))=rs41 by decide +kernel) ▸ h
def rs73 : List ℕ := [78453, 310564, 91625, 297392]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr73 : Covers (73^3) rs73 := by
  have h := PowerfulCRT.primeCube (p:=73) (by norm_num) (by decide) (78453 : ZMod (73^3)) (by decide +kernel)
  exact (show PowerfulCRT.signs (78453 : ZMod (73^3))=rs73 by decide +kernel) ▸ h
def rs89 : List ℕ := [40750, 664219, 434728, 270241]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr89 : Covers (89^3) rs89 := by
  have h := PowerfulCRT.primeCube (p:=89) (by norm_num) (by decide) (40750 : ZMod (89^3)) (by decide +kernel)
  exact (show PowerfulCRT.signs (40750 : ZMod (89^3))=rs89 by decide +kernel) ▸ h
def rs97 : List ℕ := [341293, 571380, 520729, 391944]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr97 : Covers (97^3) rs97 := by
  have h := PowerfulCRT.primeCube (p:=97) (by norm_num) (by decide) (341293 : ZMod (97^3)) (by decide +kernel)
  exact (show PowerfulCRT.signs (341293 : ZMod (97^3))=rs97 by decide +kernel) ▸ h
def rs113 : List ℕ := [576595, 866302, 823562, 619335]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr113 : Covers (113^3) rs113 := by
  have h := PowerfulCRT.primeCube (p:=113) (by norm_num) (by decide) (576595 : ZMod (113^3)) (by decide +kernel)
  exact (show PowerfulCRT.signs (576595 : ZMod (113^3))=rs113 by decide +kernel) ▸ h
def rs137 : List ℕ := [578698, 1992655, 913831, 1657522]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr137 : Covers (137^3) rs137 := by
  have h := PowerfulCRT.primeCube (p:=137) (by norm_num) (by decide) (578698 : ZMod (137^3)) (by decide +kernel)
  exact (show PowerfulCRT.signs (578698 : ZMod (137^3))=rs137 by decide +kernel) ▸ h
def rs193 : List ℕ := [1048998, 6140059, 5032466, 2156591]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr193 : Covers (193^3) rs193 := by
  have h := PowerfulCRT.primeCube (p:=193) (by norm_num) (by decide) (1048998 : ZMod (193^3)) (by decide +kernel)
  exact (show PowerfulCRT.signs (1048998 : ZMod (193^3))=rs193 by decide +kernel) ▸ h
def rs233 : List ℕ := [1620736, 11028601, 9388172, 3261165]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr233 : Covers (233^3) rs233 := by
  have h := PowerfulCRT.primeCube (p:=233) (by norm_num) (by decide) (1620736 : ZMod (233^3)) (by decide +kernel)
  exact (show PowerfulCRT.signs (1620736 : ZMod (233^3))=rs233 by decide +kernel) ▸ h
def rs241 : List ℕ := [470221, 13527300, 3493062, 10504459]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr241 : Covers (241^3) rs241 := by
  have h := PowerfulCRT.primeCube (p:=241) (by norm_num) (by decide) (470221 : ZMod (241^3)) (by decide +kernel)
  exact (show PowerfulCRT.signs (470221 : ZMod (241^3))=rs241 by decide +kernel) ▸ h
def rs257 : List ℕ := [2786458, 14188135, 6407014, 10567579]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr257 : Covers (257^3) rs257 := by
  have h := PowerfulCRT.primeCube (p:=257) (by norm_num) (by decide) (2786458 : ZMod (257^3)) (by decide +kernel)
  exact (show PowerfulCRT.signs (2786458 : ZMod (257^3))=rs257 by decide +kernel) ▸ h
def rs281 : List ℕ := [1340430, 20847611, 18216017, 3972024]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr281 : Covers (281^3) rs281 := by
  have h := PowerfulCRT.primeCube (p:=281) (by norm_num) (by decide) (1340430 : ZMod (281^3)) (by decide +kernel)
  exact (show PowerfulCRT.signs (1340430 : ZMod (281^3))=rs281 by decide +kernel) ▸ h
def rs313 : List ℕ := [11806052, 18858245, 13039705, 17624592]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr313 : Covers (313^3) rs313 := by
  have h := PowerfulCRT.primeCube (p:=313) (by norm_num) (by decide) (11806052 : ZMod (313^3)) (by decide +kernel)
  exact (show PowerfulCRT.signs (11806052 : ZMod (313^3))=rs313 by decide +kernel) ▸ h
def rs337 : List ℕ := [2293200, 35979553, 29894822, 8377931]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr337 : Covers (337^3) rs337 := by
  have h := PowerfulCRT.primeCube (p:=337) (by norm_num) (by decide) (2293200 : ZMod (337^3)) (by decide +kernel)
  exact (show PowerfulCRT.signs (2293200 : ZMod (337^3))=rs337 by decide +kernel) ▸ h
def rs353 : List ℕ := [3907241, 40079736, 31706530, 12280447]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr353 : Covers (353^3) rs353 := by
  have h := PowerfulCRT.primeCube (p:=353) (by norm_num) (by decide) (3907241 : ZMod (353^3)) (by decide +kernel)
  exact (show PowerfulCRT.signs (3907241 : ZMod (353^3))=rs353 by decide +kernel) ▸ h
def rs401 : List ℕ := [1622749, 62858452, 26630365, 37850836]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr401 : Covers (401^3) rs401 := by
  have h := PowerfulCRT.primeCube (p:=401) (by norm_num) (by decide) (1622749 : ZMod (401^3)) (by decide +kernel)
  exact (show PowerfulCRT.signs (1622749 : ZMod (401^3))=rs401 by decide +kernel) ▸ h
def rs409 : List ℕ := [4229909, 64188020, 61375292, 7042637]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr409 : Covers (409^3) rs409 := by
  have h := PowerfulCRT.primeCube (p:=409) (by norm_num) (by decide) (4229909 : ZMod (409^3)) (by decide +kernel)
  exact (show PowerfulCRT.signs (4229909 : ZMod (409^3))=rs409 by decide +kernel) ▸ h
def rs449 : List ℕ := [5424277, 85094572, 25792683, 64726166]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr449 : Covers (449^3) rs449 := by
  have h := PowerfulCRT.primeCube (p:=449) (by norm_num) (by decide) (5424277 : ZMod (449^3)) (by decide +kernel)
  exact (show PowerfulCRT.signs (5424277 : ZMod (449^3))=rs449 by decide +kernel) ▸ h
def rs457 : List ℕ := [30275086, 65168907, 50823257, 44620736]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr457 : Covers (457^3) rs457 := by
  have h := PowerfulCRT.primeCube (p:=457) (by norm_num) (by decide) (30275086 : ZMod (457^3)) (by decide +kernel)
  exact (show PowerfulCRT.signs (30275086 : ZMod (457^3))=rs457 by decide +kernel) ▸ h
def rs521 : List ℕ := [7970573, 133450188, 25215922, 116204839]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr521 : Covers (521^3) rs521 := by
  have h := PowerfulCRT.primeCube (p:=521) (by norm_num) (by decide) (7970573 : ZMod (521^3)) (by decide +kernel)
  exact (show PowerfulCRT.signs (7970573 : ZMod (521^3))=rs521 by decide +kernel) ▸ h
def rs617 : List ℕ := [9929816, 224955297, 42299808, 192585305]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr617 : Covers (617^3) rs617 := by
  have h := PowerfulCRT.primeCube (p:=617) (by norm_num) (by decide) (9929816 : ZMod (617^3)) (by decide +kernel)
  exact (show PowerfulCRT.signs (9929816 : ZMod (617^3))=rs617 by decide +kernel) ▸ h
def rs761 : List ℕ := [68906329, 371804752, 111519358, 329191723]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr761 : Covers (761^3) rs761 := by
  have h := PowerfulCRT.primeCube (p:=761) (by norm_num) (by decide) (68906329 : ZMod (761^3)) (by decide +kernel)
  exact (show PowerfulCRT.signs (68906329 : ZMod (761^3))=rs761 by decide +kernel) ▸ h
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co697 : (17^3).Coprime (41^3) := by decide +kernel
def rs697 : List ℕ := combine (17^3) (41^3) co697 rs17 rs41
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr697 : Covers (697^3) rs697 := PowerfulCRT.product (m:=17^3) (n:=41^3) (by decide) (by decide) co697 rr17 rr41
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co50881 : (697^3).Coprime (73^3) := by decide +kernel
def rs50881 : List ℕ := combine (697^3) (73^3) co50881 rs697 rs73
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr50881 : Covers (50881^3) rs50881 := PowerfulCRT.product (m:=697^3) (n:=73^3) (by decide) (by decide) co50881 rr697 rr73
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co38720441 : (50881^3).Coprime (761^3) := by decide +kernel
def rs38720441 : List ℕ := combine (50881^3) (761^3) co38720441 rs50881 rs761
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr38720441 : Covers (38720441^3) rs38720441 := PowerfulCRT.product (m:=50881^3) (n:=761^3) (by decide) (by decide) co38720441 rr50881 rr761
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no38720441 : ExcludesDivisor 38720441 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr38720441 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co78761 : (697^3).Coprime (113^3) := by decide +kernel
def rs78761 : List ℕ := combine (697^3) (113^3) co78761 rs697 rs113
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr78761 : Covers (78761^3) rs78761 := PowerfulCRT.product (m:=697^3) (n:=113^3) (by decide) (by decide) co78761 rr697 rr113
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co48595537 : (78761^3).Coprime (617^3) := by decide +kernel
def rs48595537 : List ℕ := combine (78761^3) (617^3) co48595537 rs78761 rs617
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr48595537 : Covers (48595537^3) rs48595537 := PowerfulCRT.product (m:=78761^3) (n:=617^3) (by decide) (by decide) co48595537 rr78761 rr617
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no48595537 : ExcludesDivisor 48595537 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr48595537 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co179129 : (697^3).Coprime (257^3) := by decide +kernel
def rs179129 : List ℕ := combine (697^3) (257^3) co179129 rs697 rs257
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr179129 : Covers (179129^3) rs179129 := PowerfulCRT.product (m:=697^3) (n:=257^3) (by decide) (by decide) co179129 rr697 rr257
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co73263761 : (179129^3).Coprime (409^3) := by decide +kernel
def rs73263761 : List ℕ := combine (179129^3) (409^3) co73263761 rs179129 rs409
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr73263761 : Covers (73263761^3) rs73263761 := PowerfulCRT.product (m:=179129^3) (n:=409^3) (by decide) (by decide) co73263761 rr179129 rr409
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no73263761 : ExcludesDivisor 73263761 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr73263761 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co234889 : (697^3).Coprime (337^3) := by decide +kernel
def rs234889 : List ℕ := combine (697^3) (337^3) co234889 rs697 rs337
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr234889 : Covers (234889^3) rs234889 := PowerfulCRT.product (m:=697^3) (n:=337^3) (by decide) (by decide) co234889 rr697 rr337
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co82915817 : (234889^3).Coprime (353^3) := by decide +kernel
def rs82915817 : List ℕ := combine (234889^3) (353^3) co82915817 rs234889 rs353
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr82915817 : Covers (82915817^3) rs82915817 := PowerfulCRT.product (m:=234889^3) (n:=353^3) (by decide) (by decide) co82915817 rr234889 rr353
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no82915817 : ExcludesDivisor 82915817 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr82915817 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co1241 : (17^3).Coprime (73^3) := by decide +kernel
def rs1241 : List ℕ := combine (17^3) (73^3) co1241 rs17 rs73
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr1241 : Covers (1241^3) rs1241 := PowerfulCRT.product (m:=17^3) (n:=73^3) (by decide) (by decide) co1241 rr17 rr73
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co110449 : (1241^3).Coprime (89^3) := by decide +kernel
def rs110449 : List ℕ := combine (1241^3) (89^3) co110449 rs1241 rs89
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr110449 : Covers (110449^3) rs110449 := PowerfulCRT.product (m:=1241^3) (n:=89^3) (by decide) (by decide) co110449 rr1241 rr89
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co57543929 : (110449^3).Coprime (521^3) := by decide +kernel
def rs57543929 : List ℕ := combine (110449^3) (521^3) co57543929 rs110449 rs521
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr57543929 : Covers (57543929^3) rs57543929 := PowerfulCRT.product (m:=110449^3) (n:=521^3) (by decide) (by decide) co57543929 rr110449 rr521
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no57543929 : ExcludesDivisor 57543929 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr57543929 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co140233 : (1241^3).Coprime (113^3) := by decide +kernel
def rs140233 : List ℕ := combine (1241^3) (113^3) co140233 rs1241 rs113
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr140233 : Covers (140233^3) rs140233 := PowerfulCRT.product (m:=1241^3) (n:=113^3) (by decide) (by decide) co140233 rr1241 rr113
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co64086481 : (140233^3).Coprime (457^3) := by decide +kernel
def rs64086481 : List ℕ := combine (140233^3) (457^3) co64086481 rs140233 rs457
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr64086481 : Covers (64086481^3) rs64086481 := PowerfulCRT.product (m:=140233^3) (n:=457^3) (by decide) (by decide) co64086481 rr140233 rr457
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no64086481 : ExcludesDivisor 64086481 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr64086481 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co239513 : (1241^3).Coprime (193^3) := by decide +kernel
def rs239513 : List ℕ := combine (1241^3) (193^3) co239513 rs1241 rs193
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr239513 : Covers (239513^3) rs239513 := PowerfulCRT.product (m:=1241^3) (n:=193^3) (by decide) (by decide) co239513 rr1241 rr193
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co84548089 : (239513^3).Coprime (353^3) := by decide +kernel
def rs84548089 : List ℕ := combine (239513^3) (353^3) co84548089 rs239513 rs353
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr84548089 : Covers (84548089^3) rs84548089 := PowerfulCRT.product (m:=239513^3) (n:=353^3) (by decide) (by decide) co84548089 rr239513 rr353
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no84548089 : ExcludesDivisor 84548089 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr84548089 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co299081 : (1241^3).Coprime (241^3) := by decide +kernel
def rs299081 : List ℕ := combine (1241^3) (241^3) co299081 rs1241 rs241
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr299081 : Covers (299081^3) rs299081 := PowerfulCRT.product (m:=1241^3) (n:=241^3) (by decide) (by decide) co299081 rr1241 rr241
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co93612353 : (299081^3).Coprime (313^3) := by decide +kernel
def rs93612353 : List ℕ := combine (299081^3) (313^3) co93612353 rs299081 rs313
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr93612353 : Covers (93612353^3) rs93612353 := PowerfulCRT.product (m:=299081^3) (n:=313^3) (by decide) (by decide) co93612353 rr299081 rr313
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no93612353 : ExcludesDivisor 93612353 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr93612353 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co1513 : (17^3).Coprime (89^3) := by decide +kernel
def rs1513 : List ℕ := combine (17^3) (89^3) co1513 rs17 rs89
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr1513 : Covers (1513^3) rs1513 := PowerfulCRT.product (m:=17^3) (n:=89^3) (by decide) (by decide) co1513 rr17 rr89
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co146761 : (1513^3).Coprime (97^3) := by decide +kernel
def rs146761 : List ℕ := combine (1513^3) (97^3) co146761 rs1513 rs97
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr146761 : Covers (146761^3) rs146761 := PowerfulCRT.product (m:=1513^3) (n:=97^3) (by decide) (by decide) co146761 rr1513 rr97
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co65895689 : (146761^3).Coprime (449^3) := by decide +kernel
def rs65895689 : List ℕ := combine (146761^3) (449^3) co65895689 rs146761 rs449
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr65895689 : Covers (65895689^3) rs65895689 := PowerfulCRT.product (m:=146761^3) (n:=449^3) (by decide) (by decide) co65895689 rr146761 rr449
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no65895689 : ExcludesDivisor 65895689 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr65895689 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co1649 : (17^3).Coprime (97^3) := by decide +kernel
def rs1649 : List ℕ := combine (17^3) (97^3) co1649 rs17 rs97
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr1649 : Covers (1649^3) rs1649 := PowerfulCRT.product (m:=17^3) (n:=97^3) (by decide) (by decide) co1649 rr17 rr97
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co186337 : (1649^3).Coprime (113^3) := by decide +kernel
def rs186337 : List ℕ := combine (1649^3) (113^3) co186337 rs1649 rs113
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr186337 : Covers (186337^3) rs186337 := PowerfulCRT.product (m:=1649^3) (n:=113^3) (by decide) (by decide) co186337 rr1649 rr113
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co74721137 : (186337^3).Coprime (401^3) := by decide +kernel
def rs74721137 : List ℕ := combine (186337^3) (401^3) co74721137 rs186337 rs401
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr74721137 : Covers (74721137^3) rs74721137 := PowerfulCRT.product (m:=186337^3) (n:=401^3) (by decide) (by decide) co74721137 rr186337 rr401
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no74721137 : ExcludesDivisor 74721137 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr74721137 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co1921 : (17^3).Coprime (113^3) := by decide +kernel
def rs1921 : List ℕ := combine (17^3) (113^3) co1921 rs17 rs113
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr1921 : Covers (1921^3) rs1921 := PowerfulCRT.product (m:=17^3) (n:=113^3) (by decide) (by decide) co1921 rr17 rr113
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co263177 : (1921^3).Coprime (137^3) := by decide +kernel
def rs263177 : List ℕ := combine (1921^3) (137^3) co263177 rs1921 rs137
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr263177 : Covers (263177^3) rs263177 := PowerfulCRT.product (m:=1921^3) (n:=137^3) (by decide) (by decide) co263177 rr1921 rr137
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co88690649 : (263177^3).Coprime (337^3) := by decide +kernel
def rs88690649 : List ℕ := combine (263177^3) (337^3) co88690649 rs263177 rs337
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr88690649 : Covers (88690649^3) rs88690649 := PowerfulCRT.product (m:=263177^3) (n:=337^3) (by decide) (by decide) co88690649 rr263177 rr337
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no88690649 : ExcludesDivisor 88690649 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr88690649 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co370753 : (1921^3).Coprime (193^3) := by decide +kernel
def rs370753 : List ℕ := combine (1921^3) (193^3) co370753 rs1921 rs193
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr370753 : Covers (370753^3) rs370753 := PowerfulCRT.product (m:=1921^3) (n:=193^3) (by decide) (by decide) co370753 rr1921 rr193
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co104181593 : (370753^3).Coprime (281^3) := by decide +kernel
def rs104181593 : List ℕ := combine (370753^3) (281^3) co104181593 rs370753 rs281
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr104181593 : Covers (104181593^3) rs104181593 := PowerfulCRT.product (m:=370753^3) (n:=281^3) (by decide) (by decide) co104181593 rr370753 rr281
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no104181593 : ExcludesDivisor 104181593 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr104181593 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co447593 : (1921^3).Coprime (233^3) := by decide +kernel
def rs447593 : List ℕ := combine (1921^3) (233^3) co447593 rs1921 rs233
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr447593 : Covers (447593^3) rs447593 := PowerfulCRT.product (m:=1921^3) (n:=233^3) (by decide) (by decide) co447593 rr1921 rr233
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co115031401 : (447593^3).Coprime (257^3) := by decide +kernel
def rs115031401 : List ℕ := combine (447593^3) (257^3) co115031401 rs447593 rs257
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr115031401 : Covers (115031401^3) rs115031401 := PowerfulCRT.product (m:=447593^3) (n:=257^3) (by decide) (by decide) co115031401 rr447593 rr257
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no115031401 : ExcludesDivisor 115031401 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr115031401 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co2329 : (17^3).Coprime (137^3) := by decide +kernel
def rs2329 : List ℕ := combine (17^3) (137^3) co2329 rs17 rs137
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr2329 : Covers (2329^3) rs2329 := PowerfulCRT.product (m:=17^3) (n:=137^3) (by decide) (by decide) co2329 rr17 rr137
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co449497 : (2329^3).Coprime (193^3) := by decide +kernel
def rs449497 : List ℕ := combine (2329^3) (193^3) co449497 rs2329 rs193
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr449497 : Covers (449497^3) rs449497 := PowerfulCRT.product (m:=2329^3) (n:=193^3) (by decide) (by decide) co449497 rr2329 rr193
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co115520729 : (449497^3).Coprime (257^3) := by decide +kernel
def rs115520729 : List ℕ := combine (449497^3) (257^3) co115520729 rs449497 rs257
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr115520729 : Covers (115520729^3) rs115520729 := PowerfulCRT.product (m:=449497^3) (n:=257^3) (by decide) (by decide) co115520729 rr449497 rr257
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no115520729 : ExcludesDivisor 115520729 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr115520729 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co3977 : (41^3).Coprime (97^3) := by decide +kernel
def rs3977 : List ℕ := combine (41^3) (97^3) co3977 rs41 rs97
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr3977 : Covers (3977^3) rs3977 := PowerfulCRT.product (m:=41^3) (n:=97^3) (by decide) (by decide) co3977 rr41 rr97
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co449401 : (3977^3).Coprime (113^3) := by decide +kernel
def rs449401 : List ℕ := combine (3977^3) (113^3) co449401 rs3977 rs113
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr449401 : Covers (449401^3) rs449401 := PowerfulCRT.product (m:=3977^3) (n:=113^3) (by decide) (by decide) co449401 rr3977 rr113
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co115496057 : (449401^3).Coprime (257^3) := by decide +kernel
def rs115496057 : List ℕ := combine (449401^3) (257^3) co115496057 rs449401 rs257
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr115496057 : Covers (115496057^3) rs115496057 := PowerfulCRT.product (m:=449401^3) (n:=257^3) (by decide) (by decide) co115496057 rr449401 rr257
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no115496057 : ExcludesDivisor 115496057 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr115496057 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co544849 : (3977^3).Coprime (137^3) := by decide +kernel
def rs544849 : List ℕ := combine (3977^3) (137^3) co544849 rs3977 rs137
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr544849 : Covers (544849^3) rs544849 := PowerfulCRT.product (m:=3977^3) (n:=137^3) (by decide) (by decide) co544849 rr3977 rr137
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co126949817 : (544849^3).Coprime (233^3) := by decide +kernel
def rs126949817 : List ℕ := combine (544849^3) (233^3) co126949817 rs544849 rs233
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr126949817 : Covers (126949817^3) rs126949817 := PowerfulCRT.product (m:=544849^3) (n:=233^3) (by decide) (by decide) co126949817 rr544849 rr233
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no126949817 : ExcludesDivisor 126949817 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr126949817 ?_
  · simp
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co7081 : (73^3).Coprime (97^3) := by decide +kernel
def rs7081 : List ℕ := combine (73^3) (97^3) co7081 rs73 rs97
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr7081 : Covers (7081^3) rs7081 := PowerfulCRT.product (m:=73^3) (n:=97^3) (by decide) (by decide) co7081 rr73 rr97
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co800153 : (7081^3).Coprime (113^3) := by decide +kernel
def rs800153 : List ℕ := combine (7081^3) (113^3) co800153 rs7081 rs113
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr800153 : Covers (800153^3) rs800153 := PowerfulCRT.product (m:=7081^3) (n:=113^3) (by decide) (by decide) co800153 rr7081 rr113
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem co154429529 : (800153^3).Coprime (193^3) := by decide +kernel
def rs154429529 : List ℕ := combine (800153^3) (193^3) co154429529 rs800153 rs193
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem rr154429529 : Covers (154429529^3) rs154429529 := PowerfulCRT.product (m:=800153^3) (n:=193^3) (by decide) (by decide) co154429529 rr800153 rr193
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
def no154429529 : ExcludesDivisor 154429529 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr154429529 ?_
  · simp
  · decide +kernel
def extra : List ℕ := [38720441, 48595537, 73263761, 82915817, 57543929, 64086481, 84548089, 93612353, 65895689, 74721137, 88690649, 104181593, 115031401, 115520729, 115496057, 126949817, 154429529]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem allExtra : ∀ d∈extra, ExcludesDivisor d := by
  intro d h
  simp only [extra,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact h ▸ no38720441
  · exact h ▸ no48595537
  · exact h ▸ no73263761
  · exact h ▸ no82915817
  · exact h ▸ no57543929
  · exact h ▸ no64086481
  · exact h ▸ no84548089
  · exact h ▸ no93612353
  · exact h ▸ no65895689
  · exact h ▸ no74721137
  · exact h ▸ no88690649
  · exact h ▸ no104181593
  · exact h ▸ no115031401
  · exact h ▸ no115520729
  · exact h ▸ no115496057
  · exact h ▸ no126949817
  · exact h ▸ no154429529
end PowerfulEuclid.MoreDivisors

namespace PowerfulEuclid.Five
open PowerfulEuclid.Divisors PowerfulEuclid.MoreDivisors
set_option maxRecDepth 12000 in
theorem all_divisors : ∀ d∈divisors,ExcludesDivisor d := by
  let ordered := group0++group1++group2++group3++group4++group5++group6++group7++group8++group9++group10++group11++group12++group13++group14++group15++group16++group17++group18++group19++group20++group21++extra
  have cover : divisors.all (fun z => ordered.contains z)=true := by decide +kernel
  intro d given
  have h := List.contains_iff_mem.mp (List.all_eq_true.mp cover d given)
  simp only [ordered,List.mem_append,or_assoc] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact all0 d h
  · exact all1 d h
  · exact all2 d h
  · exact all3 d h
  · exact all4 d h
  · exact all5 d h
  · exact all6 d h
  · exact all7 d h
  · exact all8 d h
  · exact all9 d h
  · exact all10 d h
  · exact all11 d h
  · exact all12 d h
  · exact all13 d h
  · exact all14 d h
  · exact all15 d h
  · exact all16 d h
  · exact all17 d h
  · exact all18 d h
  · exact all19 d h
  · exact all20 d h
  · exact all21 d h
  · exact allExtra d h
theorem excluded {b k x y : ℕ} (eligible : ∀ p∈b.primeFactors,p%8=1) (many : 5≤b.primeFactors.card)
    (pos : 0<b) (top : b≤30071232849) (xp : 0<x) (xy : x<y) (yp : y≤1325648472) (cop : x.Coprime y)
    (eq : x^4+y^4=b^3*k^2) (cap : x^4+y^4<3088257489493360278725196965477359217) : False := by
  obtain ⟨D,mem,dv⟩ := chosen many pos top eligible
  exact all_divisors D mem b k x y dv xp xy yp cop eq cap
end PowerfulEuclid.Five

theorem OMA.solution : OMA.R_mo_191889_R1_H3_R1_H2_R2.H3 := by
  intro b k x y lo hi eligible card xp xy yp cop eq cap
  exact PowerfulEuclid.Five.excluded eligible card (by omega) hi xp xy yp cop eq cap
