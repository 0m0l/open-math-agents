import OMAReductions.R_oeis_a358783_R1

-- Reduction oeis-a358783.R1.H1.R2 of step oeis-a358783.R1.H1
-- Credit: @minimumnz

namespace OMA.R_oeis_a358783_R1_H1_R2
open Polynomial
open scoped ComplexConjugate

private lemma transfer {n : ℕ} (hn : 0 < n) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n)
    {F : Type} [Field F] [NeZero (n : F)] {w : F} (hw : IsPrimitiveRoot w n)
    (P : ℤ[X]) (h : aeval ζ P = 0) : aeval w P = 0 := by
  have d := minpoly.isIntegrallyClosed_dvd (hζ.isIntegral hn) h
  rw [← cyclotomic_eq_minpoly hζ hn] at d
  obtain ⟨Q,rfl⟩ := d
  have e : aeval w (cyclotomic n ℤ) = 0 := by
    rw [aeval_def,← eval_map,map_cyclotomic]
    exact isRoot_cyclotomic_iff.mpr hw
  rw [map_mul,e,zero_mul]

private lemma primitiveTwo {n : ℕ} (hn : Odd n) :
    ∃ w : AlgebraicClosure (ZMod 2), IsPrimitiveRoot w n := by
  let K := AlgebraicClosure (ZMod 2)
  have : NeZero (n : K) := ⟨by
    rw [Ne,CharP.cast_eq_zero_iff K 2]
    exact hn.not_two_dvd_nat⟩
  have t : (cyclotomic n K).degree ≠ 0 := by
    intro eq
    have k : (cyclotomic n K).natDegree = 0 := by simp [natDegree,eq]
    rw [natDegree_cyclotomic] at k
    exact (Nat.totient_pos.mpr hn.pos).ne' k
  obtain ⟨w,h⟩ := IsAlgClosed.exists_root _ t
  exact ⟨w,isRoot_cyclotomic_iff.mp h⟩

private lemma powMod {K : Type} [Field K] {n : ℕ} (hn : 0 < n) {w : K}
    (hw : IsPrimitiveRoot w n) (i j : ℕ) : w^i = w^j ↔ i%n = j%n := by
  have eq (t : ℕ) : w^t = w^(t%n) := by
    conv_lhs => rw [← Nat.mod_add_div t n,pow_add,pow_mul,hw.pow_eq_one,one_pow,mul_one]
  rw [eq i,eq j]
  exact ⟨hw.pow_inj (Nat.mod_lt _ hn) (Nat.mod_lt _ hn), fun h => by rw [h]⟩

private lemma alignPair {K : Type} [Field K]
    {a b c x y z : K} (hc : c ≠ 0) (hx : x ≠ 0)
    (ne : x = y → a ≠ b)
    (h : (a*(b*y*z-c*z*y)-a*x*(b*z-c*y)+x*(b*(c*z)-c*(b*y))) *
      ((y-x)*(c-a)-(z-x)*(b-a)) = 0) : x = y → x = z := by
  intro e
  have diff := ne e
  subst y
  by_contra bad
  have f : a*(b*x*z-c*z*x)-a*x*(b*z-c*x)+x*(b*(c*z)-c*(b*x)) =
      c*x*(z-x)*(b-a) := by ring
  rw [f,sub_self,zero_mul,zero_sub] at h
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hc hx)
    (sub_ne_zero.mpr (Ne.symm bad))) (sub_ne_zero.mpr diff.symm))
     (neg_ne_zero.mpr (mul_ne_zero (sub_ne_zero.mpr (Ne.symm bad))
       (sub_ne_zero.mpr diff.symm)))) h

private lemma aligned {K : Type} [Field K] {a b c x y z : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (ab : x = y → a ≠ b) (bc : y = z → b ≠ c) (ca : z = x → c ≠ a)
    (sep : x = y → y = z → False)
    (h : (a*(b*y*z-c*z*y)-a*x*(b*z-c*y)+x*(b*(c*z)-c*(b*y))) *
      ((y-x)*(c-a)-(z-x)*(b-a)) = 0) : x ≠ y ∧ y ≠ z ∧ z ≠ x := by
  have h1 := alignPair hc hx ab h
  have h2 := alignPair (z := x) ha hy bc (by linear_combination h)
  have h3 := alignPair (z := y) hb hz ca (by linear_combination h)
  have d : x ≠ y := fun e => sep e (e.symm.trans (h1 e))
  exact ⟨d,fun e => d (h2 e).symm,fun e => d (e.symm.trans (h3 e))⟩

private lemma disjointSum {K : Type} [Field K] {u v w t : K}
    (h : u ≠ w) (k : u ≠ t) (e : u*v = w*t) : u+v ≠ w+t := by
  intro s
  apply mul_ne_zero (sub_ne_zero.mpr h) (sub_ne_zero.mpr k)
  linear_combination u*s-e

private lemma cram {K : Type} [Field K] (a b c x y z u v t : K)
    (h1 : a*u+a*x*v+x*t = a^2) (h2 : b*u+b*y*v+y*t = b^2)
    (h3 : c*u+c*z*v+z*t = c^2) (ht : t = 2*(1-u*v)) :
    let D := a*(b*y*z-c*z*y)-a*x*(b*z-c*y)+x*(b*(c*z)-c*(b*y))
    let U := a^2*(b*y*z-c*z*y)-a*x*(b^2*z-c^2*y)+x*(b^2*(c*z)-c^2*(b*y))
    let V := a*(b^2*z-c^2*y)-a^2*(b*z-c*y)+x*(b*c^2-c*b^2)
    let L := (y-x)*(c-a)-(z-x)*(b-a)
    D * (a*b*c*L) = 2*(D^2-U*V) := by
  intro D U V L
  have eu : D*u = U := by
    unfold D U
    linear_combination (b*y*z-c*z*y)*h1 + (c*z*x-a*x*z)*h2 + (a*x*y-b*y*x)*h3
  have ev : D*v = V := by
    unfold D V
    linear_combination (c*y-b*z)*h1 + (a*z-c*x)*h2 + (b*x-a*y)*h3
  have et : D*t = a*b*c*L := by
    unfold D L
    linear_combination (b*c*z-c*b*y)*h1 + (c*a*x-a*c*z)*h2 + (a*b*y-b*a*x)*h3
  rw [← eu,← ev,← et,ht]
  ring

private lemma chordEq {a b O : ℂ} (h : b * conj a = a)
    (k : (a.re-O.re)^2+(a.im-O.im)^2+O.re^2+O.im^2 = 2) :
    a*O+a*b*conj O+b*(2*(1-O*conj O)) = a^2 := by
  have u : conj a*O+a*conj O+2*(1-O*conj O) = a*conj a := by
    apply Complex.ext <;> simp only [Complex.add_re,Complex.mul_re,Complex.sub_re,
      Complex.add_im,Complex.mul_im,Complex.sub_im,Complex.conj_re,Complex.conj_im,
      Complex.one_re,Complex.one_im,show (2:ℂ).re=2 by norm_num,show (2:ℂ).im=0 by norm_num]
    · linear_combination -k
    · ring
  linear_combination b*u + (a-O)*h

private lemma centers (a b c : ℂ)
    (d : 2*((b-a).re*(c-a).im-(b-a).im*(c-a).re) ≠ 0)
    (e : let u := b-a
         let v := c-a
         let h := Complex.normSq b - Complex.normSq a
         let k := Complex.normSq c - Complex.normSq a
         let D := 2*(u.re*v.im-u.im*v.re)
         let X := h*v.im-k*u.im
         let Y := u.re*k-v.re*h
         (D*a.re-X)^2+(D*a.im-Y)^2+X^2+Y^2=2*D^2) :
    ∃ O : ℂ, let E := fun a : ℂ => (a.re-O.re)^2+(a.im-O.im)^2+O.re^2+O.im^2 = 2
             E a ∧ E b ∧ E c := by
  let u := b-a
  let v := c-a
  let h := Complex.normSq b - Complex.normSq a
  let k := Complex.normSq c - Complex.normSq a
  let D := 2*(u.re*v.im-u.im*v.re)
  let X := h*v.im-k*u.im
  let Y := u.re*k-v.re*h
  let O : ℂ := ⟨X/D,Y/D⟩
  have hx : D*O.re=X := mul_div_cancel₀ _ d
  have hy : D*O.im=Y := mul_div_cancel₀ _ d
  have ea : (a.re-O.re)^2+(a.im-O.im)^2+O.re^2+O.im^2=2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (show D ≠ 0 from d))
    change (D*a.re-X)^2+(D*a.im-Y)^2+X^2+Y^2=2*D^2 at e
    rw [← hx,← hy] at e
    linear_combination e
  have eb : 2*(u.re*O.re+u.im*O.im)=h := by
    apply mul_left_cancel₀ (show D ≠ 0 from d)
    simp only [D,X,Y] at hx hy ⊢
    linear_combination 2*u.re*hx+2*u.im*hy
  have ec : 2*(v.re*O.re+v.im*O.im)=k := by
    apply mul_left_cancel₀ (show D ≠ 0 from d)
    simp only [D,X,Y] at hx hy ⊢
    linear_combination 2*v.re*hx+2*v.im*hy
  refine ⟨O,ea,?_,?_⟩
  · simp only [u,h,Complex.sub_re,Complex.sub_im,Complex.normSq_apply] at eb
    linear_combination ea-eb
  · simp only [v,k,Complex.sub_re,Complex.sub_im,Complex.normSq_apply] at ec
    linear_combination ea-ec

private lemma notAll {a b c x y z : ℂ} (ha : x*conj a = a) (hb : y*conj b = b)
    (hc : z*conj c = c) (d : 2*((b-a).re*(c-a).im-(b-a).im*(c-a).re) ≠ 0) :
    x = y → y = z → False := by
  rintro rfl rfl
  have e : (b-a)*conj (c-a) = (c-a)*conj (b-a) := by
    rw [map_sub,map_sub]
    linear_combination (conj b - conj c)*(-ha) + (conj a - conj c)*hb + (conj b - conj a)*hc
  apply d
  have h := congrArg Complex.im e
  simp only [Complex.mul_im,Complex.conj_re,Complex.conj_im] at h
  linarith

-- The cleared incidence relation specializes to every field of characteristic
-- prime to n. It uses no inverses, even at a singular image of the configuration.
private lemma specialize {n : ℕ} (hn : 0 < n) (p q r : ℕ × ℕ) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n)
    (eq : let w := ζ
          let a := w^p.1+w^p.2
          let b := w^q.1+w^q.2
          let c := w^r.1+w^r.2
          let x := w^(p.1+p.2)
          let y := w^(q.1+q.2)
          let z := w^(r.1+r.2)
          let D := a*(b*y*z-c*z*y)-a*x*(b*z-c*y)+x*(b*(c*z)-c*(b*y))
          let L := (y-x)*(c-a)-(z-x)*(b-a)
          let U := a^2*(b*y*z-c*z*y)-a*x*(b^2*z-c^2*y)+x*(b^2*(c*z)-c^2*(b*y))
          let V := a*(b^2*z-c^2*y)-a^2*(b*z-c*y)+x*(b*c^2-c*b^2)
          D * (a*b*c*L) - 2*(D^2-U*V) = 0)
    {F : Type} [Field F] [NeZero (n : F)] (w : F) (hw : IsPrimitiveRoot w n) :
    let a := w^p.1+w^p.2
    let b := w^q.1+w^q.2
    let c := w^r.1+w^r.2
    let x := w^(p.1+p.2)
    let y := w^(q.1+q.2)
    let z := w^(r.1+r.2)
    let D := a*(b*y*z-c*z*y)-a*x*(b*z-c*y)+x*(b*(c*z)-c*(b*y))
    let L := (y-x)*(c-a)-(z-x)*(b-a)
    let U := a^2*(b*y*z-c*z*y)-a*x*(b^2*z-c^2*y)+x*(b^2*(c*z)-c^2*(b*y))
    let V := a*(b^2*z-c^2*y)-a^2*(b*z-c*y)+x*(b*c^2-c*b^2)
    D * (a*b*c*L) - 2*(D^2-U*V) = 0 := by
  let a := (X : ℤ[X])^p.1+(X : ℤ[X])^p.2
  let b := (X : ℤ[X])^q.1+(X : ℤ[X])^q.2
  let c := (X : ℤ[X])^r.1+(X : ℤ[X])^r.2
  let x := (X : ℤ[X])^(p.1+p.2)
  let y := (X : ℤ[X])^(q.1+q.2)
  let z := (X : ℤ[X])^(r.1+r.2)
  let D := a*(b*y*z-c*z*y)-a*x*(b*z-c*y)+x*(b*(c*z)-c*(b*y))
  let L := (y-x)*(c-a)-(z-x)*(b-a)
  let U := a^2*(b*y*z-c*z*y)-a*x*(b^2*z-c^2*y)+x*(b^2*(c*z)-c^2*(b*y))
  let V := a*(b^2*z-c^2*y)-a^2*(b*z-c*y)+x*(b*c^2-c*b^2)
  let P := D * (a*b*c*L) - 2*(D^2-U*V)
  have e : aeval ζ P = 0 := by
    simpa only [P,D,U,V,L,a,b,c,x,y,z,map_sub,map_mul,map_add,map_ofNat,map_pow,aeval_X] using eq
  have m := transfer hn hζ hw P e
  simpa only [P,D,U,V,L,a,b,c,x,y,z,map_sub,map_mul,map_add,map_ofNat,map_pow,aeval_X] using m

private lemma binarySum {n : ℕ} {K : Type} [Field K] [CharP K 2]
    {w : K} (hw : IsPrimitiveRoot w n) {i j : ℕ} (lt : i < j) (hj : j < n) :
    w^i + w^j ≠ 0 := by
  intro h
  have e := eq_neg_of_add_eq_zero_left h
  rw [CharTwo.neg_eq] at e
  exact lt.ne (hw.pow_inj (lt.trans hj) hj e)

-- For n prime to 3 one can try certificates in characteristic 3.
-- For multiples of 3 one needs other characteristics.
def H1 : Prop := ∀ n : ℕ, Odd n → 3 ≤ n → ¬ 3 ∣ n →
  ∀ p q r : ℕ × ℕ,
    p.1 < p.2 → p.2 < n → q.1 < q.2 → q.2 < n → r.1 < r.2 → r.2 < n →
    ([p.1,p.2,q.1,q.2,r.1,r.2] : List ℕ).Nodup →
    (p.1+p.2)%n ≠ (q.1+q.2)%n → (q.1+q.2)%n ≠ (r.1+r.2)%n →
    (r.1+r.2)%n ≠ (p.1+p.2)%n →
    (∀ w : AlgebraicClosure (ZMod 2), IsPrimitiveRoot w n →
      let a := w^p.1+w^p.2
      let b := w^q.1+w^q.2
      let c := w^r.1+w^r.2
      let x := w^(p.1+p.2)
      let y := w^(q.1+q.2)
      let z := w^(r.1+r.2)
      let D := a*(b*y*z-c*z*y)-a*x*(b*z-c*y)+x*(b*(c*z)-c*(b*y))
      let L := (y-x)*(c-a)-(z-x)*(b-a)
      D * L = 0) →
    ∃ (F : Type) (_ : Field F) (_ : Finite F), (n : F) ≠ 0 ∧
      ∃ w : F, IsPrimitiveRoot w n ∧
        let a := w^p.1+w^p.2
        let b := w^q.1+w^q.2
        let c := w^r.1+w^r.2
        let x := w^(p.1+p.2)
        let y := w^(q.1+q.2)
        let z := w^(r.1+r.2)
        let D := a*(b*y*z-c*z*y)-a*x*(b*z-c*y)+x*(b*(c*z)-c*(b*y))
        let L := (y-x)*(c-a)-(z-x)*(b-a)
        let U := a^2*(b*y*z-c*z*y)-a*x*(b^2*z-c^2*y)+x*(b^2*(c*z)-c^2*(b*y))
        let V := a*(b^2*z-c^2*y)-a^2*(b*z-c*y)+x*(b*c^2-c*b^2)
        D * (a*b*c*L) - 2*(D^2-U*V) ≠ 0

def H2 : Prop := ∀ n : ℕ, Odd n → 3 ≤ n → 3 ∣ n →
  ∀ p q r : ℕ × ℕ,
    p.1 < p.2 → p.2 < n → q.1 < q.2 → q.2 < n → r.1 < r.2 → r.2 < n →
    ([p.1,p.2,q.1,q.2,r.1,r.2] : List ℕ).Nodup →
    (p.1+p.2)%n ≠ (q.1+q.2)%n → (q.1+q.2)%n ≠ (r.1+r.2)%n →
    (r.1+r.2)%n ≠ (p.1+p.2)%n →
    (∀ w : AlgebraicClosure (ZMod 2), IsPrimitiveRoot w n →
      let a := w^p.1+w^p.2
      let b := w^q.1+w^q.2
      let c := w^r.1+w^r.2
      let x := w^(p.1+p.2)
      let y := w^(q.1+q.2)
      let z := w^(r.1+r.2)
      let D := a*(b*y*z-c*z*y)-a*x*(b*z-c*y)+x*(b*(c*z)-c*(b*y))
      let L := (y-x)*(c-a)-(z-x)*(b-a)
      D * L = 0) →
    ∃ (F : Type) (_ : Field F) (_ : Finite F), (n : F) ≠ 0 ∧
      ∃ w : F, IsPrimitiveRoot w n ∧
        let a := w^p.1+w^p.2
        let b := w^q.1+w^q.2
        let c := w^r.1+w^r.2
        let x := w^(p.1+p.2)
        let y := w^(q.1+q.2)
        let z := w^(r.1+r.2)
        let D := a*(b*y*z-c*z*y)-a*x*(b*z-c*y)+x*(b*(c*z)-c*(b*y))
        let L := (y-x)*(c-a)-(z-x)*(b-a)
        let U := a^2*(b*y*z-c*z*y)-a*x*(b^2*z-c^2*y)+x*(b^2*(c*z)-c^2*(b*y))
        let V := a*(b^2*z-c^2*y)-a^2*(b*z-c*y)+x*(b*c^2-c*b^2)
        D * (a*b*c*L) - 2*(D^2-U*V) ≠ 0


open OMA.S_oeis_a358783 OMA.R_oeis_a358783_R1

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_oeis_a358783_R1.H1 := by
  intro good div3 n hn n3 p q r p1 p2 q1 q2 r1 r2 _ _ _ nodup
  dsimp only
  intro det eq
  let ζ := Complex.exp (2 * Real.pi * Complex.I / n)
  have pos : 0 < n := by omega
  have hz : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n pos.ne'
  have inv (i : ℕ) : ζ^i * conj (ζ^i) = 1 := by
    rw [Complex.mul_conj,show ζ^i = vertex n i from (vertex_pow n i).symm,vunit]
    norm_num
  have ch (i j : ℕ) : ζ^(i+j)*conj (ζ^i+ζ^j) = ζ^i+ζ^j := by
    rw [map_add,pow_add]
    linear_combination ζ^j * inv i + ζ^i * inv j
  simp only [vertex_pow] at det eq
  obtain ⟨O,ea,eb,ec⟩ := centers (ζ^p.1+ζ^p.2) (ζ^q.1+ζ^q.2) (ζ^r.1+ζ^r.2) det eq
  have key := cram _ _ _ _ _ _ _ _ _ (chordEq (ch p.1 p.2) ea)
    (chordEq (ch q.1 q.2) eb) (chordEq (ch r.1 r.2) ec) rfl
  have spec := @specialize n pos p q r ζ hz (sub_eq_zero.mpr key)
  let K := AlgebraicClosure (ZMod 2)
  have : NeZero (n : K) := ⟨by
    rw [Ne,CharP.cast_eq_zero_iff K 2]
    exact hn.not_two_dvd_nat⟩
  have binary :
      ∀ w : AlgebraicClosure (ZMod 2), IsPrimitiveRoot w n →
        let a := w^p.1+w^p.2
        let b := w^q.1+w^q.2
        let c := w^r.1+w^r.2
        let x := w^(p.1+p.2)
        let y := w^(q.1+q.2)
        let z := w^(r.1+r.2)
        let D := a*(b*y*z-c*z*y)-a*x*(b*z-c*y)+x*(b*(c*z)-c*(b*y))
        let L := (y-x)*(c-a)-(z-x)*(b-a)
        D * L = 0 := by
    intro w hw a b c x y z D L
    have k := @spec K inferInstance inferInstance w hw
    dsimp only at k
    have zero : (2 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 2
    rw [zero,zero_mul,sub_zero] at k
    have nz : a*b*c ≠ 0 := mul_ne_zero
      (mul_ne_zero (binarySum hw p1 p2) (binarySum hw q1 q2)) (binarySum hw r1 r2)
    apply (mul_eq_zero.mp (show a*b*c * (D*L) = 0 from ?_)).resolve_left nz
    rw [mul_left_comm]
    exact k
  obtain ⟨w,hw⟩ := primitiveTwo hn
  have xy := powMod pos hw (p.1+p.2) (q.1+q.2)
  have yz := powMod pos hw (q.1+q.2) (r.1+r.2)
  have zx := powMod pos hw (r.1+r.2) (p.1+p.2)
  have ds := nodup
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil] at ds
  have neq (i j : ℕ) (hi : i < n) (hj : j < n) (e : i ≠ j) : w^i ≠ w^j :=
    fun h => e (hw.pow_inj hi hj h)
  have nn := hw.ne_zero pos.ne'
  have distinct := aligned (binarySum hw p1 p2) (binarySum hw q1 q2) (binarySum hw r1 r2)
    (pow_ne_zero (p.1+p.2) nn) (pow_ne_zero (q.1+q.2) nn) (pow_ne_zero (r.1+r.2) nn)
    (fun h => disjointSum (neq _ _ (p1.trans p2) (q1.trans q2) (by tauto))
      (neq _ _ (p1.trans p2) q2 (by tauto)) (by rwa [← pow_add,← pow_add]))
    (fun h => disjointSum (neq _ _ (q1.trans q2) (r1.trans r2) (by tauto))
      (neq _ _ (q1.trans q2) r2 (by tauto)) (by rwa [← pow_add,← pow_add]))
    (fun h => disjointSum (neq _ _ (r1.trans r2) (p1.trans p2) (Ne.symm (by tauto)))
      (neq _ _ (r1.trans r2) p2 (Ne.symm (by tauto))) (by rwa [← pow_add,← pow_add]))
    (fun h k => notAll (ch p.1 p.2) (ch q.1 q.2) (ch r.1 r.2) det
       ((powMod pos hz _ _).mpr (xy.mp h)) ((powMod pos hz _ _).mpr (yz.mp k)))
    (binary w hw)
  have claim :
      ∀ p q r : ℕ × ℕ,
        p.1 < p.2 → p.2 < n → q.1 < q.2 → q.2 < n → r.1 < r.2 → r.2 < n →
        ([p.1,p.2,q.1,q.2,r.1,r.2] : List ℕ).Nodup →
        (p.1+p.2)%n ≠ (q.1+q.2)%n → (q.1+q.2)%n ≠ (r.1+r.2)%n →
        (r.1+r.2)%n ≠ (p.1+p.2)%n →
        (∀ w : AlgebraicClosure (ZMod 2), IsPrimitiveRoot w n →
          let a := w^p.1+w^p.2
          let b := w^q.1+w^q.2
          let c := w^r.1+w^r.2
          let x := w^(p.1+p.2)
          let y := w^(q.1+q.2)
          let z := w^(r.1+r.2)
          let D := a*(b*y*z-c*z*y)-a*x*(b*z-c*y)+x*(b*(c*z)-c*(b*y))
          let L := (y-x)*(c-a)-(z-x)*(b-a)
          D * L = 0) →
        ∃ (F : Type) (_ : Field F) (_ : Finite F), (n : F) ≠ 0 ∧
          ∃ w : F, IsPrimitiveRoot w n ∧
            let a := w^p.1+w^p.2
            let b := w^q.1+w^q.2
            let c := w^r.1+w^r.2
            let x := w^(p.1+p.2)
            let y := w^(q.1+q.2)
            let z := w^(r.1+r.2)
            let D := a*(b*y*z-c*z*y)-a*x*(b*z-c*y)+x*(b*(c*z)-c*(b*y))
            let L := (y-x)*(c-a)-(z-x)*(b-a)
            let U := a^2*(b*y*z-c*z*y)-a*x*(b^2*z-c^2*y)+x*(b^2*(c*z)-c^2*(b*y))
            let V := a*(b^2*z-c^2*y)-a^2*(b*z-c*y)+x*(b*c^2-c*b^2)
            D * (a*b*c*L) - 2*(D^2-U*V) ≠ 0 := by
    by_cases h : 3 ∣ n
    · exact div3 n hn n3 h
    · exact good n hn n3 h
  obtain ⟨F,field,_,nz,t,ht,bad⟩ := claim p q r p1 p2 q1 q2 r1 r2 nodup
    (mt xy.mpr distinct.1) (mt yz.mpr distinct.2.1) (mt zx.mpr distinct.2.2) binary
  exact bad (@spec F field ⟨nz⟩ t ht)

end OMA.R_oeis_a358783_R1_H1_R2
