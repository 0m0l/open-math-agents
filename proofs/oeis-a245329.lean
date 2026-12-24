import OMAStatements.S_oeis_a245329

namespace OeisA245329
open Finset
open Nat (choose factorial)
open Polynomial (X C)
private abbrev Q := ℚ
private abbrev Zp := ZMod
private abbrev mI := @Finset.mem_Icc
private abbrev mR := @Finset.mem_range
private abbrev sC := @Finset.sum_congr
private abbrev pG := @Finset.prod_congr
private abbrev mS := @Finset.mul_sum
private abbrev sM := @Finset.sum_mul
private abbrev sA := @Finset.sum_add_distrib
private abbrev sB := @Finset.sum_sub_distrib
private abbrev sN := @Finset.sum_neg_distrib
private abbrev sT := @Finset.sum_Icc_succ_top
private abbrev sR := @Finset.sum_range_succ
private abbrev sP := @Finset.sum_range_succ'
private abbrev sJ := @Finset.sum_bij
private abbrev sZ := @Finset.sum_eq_zero
private abbrev sF := @Finset.sum_filter
private abbrev sU := @Finset.sum_union
private abbrev pT := @Finset.prod_Icc_succ_top
private abbrev pD := @Finset.prod_mul_distrib
private abbrev cN := @Nat.cast_ne_zero
private abbrev mC := Nat.add_one_mul_choose_eq
private abbrev cF := @Nat.choose_mul_factorial_mul_factorial
private abbrev cS := Nat.choose_succ_succ
private abbrev cY := @Nat.choose_symm
private abbrev c0 := @Nat.choose_eq_zero_of_lt
private abbrev cR := Nat.choose_zero_right
private abbrev cE := Nat.choose_self
private abbrev lC := @mul_left_cancel₀
private abbrev mF := @Finset.mem_filter
private abbrev mU := @Finset.mem_union
private abbrev dL := @Finset.disjoint_left
private abbrev sS := @Finset.sum_subset
private abbrev cA := @Nat.cast_add
private abbrev cM := @Nat.cast_mul
private abbrev cB := @Nat.cast_sub
private abbrev sK := @Nat.sub_add_cancel
private abbrev cD := Nat.choose_succ_self
private abbrev cP := @Nat.choose_pos
private abbrev fS := Nat.factorial_succ
private abbrev fN := Nat.factorial_ne_zero
private abbrev zP := @ZMod.pow_card_sub_one_eq_one
private abbrev zD := @ZMod.intCast_zmod_eq_zero_iff_dvd
private abbrev pN := @pow_ne_zero
private abbrev mN := @mul_ne_zero
private abbrev iN := @inv_ne_zero
private abbrev nN := @neg_ne_zero
private abbrev mV := @mul_inv_cancel₀
private abbrev iV := @inv_mul_cancel₀
private abbrev mD := @mul_div_cancel₀
private abbrev aT := @add_tsub_cancel_right
private abbrev pS := @pow_succ
private abbrev pA := @pow_add
private abbrev pM := @pow_mul
private abbrev pZ := @pow_zero
private abbrev p1 := @pow_one
private abbrev oW := @one_pow
private abbrev zW := @zero_pow
private abbrev mA := @mul_assoc
private abbrev mK := @mul_comm
private abbrev aK := @add_comm
private abbrev aA := @add_assoc
private abbrev oM := @one_mul
private abbrev m1 := @mul_one
private abbrev zM := @zero_mul
private abbrev m0 := @mul_zero
private abbrev a0 := @add_zero
private abbrev zA := @zero_add
private abbrev s0 := @sub_self
private abbrev nM := @neg_mul_neg
private abbrev dI := @div_eq_mul_inv
private abbrev iP := @inv_pow
private abbrev vM := @mul_inv
private abbrev mP := @mul_pow
private abbrev aM := @add_mul
private abbrev mL := @mul_add
private abbrev mB := @mul_sub
private abbrev oD := @one_div
private abbrev cO := @Nat.cast_one
private abbrev cZ := @Nat.cast_zero
private abbrev mO := @Finset.mem_Ico
private abbrev cG := @congrArg
private abbrev eT := @even_two_mul
private abbrev tM := @two_mul
private abbrev sE := @sub_eq_add_neg
private abbrev iC := @Int.cast_neg
private abbrev iO := @Int.cast_one
private abbrev iF2 := @Int.cast_ofNat
private abbrev cF2 := @Nat.cast_ofNat
private abbrev cL := @Nat.cast_le
private abbrev cT := @Nat.cast_lt
private abbrev mR2 := @mul_right_comm
private abbrev mL2 := @mul_left_comm
private abbrev sI := @Finset.sum_insert
private abbrev sV := @Finset.sum_comm
private abbrev rI := @Finset.range_eq_Ico
private abbrev pE := @Polynomial.eval_add
private abbrev pC := @Polynomial.eval_C
private abbrev pY := @Polynomial.eval_X
private abbrev nP := @Odd.neg_one_pow
private abbrev eP := @Even.neg_one_pow
private abbrev oT := @odd_two_mul_add_one
private abbrev nO := @neg_one_mul
private abbrev nA := @neg_add
private abbrev nK := @neg_mul
private abbrev mZ := @mul_neg
private abbrev sZ2 := @sub_zero
private abbrev mE := @mul_eq_zero
private lemma z1 {a b x : ℕ} : x ∈ Icc a b → a ≤ x ∧ x ≤ b := mem_Icc.mp
private lemma z2 {a b x : ℕ} : a ≤ x ∧ x ≤ b → x ∈ Icc a b := mem_Icc.mpr
private lemma z3 {b x : ℕ} : x ∈ range b → x < b := mem_range.mp
private lemma z4 {b x : ℕ} : x < b → x ∈ range b := mem_range.mpr
private lemma z5 {α} [AddGroupWithOne α] [CharZero α] {n : ℕ} :
    n ≠ 0 → (n : α) ≠ 0 := cN.mpr
private lemma z6 {a b x : ℕ} : x ∈ Ico a b → a ≤ x ∧ x < b := mem_Ico.mp
private lemma z7 {α} {s t : Finset α} : (∀ ⦃a⦄, a ∈ s → a ∉ t) → Disjoint s t := dL.mpr
private lemma z8 {α} [SubtractionMonoid α] {x : α} : x ≠ 0 → -x ≠ 0 := nN.mpr
private lemma z9 {α} [MulZeroClass α] [NoZeroDivisors α] {x y : α} :
    x * y = 0 → x = 0 ∨ y = 0 := mE.mp
/-- The cubic binomial sequence `A245329(n) = ∑_{k=0}^n C(n, k)^3 (-8)^k`. -/
def a (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℤ) ^ 3 * (-8) ^ k
/-- The second-order harmonic number `H_k^{(2)} = ∑_{j=1}^k 1 / j^2`. -/
def H2 (k : ℕ) : ℚ :=
  ∑ j ∈ Finset.Icc 1 k, 1 / (j : ℚ) ^ 2
/-- Rational congruence modulo `p^r`: equality or `p`-adic valuation at least `r`. -/
def RatCong (p r : ℕ) (x y : ℚ) : Prop :=
  x = y ∨ (r : ℤ) ≤ padicValRat p (x - y)
private abbrev RC := RatCong
/-- The Bernoulli polynomial value `B_m(1/3)`. -/
noncomputable def B (m : ℕ) : ℚ :=
  (Polynomial.bernoulli m).eval (1 / 3)
/-- The Fermat quotient `q_p(b) = ((b : ℚ)^(p - 1) - 1) / p`. -/
def fermatQuot (p b : ℕ) : ℚ :=
  ((b : ℚ) ^ (p - 1) - 1) / (p : ℚ)
private abbrev fQ := fermatQuot
private def bq (p : ℕ) (x : Q) : Prop :=
  RC p 0 x 0
private lemma c6 (n : ℕ) : Ico 1 (n + 1) = Icc 1 n := by
 ext x;simp only[mO,mI];omega
private lemma dY {n : ℕ} (hn : 1 ≤ n) : Ico 1 n=Icc 1 (n-1) := by
 ext x;simp only[mO,mI];omega
private lemma fu (p r : ℕ) (x y : Q) : RC p r x y↔(x-y=0∨(r:ℤ)≤ padicValRat p (x-y)) := by
 simp[RC,RatCong,sub_eq_zero]
private lemma bo (p r : ℕ) (x : Q) : RC p r x x :=
  Or.inl rfl
private lemma bV {p r : ℕ} {x y : Q} (h : RC p r x y) : RC p r y x := by
 rcases h with rfl | h
 · exact Or.inl rfl
 · right
   rw[show y-x = -(x-y) by ring,padicValRat.neg];exact h
private lemma bg {p r : ℕ} (hp : p.Prime) {x y z : Q}
    (h1 : RC p r x y) (h2 : RC p r y z) : RC p r x z := by
 let _:Fact p.Prime:=⟨hp⟩;rcases h1 with rfl | h1
 · exact h2
 rcases h2 with rfl | h2
 · exact Or.inr h1
 by_cases hxz:x=z
 · exact Or.inl hxz
 right
 have b:(x-y)+(y-z)≠0:=by
  rw[show (x-y)+(y-z)=x-z by ring];exact sub_ne_zero.mpr hxz
 have hm:=padicValRat.min_le_padicValRat_add (p:=p) b;rw[show (x-y)+(y-z)=x-z by ring] at hm
 exact le_trans (le_min h1 h2) hm
private lemma bv {p r s : ℕ} (hrs : r ≤ s) {x y : Q}
    (h : RC p s x y) : RC p r x y := by
 rcases h with rfl | h
 · exact Or.inl rfl
 · exact Or.inr (le_trans (Nat.cast_le.mpr hrs) h)
private lemma dC (p r : ℕ) (x : Q) : RC p r x 0↔x=0∨(r:ℤ)≤ padicValRat p x := by
 simp[RC,RatCong]
private lemma bi {p r : ℕ} {x y : Q} (h : RC p r (x - y) 0) : RC p r x y := by
 rcases (dC p r (x-y)).mp h with h0 | hv
 · exact Or.inl (sub_eq_zero.mp h0)
 · exact Or.inr hv
private lemma et {p r : ℕ} {x y : Q} (h : RC p r x y) : RC p r (x-y) 0 := by
 rw[dC];exact (fu p r x y).mp h
private lemma br {p r : ℕ} (hp : p.Prime) {x1 y1 x2 y2 : Q}
    (h1 : RC p r x1 y1) (h2 : RC p r x2 y2) : RC p r (x1+x2) (y1+y2) := by
 let _:Fact p.Prime:=⟨hp⟩;by_cases heq:x1+x2=y1+y2
 · exact Or.inl heq
 rcases h1 with rfl | h1
 · rcases h2 with rfl | h2
   · exact Or.inl rfl
   · right
     simpa only[add_sub_add_left_eq_sub] using h2
 rcases h2 with rfl | h2
 · right
   simpa only[add_sub_add_right_eq_sub] using h1
 right
 have b:(x1+x2)-(y1+y2)=(x1-y1)+(x2-y2):=(by ring);rw[b]
 have c:(x1-y1)+(x2-y2)≠0:=by
  rw[←b];exact sub_ne_zero.mpr heq
 exact le_trans (le_min h1 h2) (padicValRat.min_le_padicValRat_add (p:=p) c)
private lemma dv {p r : ℕ} {x y : Q} (h : RC p r x y) : RC p r (-x) (-y) := by
 rcases h with rfl | h
 · exact Or.inl rfl
 · right
   rw[show -x - -y = -(x-y) by ring,padicValRat.neg];exact h
private lemma bJ {p r : ℕ} (hp : p.Prime) {x1 y1 x2 y2 : Q}
    (h1 : RC p r x1 y1) (h2 : RC p r x2 y2) : RC p r (x1-x2) (y1-y2) := by
 simpa only[sE] using br hp h1 (dv h2)
private lemma bD {p r : ℕ} (hp : p.Prime) {ι : Type*} (s : Finset ι)
    (f g : ι → Q) (h : ∀ i ∈ s, RC p r (f i) (g i)) : RC p r (∑ i∈s,f i) (∑ i∈s,g i) := by
 classical
 induction s using Finset.induction_on with
 | empty=> exact bo p r 0
 | insert x s hxs ih =>
  rw[sI hxs,sI hxs]
  exact br hp (h x (Finset.mem_insert_self x s)) (ih fun i hi=> h i (Finset.mem_insert_of_mem hi))
private lemma dK (p : ℕ) (x : Q) : bq p x↔x=0∨0≤ padicValRat p x := by
 simp[bq,RC,RatCong]
private lemma el {p r : ℕ} {x : Q} (h : RC p r x 0) : bq p x :=
  bv (Nat.zero_le r) h
private lemma bj {p : ℕ} (hp : p.Prime) (z : ℤ) : bq p (z : Q) := by
 let _:Fact p.Prime:=⟨hp⟩;rw[dK];by_cases hz:z=0
 · exact Or.inl (by simp[hz])
 · right
   rw[padicValRat.of_int];exact Nat.cast_nonneg _
private lemma G {p : ℕ} (hp : p.Prime) (n : ℕ) : bq p (n : Q) := by
 simpa using bj hp (n:ℤ)
private lemma dx (p : ℕ) : bq p 0 := Or.inl rfl
private lemma bB {p : ℕ} (hp : p.Prime) (n : ℕ) [n.AtLeastTwo] :
    bq p (ofNat(n) : Q) := by exact_mod_cast G hp n
private lemma bC {p : ℕ} (hp : p.Prime) : bq p 1 := by
 simpa using bj hp 1
private lemma bu {p : ℕ} (hp : p.Prime) {x y : Q}
    (hx : bq p x) (hy : bq p y) : bq p (x + y) := by
 simpa[bq] using br hp hx hy
private lemma bl {p : ℕ} {x : Q} (hx : bq p x) : bq p (-x) := by
 simpa[bq] using dv hx
private lemma bn {p : ℕ} (hp : p.Prime) {x y : Q}
    (hx : bq p x) (hy : bq p y) : bq p (x - y) := by
 simpa[bq] using bJ hp hx hy
private lemma V {p : ℕ} (hp : p.Prime) {x y : Q}
    (hx : bq p x) (hy : bq p y) : bq p (x * y) := by
 let _:Fact p.Prime:=⟨hp⟩;rw[dK] at hx hy ⊢;by_cases h0:x*y=0
 · exact Or.inl h0
 rcases mul_ne_zero_iff.mp h0 with ⟨hx0,hy0⟩
 right
 rw[padicValRat.mul hx0 hy0];exact add_nonneg (hx.resolve_left hx0) (hy.resolve_left hy0)
private lemma bc {p : ℕ} (hp : p.Prime) {x : Q} (hx : bq p x) (n : ℕ) : bq p (x^n) := by
 induction n with
 | zero=> simpa using bC hp
 | succ n ih=> rw[pS];exact V hp ih hx
private lemma bU {p : ℕ} (hp : p.Prime) {ι : Type*} (s : Finset ι) (f : ι → Q)
    (hf : ∀ i ∈ s, bq p (f i)) : bq p (∑ i ∈ s, f i) := by
 simpa[bq] using bD hp s f (fun _=> 0) hf
private lemma d8 {p n : ℕ} (hp : p.Prime) (hnd : ¬(p ∣ n)) : padicValRat p (n:Q)=0 := by
 let _:Fact p.Prime:=⟨hp⟩;rw[padicValRat.of_nat,Nat.cast_eq_zero]
 exact padicValNat.eq_zero_of_not_dvd hnd
private lemma eb {p : ℕ} {z : ℤ} (hp : p.Prime)
    (hnd : ¬((p : ℤ) ∣ z)) : padicValRat p (z : Q) = 0 := by
 let _:Fact p.Prime:=⟨hp⟩;rw[padicValRat.of_int,Nat.cast_eq_zero,padicValInt]
 refine padicValNat.eq_zero_of_not_dvd fun h=> hnd ?_
 exact Int.natCast_dvd.mpr h
private lemma bb {p n : ℕ} (hp : p.Prime) (hnd : ¬(p ∣ n)) : bq p ((n:Q)⁻¹) := by
 let _:Fact p.Prime:=⟨hp⟩;rw[dK]
 right
 rw[padicValRat.inv,d8 hp hnd,neg_zero]
private lemma be {p : ℕ} (hp : p.Prime) {x : Q} {n : ℕ}
    (hx : bq p x) (hnd : ¬(p ∣ n)) : bq p (x / (n : Q)) := by
 rw[dI];exact V hp hx (bb hp hnd)
private lemma co {p : ℕ} (hp : p.Prime) {x : Q}
    (hx : bq p x) : ¬(p ∣ x.den) := by
 let _:Fact p.Prime:=⟨hp⟩;rw[dK] at hx;rcases hx with rfl | hv
 · simp[hp.ne_one]
 intro hd
 have f:x≠0:=by
  intro h0;rw[h0] at hd;exact hp.not_dvd_one hd
 have b:(x.num:Q)≠0:=Int.cast_ne_zero.mpr (Rat.num_ne_zero.mpr f);have c:(x.den:Q)≠0:=z5 x.den_nz
 have d:¬((p:ℤ)∣x.num):=by
  intro hpn;have e:p∣x.num.natAbs:=Int.natCast_dvd.mp hpn
  exact hp.not_dvd_one (by rw[←x.reduced];exact Nat.dvd_gcd e hd)
 have g:padicValRat p (x.num:Q)=0:=eb hp d
 have j:(1:ℤ)≤ padicValRat p (x.den:Q):=by
  rcases hd with ⟨k,hk⟩
  have i:k≠0:=fun h=> x.den_nz (by simp[h] at hk)
  rw[hk,cM,padicValRat.mul (z5 hp.ne_zero) (z5 i),padicValRat.self hp.one_lt]
  have l:0≤ padicValRat p (k:Q):=(by rw[padicValRat.of_nat];exact Nat.cast_nonneg _);linarith
 rw[←Rat.num_div_den x,padicValRat.div b c,g] at hv;linarith
private lemma bd {p r : ℕ} (hp : p.Prime) {c x y : Q}
    (hc : bq p c) (h : RC p r x y) : RC p r (c * x) (c * y) := by
 let _:Fact p.Prime:=⟨hp⟩;rcases h with rfl | h
 · exact Or.inl rfl
 by_cases hc0:c=0
 · exact Or.inl (by simp[hc0])
 by_cases hxy0:x=y
 · exact Or.inl (by rw[hxy0])
 have b:x-y≠0:=sub_ne_zero.mpr hxy0
 right
 rw[show c*x-c*y=c*(x-y) by ring,padicValRat.mul hc0 b]
 have d:0≤ padicValRat p c:=((dK p c).mp hc).resolve_left hc0;linarith
private lemma bE {p r : ℕ} (hp : p.Prime) {x y c : Q}
    (h : RC p r x y) (hc : bq p c) : RC p r (x * c) (y * c) := by
 simpa only[mK _ c] using bd hp hc h
private lemma dg {p r : ℕ} (hp : p.Prime) {x1 y1 x2 y2 : Q}
    (hx1 : bq p x1) (hy2 : bq p y2)
    (h1 : RC p r x1 y1) (h2 : RC p r x2 y2) :
    RC p r (x1 * x2) (y1 * y2) :=
  bg hp (bd hp hx1 h2) (bE hp h1 hy2)
private lemma bX {p r : ℕ} (hp : p.Prime) {x y : Q}
    (h : RC p r x y) (hy : bq p y) : bq p x := by
 rw[show x=(x-y)+y by ring];exact bu hp (el (et h)) hy
private lemma Y {p : ℕ} (hp : p.Prime) (r : ℕ) {x : Q}
    (hx : bq p x) : RC p r ((p : Q) ^ r * x) 0 := by
 let _:Fact p.Prime:=⟨hp⟩;rw[dC];by_cases hx0:x=0
 · exact Or.inl (by simp[hx0])
 right
 have b:(p:Q)^r≠0:=pN r (z5 hp.ne_zero)
 rw[padicValRat.mul b hx0,padicValRat.pow (p:Q),padicValRat.self hp.one_lt,m1]
 have c:0≤ padicValRat p x:=((dK p x).mp hx).resolve_left hx0;linarith
private lemma bt {p r : ℕ} (hp : p.Prime) {x y : Q}
    (h : RC p r x y) : RC p (r + 1) ((p : Q) * x) ((p : Q) * y) := by
 let _:Fact p.Prime:=⟨hp⟩;rcases h with rfl | h
 · exact Or.inl rfl
 by_cases hxy:x=y
 · exact Or.inl (by rw[hxy])
 right
 have b:(p:Q)≠0:=z5 hp.ne_zero
 rw[show (p:Q)*x-(p:Q)*y=(p:Q)*(x-y) by ring,
  padicValRat.mul b (sub_ne_zero.mpr hxy),padicValRat.self hp.one_lt]
 push_cast;linarith
private lemma c2 {p r : ℕ} (hp : p.Prime) {x y : Q}
    (h : RC p (r + 1) ((p : Q) * x) ((p : Q) * y)) : RC p r x y := by
 let _:Fact p.Prime:=⟨hp⟩;have b:(p:Q)≠0:=z5 hp.ne_zero;rcases h with heq | hv
 · exact Or.inl (mul_left_cancel₀ b heq)
 by_cases hxy:x=y
 · exact Or.inl hxy
 right
 rw[show (p:Q)*x-(p:Q)*y=(p:Q)*(x-y) by ring,
  padicValRat.mul b (sub_ne_zero.mpr hxy),padicValRat.self hp.one_lt] at hv
 push_cast at hv;linarith
private lemma cb {p r c : ℕ} (hp : p.Prime) (hc : ¬(p ∣ c))
    {x y : Q} (h : RC p r ((c : Q) * x) ((c : Q) * y)) : RC p r x y := by
 have b:(c:Q)≠0:=z5 fun h0=> hc (h0 ▸ dvd_zero p);have h1:=bd hp (bb hp hc) h
 simpa[←mul_assoc,inv_mul_cancel₀ b] using h1
private lemma dW {p r : ℕ} (hp : p.Prime) {a b : ℤ}
    (h : RC p r (a : Q) (b : Q)) : (p : ℤ) ^ r ∣ a - b := by
 let _:Fact p.Prime:=⟨hp⟩;rcases h with heq | hv
 · have : a=b:=Int.cast_injective heq;simp[this]
 by_cases hab:a=b
 · simp[hab]
 rw[show (a:Q)-(b:Q)=((a-b:ℤ):Q) by push_cast;rfl,padicValRat.of_int] at hv
 have c:r≤ padicValNat p (a-b).natAbs:=Nat.cast_le.mp hv
 have d:(a-b).natAbs≠0:=Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr hab)
 have hd:p^r∣(a-b).natAbs:=(padicValNat_dvd_iff_le d).mpr c
 exact Int.natCast_dvd.mpr (by simpa only[Nat.cast_pow] using hd)
private def bf (p : ℕ) (x : Q) : Zp p :=
  (x.num:Zp p)*((x.den:Zp p))⁻¹
private lemma bh {p n : ℕ} (hnd : ¬(p ∣ n)) : (n:Zp p)≠0 := by
 rwa[Ne,ZMod.natCast_eq_zero_iff]
private lemma b2 {p : ℕ} (hp : p.Prime) {x : Q} (hx : bq p x) : bf p x=0↔RC p 1 x 0 := by
 let _:Fact p.Prime:=⟨hp⟩;have hd:¬(p∣x.den):=co hp hx;have c:(x.den:Zp p)≠0:=bh hd
 have d:((x.den:Zp p))⁻¹≠0:=iN c;simp only[bf,mE,d,or_false,zD];constructor
 · intro hpn;rcases hpn with ⟨m,hm⟩
   rw[←Rat.num_div_den x,hm];push_cast
   rw[show (p:Q)*(m:Q)/(x.den:Q)=(p:Q)^1*((m:Q)/(x.den:Q)) by ring]
   exact Y hp 1 (be hp (bj hp m) hd)
 · intro hr
   have b:RC p 1 (x.num:Q) 0:=by
    have h1:=bd hp (G hp x.den) hr;have e:(x.den:Q)≠0:=z5 x.den_nz
    have f:(x.den:Q)*x=(x.num:Q):=by
     have g:=(Rat.num_div_den x).symm;exact (cG ((x.den:Q) * ·) g).trans (mul_div_cancel₀ _ e)
    simpa[f] using h1
   simpa using dW hp b
private lemma ew (p : ℕ) : bf p 0 = 0 := by
 simp[bf]
private lemma dV (p : ℕ) : bf p 1 = 1 := by
 simp[bf]
private lemma bT (p : ℕ) (z : ℤ) : bf p (z : Q) = (z : Zp p) := by
 simp[bf]
private lemma bm (p n : ℕ) : bf p (n : Q) = (n : Zp p) := by
 simp[bf]
private lemma b8 {p : ℕ} (hp : p.Prime) {x y : Q}
    (hx : bq p x) (hy : bq p y) : bf p (x+y)=bf p x+bf p y := by
 let _:Fact p.Prime:=⟨hp⟩;have b:(x.den:Zp p)≠0:=bh (co hp hx);have c:(y.den:Zp p)≠0:=bh (co hp hy)
 have d:((x+y).den:Zp p)≠0 :=bh (co hp (bu hp hx hy))
 have hq:((x+y).num:ℤ)*(x.den*y.den:ℤ) =(x.num*y.den+y.num*x.den)*((x+y).den:ℤ):=by
  have h1:((x+y).num:Q)/(x+y).den =(x.num:Q)/x.den+(y.num:Q)/y.den:=by simp[Rat.num_div_den]
  have e:(x.den:Q)≠0:=z5 x.den_nz;have f:(y.den:Q)≠0:=z5 y.den_nz
  have g:((x+y).den:Q)≠0:=z5 (x+y).den_nz
  have h2:((x+y).num:Q)*(x.den*y.den) =(x.num*y.den+y.num*x.den)*(x+y).den:=by
   field_simp at h1;linarith
  exact_mod_cast h2
 have hz:((x+y).num:Zp p)*((x.den:Zp p)*(y.den:Zp p)) =
  ((x.num:Zp p)*(y.den:Zp p)+(y.num:Zp p)*(x.den:Zp p)) *((x+y).den:Zp p):=by
  exact_mod_cast cG (fun t:ℤ=>(t:Zp p)) hq
 simp only[bf];field_simp;linear_combination hz
private lemma b6 {p : ℕ} (x : Q) : bf p (-x) = -bf p x := by
 simp[bf]
private lemma ck {p : ℕ} (hp : p.Prime) {x y : Q}
    (hx : bq p x) (hy : bq p y) : bf p (x-y)=bf p x-bf p y := by
 rw[sE,b8 hp hx (bl hy),b6,sE]
private lemma bz {p : ℕ} (hp : p.Prime) {x y : Q}
    (hx : bq p x) (hy : bq p y) : bf p (x*y)=bf p x*bf p y := by
 let _:Fact p.Prime:=⟨hp⟩;have b:(x.den:Zp p)≠0:=bh (co hp hx);have c:(y.den:Zp p)≠0:=bh (co hp hy)
 have d:((x*y).den:Zp p)≠0 :=bh (co hp (V hp hx hy))
 have hq:((x*y).num:ℤ)*(x.den*y.den:ℤ) =(x.num*y.num)*((x*y).den:ℤ):=by
  have h1:((x*y).num:Q)/(x*y).den =((x.num:Q)/x.den)*((y.num:Q)/y.den):=by simp[Rat.num_div_den]
  have e:(x.den:Q)≠0:=z5 x.den_nz;have f:(y.den:Q)≠0:=z5 y.den_nz
  have g:((x*y).den:Q)≠0:=z5 (x*y).den_nz
  have h2:((x*y).num:Q)*(x.den*y.den) =(x.num*y.num)*(x*y).den:=by
   field_simp at h1;linarith
  exact_mod_cast h2
 have hz:((x*y).num:Zp p)*((x.den:Zp p)*(y.den:Zp p)) =
  ((x.num:Zp p)*(y.num:Zp p))*((x*y).den:Zp p):=by
  exact_mod_cast cG (fun t:ℤ=>(t:Zp p)) hq
 simp only[bf];field_simp;linear_combination hz
private lemma bQ {p : ℕ} (hp : p.Prime) {x : Q} (hx : bq p x) (n : ℕ) : bf p (x^n)=(bf p x)^n := by
 induction n with
 | zero=> simp[bf]
 | succ n ih=> rw[pS,bz hp (bc hp hx n) hx,ih,pS]
private lemma dU {p : ℕ} (hp : p.Prime) {x : Q}
    (hx : bq p x) (hnz : bf p x ≠ 0) : bq p x⁻¹ := by
 let _:Fact p.Prime:=⟨hp⟩
 right;rw[sZ2,padicValRat.inv];rcases hx with h0 | hge
 · exfalso;apply hnz;rw[h0];simp[bf]
 · rw[sZ2] at hge
   have b:¬((1:ℤ)≤ padicValRat p x):=fun h1 =>
    hnz ((b2 hp (Or.inr (by rwa[sZ2]))).mpr (Or.inr (by simpa[sub_zero] using h1)))
   omega
private lemma b0 {p : ℕ} (hp : p.Prime) {x : Q}
    (hx : bq p x) (hxi : bq p x⁻¹) : bf p x⁻¹=(bf p x)⁻¹ := by
 let _:Fact p.Prime:=⟨hp⟩;by_cases hx0:x=0
 · simp[hx0,bf]
 have h1:=bz hp hx hxi;rw[mul_inv_cancel₀ hx0,show bf p 1=1 by simp[bf]] at h1
 have b:bf p x≠0:=fun h=> by simp[h] at h1
 exact mul_left_cancel₀ b (h1.symm.trans (mul_inv_cancel₀ b).symm)
private lemma fz {p : ℕ} (hp : p.Prime) {x y : Q}
    (hx : bq p x) (hy : bq p y) (hyi : bq p y⁻¹) : bf p (x/y)=bf p x*(bf p y)⁻¹ := by
 rw[dI,bz hp hx hyi,b0 hp hy hyi]
private lemma bP {p : ℕ} (hp : p.Prime) {x : Q} {n : ℕ}
    (hx : bq p x) (hn : ¬(p ∣ n)) : bf p (x/(n:Q))=bf p x*((n:Zp p))⁻¹ := by
 rw[fz hp hx (G hp n) (bb hp hn),bm]
private lemma b3 {p : ℕ} (hp : p.Prime) {ι : Type*} (s : Finset ι) (f : ι → Q)
    (hf : ∀ i ∈ s, bq p (f i)) : bf p (∑ i∈s,f i)=∑ i∈s,bf p (f i) := by
 classical
 induction s using Finset.induction_on with
 | empty=> simp[bf]
 | insert x s hxs ih =>
  rw[sI hxs,sI hxs,b8 hp (hf x (Finset.mem_insert_self x s))
   (bU hp s f fun i hi=> hf i (Finset.mem_insert_of_mem hi)),
   ih fun i hi=> hf i (Finset.mem_insert_of_mem hi)]
private lemma bG {p : ℕ} (hp : p.Prime) {x y : Q}
    (hx : bq p x) (hy : bq p y) : RC p 1 x y↔bf p x=bf p y := by
 rw[←sub_eq_zero,←ck hp hx hy,b2 hp (bn hp hx hy)];exact ⟨et,bi⟩
private lemma J {p k : ℕ} (hk0 : 1 ≤ k) (hkp : k < p) : ¬(p ∣ k) :=
  fun h=> Nat.not_lt.mpr (Nat.le_of_dvd (by omega) h) hkp
private lemma eu {p b : ℕ} (hp : p.Prime) (hb : ¬(p ∣ b)) :
 ∃ q:ℤ,(b:ℤ)^(p-1)-1=(p:ℤ)*q∧fQ p b=(q:Q) := by
 let _:Fact p.Prime:=⟨hp⟩;have c:(b:Zp p)≠0:=bh hb
 have hf:((b:ℤ)^(p-1)-1:Zp p)=0:=by simp[ZMod.pow_card_sub_one_eq_one c]
 rcases (zD _ p).mp (by exact_mod_cast hf) with ⟨q,hq⟩
 refine ⟨q,hq,?_⟩
 have d:(p:Q)≠0:=z5 hp.ne_zero;unfold fQ fermatQuot
 have e:(b:Q)^(p-1)-1=(p:Q)*(q:Q):=(by exact_mod_cast hq);rw[e,mul_div_cancel_left₀ _ d]
private lemma bK {p b : ℕ} (hp : p.Prime) (hb : ¬(p ∣ b)) : bq p (fQ p b) := by
 rcases eu hp hb with ⟨q,_,hq⟩
 rw[hq];exact bj hp q
private lemma bA {p : ℕ} (b : ℕ) (hp : p.Prime) : (b:Q)^(p-1)=1+(p:Q)*fQ p b := by
 have b:(p:Q)≠0:=z5 hp.ne_zero;unfold fQ fermatQuot;field_simp;ring
private lemma d0 {p : ℕ} (hp : p.Prime) (h : 3 < p) : 2 * ((p - 1) / 2) = p - 1 := by
 rcases hp.odd_of_ne_two (by omega) with ⟨k,hk⟩;omega
private lemma eR {p : ℕ} (h : 3 < p) : ¬(p ∣ 2) := J (by omega) (by omega)
private lemma ey {p : ℕ} (h : 3 < p) : ¬(p ∣ 3) := J (by omega) h
private lemma dy {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) : p % 3=1∨p % 3=2 := by
 have b:¬(3∣p):=fun h=> by
  rcases (hp.eq_one_or_self_of_dvd 3 h) with h1 | h2<;> omega
 omega
private lemma bS {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
 (p % 3=1∧jacobiSym (p:ℤ) 3=1)∨(p % 3=2∧jacobiSym (p:ℤ) 3 = -1) := by
 rcases dy hp hp3 with h1 | h2
 · left
   refine ⟨h1,?_⟩
   have hm:(p:ℤ) % (3:ℕ)=1:=(by omega);rw[jacobiSym.mod_left,hm];norm_num
 · right
   refine ⟨h2,?_⟩
   have hm:(p:ℤ) % (3:ℕ)=2:=by omega
   have b:jacobiSym 2 3 = -1:=by norm_num
   rw[jacobiSym.mod_left,hm,b]
private lemma cr {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) : (jacobiSym (p:ℤ) 3:Q)^2=1 := by
 rcases bS hp hp3 with ⟨_,h⟩ | ⟨_,h⟩<;> simp[h]
private lemma b5 {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) : (jacobiSym (p:ℤ) 3:Q)=(-1:Q)^(p/3) := by
 have b:p % 2=1:=hp.eq_two_or_odd.resolve_left (by omega);rcases bS hp hp3 with ⟨h1,hj⟩ | ⟨h2,hj⟩
 · have he:Even (p/3):=⟨(p/3)/2,by omega⟩;rw[hj,he.neg_one_pow];norm_num
 · have ho:Odd (p/3):=⟨(p/3)/2,by omega⟩;rw[hj,ho.neg_one_pow];norm_num
private lemma cH {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
 ((-3:Zp p))^((p-1)/2)=(jacobiSym (p:ℤ) 3:Zp p) := by
 let _:Fact p.Prime:=⟨hp⟩;have b:Odd p:=hp.odd_of_ne_two (by omega)
 have e:((-3:Zp p))^((p-1)/2)=(legendreSym p (-3):Zp p):=by
  have h:=(legendreSym.eq_pow p (-3)).symm;rw[show p/2=(p-1)/2 by rcases b with ⟨m,hm⟩;omega] at h
  simpa using h
 rw[e];congr 1
 rw[jacobiSym.legendreSym.to_jacobiSym,
  show (-3:ℤ)=(-1)*3 by ring,jacobiSym.mul_left,jacobiSym.at_neg_one b]
 have c:=jacobiSym.quadratic_reciprocity (⟨1,rfl⟩:Odd 3) b
 simp only[show (3-1)/2=1 by norm_num,oM,cF2] at c
 have d:jacobiSym (3:ℤ) p=(-1)^(p/2)*jacobiSym (p:ℤ) 3:=(by simpa using c);rw[d]
 rw[show p/2=(p-1)/2 by rcases b with ⟨m,hm⟩;omega]
 rcases Nat.even_or_odd ((p-1)/2) with ⟨k,hk⟩ | ⟨k,hk⟩
 · have hm:p % 4=1:=(by rcases b with ⟨m,hm⟩;omega);rw[ZMod.χ₄_nat_mod_four,hm,hk,eP ⟨k,rfl⟩];simp
 · have hm:p % 4=3:=(by rcases b with ⟨m,hm⟩;omega);rw[ZMod.χ₄_nat_mod_four,hm,hk,nP ⟨k,rfl⟩];simp
private lemma b9 {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
 RC p 2 ((-3:Q)^((p-1)/2)) ((jacobiSym (p:ℤ) 3:Q)*(1+(p:Q)/2*fQ p 3)) := by
 set N:=(p-1)/2;set j3:=(jacobiSym (p:ℤ) 3:Q);set x:Q:=(-3:Q)^N
 have hN:2*N=p-1:=by
  have:=hp.eq_two_or_odd.resolve_left (by omega);omega
 have c:bq p x:=bc hp (bj hp (-3)) N;have k:bq p j3:=bj hp _
 have n:RC p 1 x j3:=by
  rw[bG hp c k];have r:bq p (-3:Q):=by simpa using bj hp (-3)
  rw[bQ hp r N,show bf p (-3:Q)=(-3:Zp p) by
   simpa using bT p (-3),bT]
  exact cH hp hp3
 have s:x^2=1+(p:Q)*fQ p 3:=by
  have : x^2=(3:Q)^(p-1):=by
   simp only[x,←pM,mK N 2,hN];have he:Even (2*N):=⟨N,by ring⟩
   rw[←hN,show (-3:Q)=(-1)*3 by ring,mP,he.neg_one_pow,oM]
  rw[this];simpa using bA 3 hp
 set y:Q:=j3*(1+(p:Q)/2*fQ p 3);have m:bq p (fQ p 3):=bK hp (ey hp3);have d:¬(p∣2):=eR hp3
 have j:RC p 2 ((x-y)*(x+y)) 0:=by
  have t:j3^2=1:=cr hp hp3
  have u:(x-y)*(x+y) =(p:Q)^2*(-(fQ p 3^2/(4:Q))):=by
   calc (x-y)*(x+y)=x^2-y^2:=by ring
     _=(1+(p:Q)*fQ p 3) -
           j3^2*(1+(p:Q)/2*fQ p 3)^2:=by simp only[s,y];ring
     _=(p:Q)^2*(-(fQ p 3^2/(4:Q))):=by rw[t];ring
  rw[u]
  exact Y hp 2 (bl (be hp (bc hp m 2)
   (by intro h;exact d (hp.dvd_of_dvd_pow (show p∣2^2 by simpa using h)))))
 have g:bq p ((x+y)⁻¹):=by
  have e:bq p y:=V hp (bj hp _) (bu hp (bC hp) (V hp (be hp (G hp p) d) m))
  have f:bq p (x+y) :=bu hp (c) e
  have o:bf p (x+y)≠0:=by
   let _:Fact p.Prime:=⟨hp⟩;rw[b8 hp (c) e];have v:bf p x=bf p j3 :=(bG hp (c) (bj hp _)).mp n
   have hy1:RC p 1 y j3:=by
    apply bi
    rw[show y-j3=(p:Q)^1*(j3*fQ p 3/(2:Q)) by simp only[y];ring]
    exact Y hp 1 (be hp (V hp (bj hp _) m) d)
   have w:bf p y=bf p j3 :=(bG hp e (bj hp _)).mp hy1;rw[v,w,←tM];refine mN (bh d) ?_
   rcases bS hp hp3 with ⟨_,hj⟩ | ⟨_,hj⟩
   · simp[j3,hj,bf]
   · simp[j3,hj,bf]
  let _:Fact p.Prime:=⟨hp⟩;rw[dK]
  right
  have q:x+y≠0:=fun h0=> o (by simp[h0,bf])
  have z:padicValRat p (x+y)=0:=by
   have hge:0≤ padicValRat p (x+y):=((dK p _).mp f).resolve_left q
   have hlt:¬((1:ℤ)≤ padicValRat p (x+y)):=fun h1 =>
    o ((b2 hp f).mpr (Or.inr (by simpa using h1)))
   omega
  rw[padicValRat.inv,z,neg_zero]
 have l:x+y≠0:=by
  intro h0
  have hy1:RC p 1 y j3:=by
   apply bi
   rw[show y-j3=(p:Q)^1*(j3*fQ p 3/(2:Q)) by simp only[y];ring]
   exact Y hp 1 (be hp (V hp (bj hp _) m) d)
  have h2:RC p 1 (2*j3) 0:=by
   have h:=br hp n hy1;rw[h0] at h;simpa[two_mul] using bV h
  have h3:RC p 1 j3 0:=cb hp d (by simpa using h2)
  have i:=dW hp (a:=jacobiSym (p:ℤ) 3) (b:=0) (by simpa[j3] using h3)
  rcases bS hp hp3 with ⟨_,hj⟩ | ⟨_,hj⟩
  · rw[hj,sZ2] at i;exact hp.not_dvd_one (Int.ofNat_dvd.mp (by simpa using i))
  · rw[hj,sZ2] at i;exact hp.not_dvd_one (Int.ofNat_dvd.mp (by simpa using i.neg_right))
 apply bi
 have h:=bE hp j g;simpa[mul_assoc,mul_inv_cancel₀ l] using h
private def fD (k l : ℕ) : ℤ :=
  3*(6*(k:ℤ)+5)*(-1)^k*(choose k l:ℤ)^3*(-8)^l
private def ff (k l : ℕ) : ℤ :=
  -4*(12*(k:ℤ)^2-30*(k:ℤ)*(l:ℤ)+21*(l:ℤ)^2
        - 32*(k:ℤ)+46*(l:ℤ)+25) *
    (choose k (l+1):ℤ)^3*(-8)^l*(-1)^k
private def fj (k l : ℕ) : ℤ :=
  (12*(k:ℤ)^2-12*(k:ℤ)*(l:ℤ)+12*(l:ℤ)^2
    + 10*(k:ℤ)+4*(l:ℤ)+5) *
    (-1)^k*(choose k l:ℤ)^3*(-8)^l
private lemma bR (k l : ℕ) : ((l+1:ℤ))*(choose k (l+1):ℤ) = ((k:ℤ)-(l:ℤ))*(choose k l:ℤ) := by
 by_cases hlk:l≤ k
 · have b:=mC k l
   have h1:(l+1)*choose k (l+1)=(k-l)*choose k l:=by
    have:=Nat.choose_succ_right_eq k l;linarith
   have h2:((l+1:ℕ):ℤ)*(choose k (l+1):ℤ) =((k-l:ℕ):ℤ)*(choose k l:ℤ):=by exact_mod_cast h1
   simpa[Nat.cast_sub hlk] using h2
 · have h1:choose k l=0:=c0 (by omega);have h2:choose k (l+1)=0:=c0 (by omega);simp[h1,h2]
private lemma eN (k l : ℕ) : fD k l=(ff (k+1) l-ff k l)+(fj k (l+1)-fj k l) := by
 have d:((l+1:ℤ))*(choose k (l+1):ℤ) =((k:ℤ)-(l:ℤ))*(choose k l:ℤ):=bR k l
 have e:(choose (k+1) (l+1):ℤ) =(choose k l:ℤ)+(choose k (l+1):ℤ):=by exact_mod_cast cS k l
 have f:((l+1:ℤ)^3)≠0:=pN 3 (by positivity);apply mul_left_cancel₀ f
 have b:((l+1:ℤ)^3)*(choose k (l+1):ℤ)^3 =((k:ℤ)-(l:ℤ))^3*(choose k l:ℤ)^3:=by
  calc ((l+1:ℤ)^3)*(choose k (l+1):ℤ)^3
      = (((l+1:ℤ))*(choose k (l+1):ℤ))^3:=by ring
    _=((k:ℤ)-(l:ℤ))^3*(choose k l:ℤ)^3:=by rw[d];ring
 have c:((l+1:ℤ)^3)*(choose (k+1) (l+1):ℤ)^3 =((k:ℤ)+1)^3*(choose k l:ℤ)^3:=by
  calc ((l+1:ℤ)^3)*(choose (k+1) (l+1):ℤ)^3
      = ((l+1:ℤ)*((choose k l:ℤ)+(choose k (l+1):ℤ)))^3:=by
          rw[e];ring
    _=((l+1:ℤ)*(choose k l:ℤ) +
          ((l+1:ℤ)*(choose k (l+1):ℤ)))^3:=by ring
    _=((k:ℤ)+1)^3*(choose k l:ℤ)^3:=by rw[d];ring
 unfold fD ff fj;push_cast;rw[pS (-1:ℤ) k,pS (-8:ℤ) l]
 linear_combination (-4*(12*((k:ℤ)+1)^2-30*((k:ℤ)+1)*(l:ℤ)+21*(l:ℤ)^2
  - 32*((k:ℤ)+1)+46*(l:ℤ)+25)*(-8)^l*(-1)^k)*c
  + (-4*(12*(k:ℤ)^2-30*(k:ℤ)*(l:ℤ)+21*(l:ℤ)^2 - 32*(k:ℤ)+46*(l:ℤ)+25)*(-8)^l*(-1)^k)*b
  + (8*(12*(k:ℤ)^2-12*(k:ℤ)*((l:ℤ)+1)+12*((l:ℤ)+1)^2+ 10*(k:ℤ)+4*((l:ℤ)+1)+5)*(-1)^k*(-8)^l)*b
private lemma e9 (n : ℕ) :
 -∑ k∈range n,(12*(k:ℤ)^2+10*(k:ℤ)+5)*(-1)^k = (-1)^n*(6*(n:ℤ)^2-(n:ℤ)) := by
 induction n with
 | zero=> simp
 | succ n ih =>
  rw[sR,nA,ih,pS (-1:ℤ) n];push_cast;ring
private lemma dp (n : ℕ) :
 3*(-1)^n*∑ k∈range n,(6*(k:ℤ)+5)*(-1)^k*a k = 6*(n:ℤ)^2-(n:ℤ) - 4*∑ l∈range n,
 (12*(n:ℤ)^2-30*(n:ℤ)*(l:ℤ)+21*(l:ℤ)^2 - 32*(n:ℤ)+46*(l:ℤ)+25) *
 (choose n (l+1):ℤ)^3*(-8)^l := by
 have b:3*∑ k∈range n,(6*(k:ℤ)+5)*(-1)^k*a k =∑ k∈range n,∑ l∈range n,fD k l:=by
  rw[mS];refine sC rfl fun k hk => ?_
  have f:k+1≤ n:=z3 hk;unfold a fD;rw[mS];symm
  have g:∑ l∈range (k+1),3*(6*(k:ℤ)+5)*(-1)^k*(choose k l:ℤ)^3*(-8)^l =∑ l∈range n,
   3*(6*(k:ℤ)+5)*(-1)^k*(choose k l:ℤ)^3*(-8)^l:=by
   refine sS (Finset.range_mono f) fun l _ hlk => ?_
   simp[Nat.choose_eq_zero_of_lt (show k< l by simp at hlk;omega)]
  rw[←g,mS];exact sC rfl fun l _=> by ring
 have c:∑ k∈range n,∑ l∈range n,fD k l =(∑ l∈range n,ff n l)-(∑ k∈range n,fj k 0):=by
  simp_rw[eN,sA]
  have h1:∑ k∈range n,∑ l∈range n,(ff (k+1) l-ff k l) =∑ l∈range n,ff n l:=by
   rw[sV];refine sC rfl fun l _ => ?_
   rw[Finset.sum_range_sub (fun k=> ff k l) n];simp[ff]
  have h2:∑ k∈range n,∑ l∈range n,(fj k (l+1)-fj k l) = -∑ k∈range n,fj k 0:=by
   rw[←sN];refine sC rfl fun k hk => ?_
   rw[Finset.sum_range_sub (fun l=> fj k l) n];have h0:choose k n=0:=c0 (z3 hk);simp[fj,h0]
  rw[h1,h2];ring
 have h : -∑ k∈range n,fj k 0 =(-1)^n*(6*(n:ℤ)^2-(n:ℤ)):=by simpa[fj] using e9 n
 have d:3*(-1)^n*∑ k∈range n,(6*(k:ℤ)+5)*(-1)^k*a k =
  (-1)^n*(3*∑ k∈range n,(6*(k:ℤ)+5)*(-1)^k*a k):=by ring
 have e:(-1:ℤ)^n*(-1:ℤ)^n=1:=by
  rw[←pA,←tM];exact (eT n).neg_one_pow
 rw[d,b,c,sE,mL,h,show (-1:ℤ)^n*((-1:ℤ)^n*(6*(n:ℤ)^2-(n:ℤ))) =
  ((-1:ℤ)^n*(-1:ℤ)^n)*(6*(n:ℤ)^2-(n:ℤ)) by ring,e,oM]
 have i:(-1:ℤ)^n*∑ l∈range n,ff n l = -4*∑ l∈range n,(12*(n:ℤ)^2-30*(n:ℤ)*(l:ℤ)+21*(l:ℤ)^2
  - 32*(n:ℤ)+46*(l:ℤ)+25) *
  (choose n (l+1):ℤ)^3*(-8)^l:=by
  rw[mS,mS];refine sC rfl fun l _ => ?_
  unfold ff
  calc (-1:ℤ)^n*(-4*(12*(n:ℤ)^2-30*(n:ℤ)*(l:ℤ)+21*(l:ℤ)^2
          - 32*(n:ℤ)+46*(l:ℤ)+25) *
          (choose n (l+1):ℤ)^3*(-8)^l*(-1)^n)
      = ((-1:ℤ)^n*(-1:ℤ)^n)*(-4 *(12*(n:ℤ)^2-30*(n:ℤ)*(l:ℤ)+21*(l:ℤ)^2 - 32*(n:ℤ)+46*(l:ℤ)+25) *
          (choose n (l+1):ℤ)^3*(-8)^l):=by ring
    _=_:=by rw[e];ring
 rw[i];ring
private lemma e1 (n : ℕ) (hn : 1 ≤ n) :
 2*∑ l∈range n, (choose (n-1) l:ℤ)*(choose n (l+1):ℤ)^2 = ∑ j∈range (n+1),(choose n j:ℤ)^3 := by
 rcases Nat.exists_eq_succ_of_ne_zero (by omega:n≠0) with ⟨m,rfl⟩
 have h1:(m+1:ℤ)*(2*∑ l∈range (m+1),(choose m l:ℤ)*(choose (m+1) (l+1):ℤ)^2) =
  (m+1:ℤ)*∑ j∈range (m+2),(choose (m+1) j:ℤ)^3:=by
  have c:∑ l∈range (m+1),(m+1:ℤ)*((choose m l:ℤ)*(choose (m+1) (l+1):ℤ)^2) =
   ∑ j∈range (m+2),(j:ℤ)*(choose (m+1) j:ℤ)^3:=by
   conv_rhs => rw[sP,cZ,zM,a0]
   refine sC rfl fun l _ => ?_
   have hc:(m+1:ℤ)*(choose m l:ℤ) =(l+1:ℤ)*(choose (m+1) (l+1):ℤ):=by
    have h0:=mC m l;rw[mK _ (l+1)] at h0;exact_mod_cast h0
   calc (m+1:ℤ)*((choose m l:ℤ)*(choose (m+1) (l+1):ℤ)^2)
       = ((m+1:ℤ)*(choose m l:ℤ))*(choose (m+1) (l+1):ℤ)^2:=by
           ring
     _=((l+1:ℕ):ℤ)*(choose (m+1) (l+1):ℤ)^3:=by
           rw[hc];push_cast;ring
  have b:∑ j∈range (m+2),(j:ℤ)*(choose (m+1) j:ℤ)^3 =∑ j∈range (m+2),
   ((m+1:ℤ)-(j:ℤ))*(choose (m+1) j:ℤ)^3:=by
   conv_lhs => rw[←sum_range_reflect]
   refine sC rfl fun j hj => ?_
   have d:j≤ m+1:=(by simp at hj;omega);have e:m+2-1-j=m+1-j:=by omega
   rw[e,cY d,cB d];push_cast;ring
  have h2:2*∑ j∈range (m+2),(j:ℤ)*(choose (m+1) j:ℤ)^3 =
   (m+1:ℤ)*∑ j∈range (m+2),(choose (m+1) j:ℤ)^3:=by
   calc 2*∑ j∈range (m+2),(j:ℤ)*(choose (m+1) j:ℤ)^3
       = (∑ j∈range (m+2),(j:ℤ)*(choose (m+1) j:ℤ)^3) +(∑ j∈range (m+2),
           ((m+1:ℤ)-(j:ℤ))*(choose (m+1) j:ℤ)^3):=by rw[←b];ring
     _=∑ j∈range (m+2),
           (m+1:ℤ)*(choose (m+1) j:ℤ)^3:=by
             rw[←sA];refine sC rfl fun j _=> by ring
     _=_:=by rw[←mS]
  calc (m+1:ℤ)*(2*∑ l∈range (m+1),
          (choose m l:ℤ)*(choose (m+1) (l+1):ℤ)^2)
      = 2*∑ l∈range (m+1),(m+1:ℤ)*((choose m l:ℤ)*(choose (m+1) (l+1):ℤ)^2):=by
            rw[mS,mS,mS];exact sC rfl fun l _=> by ring
    _=(m+1:ℤ)*∑ j∈range (m+2),(choose (m+1) j:ℤ)^3:=by
            rw[c,h2]
 exact mul_left_cancel₀ (by positivity:(m+1:ℤ)≠0) h1
/-- Fourth conjecture of Sun for `A245329` (Mu and Sun 2018, Theorem 1.3): for every `n ≥ 1`,
`n` divides `∑_{k=0}^{n-1} (6k + 5) (-1)^k a(k)` and the quotient is an odd integer. -/
theorem weighted_sum_div_odd :
    ∀ n : ℕ, 1 ≤ n → ∃ m : ℤ, Odd m ∧
      ∑ k ∈ Finset.range n, (6 * (k : ℤ) + 5) * (-1) ^ k * a k = n * m := by
 intro n hn
 set M:ℤ:=6*(n:ℤ)-1-4*∑ l∈range n,((12*(n:ℤ)-30*((l:ℤ)+1)-2)*(choose n (l+1):ℤ)^3 +
  (21*((l:ℤ)+1)+4)*(choose (n-1) l:ℤ) *(choose n (l+1):ℤ)^2)*(-8)^l
 have i:3*(-1)^n*∑ k∈range n,(6*(k:ℤ)+5)*(-1)^k*a k =(n:ℤ)*M:=by
  rw[dp n];simp only[M]
  have d:∑ l∈range n,(12*(n:ℤ)^2-30*(n:ℤ)*(l:ℤ)+21*(l:ℤ)^2 - 32*(n:ℤ)+46*(l:ℤ)+25) *
   (choose n (l+1):ℤ)^3*(-8)^l =
   (n:ℤ)*∑ l∈range n,((12*(n:ℤ)-30*((l:ℤ)+1)-2)*(choose n (l+1):ℤ)^3 +
    (21*((l:ℤ)+1)+4)*(choose (n-1) l:ℤ) *(choose n (l+1):ℤ)^2)*(-8)^l:=by
   rw[mS];refine sC rfl fun l _ => ?_
   have o:((l:ℤ)+1)*(choose n (l+1):ℤ) =(n:ℤ)*(choose (n-1) l:ℤ):=by
    rcases Nat.exists_eq_succ_of_ne_zero (by omega:n≠0) with ⟨m,rfl⟩
    simpa using (show ((l+1:ℕ):ℤ)*(choose (m+1) (l+1):ℤ) =((m+1:ℕ):ℤ)*(choose m l:ℤ) by
     have h0:=(mC m l).symm
     rw[mK] at h0;exact_mod_cast h0)
   linear_combination ((21*((l:ℤ)+1)+4)*(choose n (l+1):ℤ)^2*(-8)^l)*o
  rw[d];ring
 have p:(3:ℤ)∣M:=by
  have v:(3:ℤ)∣2*M:=by
   have f:∀ l:ℕ,(3:ℤ)∣(-8:ℤ)^l-1:=fun l=> by
    induction l with
    | zero=> simp
    | succ l ih =>
     rcases ih with ⟨t,ht⟩
     refine ⟨-8*t-3,?_⟩
     rw[pS];linarith
   have g:(3:ℤ)∣M-(-1-∑ l∈range n,((choose n (l+1):ℤ)^3 +
    (choose (n-1) l:ℤ)*(choose n (l+1):ℤ)^2)):=by
    simp only[M]
    have hs:(3:ℤ)∣∑ l∈range n,((-4)*(((12*(n:ℤ)-30*((l:ℤ)+1)-2) *(choose n (l+1):ℤ)^3 +
     (21*((l:ℤ)+1)+4)*(choose (n-1) l:ℤ) *(choose n (l+1):ℤ)^2)*(-8)^l) +
     ((choose n (l+1):ℤ)^3 +(choose (n-1) l:ℤ)*(choose n (l+1):ℤ)^2)):=by
     refine Finset.dvd_sum fun l _ => ?_
     rcases f l with ⟨t,ht⟩
     have h8:(-8:ℤ)^l=3*t+1:=(by linarith);rw[h8]
     exact ⟨(-16*(n:ℤ)+40*((l:ℤ)+1)+3 +(-48*(n:ℤ)+120*((l:ℤ)+1)+8)*t) *(choose n (l+1):ℤ)^3 +
      (-28*((l:ℤ)+1)-5+(-84*((l:ℤ)+1)-16)*t) *(choose (n-1) l:ℤ)*(choose n (l+1):ℤ)^2,by ring⟩
    have b:=dvd_add (show (3:ℤ)∣6*(n:ℤ) from ⟨2*n,by ring⟩) hs;rw[sA,←mS] at b
    exact ⟨b.choose,by linarith [b.choose_spec]⟩
   rcases g with ⟨u,hu⟩
   have x:1+∑ l∈range n,(choose n (l+1):ℤ)^3 =∑ j∈range (n+1),(choose n j:ℤ)^3:=by
    rw[sP];simp[add_comm]
   have y:=e1 n hn;refine ⟨2*u-∑ j∈range (n+1),(choose n j:ℤ)^3,?_⟩
   have h:∑ l∈range n,((choose n (l+1):ℤ)^3 +(choose (n-1) l:ℤ)*(choose n (l+1):ℤ)^2) =
    (∑ l∈range n,(choose n (l+1):ℤ)^3) +
    (∑ l∈range n,(choose (n-1) l:ℤ)*(choose n (l+1):ℤ)^2) :=
    sA
   linarith
  exact Int.dvd_of_dvd_mul_right_of_gcd_one v (by norm_num)
 rcases p with ⟨q,hq⟩
 refine ⟨(-1)^n*q,?_,?_⟩
 · have e:Odd M:=by
    refine ⟨3*(n:ℤ)-1-2*∑ l∈range n,((12*(n:ℤ)-30*((l:ℤ)+1)-2)*(choose n (l+1):ℤ)^3 +
     (21*((l:ℤ)+1)+4)*(choose (n-1) l:ℤ) *(choose n (l+1):ℤ)^2)*(-8)^l,?_⟩
    simp only[M];ring
   have c:Odd q:=by
    by_contra hne
    rcases Int.not_odd_iff_even.mp hne with ⟨r,hr⟩
    rcases e with ⟨s,hs⟩
    omega
   rcases Nat.even_or_odd n with he | ho
   · simpa[he.neg_one_pow] using c
   · simpa[ho.neg_one_pow] using c.neg
 · have w:(-1:ℤ)^n*(-1:ℤ)^n=1:=by rw[←pA,←tM];exact (eT n).neg_one_pow
   apply mul_left_cancel₀ (by norm_num:(3:ℤ)≠0)
   have : 3*∑ k∈range n,(6*(k:ℤ)+5)*(-1)^k*a k =(-1)^n*(3*(-1)^n *
    ∑ k∈range n,(6*(k:ℤ)+5)*(-1)^k*a k):=by
    calc 3*∑ k∈range n,(6*(k:ℤ)+5)*(-1)^k*a k
        = ((-1:ℤ)^n*(-1:ℤ)^n) *(3*∑ k∈range n,(6*(k:ℤ)+5)*(-1)^k*a k):=by
              rw[w,oM]
      _=_:=by ring
   rw[this,i,hq];ring
/-- Sharp modulo-`p^3` refinement of the fifth conjecture of Sun for `A245329`:
for every prime `p > 3`, setting `q_2 = (2^(p - 1) - 1) / p`,
`∑_{k=0}^{p-1} (6k + 5) (-1)^k a(k) ≡ 3p + p^2 (2 + 8 q_2) (mod p^3)`. -/
theorem weighted_sum_mod_cube :
    ∀ p : ℕ, p.Prime → 3 < p → ∃ m : ℤ,
      ∑ k ∈ Finset.range p, (6 * (k : ℤ) + 5) * (-1) ^ k * a k -
        (3 * (p : ℤ) + (p : ℤ) ^ 2 * (2 + 8 * ((2 : ℤ) ^ (p - 1) - 1) / (p : ℤ))) =
        (p : ℤ) ^ 3 * m := by
 intro p hp hp3;have b:Odd p:=hp.odd_of_ne_two (by omega)
 rcases eu hp (J (by omega) (by omega):¬(p∣2)) with ⟨q,hq,_⟩
 have e:(2:ℤ)^(p-1)-1=(p:ℤ)*q:=by simpa using hq
 have f:((2:ℤ)^(p-1)-1)*8/(p:ℤ)=8*q:=by
  rw[e,show (p:ℤ)*q*8=(p:ℤ)*(8*q) by ring,
   Int.mul_ediv_cancel_left _ (by exact_mod_cast hp.ne_zero)]
 have c:8*((2:ℤ)^(p-1)-1)/(p:ℤ)=8*q:=(by simpa[mul_comm] using f);rw[c]
 set S:ℤ:=∑ k∈range p,(6*(k:ℤ)+5)*(-1)^k*a k;have g:=dp p;rw[b.neg_one_pow] at g
 have hsplit:∑ l∈range p,(12*(p:ℤ)^2-30*(p:ℤ)*(l:ℤ)+21*(l:ℤ)^2 - 32*(p:ℤ)+46*(l:ℤ)+25) *
  (choose p (l+1):ℤ)^3*(-8)^l =
  (∑ l∈range (p-1),(12*(p:ℤ)^2-30*(p:ℤ)*(l:ℤ)+21*(l:ℤ)^2 - 32*(p:ℤ)+46*(l:ℤ)+25) *
   (choose p (l+1):ℤ)^3*(-8)^l) +
  (3*(p:ℤ)^2+2*(p:ℤ))*(8:ℤ)^(p-1):=by
  have hsplit:=sR (fun l =>
   (12*(p:ℤ)^2-30*(p:ℤ)*(l:ℤ)+21*(l:ℤ)^2 - 32*(p:ℤ)+46*(l:ℤ)+25) *
    (choose p (l+1):ℤ)^3*(-8)^l) (p-1)
  have r:p-1+1=p:=(by omega);rw[r] at hsplit;rw[hsplit];congr 1
  have s:Even (p-1):=by rcases b with ⟨m,hm⟩;exact ⟨m,by omega⟩
  have h8:(-8:ℤ)^(p-1)=(8:ℤ)^(p-1):=by rw[show (-8:ℤ)=(-1)*8 by ring,mP,s.neg_one_pow,oM]
  rw[cE,h8,cB (show 1≤ p by omega)];push_cast;ring
 have i:(p:ℤ)^3∣∑ l∈range (p-1),(12*(p:ℤ)^2-30*(p:ℤ)*(l:ℤ)+21*(l:ℤ)^2 - 32*(p:ℤ)+46*(l:ℤ)+25) *
  (choose p (l+1):ℤ)^3*(-8)^l:=by
  refine Finset.dvd_sum fun l hl => ?_
  have t:l+1< p:=by simp at hl;omega
  have j:(p:ℤ)∣(choose p (l+1):ℤ) :=Int.natCast_dvd_natCast.mpr (hp.dvd_choose_self (by omega) t)
  have v:(p:ℤ)^3∣(choose p (l+1):ℤ)^3:=pow_dvd_pow_of_dvd j 3
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right v _) _
 have w:(8:ℤ)^(p-1)=(1+(p:ℤ)*q)^3:=by
  have h2:(2:ℤ)^(p-1)=1+(p:ℤ)*q:=by linarith [e]
  calc (8:ℤ)^(p-1)=((2:ℤ)^3)^(p-1):=by norm_num
    _=((2:ℤ)^(p-1))^3:=by rw[←pM,mK 3,pM]
    _=(1+(p:ℤ)*q)^3:=by rw[h2]
 have d:(p:ℤ)^3 ∣3*(S-(3*(p:ℤ)+(p:ℤ)^2*(2+8*q))):=by
  rcases i with ⟨u,hu⟩
  have n:3*S = -(6*(p:ℤ)^2-(p:ℤ) -4*((p:ℤ)^3*u +(3*(p:ℤ)^2+2*(p:ℤ))*(1+(p:ℤ)*q)^3)):=by
   rw[hsplit,hu,w] at g;linarith
  refine ⟨4*u+36*q+24*q^2+36*(p:ℤ)*q^2+8*(p:ℤ)*q^3 +12*(p:ℤ)^2*q^3,?_⟩
  rw[mB,n];ring
 have o:IsCoprime ((p:ℤ)^3) 3:=by
  refine IsCoprime.pow_left ?_
  have x:¬((p:ℤ)∣3):=fun h=> by
   have : p∣3 :=Int.natCast_dvd_natCast.mp h;have:=Nat.le_of_dvd (by omega) this;omega
  exact (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr x
 exact o.dvd_of_dvd_mul_left d
/-- Fifth conjecture of Sun for `A245329`: for every prime `p`,
`∑_{k=0}^{p-1} (6k + 5) (-1)^k a(k) ≡ 3p (mod p^2)`. -/
theorem weighted_sum_mod_sq :
    ∀ p : ℕ, p.Prime → ∃ m : ℤ,
      ∑ k ∈ Finset.range p, (6 * (k : ℤ) + 5) * (-1) ^ k * a k - 3 * p =
        (p : ℤ) ^ 2 * m := by
 intro p hp;by_cases hp3:3< p
 · rcases weighted_sum_mod_cube p hp hp3 with ⟨m,hm⟩
   refine ⟨2+8*((2:ℤ)^(p-1)-1)/(p:ℤ)+(p:ℤ)*m,?_⟩
   linarith
 · have b:p=2∨p=3:=by
    have:=hp.two_le;omega
   rcases b with rfl | rfl
   · refine ⟨19,?_⟩
     simp[sum_range_succ,a]
   · refine ⟨10,?_⟩
     simp[sum_range_succ,a]
private lemma eH (u v m : ℕ) :
 ∑ j∈range (u+1), choose u j*choose v j*choose (m+j) (u+v) = choose m u*choose m v := by
 have d:∀ s u v m:ℕ,u+v+m=s →∑ j∈range (u+1),choose u j*choose v j*choose (m+j) (u+v) =
  choose m u*choose m v:=by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
   intro u v m hs;rcases u with _ | u
   · simp
   rcases v with _ | v
   · simp[sum_range_succ']
   rcases m with _ | m
   · simp only[zA,Nat.choose_zero_succ,m0];refine sZ fun j hj => ?_
     have g:j<(u+1)+(v+1):=(by simp at hj;omega);simp[Nat.choose_eq_zero_of_lt g]
   have c:∀ j:ℕ,choose (m+1+j) ((u+1)+(v+1)) =
    choose (m+j) ((u+1)+(v+1))+choose (m+j) (u+(v+1)):=by
    intro j;rw[show m+1+j=(m+j)+1 by omega,show (u+1)+(v+1)=(u+(v+1))+1 by omega]
    rw[cS (m+j) (u+(v+1)),aK]
   simp_rw[c,mL,sA];rw[ih (u+1+(v+1)+m) (by omega) (u+1) (v+1) m rfl]
   have e:(∑ j∈range (u+2),(choose (u+1) j*choose (v+1) j:ℤ) *(choose (m+j) (u+(v+1)):ℤ)) =
    (choose m u:ℤ)*(choose m (v+1):ℤ) +
    (choose m (u+1):ℤ)*(choose m v:ℤ) +
    (choose m u:ℤ)*(choose m v:ℤ):=by
    have h1:(∑ j∈range (u+2),(choose u j*choose (v+1) j:ℤ) *(choose (m+j) (u+(v+1)):ℤ)) =
     (choose m u:ℤ)*(choose m (v+1):ℤ):=by
     rw[sR,cD,cZ,zM,zM,a0];exact_mod_cast ih (u+(v+1)+m) (by omega) u (v+1) m rfl
    have h2:(∑ j∈range (u+2),(choose (u+1) j*choose v j:ℤ) *(choose (m+j) ((u+1)+v):ℤ)) =
     (choose m (u+1):ℤ)*(choose m v:ℤ):=by
     exact_mod_cast ih (u+1+v+m) (by omega) (u+1) v m rfl
    have h3:(∑ i∈range (u+1),(choose u i*choose v i:ℤ) *(choose (m+i) (u+v):ℤ)) =
     (choose m u:ℤ)*(choose m v:ℤ):=by
     exact_mod_cast ih (u+v+m) (by omega) u v m rfl
    have h4:(∑ j∈range (u+2),(choose (u+1) j*choose (v+1) j:ℤ) *(choose (m+j) (u+(v+1)):ℤ)) =
     (∑ j∈range (u+2),(choose u j*choose (v+1) j:ℤ) *(choose (m+j) (u+(v+1)):ℤ)) +
     (∑ j∈range (u+2),(choose (u+1) j*choose v j:ℤ) *(choose (m+j) ((u+1)+v):ℤ)) +
     (∑ i∈range (u+1),(choose u i*choose v i:ℤ) *((choose (m+1+i) (u+(v+1)):ℤ) -
      (choose (m+i) (u+(v+1)):ℤ))):=by
     have f:(∑ i∈range (u+1),(choose u i*choose v i:ℤ) *((choose (m+1+i) (u+(v+1)):ℤ) -
      (choose (m+i) (u+(v+1)):ℤ))) =
      (∑ i∈range (u+1),(choose u i*choose v i:ℤ) *(choose (m+(i+1)) (u+(v+1)):ℤ)) -
      (∑ j∈range (u+2),(choose u j*choose v j:ℤ) *(choose (m+j) (u+(v+1)):ℤ)):=by
      simp_rw[mB,sB,show ∀ i,m+1+i=m+(i+1) by intro i;omega]
      congr 1;symm
      rw[sR,cD u];simp
     rw[f,show (u+1)+v=u+(v+1) by omega]
     have k:(∑ j∈range (u+2),((choose (u+1) j*choose (v+1) j:ℤ) -
      (choose u j*choose (v+1) j:ℤ) -
      (choose (u+1) j*choose v j:ℤ) +
      (choose u j*choose v j:ℤ)) *
      (choose (m+j) (u+(v+1)):ℤ)) =
      (∑ i∈range (u+1),(choose u i*choose v i:ℤ) *(choose (m+(i+1)) (u+(v+1)):ℤ)):=by
      rw[sP]
      have l:((choose (u+1) 0*choose (v+1) 0:ℤ) -(choose u 0*choose (v+1) 0:ℤ) -
       (choose (u+1) 0*choose v 0:ℤ) +
       (choose u 0*choose v 0:ℤ)) *
       (choose (m+0) (u+(v+1)):ℤ)=0:=by simp
      rw[l,a0];refine sC rfl fun i _ => ?_
      congr 1
      simp only[cS,cA];ring
     simp only[sub_mul,aM,sA,sB] at k;linarith
    have n:(∑ i∈range (u+1),(choose u i*choose v i:ℤ) *((choose (m+1+i) (u+(v+1)):ℤ) -
     (choose (m+i) (u+(v+1)):ℤ))) =
     (choose m u:ℤ)*(choose m v:ℤ):=by
     rw[←h3];refine sC rfl fun i _ => ?_
     congr 1
     have hp:choose (m+1+i) (u+(v+1)) =choose (m+i) (u+(v+1))+choose (m+i) (u+v):=by
      rw[show m+1+i=(m+i)+1 by omega,show u+(v+1)=(u+v)+1 by omega,cS (m+i) (u+v),aK]
     rw[hp,cA];ring
    rw[h4,h1,h2,n]
   have b:∑ j∈range (u+2),choose (u+1) j*choose (v+1) j*choose (m+j) (u+(v+1)) =
    choose m u*choose m (v+1) +
    choose m (u+1)*choose m v +
    choose m u*choose m v:=by
    exact_mod_cast e
   rw[b,cS m u,cS m v];ring
 exact d (u+v+m) u v m rfl
private lemma ed {n k j : ℕ} (hjk : j ≤ k) (hknk : j ≤ n - k)
    (hkn : k ≤ n) : choose (n+j) (3*j)*choose (2*j) j*choose (3*j) j * choose (n-2*j) (k-j) =
 choose n k*(choose k j*choose (n-k) j*choose (n+j) n) := by
 have f:2*j≤ n:=(by omega);have b:3*j≤ n+j:=by omega
 have c:k-j≤ n-2*j:=by omega
 have d:(3*j).factorial*j.factorial^3*(k-j).factorial *
  (n-k-j).factorial*n.factorial≠0:=by positivity
 have h1:=cF b;have h2:=cF (show j≤ 2*j by omega);have h3:=cF (show j≤ 3*j by omega);have h4:=cF c
 have h5:=cF hkn;have h6:=cF hjk;have h7:=cF hknk;have h8:=cF (show n≤ n+j by omega)
 rw[show n+j-3*j=n-2*j by omega] at h1;rw[show 2*j-j=j by omega] at h2
 rw[show 3*j-j=2*j by omega] at h3;rw[show n-2*j-(k-j)=n-k-j by omega] at h4
 rw[show n+j-n=j by omega] at h8;have g:j.factorial*(k-j).factorial≠0:=by positivity
 have e:j.factorial*(n-k-j).factorial≠0:=by positivity
 have h:n.factorial*j.factorial≠0:=by positivity
 have i:(j.factorial^3*(k-j).factorial*(n-k-j).factorial)≠0:=by positivity
 apply Nat.eq_of_mul_eq_mul_right (show 0< j.factorial^3*(k-j).factorial *
  (n-k-j).factorial*n.factorial by positivity)
 have hL:choose (n+j) (3*j)*choose (2*j) j*choose (3*j) j *choose (n-2*j) (k-j) *
  (j.factorial^3*(k-j).factorial*(n-k-j).factorial) =
  (n+j).factorial:=by
  calc choose (n+j) (3*j)*choose (2*j) j*choose (3*j) j *
        choose (n-2*j) (k-j) *
        (j.factorial^3*(k-j).factorial*(n-k-j).factorial)
      = choose (n+j) (3*j) *(choose (3*j) j*j.factorial *
          (choose (2*j) j*j.factorial*j.factorial)) *
        (choose (n-2*j) (k-j)*(k-j).factorial*(n-k-j).factorial):=by ring
    _=choose (n+j) (3*j)*(3*j).factorial*(n-2*j).factorial:=by
          rw[h2,h3,h4]
    _=(n+j).factorial:=h1
 have hR:choose n k*(choose k j*choose (n-k) j *choose (n+j) n) *
  (j.factorial^3*(k-j).factorial*(n-k-j).factorial*n.factorial) =
  (n+j).factorial*n.factorial:=by
  calc choose n k*(choose k j*choose (n-k) j *
        choose (n+j) n) *
        (j.factorial^3*(k-j).factorial*(n-k-j).factorial*n.factorial)
      = (choose (n+j) n*n.factorial*j.factorial) *
        (choose n k*(choose k j*j.factorial*(k-j).factorial) *
          (choose (n-k) j*j.factorial*(n-k-j).factorial)):=by ring
    _=(n+j).factorial*n.factorial:=by rw[h8,h6,h7,h5]
 rw[←mA,hL,hR]
private lemma fe (n : ℕ) (x : ℤ) : ∑ k∈range (n+1),(choose n k:ℤ)^3*x^k = ∑ j∈range (n/2+1),
 (choose (n+j) (3*j)*choose (2*j) j*choose (3*j) j:ℤ) * x^j*(1+x)^(n-2*j) := by
 have e:∑ j∈range (n/2+1),(choose (n+j) (3*j)*choose (2*j) j*choose (3*j) j:ℤ) *x^j*(1+x)^(n-2*j) =
  ∑ k∈range (n+1),(∑ j∈range (k+1),(choose (n+j) (3*j)*choose (2*j) j*choose (3*j) j *
   choose (n-2*j) (k-j):ℤ))*x^k:=by
  trans ∑ j∈range (n/2+1),∑ k∈range (n+1),(if j≤ k then
   (choose (n+j) (3*j)*choose (2*j) j*choose (3*j) j *choose (n-2*j) (k-j):ℤ)*x^k else 0)
  · refine sC rfl fun j hj => ?_
    have i:2*j≤ n:=(by simp at hj;omega);rw[aK 1 x,add_pow];simp_rw[oW,m1,mS]
    trans ∑ r∈range (n-2*j+1),(choose (n+j) (3*j)*choose (2*j) j*choose (3*j) j *
     choose (n-2*j) r:ℤ)*x^(j+r)
    · refine sC rfl fun r _=> by rw[pA];ring
    · have d:∑ r∈range (n-2*j+1),(choose (n+j) (3*j)*choose (2*j) j*choose (3*j) j *
       choose (n-2*j) r:ℤ)*x^(j+r) =
       ∑ k∈Ico j (n-j+1),(if j≤ k then
        (choose (n+j) (3*j)*choose (2*j) j*choose (3*j) j *
         choose (n-2*j) (k-j):ℤ)*x^k else 0):=by
       refine sJ (fun r _=> j+r) ?_ ?_ ?_ ?_
       · intro r hr;simp at hr ⊢;omega
       · intro _ _ _ _ h;omega
       · intro k hk;refine ⟨k-j,?_,?_⟩<;>(simp at hk ⊢;omega)
       · intro r _;rw[if_pos (by omega),Nat.add_sub_cancel_left]
      rw[d];refine sS ?_ ?_
      · intro k hk;simp at hk ⊢;omega
      · intro k hk hni;simp only[mR,mO] at hk hni
        split_ifs with c
        · have hgt:n-2*j< k-j:=(by omega);simp[Nat.choose_eq_zero_of_lt hgt]
        · rfl
  · rw[sV];refine sC rfl fun k hk => ?_
    have hkn:k≤ n:=(by simp at hk;omega);rw[sM];by_cases hle:k≤ n/2
    · rw[←sS (Finset.range_mono (by omega:k+1≤ n/2+1))]
      · refine sC rfl fun j hj => ?_
        rw[if_pos (by simp at hj;omega)]
      · intro j _ c;rw[if_neg (by simp at c;omega)]
    · symm
      rw[←sS (Finset.range_mono (by omega:n/2+1≤ k+1))]
      · refine sC rfl fun j hj => ?_
        rw[if_pos (by simp at hj;omega)]
      · intro j hj hjn;have hgt:n+j< 3*j:=by simp at hj hjn;omega
        simp[Nat.choose_eq_zero_of_lt hgt]
 · rw[e];refine sC rfl fun k hk => ?_
   congr 1
   have hkn:k≤ n:=by simp at hk;omega
   have f:∑ j∈range (k+1),choose (n+j) (3*j)*choose (2*j) j*choose (3*j) j *
    choose (n-2*j) (k-j)=(choose n k)^3:=by
    have b:∑ j∈range (k+1),choose (n+j) (3*j)*choose (2*j) j*choose (3*j) j *
     choose (n-2*j) (k-j) =
     choose n k*∑ j∈range (k+1),choose k j*choose (n-k) j*choose (n+j) (k+(n-k)):=by
     rw[mS];refine sC rfl fun j hj => ?_
     have c:j≤ k:=(by simp at hj;omega);rw[Nat.add_sub_cancel' hkn];by_cases hjnk:j≤ n-k
     · exact ed c hjnk hkn
     · have g:choose (n-k) j=0:=c0 (by omega);by_cases hjk':j=k
       · subst hjk';simp[g,Nat.choose_eq_zero_of_lt (show n+j< 3*j by omega)]
       · simp[g,Nat.choose_eq_zero_of_lt (show n-2*j< k-j by omega)]
    rw[b,eH k (n-k) n,cY hkn];ring
   have hz:=cG (Nat.cast (R := ℤ)) f;push_cast at hz;linarith
private lemma fi (n : ℕ) :
 (-1:ℤ)^n*a n = ∑ j∈range (n/2+1), (choose (n+j) (3*j)*choose (2*j) j*choose (3*j) j:ℤ) *
 (-8)^j*(7:ℤ)^(n-2*j) := by
 unfold a;rw[fe n (-8),show (1:ℤ)+(-8) = -7 by norm_num,mS];refine sC rfl fun j hj => ?_
 have c:2*j≤ n:=by simp at hj;omega
 have b:(-1:ℤ)^n*(-7:ℤ)^(n-2*j)=(7:ℤ)^(n-2*j):=by
  rw[show (-7:ℤ)=(-1)*7 by ring,mP,←mA,←pA];have he:Even (n+(n-2*j)):=⟨n-j,by omega⟩
  rw[he.neg_one_pow,oM]
 calc (-1:ℤ)^n*((choose (n+j) (3*j)*choose (2*j) j *
         choose (3*j) j:ℤ)*(-8)^j*(-7)^(n-2*j))
     = (choose (n+j) (3*j)*choose (2*j) j *choose (3*j) j:ℤ)*(-8)^j*((-1:ℤ)^n*(-7)^(n-2*j)):=by
         ring
   _=_:=by rw[b]
private lemma c7 (k D : ℕ) (hD : 3 * (k / 2) + (k - 2 * (k / 2)) ≤ D) :
 (-1:ℤ)^k*a k = ∑ d∈range (D+1),(-2:ℤ)^d * ∑ j∈range (d/3+1),
 (choose (2*j) j*choose (3*j) j*choose d (3*j):ℤ) * (-3:ℤ)^(d-3*j)*(choose (k+j) d:ℤ) := by
 rw[fi k]
 trans ∑ j∈range (k/2+1),∑ d∈range (D+1),(if 3*j≤ d then (-2:ℤ)^d *
  ((choose (2*j) j*choose (3*j) j*choose d (3*j):ℤ) *
   (-3:ℤ)^(d-3*j)*(choose (k+j) d:ℤ)) else 0)
 · refine sC rfl fun j hj => ?_
   have i:2*j≤ k:=by simp at hj;omega
   have h7:(7:ℤ)^(k-2*j) =∑ u∈range (k-2*j+1),(choose (k-2*j) u:ℤ)*(6:ℤ)^u:=by
    rw[show (7:ℤ)=6+1 by norm_num,add_pow];refine sC rfl fun u _=> by ring
   rw[h7,mS,←sF]
   have b:((range (D+1)).filter fun d=> 3*j≤ d).sum (fun d =>
    (-2:ℤ)^d*((choose (2*j) j*choose (3*j) j *choose d (3*j):ℤ)*(-3:ℤ)^(d-3*j) *
     (choose (k+j) d:ℤ))) =
    (Icc (3*j) (k+j)).sum (fun d =>
    (-2:ℤ)^d*((choose (2*j) j*choose (3*j) j *choose d (3*j):ℤ)*(-3:ℤ)^(d-3*j) *
     (choose (k+j) d:ℤ))):=by
    symm;refine sS (fun d hd=> by
     simp only[mI,mF,mR] at hd ⊢;omega)
     fun d hd hnd => ?_
    simp only[mI,mF,mR] at hd hnd;simp[Nat.choose_eq_zero_of_lt (show k+j< d by omega)]
   conv_rhs => rw[b]
   refine sum_bij' (fun u _=> 3*j+u) (fun d _=> d-3*j) ?_ ?_ ?_ ?_ ?_
   · intro u hu;simp only[mR,mI] at hu ⊢;omega
   · intro d hd;simp only[mR,mI] at hd ⊢;omega
   · intro u _;omega
   · intro d hd;simp only[mI] at hd;omega
   · intro u hu;have l:u≤ k-2*j:=by simp at hu;omega
     rw[Nat.add_sub_cancel_left]
     have f:choose (k+j) (3*j)*choose (k-2*j) u =choose (3*j+u) (3*j)*choose (k+j) (3*j+u):=by
      have h:=Nat.choose_mul (n:=k+j) (show 3*j≤ 3*j+u by omega)
      rw[show k+j-3*j=k-2*j by omega,show 3*j+u-3*j=u by omega] at h;linarith
     have c:(choose (k+j) (3*j):ℤ)*(choose (k-2*j) u:ℤ) =
      (choose (3*j+u) (3*j):ℤ)*(choose (k+j) (3*j+u):ℤ):=by
      exact_mod_cast f
     have e:(-8:ℤ)^j*(6:ℤ)^u=(-2:ℤ)^(3*j+u)*(-3:ℤ)^u:=by
      rw[pA,pM,show (-2:ℤ)^3 = -8 by norm_num,mA,←mP];norm_num
     calc (choose (k+j) (3*j)*choose (2*j) j *
             choose (3*j) j:ℤ)*(-8)^j *
             ((choose (k-2*j) u:ℤ)*(6:ℤ)^u)
         = (choose (2*j) j*choose (3*j) j:ℤ) *((choose (k+j) (3*j):ℤ)*(choose (k-2*j) u:ℤ)) *
             ((-8:ℤ)^j*(6:ℤ)^u):=by ring
       _=_:=by rw[c,e];ring
 · rw[sV];refine sC rfl fun d hd => ?_
   rw[mS];by_cases hle:d/3≤ k/2
   · rw[←sS (Finset.range_mono (by omega:d/3+1≤ k/2+1))]
     · refine sC rfl fun j hj=> if_pos (by simp at hj;omega)
     · intro j _ hjd;exact if_neg (by simp at hjd;omega)
   · symm
     rw[←sS (Finset.range_mono (by omega:k/2+1≤ d/3+1))]
     · refine sC rfl fun j hj=>(if_pos (by simp at hj;omega)).symm
     · intro j hj hjk;have g:k+j< d:=by simp at hj hjk;omega
       simp[Nat.choose_eq_zero_of_lt g]
private def H (k : ℕ) : Q :=
  ∑ j∈range k,1/((j:Q)+1)
private lemma dX : H 0 = 0 := by simp [H]
private lemma ci (k : ℕ) : H (k + 1) = H k + 1 / ((k : Q) + 1) :=
  sR _ k
private lemma cj (k : ℕ) : H k = ∑ j ∈ Icc 1 k, 1 / (j : Q) := by
 induction k with
 | zero=> simp[H]
 | succ k ih =>
  rw[ci,ih,sT (by omega)];push_cast
  rfl
private lemma fF : H2 0 = 0 := by simp [H2]
private lemma dR (k : ℕ) : H2 (k + 1) = H2 k + 1 / ((k : Q) + 1) ^ 2 := by
 unfold H2;rw[sT (by omega)];push_cast
 rfl
private lemma bH {p k : ℕ} (hp : p.Prime) (hk : k < p) : bq p (H k) := by
 unfold H;refine bU hp _ _ fun j hj => ?_
 have b:j+1< p:=(by simp at hj;omega);simpa[one_div] using bb hp (J (by omega) b)
private lemma ca {p k : ℕ} (hp : p.Prime) (hk : k < p) : bq p (H2 k) := by
 unfold H2;refine bU hp _ _ fun j hj => ?_
 rcases z1 hj with ⟨h1,hjk⟩
 have b:¬(p∣j):=J h1 (lt_of_le_of_lt hjk hk);simpa[one_div,inv_pow] using bc hp (bb hp b) 2
private lemma fq (n m : ℕ) : ∑ k∈range n,choose k m=choose n (m+1) := by
 induction n with
 | zero=> simp
 | succ n ih=> rw[sR,ih,aK,cS]
private lemma dh (k j d : ℕ) (hjd : j ≤ d) :
 choose (k+j) d = ∑ s∈range (j+1),choose j s*choose k (d-s) := by
 rw[aK k j,Nat.add_choose_eq,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
  (fun s t=> choose j s*choose k t) d]
 symm
 refine sS (Finset.range_mono (by omega:j+1≤ d+1)) fun s _ hsj => ?_
 rw[c0 (show j< s by simp at hsj;omega),zM]
private lemma fm (j : ℕ) : ∀ d : ℕ, j < d →
    ∑ s ∈ range (j + 1), (-1 : Q) ^ s * (choose j s : Q) / ((d : Q) - (s : Q)) =
      (-1 : Q) ^ j / (((d : Q) - (j : Q)) * (choose d j : Q)) := by
 induction j with
 | zero=> intro d _;simp
 | succ j ih =>
  intro d hjd
  have b:∑ s∈range (j+2),(-1:Q)^s*(choose (j+1) s:Q)/((d:Q)-(s:Q)) =(∑ s∈range (j+1),
   (-1:Q)^s*(choose j s:Q)/((d:Q)-(s:Q))) -
   (∑ s∈range (j+1),(-1:Q)^s*(choose j s:Q)/(((d-1:ℕ):Q)-(s:Q))):=by
   have h1:∑ s∈range (j+2),(-1:Q)^s*(choose (j+1) s:Q)/((d:Q)-(s:Q)) =1/(d:Q)+∑ s∈range (j+1),
    (-1:Q)^(s+1)*((choose j s:Q)+(choose j (s+1):Q)) /((d:Q)-((s:Q)+1)):=by
    rw[sP];simp[Nat.choose_succ_succ,add_comm]
   have h2:∑ s∈range (j+1),(-1:Q)^s*(choose j s:Q)/((d:Q)-(s:Q)) =1/(d:Q)+∑ s∈range (j+1),
    (-1:Q)^(s+1)*(choose j (s+1):Q)/((d:Q)-((s:Q)+1)):=by
    have:=sP (fun s=>(-1:Q)^s*(choose j s:Q)/((d:Q)-(s:Q))) (j+1);rw[sR,cD] at this
    simpa[add_comm] using this
   rw[h1,h2,cB (by omega:1≤ d)];push_cast
   have : ∀ s:ℕ,(-1:Q)^(s+1)*((choose j s:Q)+(choose j (s+1):Q)) /((d:Q)-((s:Q)+1)) =
    (-1:Q)^(s+1)*(choose j (s+1):Q)/((d:Q)-((s:Q)+1)) -
    (-1:Q)^s*(choose j s:Q)/((d:Q)-1-(s:Q)):=fun s=> by
    rw[pS,show (d:Q)-((s:Q)+1)=(d:Q)-1-(s:Q) by ring];ring
   simp_rw[this,sB];ring
  rw[b,ih d (by omega),ih (d-1) (by omega),cB (by omega:1≤ d)]
  have n:(choose d (j+1):Q)*((j:Q)+1) =(choose d j:Q)*((d:Q)-(j:Q)):=by
   have:=bR d j;exact_mod_cast (by linarith:(choose d (j+1):ℤ)*(j+1) =(choose d j:ℤ)*(d-j))
  have o:(choose d (j+1):Q)*((j:Q)+1) =(d:Q)*(choose (d-1) j:Q):=by
   rcases Nat.exists_eq_succ_of_ne_zero (by omega:d≠0) with ⟨m,rfl⟩
   have:=mC m j;exact_mod_cast (by linarith:choose (m+1) (j+1)*(j+1) =(m+1)*choose m j)
  have p:(d:Q)-(j:Q)≠0:=by
   have : (j:Q)<(d:Q):=Nat.cast_lt.mpr (by omega);linarith
  have k:(d:Q)-1-(j:Q)≠0:=by
   have : (j:Q)+1<(d:Q):=(by exact_mod_cast hjd);linarith
  have l:(choose d j:Q)≠0 :=z5 (cP (by omega)).ne'
  have f:(choose (d-1) j:Q)≠0 :=z5 (cP (by omega)).ne'
  have g:(choose d (j+1):Q)≠0 :=z5 (cP (by omega)).ne';have q:(d:Q)≠0:=z5 (by omega);rw[pS (-1:Q) j]
  push_cast;field_simp
  have h:((d:Q)-(j:Q))*(choose d j:Q) =(choose d (j+1):Q)*((j:Q)+1):=by linarith
  have i:(choose (d-1) j:Q)*(d:Q) =(choose d (j+1):Q)*((j:Q)+1):=by linarith
  have c:(choose d j:Q) =(choose d (j+1):Q)*((j:Q)+1)/((d:Q)-(j:Q)):=by field_simp;linarith [h]
  have e:(choose (d-1) j:Q) =(choose d (j+1):Q)*((j:Q)+1)/(d:Q):=by field_simp;linarith [i]
  rw[c,e,show (d:Q)-((j:Q)+1)=(d:Q)-1-(j:Q) by ring];field_simp;ring
private lemma eg (j : ℕ) : ∀ d : ℕ, j ≤ d →
    ∑ s ∈ range (j + 1),
      (-1 : Q) ^ s * (choose j s : Q) * H (d - s) / ((d : Q) + 1 - (s : Q)) =
      (-1 : Q) ^ j * (H (d - j) - H j) / (((d : Q) + 1) * (choose d j : Q)) := by
 induction j with
 | zero=> intro d _;simp[dX]
 | succ j ih =>
  intro d hjd;rcases d with _ | d
  · omega
  have b:∑ s∈range (j+2),(-1:Q)^s*(choose (j+1) s:Q)*H (d+1-s) /(((d+1:ℕ):Q)+1-(s:Q)) =
   (∑ s∈range (j+1),(-1:Q)^s*(choose j s:Q)*H (d+1-s) /(((d+1:ℕ):Q)+1-(s:Q))) -
   (∑ s∈range (j+1),(-1:Q)^s*(choose j s:Q)*H (d-s) /((d:Q)+1-(s:Q))):=by
   have h1:=sP (fun s=>(-1:Q)^s*(choose (j+1) s:Q)*H (d+1-s) /(((d+1:ℕ):Q)+1-(s:Q))) (j+1)
   have h2:=sP (fun s=>(-1:Q)^s*(choose j s:Q)*H (d+1-s) /(((d+1:ℕ):Q)+1-(s:Q))) (j+1)
   rw[sR,cD] at h2;simp only[cZ,m0,zM,zero_div,a0] at h2;rw[h1,h2]
   have c:∀ s:ℕ,(-1:Q)^(s+1)*(choose (j+1) (s+1):Q)*H (d+1-(s+1)) /(((d+1:ℕ):Q)+1-((s+1:ℕ):Q)) =
    (-1:Q)^(s+1)*(choose j (s+1):Q)*H (d+1-(s+1)) /(((d+1:ℕ):Q)+1-((s+1:ℕ):Q)) -
    (-1:Q)^s*(choose j s:Q)*H (d-s) /((d:Q)+1-(s:Q)):=fun s=> by
    rw[cS,cA,Nat.add_sub_add_right,pS];push_cast;rw[show (d:Q)+1+1-((s:Q)+1)=(d:Q)+1-(s:Q) by ring]
    ring
   simp_rw[c,sB];simp only[pZ,cR,cO,m1,Nat.sub_zero,sZ2];ring
  rw[b,ih (d+1) (by omega),ih d (by omega)]
  have g:H (d+1-j)=H (d-j)+1/((d:Q)-(j:Q)+1):=by
   rw[show d+1-j=(d-j)+1 by omega,ci,cB (by omega:j≤ d)]
  have i:H (j+1)=H j+1/((j:Q)+1):=ci j
  have h:(choose (d+1) (j+1):Q)*((j:Q)+1) =((d:Q)+1)*(choose d j:Q):=by
   have:=mC d j;exact_mod_cast (by linarith:choose (d+1) (j+1)*(j+1) =(d+1)*choose d j)
  have m:(choose (d+1) j:Q)*((d:Q)+1-(j:Q)) =(choose (d+1) (j+1):Q)*((j:Q)+1):=by
   have:=bR (d+1) j;push_cast at this
   exact_mod_cast (by linarith:(choose (d+1) j:ℤ)*(d+1-j) =(choose (d+1) (j+1):ℤ)*(j+1))
  rw[show d+1-(j+1)=d-j by omega,g,i,pS (-1:Q) j];have n:(d:Q)+1≠0:=by positivity
  have o:((d+1:ℕ):Q)+1≠0:=(by positivity);have p:(j:Q)+1≠0:=by positivity
  have hdj1:(d:Q)-(j:Q)+1≠0:=by
   have : (j:Q)≤(d:Q):=Nat.cast_le.mpr (by omega);linarith
  have q:(choose (d+1) j:Q)≠0 :=z5 (cP (by omega)).ne'
  have r:(choose d j:Q)≠0 :=z5 (cP (by omega)).ne'
  have t:(choose (d+1) (j+1):Q)≠0 :=z5 (cP (by omega)).ne'
  have e:((d:Q)+1)*(choose d j:Q) =(choose (d+1) (j+1):Q)*((j:Q)+1):=h.symm
  have f:(choose (d+1) j:Q)*((d:Q)-(j:Q)+1) =(choose (d+1) (j+1):Q)*((j:Q)+1):=by linarith
  have k:(-1:Q)^j*(H (d-j)+1/((d:Q)-(j:Q)+1)-H j) /(((d+1:ℕ):Q)+1)/(choose (d+1) j:Q) =
   (-1:Q)^j*((H (d-j)-H j)*((d:Q)-(j:Q)+1)+1) /
    ((((d+1:ℕ):Q)+1)*(choose (d+1) (j+1):Q)*((j:Q)+1)):=by
   have hdj1:(d:Q)-(j:Q)+1≠0:=by have : (j:Q)≤(d:Q):=Nat.cast_le.mpr (by omega);linarith
   have h1:(choose (d+1) j:Q) =(choose (d+1) (j+1):Q)*((j:Q)+1)/((d:Q)-(j:Q)+1):=by
    field_simp;linarith [f]
   rw[h1];field_simp;ring
  have l:(-1:Q)^j*(H (d-j)-H j)/(((d:Q)+1)*(choose d j:Q)) =(-1:Q)^j*(H (d-j)-H j) /
   ((choose (d+1) (j+1):Q)*((j:Q)+1)):=by
   rw[e]
  rw[div_mul_eq_div_div,k,l];push_cast;field_simp;ring
private lemma fB (j : ℕ) : ∑ s∈Icc 1 j,(-1:Q)^(s-1)*(choose j s:Q)*H s/(s:Q)=H2 j := by
 induction j with
 | zero=> simp[H2]
 | succ j ih =>
  rw[dR,←ih]
  have k:∑ s∈Icc 1 (j+1),(-1:Q)^(s-1)*(choose (j+1) s:Q)*H s/(s:Q) -
   ∑ s∈Icc 1 j,(-1:Q)^(s-1)*(choose j s:Q)*H s/(s:Q) =
   (1/((j:Q)+1))*∑ s∈Icc 1 (j+1),(-1:Q)^(s-1)*(choose (j+1) s:Q)*H s:=by
   rw[sT (by omega),mS,sT (by omega)];simp only[cE,cO,m1]
   have d:(-1:Q)^(j+1-1)*H (j+1)/(((j+1:ℕ):Q)) =
    1/((j:Q)+1)*((-1:Q)^(j+1-1)*H (j+1)):=by push_cast;ring
   rw[d,add_sub_right_comm,←sB];congr 1
   refine sC rfl fun s hs => ?_
   rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp (z1 hs).1) with
    ⟨t,rfl⟩
   have hc:((j+1:ℕ):Q)*(choose j t:Q) =((t+1:ℕ):Q)*(choose (j+1) (t+1):Q):=by
    have h0:=mC j t;rw[mK _ (t+1)] at h0;exact_mod_cast h0
   simp only[Nat.succ_eq_add_one,aT];have ht1:(t:Q)+1≠0:=by positivity
   have hj1:(j:Q)+1≠0:=by positivity
   have n:(choose (j+1) (t+1):Q) =(choose j t:Q)+(choose j (t+1):Q):=by exact_mod_cast cS j t
   have o:(choose (j+1) (t+1):Q)-(choose j (t+1):Q) =(choose j t:Q):=by linarith [n]
   have p:(choose j t:Q)/((t:Q)+1) =(choose (j+1) (t+1):Q)/((j:Q)+1):=by
    push_cast at hc;field_simp;linarith [hc]
   push_cast
   calc (-1:Q)^t*(choose (j+1) (t+1):Q)*H (t+1)/((t:Q)+1) -
         (-1:Q)^t*(choose j (t+1):Q)*H (t+1)/((t:Q)+1)
       = (-1:Q)^t*H (t+1) *(((choose (j+1) (t+1):Q)-(choose j (t+1):Q)) /((t:Q)+1)):=by ring
     _=(-1:Q)^t*H (t+1) *
           ((choose (j+1) (t+1):Q)/((j:Q)+1)):=by rw[o,p]
     _=_:=by ring
  have e:∀ m:ℕ,1≤ m →∑ s∈Icc 1 m,(-1:Q)^(s-1)*(choose m s:Q)*H s =1/(m:Q):=by
   intro m hm
   induction m with
   | zero=> omega
   | succ m ihm =>
    rcases m with _ | m
    · simp[H]
    · have q:=ihm (by omega)
      have r:∑ s∈Icc 1 (m+2),(-1:Q)^(s-1)*(choose (m+2) s:Q)*H s -∑ s∈Icc 1 (m+1),
       (-1:Q)^(s-1)*(choose (m+1) s:Q)*H s =
       -1/(((m+1:ℕ):Q)*((m+2:ℕ):Q)):=by
       rw[sT (by omega),add_sub_right_comm,←sB]
       have b:(∑ s∈Icc 1 (m+1),((-1:Q)^(s-1)*(choose (m+2) s:Q)*H s -
        (-1:Q)^(s-1)*(choose (m+1) s:Q)*H s)) +
        (-1:Q)^(m+1)*(choose (m+2) (m+2):Q)*H (m+2) =
        -(∑ t∈Icc 1 (m+1),(-1:Q)^(t-1)*(choose (m+1) t:Q)*H t) -
        ∑ t∈range (m+2),(-1:Q)^(t+1)*(choose (m+1) t:Q)/((t:Q)+1):=by
        have u:∀ s∈Icc 1 (m+1),(-1:Q)^(s-1)*(choose (m+2) s:Q)*H s -
         (-1:Q)^(s-1)*(choose (m+1) s:Q)*H s =
         (-1:Q)^(s-1)*(choose (m+1) (s-1):Q)*H s:=by
         intro s hs
         rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp (z1 hs).1) with ⟨t,rfl⟩
         simp only[Nat.succ_sub_one,cS,cA];ring
        rw[sC rfl u,cE,cO,m1]
        have c:(∑ s∈Icc 1 (m+1),(-1:Q)^(s-1)*(choose (m+1) (s-1):Q)*H s) +
         (-1:Q)^(m+1)*H (m+2) =
         ∑ t∈range (m+2),(-1:Q)^t*(choose (m+1) t:Q)*H (t+1):=by
         rw[sR,cE,cO,m1];congr 1
         refine sJ (fun s _=> s-1) ?_ ?_ ?_ ?_
         · intro s hs;have:=z1 hs;simp;omega
         · intro s1 i s2 hs2 he;have:=z1 i;have:=z1 hs2;omega
         · intro t ht;refine ⟨t+1,?_,by omega⟩;simp at ht ⊢;omega
         · intro s hs;have:=(z1 hs).1;rw[show s-1+1=s by omega]
        rw[c];simp_rw[ci,mL,sA]
        have hA:∑ t∈range (m+2),(-1:Q)^t*(choose (m+1) t:Q)*H t = -∑ t∈Icc 1 (m+1),
         (-1:Q)^(t-1)*(choose (m+1) t:Q)*H t:=by
         rw[rI,Finset.sum_eq_sum_Ico_succ_bot (by omega:0< m+2),dX,m0,zA,zA,c6,←sN]
         refine sC rfl fun t ht => ?_
         have h1:=(z1 ht).1
         rw[show (-1:Q)^t = -((-1:Q)^(t-1)) by
          conv_lhs => rw[show t=(t-1)+1 by omega,pS];ring_nf]
         ring
        have hB:∑ t∈range (m+2),(-1:Q)^t*(choose (m+1) t:Q)*(1/((t:Q)+1)) = -∑ t∈range (m+2),
         (-1:Q)^(t+1)*(choose (m+1) t:Q)/((t:Q)+1):=by
         rw[←sN];refine sC rfl fun t _=> by rw[pS];ring
        rw[hA,hB];ring
       have f : -∑ t∈range (m+2),(-1:Q)^(t+1)*(choose (m+1) t:Q)/((t:Q)+1) =1/((m+2:ℕ):Q):=by
        have h1:∑ t∈range (m+2),(-1:Q)^(t+1)*(choose (m+1) t:Q)/((t:Q)+1) =
         (1/((m+2:ℕ):Q))*∑ s∈Icc 1 (m+2),(-1:Q)^s*(choose (m+2) s:Q):=by
         rw[mS];refine sJ (fun t _=> t+1) ?_ ?_ ?_ ?_
         · intro t ht;simp at ht ⊢;omega
         · intro _ _ _ _ h;omega
         · intro s hs;refine ⟨s-1,?_,?_⟩
           · have:=z1 hs;simp;omega
           · have:=(z1 hs).1;omega
         · intro t _
           have hc:((t+1:ℕ):Q)*(choose (m+2) (t+1):Q) =((m+2:ℕ):Q)*(choose (m+1) t:Q):=by
            have h:=(mC (m+1) t).symm;rw[mK] at h;exact_mod_cast h
           have ht1:(t:Q)+1≠0:=(by positivity);have y:((m+2:ℕ):Q)≠0:=by positivity
           push_cast at hc ⊢;field_simp;linarith
        have h0:((-1:Q)+1)^(m+2) =1+∑ s∈Icc 1 (m+2),(-1:Q)^s*(choose (m+2) s:Q):=by
         rw[add_pow,rI,Finset.sum_eq_sum_Ico_succ_bot (by omega:0< m+3),zA,c6];simp only[pZ,cR,cO,
           m1]
         have g:∑ s∈Icc 1 (m+2),(-1:Q)^s*1^(m+2-s)*(choose (m+2) s:Q) =∑ s∈Icc 1 (m+2),
          (-1:Q)^s*(choose (m+2) s:Q) :=
          sC rfl fun s _=> by simp
         rw[g];ring
        rw[show (-1:Q)+1=0 by ring,zW (by omega)] at h0
        have i:∑ s∈Icc 1 (m+2),(-1:Q)^s*(choose (m+2) s:Q) = -1:=(by linarith);rw[h1,i];ring
       simp only[aT];rw[b,q,sE,f];have w:((m+1:ℕ):Q)≠0:=by positivity
       have x:((m+2:ℕ):Q)≠0:=(by positivity);push_cast;field_simp;ring
      have v:1/((m+1:ℕ):Q) +(-1/(((m+1:ℕ):Q)*((m+2:ℕ):Q))) =1/((m+2:ℕ):Q):=by
       push_cast;field_simp;ring
      linarith
  have l:=e (j+1) (by omega);rw[l] at k
  have z:1/((j:Q)+1)*(1/(((j+1:ℕ):Q)))=1/((j:Q)+1)^2:=by
   have hj1:(j:Q)+1≠0:=(by positivity);push_cast;field_simp
  linarith
private lemma cu {d j : ℕ} (_ : 3 * j ≤ d) : choose (2*j) j*choose (3*j) j*choose d (3*j) =
 choose d j*(choose (d-j) (2*j)*choose (2*j) j) := by
 have hm:=Nat.choose_mul (n:=d) (show j≤ 3*j by omega);rw[show 3*j-j=2*j by omega] at hm
 calc choose (2*j) j*choose (3*j) j*choose d (3*j)
     = (choose d (3*j)*choose (3*j) j)*choose (2*j) j:=by ring
   _=choose d j*(choose (d-j) (2*j)*choose (2*j) j):=by
       rw[hm];ring
private def Ad (d : ℕ) : Q :=
  ∑ k∈range (d+1),(choose (2*k) k:Q)
private def Gd (d : ℕ) : Q :=
  3*∑ k∈Icc 1 d,(choose (2*k) k:Q)*(H k-H (2*k))
private def bN (d j : ℕ) : Q :=
  (choose (d-j) (2*j)*choose (2*j) j:Q)*(3:Q)^(d-3*j)
private lemma b1 (d : ℕ) :
 ((d:Q)+1)*(choose (2*(d+1)) (d+1):Q) = 2*(2*(d:Q)+1)*(choose (2*d) d:Q) := by
 have h1:(d+1)*choose (2*d+2) (d+1)=(2*d+2)*choose (2*d+1) d :=by linarith [mC (2*d+1) d]
 have h2:(d+1)*choose (2*d+1) (d+1)=(2*d+1)*choose (2*d) d :=by linarith [mC (2*d) d]
 have b:choose (2*d+1) d=choose (2*d+1) (d+1):=by
  rw[←cY (by omega:d≤ 2*d+1)];congr 1;omega
 have h3:(d+1)*((d+1)*choose (2*(d+1)) (d+1)) =(d+1)*(2*(2*d+1)*choose (2*d) d):=by
  calc (d+1)*((d+1)*choose (2*(d+1)) (d+1))
      = (2*d+2)*((d+1)*choose (2*d+1) (d+1)):=by
          rw[show 2*(d+1)=2*d+2 by omega,h1,b];ring
    _=(d+1)*(2*(2*d+1)*choose (2*d) d):=by rw[h2];ring
 have h4:=Nat.eq_of_mul_eq_mul_left (by omega:0< d+1) h3;exact_mod_cast h4
private lemma fE (m j : ℕ) :
 let d':=m+1;let f:ℕ → ℕ→Q:=fun n j => if 3*j≤ n then (n:Q)/((n:Q)-(j:Q))*bN n j else 0;
 let g:ℕ→Q:=fun j => if 1≤ j∧3*j≤ d'+1 then -9*(j:Q)*(choose (d'-j) (2*j-1) *
 choose (2*j-1) (j-1):Q)*(3:Q)^(d'+1-3*j) else 0;
 ((d':Q)+1)*f (d'+1) j-2*(2*(d':Q)+1)*f d' j=g (j+1)-g j := by
 intro d' f g
 have n:g (j+1)=if 3*(j+1)≤ d'+1 then
  -9*((j:Q)+1)*(choose (d'-(j+1)) (2*j+1) *choose (2*j+1) j:Q)*(3:Q)^(d'+1-3*(j+1)) else 0:=by
  simp only[g,show 1≤ j+1 by omega,true_and,show 2*(j+1)-1=2*j+1 by omega,aT];push_cast;rfl
 by_cases h0:j=0
 · subst h0
   simp only[f,g,n,Nat.mul_zero,Nat.zero_le,if_true,cZ,sZ2,
    show ¬(1≤ 0) by omega,false_and,if_false,sZ2,bN,Nat.sub_zero,
    cR,cO,m1]
   have z:(d':Q)≠0:=(by positivity);have h4:(d':Q)+1≠0:=by positivity
   push_cast;rw[div_self z,div_self h4,oM,oM];by_cases h3:3≤ d'+1
   · rw[if_pos (by omega)];simp only[zA,Nat.choose_one_right,m1]
     rw[cB (by omega:1≤ d'),show (3:Q)^(d'+1)=27*(3:Q)^(d'-2) by
      rw[show d'+1=3+(d'-2) by omega,pA];norm_num,
      show (3:Q)^d'=9*(3:Q)^(d'-2) by
       rw[show d'=2+(d'-2) by omega,pA];norm_num]
     push_cast;ring
   · rw[if_neg (by omega)];have q:d'=1:=by omega
     rw[q];norm_num
 · have h5:1≤ j:=(by omega);by_cases hA:3*j≤ d'+1
   · have h6:2*j-1≤ d'-j:=(by omega);set B:Q:=(choose (d'-j) (2*j-1):Q)
     set E:Q:=(choose (2*j-1) (j-1):Q)
     have hE:(choose (2*j) j:Q)=2*E:=by
      have h:=mC (2*j-1) (j-1);rw[show j-1+1=j by omega,show 2*j-1+1=2*j by omega] at h
      have h':j*choose (2*j) j=2*j*choose (2*j-1) (j-1):=by linarith
      have hq:(j:Q)*(choose (2*j) j:Q)=(2*(j:Q))*E:=by
       simpa[E,Nat.cast_mul] using (cG (Nat.cast (R:=Q)) h')
      exact mul_left_cancel₀ (by positivity:(j:Q)≠0) (by linarith)
     have h7:((j:Q)+1)*(choose (2*j+1) j:Q) =(2*(j:Q)+1)*(2*E):=by
      have h:=mC (2*j) j
      have r:choose (2*j+1) (j+1)=choose (2*j+1) j:=by rw[←cY (by omega:j≤ 2*j+1)];congr 1;omega
      rw[r] at h
      have hq:((j:Q)+1)*(choose (2*j+1) j:Q) =(2*(j:Q)+1)*(choose (2*j) j:Q):=by
       rw[mK _ (j+1)] at h;exact_mod_cast h.symm
      rw[hq,hE]
     have s:(2*(j:Q))*(choose (d'-j) (2*j):Q) =((d':Q)-3*(j:Q)+1)*B:=by
      have h:=bR (d'-j) (2*j-1)
      have hq:(2*(j:Q))*(choose (d'-j) (2*j):Q) =((d':Q)-(j:Q)-(2*(j:Q)-1))*B:=by
       have i:=cG (Int.cast (R:=Q)) h;push_cast at i
       change (((2*j-1:ℕ):Q)+1)*(choose (d'-j) (2*j-1+1):Q) =(((d'-j:ℕ):Q)-((2*j-1:ℕ):Q))*B at i
       rw[show 2*j-1+1=2*j by omega,cB (by omega:j≤ d'),cB (by omega:1≤ 2*j)] at i
       push_cast at i;linarith
      linarith
     have h8:(2*(j:Q))*(choose (d'+1-j) (2*j):Q) =((d':Q)+1-(j:Q))*B:=by
      have h:=mC (d'-j) (2*j-1);rw[show 2*j-1+1=2*j by omega,show d'-j+1=d'+1-j by omega] at h
      have h':2*j*choose (d'+1-j) (2*j) =(d'+1-j)*choose (d'-j) (2*j-1):=by linarith
      have hq:((2*j:ℕ):Q)*(choose (d'+1-j) (2*j):Q) =((d'+1-j:ℕ):Q)*B:=by
       simpa[B] using (cG (Nat.cast (R:=Q)) h')
      rw[cB (by omega:j≤ d'+1)] at hq;push_cast at hq;linarith
     have hf1:((d':Q)+1)*f (d'+1) j =(((d':Q)+1)^2/(j:Q))*B*E*(3:Q)^(d'+1-3*j):=by
      simp only[f,if_pos hA,bN,hE]
      have hdj:(d':Q)+1-(j:Q)≠0:=by
       have : (j:Q)<(d':Q)+1:=(by exact_mod_cast (show j< d'+1 by omega));linarith
      have hj0:(j:Q)≠0:=(by positivity);push_cast
      have t:(choose (d'+1-j) (2*j):Q) =((d':Q)+1-(j:Q))*B/(2*(j:Q)):=by field_simp;linarith [h8]
      rw[t];field_simp
     have h9:2*(2*(d':Q)+1)*f d' j =if 3*j≤ d' then
      (2*(2*(d':Q)+1)*(d':Q)*((d':Q)-3*(j:Q)+1) /(3*(j:Q)*((d':Q)-(j:Q))))*B*E *
       (3:Q)^(d'+1-3*j)
      else 0:=by
      by_cases b:3*j≤ d'
      · simp only[f,if_pos b,bN,hE]
        have h3p:(3:Q)^(d'+1-3*j)=3*(3:Q)^(d'-3*j):=by
         rw[show d'+1-3*j=(d'-3*j)+1 by omega,pS];ring
        rw[h3p];have hdj:(d':Q)-(j:Q)≠0:=by have : (j:Q)<(d':Q):=Nat.cast_lt.mpr (by omega);linarith
        have hj0:(j:Q)≠0:=by positivity
        have u:(choose (d'-j) (2*j):Q) =((d':Q)-3*(j:Q)+1)*B/(2*(j:Q)):=by field_simp;linarith [s]
        rw[u];field_simp
      · simp[f,if_neg b]
     have d:g j = -9*(j:Q)*B*E*(3:Q)^(d'+1-3*j):=by simp only[g,if_pos (And.intro h5 hA),B,E];ring
     have c:g (j+1) =(-((d':Q)-3*(j:Q)+1)*((d':Q)-3*(j:Q)) *((d':Q)-3*(j:Q)-1) /
      (3*(j:Q)*((d':Q)-(j:Q))))*B*E *
      (3:Q)^(d'+1-3*j):=by
      rw[n];by_cases m:3*(j+1)≤ d'+1
      · rw[if_pos m]
        have h3p:(3:Q)^(d'+1-3*j) =27*(3:Q)^(d'+1-3*(j+1)):=by
         rw[show d'+1-3*j=3+(d'+1-3*(j+1)) by omega,pA];norm_num
        have k:((d':Q)-(j:Q))*(2*(j:Q))*(2*(j:Q)+1) *(choose (d'-(j+1)) (2*j+1):Q) =
         ((d':Q)-3*(j:Q)+1)*((d':Q)-3*(j:Q)) *((d':Q)-3*(j:Q)-1)*B:=by
         have v:=bR (d'-j) (2*j)
         have e:((d'-j:ℕ):Q) *(choose (d'-(j+1)) (2*j+1):Q) =((d'-j-(2*j+1):ℕ):Q) *
          (choose (d'-j) (2*j+1):Q):=by
          have h1:=cF (show 2*j+1≤ d'-(j+1) by omega);have h2:=cF (show 2*j+1≤ d'-j by omega)
          have w:(d'-j)*choose (d'-(j+1)) (2*j+1) *
           ((2*j+1).factorial*(d'-(j+1)-(2*j+1)).factorial) =
           (d'-j-(2*j+1))*choose (d'-j) (2*j+1) *
           ((2*j+1).factorial*(d'-(j+1)-(2*j+1)).factorial):=by
           have hf1:(d'-j)*(d'-(j+1)).factorial=(d'-j).factorial:=by
            rw[show d'-j=(d'-(j+1))+1 by omega,fS]
           have hB:(d'-j-(2*j+1)) *(d'-(j+1)-(2*j+1)).factorial =(d'-j-(2*j+1)).factorial:=by
            rw[show d'-j-(2*j+1) =(d'-(j+1)-(2*j+1))+1 by omega,fS]
           calc (d'-j)*choose (d'-(j+1)) (2*j+1) *
                 ((2*j+1).factorial*(d'-(j+1)-(2*j+1)).factorial)
               = (d'-j)*(choose (d'-(j+1)) (2*j+1) *(2*j+1).factorial *
                   (d'-(j+1)-(2*j+1)).factorial):=by ring
             _=(d'-j).factorial:=by rw[h1,hf1]
             _=choose (d'-j) (2*j+1)*(2*j+1).factorial *
                   ((d'-j-(2*j+1)) *(d'-(j+1)-(2*j+1)).factorial):=by
                   rw[hB,h2]
             _=_:=by ring
          exact_mod_cast Nat.eq_of_mul_eq_mul_right (by positivity) w
         have o:(2*(j:Q)+1)*(choose (d'-j) (2*j+1):Q) =
          ((d':Q)-3*(j:Q))*(choose (d'-j) (2*j):Q):=by
          have h0:((2*j+1:ℕ):Q)*(choose (d'-j) (2*j+1):Q) =(((d'-j:ℕ):Q)-((2*j:ℕ):Q)) *
           (choose (d'-j) (2*j):Q):=by exact_mod_cast v
          rw[cB (by omega:j≤ d')] at h0;push_cast at h0;linarith
         rw[cB (by omega:j≤ d'),cB (by omega:2*j+1≤ d'-j),cB (by omega:j≤ d')] at e;push_cast at e
         linear_combination (2*(j:Q)*(2*(j:Q)+1))*e +(2*(j:Q)*((d':Q)-3*(j:Q)-1))*o +
          (((d':Q)-3*(j:Q)-1)*((d':Q)-3*(j:Q)))*s
        rw[h3p];have hj0:(j:Q)≠0:=by positivity
        have hdj:(d':Q)-(j:Q)≠0:=by have : (j:Q)<(d':Q):=Nat.cast_lt.mpr (by omega);linarith
        have hD:2*(j:Q)+1≠0:=by positivity
        have x:(choose (2*j+1) j:Q) =(2*(j:Q)+1)*(2*E)/((j:Q)+1):=by field_simp;linarith [h7]
        have y:(choose (d'-(j+1)) (2*j+1):Q) =((d':Q)-3*(j:Q)+1)*((d':Q)-3*(j:Q)) *
         ((d':Q)-3*(j:Q)-1)*B /
         (2*(j:Q)*(2*(j:Q)+1)*((d':Q)-(j:Q))):=by
         field_simp;linarith [k]
        rw[x,y];field_simp;ring
      · rw[if_neg m];have l:d'+1=3*j∨d'+1=3*j+1∨d'+1=3*j+2:=by omega
        rcases l with hc | hc | hc
        · have h0:(d':Q)-3*(j:Q)+1=0:=by
           have h':(d':Q)+1=3*(j:Q):=(by exact_mod_cast hc);linarith
          simp[h0]
        · have h0:(d':Q)-3*(j:Q)=0:=by
           have h':(d':Q)+1=3*(j:Q)+1:=(by exact_mod_cast hc);linarith
          simp[h0]
        · have h0:(d':Q)-3*(j:Q)-1=0:=by
           have h':(d':Q)+1=3*(j:Q)+2:=(by exact_mod_cast hc);linarith
          simp[h0]
     rw[hf1,h9,c,d];have hj0:(j:Q)≠0:=by positivity
     have hdj:(d':Q)-(j:Q)≠0:=by have : (j:Q)<(d':Q):=Nat.cast_lt.mpr (by omega);linarith
     by_cases b:3*j≤ d'
     · rw[if_pos b];field_simp;ring
     · rw[if_neg b]
       have hC:(d':Q)-3*(j:Q)+1=0:=by
        have : d'+1=3*j:=(by omega);have hq:(d':Q)+1=3*(j:Q):=by exact_mod_cast this
        linarith
       have p:2*(2*(d':Q)+1)*(d':Q) *((d':Q)-3*(j:Q)+1) /(3*(j:Q)*((d':Q)-(j:Q)))*B*E *
        (3:Q)^(d'+1-3*j)=0:=by rw[hC];simp
       rw[←p];field_simp;ring
   · have b:¬(3*j≤ d'):=(by omega);have m:¬(3*(j+1)≤ d'+1):=by omega
     simp[f,g,hA,b,m]
private lemma em (d : ℕ) (hd : 1 ≤ d) :
 ∑ j∈range (d/3+1),bN d j/((d:Q)-(j:Q)) = 3/(2*(d:Q))*(choose (2*d) d:Q) := by
 suffices hU:∀ m:ℕ,1≤ m →∑ j∈range (m/3+1),(m:Q)/((m:Q)-(j:Q))*bN m j =(3/2:Q)*(choose (2*m) m:Q) by
  have hm:=hU d hd;have e:(d:Q)≠0:=z5 (by omega);apply mul_left_cancel₀ e
  rw[mS];convert hm using 1
  · refine sC rfl fun j _=> by ring
  · field_simp
 intro m hm
 induction m with
 | zero=> omega
 | succ m ihm =>
  rcases m with _ | m
  · simp[bN]
  · set d':=m+1;have ih:=ihm (by omega)
    let f:ℕ → ℕ→Q:=fun n j => if 3*j≤ n then (n:Q)/((n:Q)-(j:Q))*bN n j else 0
    let g:ℕ→Q:=fun j =>
     if 1≤ j∧3*j≤ d'+1 then
      -9*(j:Q)*(choose (d'-j) (2*j-1) *choose (2*j-1) (j-1):Q)*(3:Q)^(d'+1-3*j)
     else 0
    have c:∀ j:ℕ,((d':Q)+1)*f (d'+1) j -2*(2*(d':Q)+1)*f d' j=g (j+1)-g j:=fE m;set K:=(d'+1)/3+1
    have b:∑ j∈range K,(((d':Q)+1)*f (d'+1) j-2*(2*(d':Q)+1)*f d' j)=0:=by
     simp_rw[c];rw[Finset.sum_range_sub g K];have h:g K=0:=by simp[g,show ¬(3*K≤ d'+1) by omega]
     have i:g 0=0:=(by simp[g]);rw[h,i,s0]
    have k:∑ j∈range K,f (d'+1) j =∑ j∈range ((d'+1)/3+1),
     (((d'+1:ℕ):Q)/(((d'+1:ℕ):Q)-(j:Q))*bN (d'+1) j):=by
     refine sC rfl fun j hj => ?_
     simp only[f,if_pos (show 3*j≤ d'+1 by
      have:=z3 hj;omega)]
    have l:∑ j∈range K,f d' j =∑ j∈range (d'/3+1),((d':Q)/((d':Q)-(j:Q))*bN d' j):=by
     rw[←sS (Finset.range_mono (by omega:d'/3+1≤ K))]
     · refine sC rfl fun j hj => if_pos (show 3*j≤ d' by simp at hj;omega)
     · intro j _ hj;exact if_neg (show ¬(3*j≤ d') by simp at hj;omega)
    simp_rw[sB,←mS] at b;rw[k,l,ih] at b;have p:=b1 d';have o:(d':Q)+1≠0:=by positivity
    apply mul_left_cancel₀ o
    linarith
private lemma dH (d : ℕ) : ∑ j∈range (d/3+1),bN d j=Ad d := by
 induction d with
 | zero=> simp[bN,Ad]
 | succ d ih =>
  have hA:Ad (d+1)=Ad d+(choose (2*(d+1)) (d+1):Q):=(by unfold Ad;rw[sR]);rw[hA,←ih]
  have b:∑ j∈range ((d+1)/3+1),bN (d+1) j -∑ j∈range (d/3+1),bN d j =(2/3:Q)*(((d+1:ℕ):Q) *
   ∑ j∈range ((d+1)/3+1),bN (d+1) j/(((d+1:ℕ):Q)-(j:Q))):=by
   have c:∑ j∈range (d/3+1),bN d j =∑ j∈range ((d+1)/3+1),(if 3*j≤ d then bN d j else 0):=by
    rw[←sS (Finset.range_mono (by omega:d/3+1≤(d+1)/3+1))]
    · exact sC rfl fun j hj=>(if_pos (by simp at hj;omega)).symm
    · intro j _ hj;exact if_neg (by simp at hj;omega)
   rw[c,←sB,mS,mS];refine sC rfl fun j hj => ?_
   have h3:3*j≤ d+1:=by simp at hj;omega
   have o:((d+1:ℕ):Q)-(j:Q)≠0:=by have : (j:Q)<((d+1:ℕ):Q):=Nat.cast_lt.mpr (by omega);linarith
   by_cases h3d:3*j≤ d
   · rw[if_pos h3d];unfold bN
     have hc:((d+1-j:ℕ):Q)*(choose (d-j) (2*j):Q) =((d+1-3*j:ℕ):Q)*(choose (d+1-j) (2*j):Q):=by
      have h1:=cF (show 2*j≤ d-j by omega);have h2:=cF (show 2*j≤ d+1-j by omega)
      rw[show d-j-2*j=d-3*j by omega] at h1;rw[show d+1-j-2*j=d+1-3*j by omega] at h2
      have e:(d+1-j)*choose (d-j) (2*j) *((2*j).factorial*(d-3*j).factorial) =
       (d+1-3*j)*choose (d+1-j) (2*j) *
       ((2*j).factorial*(d-3*j).factorial):=by
       have f:(d+1-j)*(d-j).factorial=(d+1-j).factorial:=by rw[show d+1-j=(d-j)+1 by omega,fS]
       have g:(d+1-3*j)*(d-3*j).factorial=(d+1-3*j).factorial:=by
        rw[show d+1-3*j=(d-3*j)+1 by omega,fS]
       calc (d+1-j)*choose (d-j) (2*j) *
             ((2*j).factorial*(d-3*j).factorial)
           = (d+1-j)*(choose (d-j) (2*j)*(2*j).factorial *(d-3*j).factorial):=by ring
         _=(d+1-j).factorial:=by rw[h1,f]
         _=choose (d+1-j) (2*j)*(2*j).factorial *
               ((d+1-3*j)*(d-3*j).factorial):=by rw[g,h2]
         _=_:=by ring
      exact_mod_cast Nat.eq_of_mul_eq_mul_right (by positivity) e
     rw[cB (by omega:j≤ d+1),cB h3] at hc
     have h:(3:Q)^(d+1-3*j)=3*(3:Q)^(d-3*j):=(by rw[show d+1-3*j=(d-3*j)+1 by omega,pS];ring);rw[h]
     push_cast at hc ⊢
     have n:(d:Q)+1-(j:Q)≠0:=by
      have : (j:Q)<(d:Q)+1:=(by exact_mod_cast (show j< d+1 by omega));linarith
     have i:(choose (d-j) (2*j):Q) =((d:Q)+1-3*(j:Q))*(choose (d+1-j) (2*j):Q) /
      ((d:Q)+1-(j:Q)):=by field_simp;linarith [hc]
     rw[i];field_simp;ring
   · rw[if_neg h3d];have k:d+1=3*j:=by omega
     have hq:((d+1:ℕ):Q)=3*(j:Q):=(by exact_mod_cast k);field_simp;rw[hq];ring
  have l:=em (d+1) (by omega);have p:((d+1:ℕ):Q)≠0:=by positivity
  rw[l] at b
  have m:(2/3:Q)*(((d+1:ℕ):Q) *(3/(2*((d+1:ℕ):Q))*(choose (2*(d+1)) (d+1):Q))) =
   (choose (2*(d+1)) (d+1):Q):=by field_simp
  linarith
private lemma cU (n : ℕ) : ∑ s∈Icc 1 n, (choose (2*s) s:Q)/(s:Q)*(choose (2*(n-s)) (n-s):Q) =
 2*(choose (2*n) n:Q)*(H (2*n)-H n) := by
 have b:∀ m:ℕ,∑ s∈range (m+1),(choose (2*s) s:Q)*(choose (2*(m-s)) (m-s):Q)=(4:Q)^m:=by
  intro m
  induction m with
  | zero=> simp
  | succ m ihm =>
   have h1:∑ s∈range (m+2),(2*(s:Q))*((choose (2*s) s:Q) *(choose (2*(m+1-s)) (m+1-s):Q)) =
    ((m:Q)+1)*∑ s∈range (m+2),(choose (2*s) s:Q)*(choose (2*(m+1-s)) (m+1-s):Q):=by
    have hflip:∑ s∈range (m+2),(s:Q)*((choose (2*s) s:Q) *(choose (2*(m+1-s)) (m+1-s):Q)) =
     ∑ s∈range (m+2),((m:Q)+1-(s:Q))*((choose (2*s) s:Q) *(choose (2*(m+1-s)) (m+1-s):Q)):=by
     conv_lhs => rw[←sum_range_reflect]
     refine sC rfl fun s hs => ?_
     have q:s≤ m+1:=by simp at hs;omega
     rw[show m+2-1-s=m+1-s by omega,show m+1-(m+1-s)=s by omega,cB q];push_cast;ring
    calc ∑ s∈range (m+2),
          (2*(s:Q))*((choose (2*s) s:Q) *(choose (2*(m+1-s)) (m+1-s):Q))
        = (∑ s∈range (m+2),(s:Q)*((choose (2*s) s:Q) *(choose (2*(m+1-s)) (m+1-s):Q))) +
          (∑ s∈range (m+2),((m:Q)+1-(s:Q))*((choose (2*s) s:Q) *
              (choose (2*(m+1-s)) (m+1-s):Q))):=by
            conv_rhs => rw[←hflip,←sA]
            refine sC rfl fun s _=> by ring
      _=_:=by
            rw[←sA,mS];refine sC rfl fun s _=> by ring
   have h2:∑ s∈range (m+2),(2*(s:Q))*((choose (2*s) s:Q) *(choose (2*(m+1-s)) (m+1-s):Q)) =
    4*∑ t∈range (m+1),(2*(t:Q)+1)*((choose (2*t) t:Q) *(choose (2*(m-t)) (m-t):Q)):=by
    rw[sP,mS];simp only[cZ,m0,zM,a0];refine sC rfl fun t _ => ?_
    have hcb:=b1 t;rw[show m+1-(t+1)=m-t by omega];push_cast
    linear_combination (2*(choose (2*(m-t)) (m-t):Q))*hcb
   have h3:∑ t∈range (m+1),(2*(t:Q)+1)*((choose (2*t) t:Q) *(choose (2*(m-t)) (m-t):Q)) =
    ((m:Q)+1)*(4:Q)^m:=by
    have hflip:∑ t∈range (m+1),(t:Q)*((choose (2*t) t:Q)*(choose (2*(m-t)) (m-t):Q)) =
     ∑ t∈range (m+1),((m:Q)-(t:Q)) *((choose (2*t) t:Q)*(choose (2*(m-t)) (m-t):Q)):=by
     conv_lhs => rw[←sum_range_reflect]
     refine sC rfl fun t ht => ?_
     have r:t≤ m:=(by simp at ht;omega);rw[show m+1-1-t=m-t by omega,show m-(m-t)=t by omega,cB r]
     ring
    have i:∑ t∈range (m+1),(2*(t:Q)+1)*((choose (2*t) t:Q) *(choose (2*(m-t)) (m-t):Q)) =
     ((m:Q)+1)*∑ t∈range (m+1),(choose (2*t) t:Q)*(choose (2*(m-t)) (m-t):Q):=by
     have : 2*∑ t∈range (m+1),(t:Q)*((choose (2*t) t:Q)*(choose (2*(m-t)) (m-t):Q)) =
      (m:Q)*∑ t∈range (m+1),(choose (2*t) t:Q)*(choose (2*(m-t)) (m-t):Q):=by
      calc 2*∑ t∈range (m+1),
            (t:Q)*((choose (2*t) t:Q)*(choose (2*(m-t)) (m-t):Q))
          = (∑ t∈range (m+1),(t:Q)*((choose (2*t) t:Q) *(choose (2*(m-t)) (m-t):Q))) +
            (∑ t∈range (m+1),((m:Q)-(t:Q))*((choose (2*t) t:Q) *
                (choose (2*(m-t)) (m-t):Q))):=by rw[←hflip];ring
        _=_:=by
            rw[←sA,mS];refine sC rfl fun t _=> by ring
     have e:∑ t∈range (m+1),(2*(t:Q)+1)*((choose (2*t) t:Q) *(choose (2*(m-t)) (m-t):Q)) =
      2*(∑ t∈range (m+1),(t:Q)*((choose (2*t) t:Q) *(choose (2*(m-t)) (m-t):Q))) +
      ∑ t∈range (m+1),(choose (2*t) t:Q)*(choose (2*(m-t)) (m-t):Q):=by
      rw[mS,←sA];refine sC rfl fun t _=> by ring
     rw[e,this];ring
    rw[i,ihm]
   apply mul_left_cancel₀ (by positivity:(m:Q)+1≠0)
   rw[←h1,h2,h3,pS];ring
 induction n with
 | zero=> simp[H]
 | succ n ih =>
  apply mul_left_cancel₀ (by positivity:(n:Q)+1≠0)
  have j:((n:Q)+1)*∑ s∈Icc 1 (n+1),(choose (2*s) s:Q)/(s:Q) *(choose (2*(n+1-s)) (n+1-s):Q) =
   2*(2*(n:Q)+1)*(∑ s∈Icc 1 n,(choose (2*s) s:Q)/(s:Q)*(choose (2*(n-s)) (n-s):Q)) +
   (4*(choose (2*n) n:Q)-(choose (2*(n+1)) (n+1):Q)):=by
   have c:=b n
   have u:∑ s∈Icc 1 (n+1),((n:Q)+1)*((choose (2*s) s:Q)/(s:Q) *(choose (2*(n+1-s)) (n+1-s):Q)) =
    (∑ s∈Icc 1 (n+1),(choose (2*s) s:Q)*(choose (2*(n+1-s)) (n+1-s):Q)) +
    (∑ s∈Icc 1 n,((n+1-s:ℕ):Q)*(choose (2*(n+1-s)) (n+1-s):Q) *((choose (2*s) s:Q)/(s:Q))):=by
    rw[sT (by omega),sT (by omega)]
    have k:((n:Q)+1)*((choose (2*(n+1)) (n+1):Q) /(((n+1:ℕ):Q)) *
     (choose (2*(n+1-(n+1))) (n+1-(n+1)):Q)) =
     (choose (2*(n+1)) (n+1):Q) *(choose (2*(n+1-(n+1))) (n+1-(n+1)):Q):=by
     have : (n:Q)+1≠0:=(by positivity);push_cast;field_simp
    rw[k,add_right_comm,←sA];congr 1
    refine sC rfl fun s hs => ?_
    have hsn:=z1 hs;have hs0:(s:Q)≠0:=z5 (by omega);rw[cB (by omega:s≤ n+1)]
    push_cast;field_simp;ring
   have f:∑ s∈Icc 1 (n+1),(choose (2*s) s:Q)*(choose (2*(n+1-s)) (n+1-s):Q) =
    (4:Q)^(n+1)-(choose (2*(n+1)) (n+1):Q):=by
    have l:=b (n+1);rw[rI,Finset.sum_eq_sum_Ico_succ_bot (by omega:0< n+2),zA,c6] at l
    simp only[Nat.mul_zero,cR,cO,oM,Nat.sub_zero] at l;linarith
   have d:∑ s∈Icc 1 n,((n+1-s:ℕ):Q)*(choose (2*(n+1-s)) (n+1-s):Q) *((choose (2*s) s:Q)/(s:Q)) =
    2*(2*(n:Q)+1)*(∑ s∈Icc 1 n,(choose (2*s) s:Q)/(s:Q)*(choose (2*(n-s)) (n-s):Q)) -
    4*∑ s∈Icc 1 n,(choose (2*s) s:Q)*(choose (2*(n-s)) (n-s):Q):=by
    rw[mS,mS,←sB];refine sC rfl fun s hs => ?_
    have hsn:=z1 hs;have hcb:=b1 (n-s);rw[show n-s+1=n+1-s by omega] at hcb
    have o:((n+1-s:ℕ):Q)*(choose (2*(n+1-s)) (n+1-s):Q) =(2*(2*(n:Q)+1)-4*(s:Q)) *
     (choose (2*(n-s)) (n-s):Q):=by
     rw[cB (by omega:s≤ n)] at hcb;rw[cB (by omega:s≤ n+1)];push_cast at hcb ⊢;linarith
    have hs0:(s:Q)≠0:=z5 (by omega);rw[o];field_simp
   have h:∑ s∈Icc 1 n,(choose (2*s) s:Q)*(choose (2*(n-s)) (n-s):Q) =
    (4:Q)^n-(choose (2*n) n:Q):=by
    rw[rI,Finset.sum_eq_sum_Ico_succ_bot (by omega:0< n+1),zA,c6] at c
    simp only[Nat.mul_zero,cR,cO,oM,Nat.sub_zero] at c;linarith
   rw[mS,u,f,d,h,pS];ring
  have hcb:=b1 n
  have p:H (2*(n+1)) =H (2*n)+1/(2*(n:Q)+1)+1/(2*(n:Q)+2):=by
   rw[show 2*(n+1)=(2*n+1)+1 by omega,ci,ci];push_cast;ring
  have v:H (n+1)=H n+1/((n:Q)+1):=ci n;rw[j,ih,p,v];have w:(n:Q)+1≠0:=by positivity
  have x:2*(n:Q)+1≠0:=(by positivity);have y:2*(n:Q)+2≠0:=by positivity
  apply mul_left_cancel₀ w
  have g:((n:Q)+1)*(4*(choose (2*n) n:Q) -(choose (2*(n+1)) (n+1):Q))=2*(choose (2*n) n:Q):=by
   linear_combination -hcb
  calc ((n:Q)+1)*(2*(2*(n:Q)+1) *
          (2*(choose (2*n) n:Q)*(H (2*n)-H n)) +
          (4*(choose (2*n) n:Q)-(choose (2*(n+1)) (n+1):Q)))
      = ((n:Q)+1)*(2*(2*(n:Q)+1) *(2*(choose (2*n) n:Q)*(H (2*n)-H n))) +
          2*(choose (2*n) n:Q):=by rw[mL,g]
    _=((n:Q)+1)*(2*(((n:Q)+1)*(choose (2*(n+1)) (n+1):Q)) *
          (H (2*n)+1/(2*(n:Q)+1)+1/(2*(n:Q)+2) -(H n+1/((n:Q)+1)))):=by
        rw[hcb];field_simp;ring
    _=_:=by ring
private lemma eU (a b U : ℕ) :
 ∑ u∈range (U+1), choose (u+a) a*choose (U-u+b) b = choose (U+a+b+1) (a+b+1) := by
 induction b generalizing U with
 | zero =>
  induction U with
  | zero=> simp
  | succ U ih =>
   rw[sR,cR,m1,sC rfl (fun u _=> show choose (u+a) a *
    choose (U+1-u+0) 0=choose (u+a) a*choose (U-u+0) 0 by
    simp),ih,a0,show U+1+a+1=(U+a+1)+1 by omega,
    show U+1+a=U+a+1 by omega,a0,cS (U+a+1) a,aK]
 | succ b ihb =>
  induction U with
  | zero=> simp
  | succ U ihU =>
   have c:∑ u∈range (U+2),choose (u+a) a*choose (U+1-u+(b+1)) (b+1) =(∑ u∈range (U+1),
    choose (u+a) a*choose (U-u+(b+1)) (b+1)) +
    (∑ u∈range (U+2),choose (u+a) a*choose (U+1-u+b) b):=by
    conv_lhs => rw[sR]
    conv_rhs => rw[sR (f:=fun u =>
     choose (u+a) a*choose (U+1-u+b) b)]
    simp only[tsub_self,zA,cE,m1];rw[←aA,←sA];congr 1
    refine sC rfl fun u hu => ?_
    have d:u≤ U:=by simp at hu;omega
    rw[show U+1-u+(b+1)=(U-u+b+1)+1 by omega,show U-u+(b+1)=U-u+b+1 by omega,
     show U+1-u+b=U-u+b+1 by omega,
     cS (U-u+b+1) b,mL,aK]
   rw[c,ihU,ihb (U+1),show U+1+a+(b+1)+1=(U+a+b+2)+1 by omega,show U+a+(b+1)+1=U+a+b+2 by omega,
    show U+1+a+b+1=U+a+b+2 by omega,
    show a+(b+1)+1=(a+b+1)+1 by omega,
    cS (U+a+b+2) (a+b+1),aK]
private lemma ev (m U : ℕ) :
 ∑ u∈Icc 1 U,(choose (U-u+m) m:Q)/(u:Q) = (choose (U+m) m:Q)*(H (U+m)-H m) := by
 induction m generalizing U with
 | zero=> simp[cj,one_div]
 | succ m ihm =>
  induction U with
  | zero=> simp
  | succ U ihU =>
   have b:∑ u∈Icc 1 (U+1),(choose (U+1-u+(m+1)) (m+1):Q)/(u:Q) =
    (∑ u∈Icc 1 U,(choose (U-u+(m+1)) (m+1):Q)/(u:Q)) +
    (∑ u∈Icc 1 (U+1),(choose (U+1-u+m) m:Q)/(u:Q)):=by
    rw[sT (by omega),sT (by omega)];simp only[tsub_self,zA,cE,cO];rw[←aA,←sA];congr 1
    refine sC rfl fun u hu => ?_
    have:=z1 hu
    rw[show U+1-u+(m+1)=(U-u+(m+1))+1 by omega,show U+1-u+m=U-u+(m+1) by omega,
     cS (U-u+(m+1)) m,cA,add_div,aK]
   rw[b,ihU,ihm (U+1),show U+1+m=U+(m+1) by omega,ci m,show U+1+(m+1)=(U+(m+1))+1 by omega,
    cS (U+(m+1)) m,ci (U+(m+1)),cA]
   have hc:((m:Q)+1)*(choose (U+(m+1)+1) (m+1):Q) =((U+(m+1):ℕ):Q)*(choose (U+(m+1)) m:Q) +
    (choose (U+(m+1)) m:Q):=by
    have h:=mC (U+(m+1)) m
    have h':(m+1)*choose (U+(m+1)+1) (m+1) =(U+(m+1)+1)*choose (U+(m+1)) m:=by linarith
    have hq:((m+1:ℕ):Q)*(choose (U+(m+1)+1) (m+1):Q) =
     ((U+(m+1)+1:ℕ):Q)*(choose (U+(m+1)) m:Q):=by exact_mod_cast h'
    push_cast at hq ⊢;linarith
   have f:(m:Q)+1≠0:=(by positivity);have e:((U+(m+1):ℕ):Q)+1≠0:=by positivity
   have g:(choose (U+(m+1)) m:Q) =((m:Q)+1)*(choose (U+(m+1)+1) (m+1):Q) /
    (((U+(m+1):ℕ):Q)+1):=by field_simp;push_cast at hc ⊢;linarith [hc]
   have c:(choose (U+(m+1)) m:Q)/((m:Q)+1) =(choose (U+(m+1)+1) (m+1):Q) /(((U+(m+1):ℕ):Q)+1):=by
    field_simp;linarith [hc]
   have d:(choose (U+(m+1)+1) (m+1):Q) =(choose (U+(m+1)) m:Q)+(choose (U+(m+1)) (m+1):Q):=by
    exact_mod_cast cS (U+(m+1)) m
   linear_combination c+(1/(((U+(m+1):ℕ):Q)+1))*d
private lemma dl (d : ℕ) : ∑ j∈range (d/3+1),bN d j*(H j-H (d-j))=Gd d := by
 have h7:Gd d = -(3/2:Q)*∑ s∈Icc 1 d,(choose (2*s) s:Q)/(s:Q)*Ad (d-s):=by
  unfold Gd Ad
  have l:∑ k∈Icc 1 d,2*(choose (2*k) k:Q)*(H (2*k)-H k) =∑ s∈Icc 1 d,(choose (2*s) s:Q)/(s:Q) *
   ∑ m∈range (d-s+1),(choose (2*m) m:Q):=by
   simp_rw[←cU,mS]
   trans ∑ p∈(Icc 1 d).sigma (fun k=> Icc 1 k),(choose (2*p.2) p.2:Q)/(p.2:Q) *
    (choose (2*(p.1-p.2)) (p.1-p.2):Q)
   · rw[sum_sigma]
   · symm
     refine (sum_sigma (Icc 1 d) (fun s=> range (d-s+1)) (fun q=>(choose (2*q.1) q.1:Q)/(q.1:Q) *
      (choose (2*q.2) q.2:Q))).symm.trans ?_
     refine sJ (fun q _=>⟨q.1+q.2,q.1⟩) ?_ ?_ ?_ ?_
     · intro ⟨s,m⟩ h;simp only[mem_sigma,mI,mR] at h ⊢;omega
     · intro ⟨s1,m1⟩ _ ⟨s2,m2⟩ _ h;have h1:s1+m1=s2+m2:=cG Sigma.fst h
       have h2:s1=s2:=eq_of_heq (Sigma.mk.inj_iff.mp h).2;have h3:m1=m2:=by omega
       cases h2;cases h3;rfl
     · intro ⟨k,s⟩ h;simp only[mem_sigma,mI] at h;refine ⟨⟨s,k-s⟩,?_,?_⟩
       · simp only[mem_sigma,mI,mR];omega
       · have h8:s+(k-s)=k:=(by omega);simp only[h8]
     · intro ⟨s,m⟩ _;simp
  have t:∑ k∈Icc 1 d,(choose (2*k) k:Q)*(H k-H (2*k)) = -(1/2:Q)*∑ k∈Icc 1 d,
   2*(choose (2*k) k:Q)*(H (2*k)-H k):=by
   rw[mS];refine sC rfl fun k _=> by ring
  rw[t,l];ring
 rw[h7]
 have v : -(3/2:Q)*∑ s∈Icc 1 d,(choose (2*s) s:Q)/(s:Q)*Ad (d-s) = -∑ s∈Icc 1 d,
  (∑ i∈range (s/3+1),bN s i/((s:Q)-(i:Q))) *
  (∑ m∈range ((d-s)/3+1),bN (d-s) m):=by
  rw[mS,←sN];refine sC rfl fun s hs => ?_
  have h9:1≤ s:=(z1 hs).1;rw[em s h9,dH (d-s)];ring
 rw[v]
 have b:∑ s∈Icc 1 d,(∑ i∈range (s/3+1),bN s i/((s:Q)-(i:Q))) *(∑ m∈range ((d-s)/3+1),bN (d-s) m) =
  ∑ j∈range (d/3+1),(3:Q)^(d-3*j) *∑ i∈range (j+1),(choose (2*i) i*choose (2*(j-i)) (j-i):Q) *
   ∑ u∈range (d-3*j+1),(if i=0∧u=0 then 0 else
    (choose (u+2*i) (2*i):Q)/((u:Q)+2*(i:Q)) *(choose (d-3*j-u+2*(j-i)) (2*(j-i)):Q)):=by
  let S1:=(Icc 1 d).sigma fun s =>(range (s/3+1)).sigma fun _=> range ((d-s)/3+1)
  let S2:=(range (d/3+1)).sigma fun j =>
   (range (j+1)).sigma fun i =>(range (d-3*j+1)).filter fun u=>¬(i=0∧u=0)
  have hL:∑ s∈Icc 1 d,(∑ i∈range (s/3+1),bN s i/((s:Q)-(i:Q))) *
   (∑ m∈range ((d-s)/3+1),bN (d-s) m) =
   ∑ x∈S1,(bN x.1 x.2.1/((x.1:Q)-(x.2.1:Q))) *bN (d-x.1) x.2.2:=by
   simp_rw[Finset.sum_mul_sum,S1,sum_sigma]
  have hR:∑ j∈range (d/3+1),(3:Q)^(d-3*j) *∑ i∈range (j+1),
   (choose (2*i) i*choose (2*(j-i)) (j-i):Q) *
   ∑ u∈range (d-3*j+1),(if i=0∧u=0 then 0 else
    (choose (u+2*i) (2*i):Q)/((u:Q)+2*(i:Q)) *(choose (d-3*j-u+2*(j-i)) (2*(j-i)):Q)) =
   ∑ y∈S2,(3:Q)^(d-3*y.1) *((choose (2*y.2.1) y.2.1*choose (2*(y.1-y.2.1)) (y.1-y.2.1):Q) *
    ((choose (y.2.2+2*y.2.1) (2*y.2.1):Q) /((y.2.2:Q)+2*(y.2.1:Q)) *
     (choose (d-3*y.1-y.2.2+2*(y.1-y.2.1)) (2*(y.1-y.2.1)):Q))):=by
   simp only[S2,sum_sigma,sF,mS,mul_ite,m0]
   exact sC rfl fun j _=> sC rfl fun i _ =>
    sC rfl fun u _=> by split_ifs<;> rfl
  rw[hL,hR];refine sJ (fun x _=>⟨x.2.1+x.2.2,x.2.1,x.1-3*x.2.1⟩) ?_ ?_ ?_ ?_
  · intro ⟨s,i,m⟩ hx;simp only[S1,S2,mem_sigma,mI,mR,mF] at hx ⊢;omega
  · intro ⟨s1,i1,m1⟩ hx1 ⟨s2,i2,m2⟩ hx2 he;simp only[S1,mem_sigma,mI,mR] at hx1 hx2
    have h1:i1+m1=i2+m2:=cG Sigma.fst he
    have w:(⟨i1,s1-3*i1⟩:(_:ℕ) × ℕ)=⟨i2,s2-3*i2⟩ :=eq_of_heq (Sigma.mk.inj_iff.mp he).2
    have hi:i1=i2:=cG Sigma.fst w;subst hi
    have h3':s1-3*i1=s2-3*i1:=eq_of_heq (Sigma.mk.inj_iff.mp w).2;have hm:m1=m2:=by omega
    have hs:s1=s2:=(by omega);subst hm;subst hs;rfl
  · intro ⟨j,i,u⟩ hy;simp only[S1,S2,mem_sigma,mI,mR,mF] at hy ⊢;have z:1≤ 3*i+u:=by omega
    have h0:3*i+u≤ d:=(by omega);have n:i<(3*i+u)/3+1:=by omega
    have hA:j-i<(d-(3*i+u))/3+1:=(by omega);refine ⟨⟨3*i+u,i,j-i⟩,⟨⟨z,h0⟩,n,hA⟩,?_⟩
    have ha:i+(j-i)=j:=(by omega);have hb:3*i+u-3*i=u:=by omega
    simp only[ha,hb]
  · intro ⟨s,i,m⟩ hx;simp only[S1,mem_sigma,mI,mR] at hx;unfold bN;have h1:s-3*i+2*i=s-i:=by omega
    have h2:i+m-i=m:=(by omega);have h3:d-3*(i+m)-(s-3*i)+2*m=d-s-m:=by omega
    have h4:d-3*(i+m)=(s-3*i)+(d-s-3*m):=by omega
    have h5:((s-3*i:ℕ):Q)+2*(i:Q)=(s:Q)-(i:Q):=by rw[cB (by omega:3*i≤ s)];push_cast;ring
    rw[h1,h2,h3,h5,h4,pA];ring
 rw[b,←sN];refine sC rfl fun j hj => ?_
 have h3j:3*j≤ d:=(by simp at hj;omega);set U:=d-3*j
 have f:∑ i∈range (j+1),(choose (2*i) i*choose (2*(j-i)) (j-i):Q) *∑ u∈range (U+1),
  (if i=0∧u=0 then 0 else
   (choose (u+2*i) (2*i):Q)/((u:Q)+2*(i:Q)) *(choose (U-u+2*(j-i)) (2*(j-i)):Q)) =
  (choose (U+2*j) (2*j)*choose (2*j) j:Q) *(H (U+2*j)-H j):=by
  rw[rI,Finset.sum_eq_sum_Ico_succ_bot (by omega:0< j+1),zA,c6]
  have hB:(choose (2*0) 0*choose (2*(j-0)) (j-0):Q) *∑ u∈range (U+1),(if (0:ℕ)=0∧u=0 then 0 else
   (choose (u+2*0) (2*0):Q)/((u:Q)+2*((0:ℕ):Q)) *(choose (U-u+2*(j-0)) (2*(j-0)):Q)) =
   (choose (U+2*j) (2*j)*choose (2*j) j:Q) *(H (U+2*j)-H (2*j)):=by
   simp only[Nat.mul_zero,cR,Nat.sub_zero,cO,oM,true_and,a0,cZ]
   have c:∑ u∈range (U+1),(if u=0 then (0:Q) else 1/(u:Q)*(choose (U-u+2*j) (2*j):Q)) =
    ∑ u∈Icc 1 U,(choose (U-u+2*j) (2*j):Q)/(u:Q):=by
    rw[rI,Finset.sum_eq_sum_Ico_succ_bot (by omega:0< U+1),if_pos rfl,zA,zA,c6]
    refine sC rfl fun u hu => ?_
    rw[if_neg (by have:=(z1 hu).1;omega),oD,inv_mul_eq_div]
   have h6:∑ u∈range (U+1),(if u=0 then (0:Q) else (choose (U-u+2*j) (2*j):Q)/(u:Q)) =
    ∑ u∈Icc 1 U,(choose (U-u+2*j) (2*j):Q)/(u:Q):=by
    rw[←c];exact sC rfl fun u _=> by split_ifs<;> ring
   have e:∑ u∈range (U+1),(if u=0 then (0:Q) else
    1/(u:Q)*(choose (U-u+2*j) (2*j):Q)) =
    (choose (U+2*j) (2*j):Q)*(H (U+2*j)-H (2*j)):=by
    rw[c,ev (2*j) U]
   simp only[m0,a0];rw[e];ring
  have o:∑ i∈Icc 1 j,(choose (2*i) i*choose (2*(j-i)) (j-i):Q) *∑ u∈range (U+1),
   (if i=0∧u=0 then 0 else
    (choose (u+2*i) (2*i):Q)/((u:Q)+2*(i:Q)) *(choose (U-u+2*(j-i)) (2*(j-i)):Q)) =
   (choose (U+2*j) (2*j)*choose (2*j) j:Q) *(H (2*j)-H j):=by
   have r:∀ i∈Icc 1 j,(choose (2*i) i*choose (2*(j-i)) (j-i):Q) *∑ u∈range (U+1),
    (if i=0∧u=0 then 0 else
     (choose (u+2*i) (2*i):Q)/((u:Q)+2*(i:Q)) *(choose (U-u+2*(j-i)) (2*(j-i)):Q)) =
    ((choose (2*i) i:Q)/(i:Q)*(choose (2*(j-i)) (j-i):Q)) *
     ((1/2:Q)*(choose (U+2*j) (2*j):Q)):=by
    intro i hi;rcases z1 hi with ⟨hi1,hij⟩
    have g:∑ u∈range (U+1),(if i=0∧u=0 then (0:Q) else
     (choose (u+2*i) (2*i):Q)/((u:Q)+2*(i:Q)) *(choose (U-u+2*(j-i)) (2*(j-i)):Q)) =
     (1/(2*(i:Q)))*(choose (U+2*j) (2*j):Q):=by
     have hC:(∑ u∈range (U+1),(choose (u+(2*i-1)) (2*i-1):Q) *
      (choose (U-u+2*(j-i)) (2*(j-i)):Q)) =
      (choose (U+2*j) (2*j):Q):=by
      have:=eU (2*i-1) (2*(j-i)) U
      rw[show U+(2*i-1)+2*(j-i)+1=U+2*j by omega,show 2*i-1+2*(j-i)+1=2*j by omega] at this
      exact_mod_cast this
     rw[←hC,mS];refine sC rfl fun u _ => ?_
     rw[if_neg (by omega)]
     have hc:((2*i:ℕ):Q)*(choose (u+2*i) (2*i):Q) =
      ((u+2*i:ℕ):Q)*(choose (u+(2*i-1)) (2*i-1):Q):=by
      have h:=mC (u+(2*i-1)) (2*i-1)
      rw[show 2*i-1+1=2*i by omega,show u+(2*i-1)+1=u+2*i by omega,mK _ (2*i)] at h
      exact_mod_cast h.symm
     have hi0':(i:Q)≠0:=z5 (by omega);have hui:(u:Q)+2*(i:Q)≠0:=by positivity
     push_cast at hc ⊢;field_simp;linear_combination (choose (U-u+2*(j-i)) (2*(j-i)):Q)*hc
    rw[g];have hi0':(i:Q)≠0:=z5 (by omega);field_simp
   rw[sC rfl r,←sM,cU j];ring
  rw[hB,o];ring
 rw[f];unfold bN;rw[show U+2*j=d-j by omega];ring
private def dO (M : ℕ) : Q :=
  ∑ k∈Icc 1 M,(-1:Q)^(k-1)/(k:Q)^2
private def bI (M j : ℕ) : Q :=
  (-1:Q)^(M+j)*(choose M j*choose (M+j) j:Q)
private lemma d9 (M : ℕ) : ∀(f:Polynomial Q),f.natDegree≤ M → ∑ j∈range (M+1),
 (-1:Q)^(M+j)*(choose M j:Q)*f.eval (j:Q) = (M.factorial:Q)*f.coeff M := by
 induction M with
 | zero =>
  intro f hf;rw[Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hf)]
  simp
 | succ M ih =>
  intro f hf;let g:Polynomial Q:=f.comp (X+1)-f
  have d:∑ j∈range (M+2),(-1:Q)^(M+1+j)*(choose (M+1) j:Q)*f.eval (j:Q) =∑ j∈range (M+1),
   (-1:Q)^(M+j)*(choose M j:Q)*g.eval (j:Q):=by
   have h1:=sP (fun j=>(-1:Q)^(M+1+j)*(choose (M+1) j:Q)*f.eval (j:Q)) (M+1)
   simp only[a0,cR,cO,m1,cZ] at h1;rw[h1]
   have m:∀ j:ℕ,(choose (M+1) (j+1):Q) =(choose M j:Q)+(choose M (j+1):Q):=fun j=> by
    exact_mod_cast cS M j
   simp_rw[m,show ∀ j,M+1+(j+1)=M+j+2 by intro j;omega,show ∀ j,(-1:Q)^(M+j+2)=(-1:Q)^(M+j) by
    intro j;rw[pA];norm_num,
    mL,aM,sA]
   have h2:(∑ x∈range (M+1),(-1:Q)^(M+x)*(choose M (x+1):Q)*f.eval (((x+1:ℕ):Q))) +
    (-1:Q)^(M+1)*f.eval 0 =
    -∑ j∈range (M+1),(-1:Q)^(M+j)*(choose M j:Q)*f.eval (j:Q):=by
    have h3:=sP (fun j=>(-1:Q)^(M+j)*(choose M j:Q)*f.eval (j:Q)) (M+1);rw[sR,cD] at h3
    simp only[cZ,m0,zM,a0,cR,cO,m1] at h3;rw[h3,nA,←sN];congr 1
    · refine sC rfl fun x _=> by
       rw[show M+(x+1)=(M+x)+1 by omega,pS];ring
    · rw[pS];ring
   rw[aA,h2,←sE,←sB];refine sC rfl fun j _ => ?_
   simp only[g,Polynomial.eval_sub,Polynomial.eval_comp,pE,pY,Polynomial.eval_one,cA,cO];ring
  have c:∀ k:ℕ,M≤ k → g.coeff k=if k=M then ((M+1:ℕ):Q)*f.coeff (M+1) else 0:=by
   intro k hk
   have o:g=∑ i∈range (M+2),C (f.coeff i)*((X+1)^i-X^i):=by
    have n:f=∑ i∈range (M+2),C (f.coeff i)*X^i:=by
     ext r
     rw[Polynomial.finsetSum_coeff]
     simp only[Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,mul_ite,m1,m0];by_cases hr:r< M+2
     · rw[sum_eq_single r (fun b _ hbr=> if_neg hbr.symm)
        (fun h=> False.elim (h (z4 hr))),if_pos rfl]
     · rw[sZ fun b hb=> if_neg (by simp at hb;omega)]
       exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    simp only[g]
    conv_lhs => rw[n]
    simp[Polynomial.sum_comp,sum_sub_distrib,mul_sub]
   rw[o,Polynomial.finsetSum_coeff]
   have e:∀ i∈range (M+2),(C (f.coeff i)*((X+1)^i-X^i)).coeff k =
    if i=M+1∧k=M then ((M+1:ℕ):Q)*f.coeff (M+1) else 0:=by
    intro i hi
    rw[Polynomial.coeff_C_mul,Polynomial.coeff_sub,
     Polynomial.coeff_X_add_one_pow,Polynomial.coeff_X_pow]
    have q:i≤ M+1:=(by simp at hi;omega);by_cases hik:i=k
    · subst hik;simp[show ¬(i=M+1∧i=M) by omega]
    · rw[if_neg (Ne.symm hik),sZ2];by_cases hlt:i< k
      · rw[c0 hlt,cZ,m0,if_neg (by omega)]
      · have p:i=M+1∧k=M:=(by omega);rcases p with ⟨rfl,rfl⟩
        simp[Nat.choose_succ_self_right,mul_comm]
   rw[sC rfl e];by_cases hkM:k=M
   · subst hkM
     rw[if_pos rfl,sum_eq_single (k+1) (fun b _ hb=> if_neg fun h=> hb h.1)
      (fun h=> False.elim (h (z4 (by omega)))),
      if_pos ⟨rfl,rfl⟩]
   · rw[if_neg hkM,sZ fun b _=> if_neg fun h=> hkM h.2]
  have l:g.natDegree≤ M:=Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk=> by
   rw[c k (by omega),if_neg (by omega)]
  rw[d,ih g l,c M (le_refl M),if_pos rfl,fS];push_cast;ring
private lemma ej (M : ℕ) (t : Q) : ∑ j∈range (M+1), bI M j*∏ r∈Icc 1 M,(1+t/((j:Q)+(r:Q)))=1 := by
 let f:Polynomial Q :=C (1/(M.factorial:Q)) *∏ r∈Icc 1 M,(X+C ((r:Q)+t))
 have d:(∏ r∈Icc 1 M,(X+C ((r:Q)+t))).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun r _=> Polynomial.monic_X_add_C _
 have b:(∏ r∈Icc 1 M,(X+C ((r:Q)+t))).natDegree=M:=by
  rw[Polynomial.natDegree_prod_of_monic _ _ fun r _=> Polynomial.monic_X_add_C _]
  have h1:∀ r∈Icc 1 M,(X+C ((r:Q)+t)).natDegree=1:=fun r _ => Polynomial.natDegree_X_add_C _
  rw[sC rfl h1]
  simp
 have e:f.natDegree≤ M:=by
  refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
  rw[b]
 have c:f.coeff M=1/(M.factorial:Q):=by
  simp only[f,Polynomial.coeff_C_mul]
  have : (∏ r∈Icc 1 M,(X+C ((r:Q)+t))).coeff M=1:=by rw[←d.leadingCoeff,Polynomial.leadingCoeff,b]
  rw[this,m1]
 have i:=d9 M f e;rw[c,mul_one_div_cancel (z5 (fN M))] at i
 conv_rhs => rw[←i]
 refine sC rfl fun j _ => ?_
 unfold bI;simp only[f,Polynomial.eval_mul,pC,Polynomial.eval_prod,pE,pY]
 have m:(choose (M+j) j:Q) =(1/(M.factorial:Q))*∏ r∈Icc 1 M,((j:Q)+(r:Q)):=by
  have l:choose (M+j) j*M.factorial*j.factorial =(∏ r∈Icc 1 M,(j+r))*j.factorial:=by
   have h1:=cF (show j≤ M+j by omega);rw[show M+j-j=M by omega] at h1
   have h2:∀ k:ℕ,(∏ r∈Icc 1 k,(j+r))*j.factorial=(j+k).factorial:=by
    intro k
    induction k with
    | zero=> simp
    | succ k ihk => rw[pT (by omega),mR2,ihk,show j+(k+1)=(j+k)+1 by omega,fS,mK]
   rw[mR2,h1,h2 M,aK M j]
  have g:=Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos j) l
  have hq:(choose (M+j) j:Q)*(M.factorial:Q) =∏ r∈Icc 1 M,((j:Q)+(r:Q)):=by exact_mod_cast g
  have n:(M.factorial:Q)≠0:=z5 (fN M);field_simp;linarith
 have h:(∏ r∈Icc 1 M,((j:Q)+(r:Q))) *(∏ r∈Icc 1 M,(1+t/((j:Q)+(r:Q)))) =
  ∏ r∈Icc 1 M,((j:Q)+((r:Q)+t)):=by
  rw[←pD];refine pG rfl fun r hr => ?_
  have o:(j:Q)+(r:Q)≠0:=by
   have:=(z1 hr).1;have : (1:Q)≤(r:Q):=Nat.cast_le.mpr this;have : (0:Q)≤(j:Q):=Nat.cast_nonneg j
   linarith
  field_simp;ring
 rw[m]
 calc (-1:Q)^(M+j) *
       ((choose M j:Q) *(1/(M.factorial:Q)*∏ r∈Icc 1 M,((j:Q)+(r:Q)))) *
       ∏ r∈Icc 1 M,(1+t/((j:Q)+(r:Q)))
     = (-1:Q)^(M+j)*(choose M j:Q)*(1/(M.factorial:Q) *((∏ r∈Icc 1 M,((j:Q)+(r:Q))) *
           ∏ r∈Icc 1 M,(1+t/((j:Q)+(r:Q))))):=by ring
   _=_:=by rw[h]
private lemma dd {ι : Type*} (s : Finset ι) (c : ι → Q) :
 (∏ i∈s,(1+C (c i)*X)).coeff 0=1 ∧ (∏ i∈s,(1+C (c i)*X)).coeff 1=∑ i∈s,c i ∧
 2*(∏ i∈s,(1+C (c i)*X)).coeff 2 = (∑ i∈s,c i)^2-∑ i∈s,(c i)^2 := by
 classical
 induction s using Finset.induction_on with
 | empty =>
  simp only[Finset.prod_empty,sum_empty,Polynomial.coeff_one_zero,true_and]
  have h1:(1:Polynomial Q).coeff 1=0:=by rw[←Polynomial.C_1,Polynomial.coeff_C];simp
  have h2:(1:Polynomial Q).coeff 2=0:=(by rw[←Polynomial.C_1,Polynomial.coeff_C];simp);simp[h1,h2]
 | insert a s has ih =>
  rcases ih with ⟨h0,h1,h2⟩
  set P:=∏ i∈s,(1+C (c i)*X);have b:((1+C (c a)*X)*P).coeff 0=P.coeff 0:=by simp[add_mul,mul_assoc]
  have d:((1+C (c a)*X)*P).coeff 1 =P.coeff 1+c a*P.coeff 0:=by
   rw[aM,Polynomial.coeff_add,oM,mA,Polynomial.coeff_C_mul,mK X P,Polynomial.coeff_mul_X]
  have e:((1+C (c a)*X)*P).coeff 2 =P.coeff 2+c a*P.coeff 1:=by
   rw[aM,Polynomial.coeff_add,oM,mA,Polynomial.coeff_C_mul,
    mK X P,show (2:ℕ)=1+1 from rfl,Polynomial.coeff_mul_X]
  rw[Finset.prod_insert has,sI has,sI has];refine ⟨by rw[b,h0],by rw[d,h1,h0];ring,?_⟩
  rw[e,mL,h2,h1];ring
private lemma d4 (M : ℕ) :
 (∑ j∈range (M+1),bI M j=1) ∧ (∑ j∈range (M+1),bI M j*(H j-H (M+j))=0) ∧ (∑ j∈range (M+1),
 bI M j*((H j-H (M+j))^2+H2 j-H2 (M+j))=0) := by
 let Qp:Polynomial Q :=(∑ j∈range (M+1),C (bI M j) *∏ r∈Icc 1 M,(1+C (1/((j:Q)+(r:Q)))*X))-1
 have b:Qp=0:=by
  apply Polynomial.eq_zero_of_infinite_isRoot
  refine Set.infinite_of_injective_forall_mem (f:=fun n:ℕ=>(n:Q)) Nat.cast_injective fun n => ?_
  simp only[Qp,Polynomial.IsRoot.def,Polynomial.eval_sub,Polynomial.eval_one,
   Polynomial.eval_finsetSum,Polynomial.eval_mul,pC,
   Polynomial.eval_prod,pE,pY]
  have h:=ej M (n:Q)
  have l:(∑ x∈range (M+1),bI M x *∏ x_1∈Icc 1 M,(1+(1/((x:Q)+(x_1:Q)))*(n:Q))) =
   ∑ j∈range (M+1),bI M j *∏ r∈Icc 1 M,(1+(n:Q)/((j:Q)+(r:Q))) :=
   sC rfl fun j _=> cG _ (pG rfl fun r _=> by ring)
  change (∑ x∈range (M+1),bI M x *∏ x_1∈Icc 1 M,(1+1/((x:Q)+(x_1:Q))*(n:Q)))-1=0;rw[l,h,s0]
 have c:Qp.coeff 0=0:=(by rw[b];simp);have d:Qp.coeff 1=0:=by rw[b];simp
 have e:Qp.coeff 2=0:=by rw[b];simp
 simp only[Qp,Polynomial.coeff_sub,Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul,
  Polynomial.coeff_one] at c d e
 have g:∀(k j:ℕ),∑ r∈Icc 1 k,(1/((j:Q)+(r:Q))) =H (k+j)-H j:=fun k j=> by
  induction k with
  | zero=> simp
  | succ k ihk =>
   rw[sT (by omega),ihk,show k+1+j=(k+j)+1 by omega,ci];push_cast;ring
 have m:∀(k j:ℕ),∑ r∈Icc 1 k,(1/((j:Q)+(r:Q)))^2 =H2 (k+j)-H2 j:=fun k j=> by
  induction k with
  | zero=> simp
  | succ k ihk =>
   rw[sT (by omega),ihk,show k+1+j=(k+j)+1 by omega,dR];have q:(j:Q)+((k:Q)+1)≠0:=by positivity
   have p:(k:Q)+(j:Q)+1≠0:=(by positivity);push_cast;field_simp;ring
 refine ⟨?_,?_,?_⟩
 · have h:=c;simp only[(dd (Icc 1 M) _).1,m1,if_true] at h;linarith
 · have h:=d;simp only[(dd (Icc 1 M) _).2.1,g M,show ¬((1:ℕ)=0) by omega,if_false,sZ2] at h
   have : ∑ j∈range (M+1),bI M j*(H j-H (M+j)) = -∑ j∈range (M+1),bI M j*(H (M+j)-H j):=by
    rw[←sN];exact sC rfl fun j _=> by ring
   rw[this];linarith
 · have h:=e
   have h2:2*∑ j∈range (M+1),bI M j *(∏ r∈Icc 1 M,(1+C (1/((j:Q)+(r:Q)))*X)).coeff 2=0:=by
    simp only[show ¬((2:ℕ)=0) by omega,if_false,sZ2] at h;rw[h,m0]
   rw[mS] at h2
   have o:∀ j∈range (M+1),2*(bI M j*(∏ r∈Icc 1 M,(1+C (1/((j:Q)+(r:Q)))*X)).coeff 2) =
    bI M j*((H j-H (M+j))^2+H2 j-H2 (M+j)):=by
    intro j _;have i:=(dd (Icc 1 M) (fun r=> 1/((j:Q)+(r:Q)))).2.2;rw[g M j,m M j] at i
    linear_combination bI M j*i
   rwa[←sC rfl o]
private lemma e8 (M : ℕ) : ∑ j∈range (M+1),bI M j*H2 j=2*dO M := by
 induction M with
 | zero=> simp[H2,dO]
 | succ M ih =>
  have p:dO (M+1)=dO M+(-1:Q)^M/((M:Q)+1)^2:=by
   unfold dO;rw[sT (by omega)];simp only[aT];push_cast;rfl
  rw[p,mL,←ih]
  let h:ℕ→Q:=fun j =>
   if 1≤ j∧j≤ M+1 then
    2*(-1:Q)^(M+1+j) *(choose M (j-1)*choose (M+j) (j-1):Q)
   else 0
  have q:∀ j∈range (M+2),bI (M+1) j-(if j≤ M then bI M j else 0)=h j-h (j+1):=by
   intro j hj;have hjM:j≤ M+1:=by simp at hj;omega
   rcases j with _ | j
   · simp only[bI,h,zero_le,if_true,a0,cR,cO,m1,show ¬(1≤ 0) by omega,if_false,false_and,zA,
      le_refl,show 1≤ M+1 by omega,and_self,tsub_self,zero_sub]
     rw[pS (-1:Q) M,show M+1+1=M+2 by omega,pA];norm_num;ring
   · have hj1:h (j+1)=2*(-1:Q)^(M+1+(j+1)) *(choose M j*choose (M+(j+1)) j:Q):=by simp[h,hjM]
     by_cases hle:j+1≤ M
     · have hj2:h (j+2)=2*(-1:Q)^(M+1+(j+2)) *(choose M (j+1)*choose (M+(j+2)) (j+1):Q):=by
        simp[h,show 1≤ j+2 by omega,show j+2≤ M+1 by omega]
       rw[if_pos hle,hj1,hj2];unfold bI
       have i:(-1:Q)^(M+(j+1)) = -((-1:Q)^(M+1+(j+1))):=by
        rw[show M+1+(j+1)=(M+(j+1))+1 by omega,pS];ring
       have l:(-1:Q)^(M+1+(j+2)) = -((-1:Q)^(M+1+(j+1))):=by
        rw[show M+1+(j+2)=(M+1+(j+1))+1 by omega,pS];ring
       rw[i,l]
       have hc1:(choose (M+1) (j+1):Q) =(choose M j:Q)+(choose M (j+1):Q):=by
        exact_mod_cast cS M j
       have hc2:(choose (M+1+(j+1)) (j+1):Q) =
        (choose (M+(j+1)) j:Q)+(choose (M+(j+1)) (j+1):Q):=by
        rw[show M+1+(j+1)=(M+(j+1))+1 by omega];exact_mod_cast cS (M+(j+1)) j
       have y:(choose (M+(j+2)) (j+1):Q) =(choose (M+(j+1)) j:Q)+(choose (M+(j+1)) (j+1):Q):=by
        rw[show M+(j+2)=(M+(j+1))+1 by omega];exact_mod_cast cS (M+(j+1)) j
       have hma:M+(j+1)=M+j+1:=(by omega);have h7:M+(j+2)=M+j+2:=by omega
       have h8:M+1+(j+1)=M+j+2:=(by omega);have z:M+1+(j+1)=M+(j+2):=by omega
       have s:(choose (M+(j+1)) (j+1):Q)*((j:Q)+1) =(choose (M+(j+1)) j:Q)*((M:Q)+1):=by
        have h0:=Nat.choose_succ_right_eq (M+(j+1)) j;rw[show M+(j+1)-j=M+1 by omega] at h0
        exact_mod_cast h0
       have t:(choose M (j+1):Q)*((j:Q)+1) =(choose M j:Q)*((M:Q)-(j:Q)):=by
        have h0:=Nat.choose_succ_right_eq M j
        have hq:((choose M (j+1)*(j+1):ℕ):Q) =((choose M j*(M-j):ℕ):Q):=by exact_mod_cast h0
        rwa[cM,cM,cA,cO,cB (by omega:j≤ M)] at hq
       have n:(j:Q)+1≠0:=(by positivity);apply mul_right_cancel₀ n
       rw[z,hc1,y]
       linear_combination ((-1:Q)^(M+1+(j+1))*(choose M j:Q))*s -
        ((-1:Q)^(M+1+(j+1))*(choose (M+(j+1)) j:Q))*t
     · have heq:j=M:=(by omega);subst j;have hj2:h (M+2)=0:=by simp[h]
       rw[if_neg (by omega),hj1,hj2,sZ2];unfold bI;simp only[cE,cO,oM]
       have hc:(choose (M+1+(M+1)) (M+1):Q) =2*(choose (M+(M+1)) M:Q):=by
        rw[show M+1+(M+1)=(M+(M+1))+1 by omega,cS (M+(M+1)) M]
        have hs:choose (M+(M+1)) (M+1)=choose (M+(M+1)) M:=by
         rw[←cY (by omega:M≤ M+(M+1))];congr 1;omega
        rw[hs];push_cast;ring
       rw[hc];ring
  have h3:∑ j∈range (M+2),bI (M+1) j*H2 j -∑ j∈range (M+1),bI M j*H2 j =
   ∑ j∈range (M+1),h (j+1)/((j:Q)+1)^2:=by
   have u:∑ j∈range (M+1),bI M j*H2 j =∑ j∈range (M+2),(if j≤ M then bI M j else 0)*H2 j:=by
    rw[sR (f:=fun j=>(if j≤ M then bI M j else 0)*H2 j),if_neg (show ¬(M+1≤ M) by omega),zM,a0]
    symm;exact sC rfl fun j hj=> by rw[if_pos (by simp at hj;omega)]
   rw[u,←sB]
   have h4:∑ j∈range (M+2),(bI (M+1) j*H2 j-(if j≤ M then bI M j else 0)*H2 j) =
    (∑ j∈range (M+2),h j*H2 j) -
    (∑ j∈range (M+2),h (j+1)*H2 j):=by
    rw[←sB]
    refine sC rfl fun j hj=> by
     rw[←sub_mul,q j hj,sub_mul]
   rw[h4]
   have hA:∑ j∈range (M+2),h j*H2 j =∑ j∈range (M+1),h (j+1)*H2 (j+1):=by
    rw[sP];simp[fF]
   have hB:∑ j∈range (M+2),h (j+1)*H2 j =∑ j∈range (M+1),h (j+1)*H2 j:=by
    rw[sR];have : h (M+2)=0:=by simp[h]
    rw[this,zM,a0]
   rw[hA,hB,←sB];refine sC rfl fun j _=> by rw[dR];ring
  have h5:∑ j∈range (M+1),h (j+1)/((j:Q)+1)^2 =2*((-1:Q)^M/((M:Q)+1)^2):=by
   have e:∀ j∈range (M+1),h (j+1)/((j:Q)+1)^2 =(2/((M:Q)+1)^2) *
    ((-1:Q)^(M+1+(j+1))*(choose (M+1) (j+1):Q) *(choose (M+(j+1)) M:Q)):=by
    intro j hj;have hjM:j≤ M:=by simp at hj;omega
    simp only[h,show 1≤ j+1 by omega,show j+1≤ M+1 by omega,and_self,if_true,aT]
    have hc1:((M+1:ℕ):Q)*(choose M j:Q) =((j+1:ℕ):Q)*(choose (M+1) (j+1):Q):=by
     have h0:=mC M j;rw[mK _ (j+1)] at h0;exact_mod_cast h0
    have hc2:((j+1:ℕ):Q)*(choose (M+(j+1)) M:Q) =((M+1:ℕ):Q)*(choose (M+(j+1)) j:Q):=by
     have hs:choose (M+(j+1)) M=choose (M+(j+1)) (j+1):=by
      rw[←cY (by omega:j+1≤ M+(j+1))];congr 1;omega
     rw[hs];have h0:=bR (M+(j+1)) j
     have hq:((j+1:ℕ):Q)*(choose (M+(j+1)) (j+1):Q) =(((M+(j+1):ℕ):Q)-(j:Q)) *
      (choose (M+(j+1)) j:Q):=by exact_mod_cast h0
     push_cast at hq ⊢;linarith
    have hj1:(j:Q)+1≠0:=(by positivity);have hm1:(M:Q)+1≠0:=by positivity
    push_cast at hc1 hc2 ⊢;field_simp
    have c:((M:Q)+1)^2 *((choose M j:Q)*(choose (M+(j+1)) j:Q)) =((j:Q)+1)^2 *
     ((choose (M+1) (j+1):Q)*(choose (M+(j+1)) M:Q)):=by
     calc ((M:Q)+1)^2 *
           ((choose M j:Q)*(choose (M+(j+1)) j:Q))
         = (((M:Q)+1)*(choose M j:Q)) *(((M:Q)+1)*(choose (M+(j+1)) j:Q)):=by ring
       _=_:=by rw[hc1,←hc2];ring
    have hma:M+(j+1)=M+j+1:=(by omega);simp only[hma] at c ⊢;linear_combination c
   rw[sC rfl e,←mS];let P:Polynomial Q:=∏ r∈Icc 1 M,(X+C (r:Q))
   have o:P.natDegree≤ M+1:=by
    have : P.natDegree=M:=by
     rw[Polynomial.natDegree_prod_of_monic _ _ fun r _=> Polynomial.monic_X_add_C _]
     have h1:∀ r∈Icc 1 M,(X+C (r:Q)).natDegree=1:=fun r _ => Polynomial.natDegree_X_add_C _
     rw[sC rfl h1];simp
    omega
   have d:P.coeff (M+1)=0:=Polynomial.coeff_eq_zero_of_natDegree_lt (by
    have : P.natDegree=M:=by
     rw[Polynomial.natDegree_prod_of_monic _ _ fun r _=> Polynomial.monic_X_add_C _]
     have h1:∀ r∈Icc 1 M,(X+C (r:Q)).natDegree=1:=fun r _ => Polynomial.natDegree_X_add_C _
     rw[sC rfl h1];simp
    omega)
   have b:=d9 (M+1) P o;rw[d,m0] at b
   have g:∀ k:ℕ,P.eval (k:Q) =(M.factorial:Q)*(choose (M+k) M:Q):=fun k=> by
    simp only[P,Polynomial.eval_prod,pE,pY,pC]
    have v:(∏ r∈Icc 1 M,(k+r))*k.factorial =M.factorial*choose (M+k) M*k.factorial:=by
     have h1:=cF (show M≤ M+k by omega);rw[Nat.add_sub_cancel_left] at h1
     have h2:∀ m:ℕ,(∏ r∈Icc 1 m,(k+r))*k.factorial =(k+m).factorial:=fun m=> by
      induction m with
      | zero=> simp
      | succ m ihm => rw[pT (by omega),mR2,ihm,show k+(m+1)=(k+m)+1 by omega,fS,mK]
     rw[h2 M,aK k M,←h1];ring
    exact_mod_cast Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos k) v
   simp_rw[g] at b;rw[sP] at b;simp only[a0,cR,cO,m1,cE] at b
   have w:∑ j∈range (M+1),(-1:Q)^(M+1+(j+1))*(choose (M+1) (j+1):Q) *
    (choose (M+(j+1)) M:Q)=(-1:Q)^M:=by
    have h6:(M.factorial:Q)≠0:=z5 (fN M);apply mul_left_cancel₀ h6
    have x:(M.factorial:Q)*∑ j∈range (M+1),(-1:Q)^(M+1+(j+1))*(choose (M+1) (j+1):Q) *
     (choose (M+(j+1)) M:Q) =
     ∑ j∈range (M+1),(-1:Q)^(M+1+(j+1))*(choose (M+1) (j+1):Q) *
      ((M.factorial:Q)*(choose (M+(j+1)) M:Q)):=by
     rw[mS];refine sC rfl fun j _=> by ring
    rw[pS (-1:Q) M] at b;linarith [x,b]
   rw[w];ring
  linarith
private lemma d5 {p k : ℕ} (hp : p.Prime) (hk : k + 1 < p) : bq p (_root_.bernoulli k) := by
 induction k using Nat.strong_induction_on with
 | h k ih =>
  rcases k with _ | m
  · rw[_root_.bernoulli_zero];exact G hp 1
  · set k:=m+1;have hs:=_root_.sum_bernoulli (k+1);rw[if_neg (by omega:k+1≠1),sR] at hs
    have c:choose (k+1) k=k+1:=Nat.choose_succ_self_right k;rw[c] at hs
    have b:bq p (∑ i∈range k,(choose (k+1) i:Q)*_root_.bernoulli i) :=bU hp _ _ fun i hi =>
     V hp (G hp _) (ih i (z3 hi) (by simp at hi;omega))
    have d:_root_.bernoulli k = -(∑ i∈range k,(choose (k+1) i:Q)*_root_.bernoulli i) /
     ((k+1:ℕ):Q):=by
     have e:((k+1:ℕ):Q)≠0:=(by positivity);field_simp;linarith
    rw[d];exact be hp (bl b) (J (by omega) hk)
private lemma eF {p : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    {x : Q} (hx : bq p x) : bq p ((Polynomial.bernoulli (p - 2)).eval x) := by
 rw[Polynomial.bernoulli_def,Polynomial.eval_finsetSum];refine bU hp _ _ fun i hi => ?_
 simp only[Polynomial.eval_monomial];have b:i≤ p-2:=by simp at hi;omega
 exact V hp (V hp (d5 hp (by omega)) (G hp _)) (bc hp hx _)
private lemma fl {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) : bq p (B (p - 2)) := by
 unfold B;refine eF hp hp3 ?_
 simpa[one_div] using bb hp (ey hp3)
private lemma dm (n m : ℕ) (x : Q) :
 (Polynomial.bernoulli n).eval (x+(m:Q)) = (Polynomial.bernoulli n).eval x +
 (n:Q)*∑ j∈range m,(x+(j:Q))^(n-1) := by
 induction m with
 | zero=> simp
 | succ m ih =>
  rw[sR,mL,←aA,←ih,show x+((m+1:ℕ):Q)=1+(x+(m:Q)) by push_cast;ring,
   Polynomial.bernoulli_eval_one_add]
private lemma dj {p : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    {x y : Q} (hx : bq p x) (hy : bq p y) (hxy : RC p 1 x y) :
 RC p 1 ((Polynomial.bernoulli (p-2)).eval x) ((Polynomial.bernoulli (p-2)).eval y) := by
 rw[Polynomial.bernoulli_def,Polynomial.eval_finsetSum,Polynomial.eval_finsetSum]
 refine bD hp _ _ _ fun i hi => ?_
 simp only[Polynomial.eval_monomial];have c:i≤ p-2:=by simp at hi;omega
 refine bd hp (V hp (d5 hp (by omega)) (G hp _)) ?_
 have b:∀ m:ℕ,RC p 1 (x^m) (y^m):=fun m=> by
  induction m with
  | zero=> simpa using bo p 1 (1:Q)
  | succ m ihm =>
   rw[pS,pS];exact dg hp (bc hp hx m) hy ihm hxy
 exact b i
private lemma ee {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
 RC p 1 (H2 (p/3)) ((1/2:Q)*(jacobiSym (p:ℤ) 3:Q)*B (p-2)) := by
 let _:Fact p.Prime:=⟨hp⟩;set M:=p/3
 have l:Odd (p-2):=by
  rcases hp.odd_of_ne_two (by omega) with ⟨k,hk⟩
  exact ⟨k-1,by omega⟩
 have m:(Polynomial.bernoulli (p-2)).eval 0=0:=by
  rw[Polynomial.bernoulli_eval_zero];exact bernoulli_eq_zero_of_odd l (by omega)
 have o:(Polynomial.bernoulli (p-2)).eval (2/3) = -B (p-2):=by
  have:=Polynomial.bernoulli_eval_one_sub (p-2) (1/3)
  rw[l.neg_one_pow,show (1:Q)-1/3=2/3 by norm_num] at this;simpa[B] using this
 have c:bq p (1/3:Q):=by simpa[one_div] using bb hp (ey hp3)
 have d:bq p (2/3:Q) :=be (n:=3) hp (G hp 2) (J (by omega) hp3);have g:(3:Zp p)≠0:=bh (ey hp3)
 have i:(2:Zp p)≠0:=by simpa using bh (n:=2) (J (by omega) (by omega))
 have b:∀ u:Q,bq p u→bf p u≠0 →bf p (u^(p-3))=(bf p u^2)⁻¹:=by
  intro u hu huz;rw[bQ hp hu (p-3)];apply mul_left_cancel₀ (pN 2 huz)
  rw[mul_inv_cancel₀ (pN 2 huz),←pA,show 2+(p-3)=p-1 by omega];exact zP huz
 have f:bf p (H2 M)=∑ k∈Icc 1 M,((k:Zp p)^2)⁻¹:=by
  unfold H2;rw[b3 hp]
  · refine sC rfl fun k hk => ?_
    rcases z1 hk with ⟨h1,hkM⟩
    have s:¬(p∣k):=J h1 (by omega);have q:bq p ((k:Q)⁻¹):=bb hp s
    rw[oD,←iP,bQ hp q 2,b0 hp (G hp k) q,bm,iP]
  · intro k hk;rcases z1 hk with ⟨h1,hkM⟩
    simpa[one_div,inv_pow] using bc hp (bb hp (J h1 (by omega))) 2
 have e:bq p ((1/2:Q)*(jacobiSym (p:ℤ) 3:Q)*B (p-2)) :=V hp (V hp
  (by simpa[one_div] using bb (n:=2) hp (J (by omega) (by omega)))
  (bj hp _)) (fl hp hp3)
 rw[bG hp (ca hp (by omega)) e];rcases bS hp hp3 with ⟨hm1,hj1⟩ | ⟨hm2,hj2⟩
 · have hpM:p=3*M+1:=(by omega);have harg:(1/3:Q)+(M:Q)=(p:Q)/3:=by rw[hpM];push_cast;ring
   have hsh:=dm (p-2) M (1/3);rw[harg,show p-2-1=p-3 by omega] at hsh
   have hpd3:bq p ((p:Q)/3):=by simpa[div_eq_mul_inv] using V hp (G hp p) c
   have hcong:RC p 1 ((Polynomial.bernoulli (p-2)).eval ((p:Q)/3)) 0:=by
    rw[←m];refine dj hp hp3 hpd3 (dx p) ?_
    rw[show (p:Q)/3=(p:Q)^1*(1/3) by ring];exact Y hp 1 c
   have hsum_int:bq p (∑ j∈range M,((1/3:Q)+(j:Q))^(p-3)) :=bU hp _ _ fun j _ =>
    bc hp (bu hp c (G hp j)) (p-3)
   have hz0:bf p (B (p-2)) +bf p (((p-2:ℕ):Q)) *bf p (∑ j∈range M,((1/3:Q)+(j:Q))^(p-3))=0:=by
    have hlhs:bf p ((Polynomial.bernoulli (p-2)).eval ((p:Q)/3))=0 :=
     (b2 hp (bX hp hcong (dx p))).mpr hcong
    rw[hsh,b8 hp (by simpa[B] using fl hp hp3) (V hp (G hp _) hsum_int),
     bz hp (G hp _) hsum_int] at hlhs
    exact hlhs
   have hsz1:bf p (∑ j∈range M,((1/3:Q)+(j:Q))^(p-3)) =bf p (H2 M):=by
    rw[b3 hp _ _ fun j _ =>
     bc hp (bu hp c (G hp j)) (p-3),f]
    conv_lhs => rw[←sum_range_reflect]
    refine sJ (fun k _=> k+1) ?_ ?_ ?_ ?_
    · intro k hk;simp at hk ⊢;omega
    · intro _ _ _ _ h;omega
    · intro r hr;have:=z1 hr;exact ⟨r-1,z4 (by omega),by omega⟩
    · intro k hk;have hkM:k< M:=z3 hk;set j:=M-1-k
      have huj:bf p ((1/3:Q)+(j:Q)) = -((k+1:ℕ):Zp p):=by
       rw[b8 hp c (G hp j),oD,b0 hp (x:=(3:Q)) (bB hp 3) (by simpa[one_div] using c),
        show bf p (3:Q)=(3:Zp p) by simpa using bm p 3,
        bm]
       apply mul_left_cancel₀ g
       rw[mL,mul_inv_cancel₀ g];have hnat:(3*j+1)+3*(k+1)=p:=by omega
       have hz:((3*j+1:ℕ):Zp p)+((3*(k+1):ℕ):Zp p)=0:=by rw[←cA,hnat,ZMod.natCast_self]
       push_cast at hz ⊢;linear_combination hz
      have hknz : -((k+1:ℕ):Zp p)≠0 :=z8 (bh (J (by omega) (by omega)))
      rw[b _ (bu hp c (G hp j)) (huj ▸ hknz),huj,neg_sq]
   have hp2z:bf p (((p-2:ℕ):Q)) = -(2:Zp p):=by
    rw[bm];have : ((p-2:ℕ):Zp p)+((2:ℕ):Zp p)=0:=by rw[←cA,show p-2+2=p by omega,ZMod.natCast_self]
    push_cast at this;linear_combination this
   rw[hsz1,hp2z] at hz0
   have h2i:bq p ((2:Q)⁻¹):=by simpa using bb (n:=2) hp (J (by omega) (by omega))
   rw[hj1,iO,m1,oD,bz hp h2i (fl hp hp3),b0 hp (x:=(2:Q)) (bB hp 2) h2i,
    show bf p (2:Q)=(2:Zp p) by simpa using bm p 2]
   apply mul_left_cancel₀ i
   rw[←mA,mul_inv_cancel₀ i,oM];linear_combination -hz0
 · have hpM:p=3*M+2:=(by omega);have harg:(2/3:Q)+(M:Q)=(p:Q)/3:=by rw[hpM];push_cast;ring
   have hsh:=dm (p-2) M (2/3);rw[harg,o,show p-2-1=p-3 by omega] at hsh
   have hpd3:bq p ((p:Q)/3):=by simpa[div_eq_mul_inv] using V hp (G hp p) c
   have hcong:RC p 1 ((Polynomial.bernoulli (p-2)).eval ((p:Q)/3)) 0:=by
    rw[←m];refine dj hp hp3 hpd3 (dx p) ?_
    rw[show (p:Q)/3=(p:Q)^1*(1/3) by ring];exact Y hp 1 c
   have hsum_int:bq p (∑ j∈range M,((2/3:Q)+(j:Q))^(p-3)) :=bU hp _ _ fun j _ =>
    bc hp (bu hp d (G hp j)) (p-3)
   have hz0 : -bf p (B (p-2)) +bf p (((p-2:ℕ):Q)) *bf p (∑ j∈range M,((2/3:Q)+(j:Q))^(p-3))=0:=by
    have hlhs:bf p ((Polynomial.bernoulli (p-2)).eval ((p:Q)/3))=0 :=
     (b2 hp (bX hp hcong (dx p))).mpr hcong
    rw[hsh,b8 hp (bl (fl hp hp3)) (V hp (G hp _) hsum_int),b6,bz hp (G hp _) hsum_int] at hlhs
    exact hlhs
   have hsz1:bf p (∑ j∈range M,((2/3:Q)+(j:Q))^(p-3)) =bf p (H2 M):=by
    rw[b3 hp _ _ fun j _ =>
     bc hp (bu hp d (G hp j)) (p-3),f]
    conv_lhs => rw[←sum_range_reflect]
    refine sJ (fun k _=> k+1) ?_ ?_ ?_ ?_
    · intro k hk;simp at hk ⊢;omega
    · intro _ _ _ _ h;omega
    · intro r hr;have:=z1 hr;exact ⟨r-1,z4 (by omega),by omega⟩
    · intro k hk;have hkM:k< M:=z3 hk;set j:=M-1-k
      have huj:bf p ((2/3:Q)+(j:Q)) = -((k+1:ℕ):Zp p):=by
       rw[b8 hp d (G hp j),show (2/3:Q)=((2:ℕ):Q)/((3:ℕ):Q) by norm_num,bP hp (G hp 2) (ey hp3),
        bm,bm]
       apply mul_left_cancel₀ g
       rw[mL,mL2,show (3:Zp p)*((3:ℕ):Zp p)⁻¹=1 by
        push_cast;exact mul_inv_cancel₀ g,m1]
       have hnat:(3*j+2)+3*(k+1)=p:=by omega
       have hz:((3*j+2:ℕ):Zp p)+((3*(k+1):ℕ):Zp p)=0:=by rw[←cA,hnat,ZMod.natCast_self]
       push_cast at hz ⊢;linear_combination hz
      have hknz : -((k+1:ℕ):Zp p)≠0 :=z8 (bh (J (by omega) (by omega)))
      rw[b _ (bu hp d (G hp j)) (huj ▸ hknz),huj,neg_sq]
   have hp2z:bf p (((p-2:ℕ):Q)) = -(2:Zp p):=by
    rw[bm];have : ((p-2:ℕ):Zp p)+((2:ℕ):Zp p)=0:=by rw[←cA,show p-2+2=p by omega,ZMod.natCast_self]
    push_cast at this;linear_combination this
   rw[hsz1,hp2z] at hz0
   have h2i:bq p ((2:Q)⁻¹):=by simpa using bb (n:=2) hp (J (by omega) (by omega))
   rw[hj2,iC,iO,mul_neg_one,nK,b6,oD,bz hp h2i (fl hp hp3),show (2:Q)⁻¹=((2:ℕ):Q)⁻¹ by norm_num,
    b0 hp (G hp 2) (by simpa using h2i),bm]
   apply mul_left_cancel₀ i
   push_cast;rw[mZ,←mA,mul_inv_cancel₀ i,oM];linear_combination -hz0
private lemma b7 {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    {ι : Type*} (s : Finset ι) (c : ι → Q) (hc : ∀ i ∈ s, bq p (c i)) :
 RC p 3 (∏ i∈s,(1+(p:Q)*c i)) (1+(p:Q)*(∑ i∈s,c i) +
 (p:Q)^2/2*((∑ i∈s,c i)^2-∑ i∈s,(c i)^2)) := by
 classical
 have e:bq p ((2:Q)⁻¹):=by simpa using bb (n:=2) hp (J (by omega) hp2)
 induction s using Finset.induction_on with
 | empty=> simp[bo]
 | insert x s hxs ih =>
  have d:bq p (c x):=hc x (Finset.mem_insert_self x s)
  have b:∀ i∈s,bq p (c i):=fun i hi=> hc i (Finset.mem_insert_of_mem hi);set S1:=∑ i∈s,c i
  set S2:=∑ i∈s,(c i)^2;have f:bq p S1:=bU hp s c b
  have g:bq p S2:=bU hp s _ fun i hi=> bc hp (b i hi) 2;rw[Finset.prod_insert hxs,sI hxs,sI hxs]
  have h1:=bd hp (bu hp (bC hp) (V hp (G hp p) d)) (ih b);refine bg hp h1 ?_
  apply bi
  rw[show (1+(p:Q)*c x)*(1+(p:Q)*S1+(p:Q)^2/2*(S1^2-S2)) -
   (1+(p:Q)*(c x+S1)+(p:Q)^2/2*((c x+S1)^2-(c x^2+S2))) =
   (p:Q)^3*(c x*(S1^2-S2)*(2:Q)⁻¹) by ring]
  exact Y hp 3 (V hp (V hp d (bn hp (bc hp f 2) g)) e)
private lemma c3 {p k : ℕ} (hp : p.Prime) (hk1 : 1 ≤ k) (hkp : k < p) :
 RC p 2 (1/((p:Q)-(k:Q))) (-(1/(k:Q))-(p:Q)/(k:Q)^2) := by
 have c:¬(p∣k):=J hk1 hkp;have b:¬(p∣p-k):=J (k:=p-k) (by omega) (by omega)
 have f:(k:Q)≠0:=z5 (by omega)
 have e:(p:Q)-(k:Q)≠0:=(by have : (k:Q)<(p:Q):=Nat.cast_lt.mpr hkp;linarith);apply bi
 have d:1/((p:Q)-(k:Q))-(-(1/(k:Q))-(p:Q)/(k:Q)^2) =(p:Q)^2*((k:Q)⁻¹^2*((p-k:ℕ):Q)⁻¹):=by
  rw[cB (le_of_lt hkp)];field_simp;ring
 rw[d];exact Y hp 2 (V hp (bc hp (bb hp c) 2) (bb hp b))
private lemma cn {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) : RC p 1 (H2 (p-1)) 0 := by
 let _:Fact p.Prime:=⟨hp⟩;rw[←b2 hp (ca hp (by omega))];unfold H2
 rw[b3 hp _ _ fun k hk=> by
  rcases z1 hk with ⟨h1,hkp⟩
  simpa[one_div,inv_pow] using bc hp (bb hp (J h1 (by omega))) 2]
 have e:∑ k∈Icc 1 (p-1),bf p (1/(k:Q)^2) =∑ x:Zp p,(x^2)⁻¹:=by
  have h0:∑ x:Zp p,(x^2)⁻¹=∑ k∈range p,((k:Zp p)^2)⁻¹:=by
   rcases p with _ | p'
   · omega
   rw[←Fin.sum_univ_eq_sum_range (fun k:ℕ=>((k:Zp (p'+1))^2)⁻¹) (p'+1)]
   exact Fintype.sum_equiv (ZMod.finEquiv (p'+1)).toEquiv.symm (fun x:Zp (p'+1)=>(x^2)⁻¹)
    (fun i:Fin (p'+1)=>(((i:ℕ):Zp (p'+1))^2)⁻¹)
    fun x=> by
     change (x^2)⁻¹=(((ZMod.val x:ℕ):Zp (p'+1))^2)⁻¹;rw[ZMod.natCast_zmod_val]
  rw[h0,rI,Finset.sum_eq_sum_Ico_succ_bot (by omega:0< p),zA,dY (by omega)]
  simp only[cZ,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zW,inv_zero,zA]
  refine sC rfl fun k hk => ?_
  rcases z1 hk with ⟨h1,hkp⟩
  have f:=bb hp (J h1 (by omega));rw[oD,←iP,bQ hp f 2,b0 hp (G hp k) f,bm,iP]
 rw[e];have g:(2:Zp p)≠0:=by simpa using bh (n:=2) (J (by omega) (by omega))
 have h4:(3:Zp p)*∑ x:Zp p,(x^2)⁻¹=0:=by
  have b:((2:Zp p)^2)⁻¹*∑ x:Zp p,(x^2)⁻¹ =∑ x:Zp p,(x^2)⁻¹:=by
   rw[mS];refine Fintype.sum_equiv (Equiv.mulLeft₀ (2:Zp p) g) _ _ fun x => ?_
   rw[Equiv.mulLeft₀_apply,mP,vM]
  have c:=cG ((4:Zp p) * ·) b
  have d:(4:Zp p)*((2:Zp p)^2)⁻¹=1:=by
   rw[show (4:Zp p)=(2:Zp p)^2 by norm_num,mul_inv_cancel₀ (pN 2 g)]
  rw[←mA,d,oM] at c;linear_combination -c
 exact (z9 h4).resolve_left (bh (ey hp3))
private lemma cq {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) : RC p 2 (H (p-1)) 0 := by
 have h2:2*H (p-1)=(p:Q) *∑ k∈Icc 1 (p-1),1/((k:Q)*((p:Q)-(k:Q))):=by
  rw[cj]
  have d:∑ k∈Icc 1 (p-1),1/(k:Q) =∑ k∈Icc 1 (p-1),1/((p:Q)-(k:Q)):=by
   refine sJ (fun k _=> p-k) ?_ ?_ ?_ ?_
   · intro k hk;have:=z1 hk;simp;omega
   · intro k1 hk1 k2 hk2 h;have:=z1 hk1;have:=z1 hk2;omega
   · intro k hk;have:=z1 hk;refine ⟨p-k,by simp;omega,by omega⟩
   · intro k hk;rw[cB (by have:=z1 hk;omega)]
     congr 1;ring
  calc 2*∑ k∈Icc 1 (p-1),1/(k:Q)
      = (∑ k∈Icc 1 (p-1),1/(k:Q)) +(∑ k∈Icc 1 (p-1),1/((p:Q)-(k:Q))):=by rw[←d];ring
    _=∑ k∈Icc 1 (p-1),(p:Q)*(1/((k:Q)*((p:Q)-(k:Q)))):=by
        rw[←sA];refine sC rfl fun k hk => ?_
        rcases z1 hk with ⟨h1,hkp⟩
        have i:(k:Q)≠0:=z5 (by omega)
        have g:(p:Q)-(k:Q)≠0:=by have : (k:Q)<(p:Q):=Nat.cast_lt.mpr (by omega);linarith
        field_simp;ring
    _=_:=by rw[←mS]
 have c:RC p 1 (∑ k∈Icc 1 (p-1),1/((k:Q)*((p:Q)-(k:Q)))) (-H2 (p-1)):=by
  unfold H2;rw[←sN];refine bD hp _ _ _ fun k hk => ?_
  rcases z1 hk with ⟨h1,hkp⟩
  have hc:=bv (by omega:1≤ 2) (c3 hp h1 (by omega))
  have e:RC p 1 (1/((p:Q)-(k:Q))) (-(1/(k:Q))):=by
   refine bg hp hc ?_
   apply bi
   rw[show -(1/(k:Q))-(p:Q)/(k:Q)^2 - -(1/(k:Q)) =(p:Q)^1*(-((k:Q)⁻¹^2)) by ring]
   exact Y hp 1 (bl (bc hp (bb hp (J h1 (by omega))) 2))
  have hm:=bd hp (bb hp (J h1 (by omega))) e
  have hL:1/((k:Q)*((p:Q)-(k:Q))) =((k:Q)⁻¹)*(1/((p:Q)-(k:Q))):=by rw[oD,vM,oD]
  have hR : -(1/(k:Q)^2)=((k:Q)⁻¹)*(-(1/(k:Q))):=(by ring);rwa[hL,hR]
 have b:RC p 1 (∑ k∈Icc 1 (p-1),1/((k:Q)*((p:Q)-(k:Q)))) 0 :=
  bg hp c (by simpa using dv (cn hp hp3))
 have f:RC p 2 ((2:Q)*H (p-1)) ((2:Q)*0):=by
  rw[m0,h2];simpa using bt hp b
 exact cb hp (eR hp3) f
private lemma fA {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) : RC p 1 (H2 ((p-1)/2)) 0 := by
 set N:=(p-1)/2;have f:2*N=p-1:=by rcases hp.odd_of_ne_two (by omega) with ⟨k,hk⟩;omega
 have b:H2 (p-1) =H2 N+∑ k∈Icc 1 N,1/((p:Q)-(k:Q))^2:=by
  unfold H2;have h1:Icc 1 (p-1)=Icc 1 N∪Icc (N+1) (p-1):=by ext x;simp only[mI,mU];omega
  rw[h1,sU (z7 fun x h1 h2=> by
   simp at h1 h2;omega)]
  congr 1
  refine sJ (fun k _=> p-k) ?_ ?_ ?_ ?_
  · intro k hk;have:=z1 hk;simp;omega
  · intro k1 hk1 k2 hk2 h;have:=z1 hk1;have:=z1 hk2;omega
  · intro k hk;have:=z1 hk;refine ⟨p-k,by simp;omega,by omega⟩
  · intro k hk;rw[cB (by have:=z1 hk;omega)]
    congr 2;ring
 have h2:RC p 1 (H2 (p-1)) ((2:Q)*H2 N):=by
  rw[b,tM];refine br hp (bo p 1 _) ?_
  unfold H2;refine bD hp _ _ _ fun k hk => ?_
  rcases z1 hk with ⟨h1,hkN⟩
  apply bi
  have g:(k:Q)≠0:=z5 (by omega)
  have e:(p:Q)-(k:Q)≠0:=by have : (k:Q)<(p:Q):=Nat.cast_lt.mpr (by omega);linarith
  have d:1/((p:Q)-(k:Q))^2-1/(k:Q)^2 =(p:Q)^1*((2*(k:Q)-(p:Q))*(k:Q)⁻¹^2 *((p-k:ℕ):Q)⁻¹^2):=by
   rw[cB (by omega:k≤ p)];field_simp;ring
  rw[d]
  exact Y hp 1 (V hp (V hp (bn hp (V hp (G hp 2) (G hp k)) (G hp p))
   (bc hp (bb hp (J h1 (by omega))) 2))
   (bc hp (bb (n:=p-k) hp (J (by omega) (by omega))) 2))
 have h3:RC p 1 ((2:Q)*H2 N) ((2:Q)*0):=by
  rw[m0];exact bg hp (bV h2) (cn hp hp3)
 exact cb (c:=2) hp (J (by omega) (by omega)) (by simpa using h3)
private lemma fC {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) : RC p 1 (H2 (p/6)) (5*H2 (p/3)) := by
 set M:=p/3;set K:=p/6;have hKM:K=M/2:=by omega
 set N:=(p-1)/2;have q:p % 2=1:=hp.eq_two_or_odd.resolve_left (by omega)
 have r:p % 3≠0:=fun h=> by
  rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h) with h1 | h2<;> omega
 let S1:=(Icc 1 N).filter fun m=> m % 3=0
 let S2:=(Icc 1 N).filter fun m=> m % 3=p % 3
 let S3:=(Icc 1 N).filter fun m=> m % 3=(2*p) % 3
 have d:Icc 1 N=S1∪(S2∪S3):=by
  ext m
  simp only[S1,S2,S3,mU,mF];constructor
  · intro hm;have s:m % 3=0∨m % 3=1∨m % 3=2:=by omega
    rcases s with h | h | h
    · exact Or.inl ⟨hm,h⟩
    · exact Or.inr (by
       have h3p:p % 3=1∨p % 3=2:=by
        rcases bS hp hp3 with ⟨a,_⟩ | ⟨a,_⟩<;>[left;right]<;> exact a
       rcases h3p with hp1 | hp2
       · exact Or.inl ⟨hm,by omega⟩
       · exact Or.inr ⟨hm,by omega⟩)
    · exact Or.inr (by
       have h3p:p % 3=1∨p % 3=2:=by
        rcases bS hp hp3 with ⟨a,_⟩ | ⟨a,_⟩<;>[left;right]<;> exact a
       rcases h3p with hp1 | hp2
       · exact Or.inr ⟨hm,by omega⟩
       · exact Or.inl ⟨hm,by omega⟩)
  · rintro (⟨hm,_⟩ | ⟨hm,_⟩ | ⟨hm,_⟩)<;> exact hm
 have e:Disjoint S1 (S2∪S3):=z7 fun m h1 h23=> by
  simp only[S1,S2,S3,mU,mF] at h1 h23;omega
 have l:Disjoint S2 S3:=z7 fun m h2 h3=> by
  simp only[S2,S3,mF] at h2 h3;omega
 have f:H2 N=(∑ m∈S1,1/(m:Q)^2)+(∑ m∈S2,1/(m:Q)^2) +(∑ m∈S3,1/(m:Q)^2):=by
  unfold H2;rw[d,sU e,sU l,aA]
 have t:∑ m∈S1,1/(m:Q)^2=(1/9:Q)*H2 K:=by
  unfold H2;rw[mS];symm
  refine sJ (fun i _=> 3*i) ?_ ?_ ?_ ?_
  · intro i hi;have:=z1 hi;simp only[S1,mF,mI];omega
  · intro _ _ _ _ h;omega
  · intro m hm;simp only[S1,mF,mI] at hm;refine ⟨m/3,by simp only[mI];omega,by omega⟩
  · intro i _;push_cast;ring
 have v:RC p 1 (∑ m∈S2,1/(m:Q)^2) ((1/9:Q)*(H2 M-H2 K)):=by
  have g:H2 M-H2 K=∑ i∈Icc (K+1) M,1/(i:Q)^2:=by
   unfold H2;have hu:Icc 1 M=Icc 1 K∪Icc (K+1) M:=by ext x;simp only[mI,mU];omega
   rw[hu,sU (z7 fun x a b=> by simp at a b;omega)]
   ring
  rw[g,mS]
  have hbij:∑ m∈S2,1/(m:Q)^2 =∑ i∈Icc (K+1) M,1/((p-3*i:ℕ):Q)^2:=by
   symm
   refine sJ (fun i _=> p-3*i) ?_ ?_ ?_ ?_
   · intro i hi;have:=z1 hi;simp only[S2,mF,mI];omega
   · intro i1 hi1 i2 hi2 h;have:=z1 hi1;have:=z1 hi2;omega
   · intro m hm;simp only[S2,mF,mI] at hm;refine ⟨(p-m)/3,by simp only[mI];omega,by omega⟩
   · intro _ _;rfl
  rw[hbij];refine bD hp _ _ _ fun i hi => ?_
  rcases z1 hi with ⟨h1,hiM⟩
  apply bi
  have hnd1:¬(p∣p-3*i):=J (k:=p-3*i) (by omega) (by omega)
  have hnd2:¬(p∣3*i):=J (k:=3*i) (by omega) (by omega);have h1':((p-3*i:ℕ):Q)≠0:=z5 (by omega)
  have h2':(i:Q)≠0:=z5 (by omega)
  have hid:1/((p-3*i:ℕ):Q)^2-(1/9:Q)*(1/(i:Q)^2) =(p:Q)^1*((6*(i:Q)-(p:Q))*((p-3*i:ℕ):Q)⁻¹^2 *
   ((3*i:ℕ):Q)⁻¹^2):=by
   have h7:(p:Q)-3*(i:Q)≠0:=by
    have : ((p-3*i:ℕ):Q)=(p:Q)-3*(i:Q):=(by rw[cB (show 3*i≤ p by omega)];push_cast;rfl);rwa[←this]
   rw[cB (by omega:3*i≤ p)];push_cast;field_simp;ring
  rw[hid]
  exact Y hp 1 (V hp (V hp (bn hp (V hp (G hp 6) (G hp i)) (G hp p)) (bc hp (bb hp hnd1) 2))
   (bc hp (bb hp hnd2) 2))
 have w:RC p 1 (∑ m∈S3,1/(m:Q)^2) ((4/9:Q)*(H2 M-(1/4:Q)*H2 K)):=by
  let Sodd:=(Icc 1 M).filter fun u=> u % 2=1
  have c:H2 M-(1/4:Q)*H2 K=∑ u∈Sodd,1/(u:Q)^2:=by
   let Seven:=(Icc 1 M).filter fun u=> u % 2=0
   have hu:Icc 1 M=Seven∪Sodd:=by
    ext u;simp only[Seven,Sodd,mU,mF]
    exact ⟨fun h=> if he:u % 2=0 then Or.inl ⟨h,he⟩ else Or.inr ⟨h,by omega⟩,
     fun h=> h.elim And.left And.left⟩
   have hd:Disjoint Seven Sodd:=z7 fun u a b=> by
    simp only[Seven,Sodd,mF] at a b;omega
   have y:∑ u∈Seven,1/(u:Q)^2=(1/4:Q)*H2 K:=by
    unfold H2;rw[mS];symm
    refine sJ (fun i _=> 2*i) ?_ ?_ ?_ ?_
    · intro i hi;have:=z1 hi;simp only[Seven,mF,mI];omega
    · intro _ _ _ _ h;omega
    · intro u hu;simp only[Seven,mF,mI] at hu;refine ⟨u/2,by simp only[mI];omega,by omega⟩
    · intro i _;push_cast;ring
   unfold H2;rw[hu,sU hd,y];unfold H2;simp only[oD];ring
  rw[c,mS]
  have hbij:∑ m∈S3,1/(m:Q)^2 =∑ u∈Sodd,1/(((p-3*u)/2:ℕ):Q)^2:=by
   symm
   refine sJ (fun u _=>(p-3*u)/2) ?_ ?_ ?_ ?_
   · intro u hu;simp only[Sodd,S3,mF,mI] at hu ⊢;omega
   · intro u1 hu1 u2 hu2 h;simp only[Sodd,mF,mI] at hu1 hu2;omega
   · intro m hm;simp only[S3,Sodd,mF,mI] at hm ⊢;refine ⟨(p-2*m)/3,by omega,by omega⟩
   · intro _ _;rfl
  rw[hbij];refine bD hp _ _ _ fun u hu => ?_
  simp only[Sodd,mF,mI] at hu;set m:=(p-3*u)/2;have z:2*m=p-3*u:=by omega
  have hnd1:¬(p∣m):=J (k:=m) (by omega) (by omega)
  have hnd2:¬(p∣3*u):=J (k:=3*u) (by omega) (by omega);have hm0:(m:Q)≠0:=z5 (by omega)
  have hu0:(u:Q)≠0:=z5 (by omega)
  have n:2*(m:Q)=(p:Q)-3*(u:Q):=by
   have : ((2*m:ℕ):Q)=((p-3*u:ℕ):Q):=(by exact_mod_cast z);rw[cB (by omega:3*u≤ p)] at this
   push_cast at this;linarith
  apply bi
  have hid:1/(m:Q)^2-(4/9:Q)*(1/(u:Q)^2) =(p:Q)^1*((6*(u:Q)-(p:Q))*(m:Q)⁻¹^2 *((3*u:ℕ):Q)⁻¹^2):=by
   push_cast;field_simp
   have h0:(m:Q)^2=((p:Q)-3*(u:Q))^2/4:=by linear_combination (1/4)*(2*(m:Q)+(p:Q)-3*(u:Q))*n
   rw[h0];ring
  rw[hid]
  exact Y hp 1 (V hp (V hp (bn hp (V hp (G hp 6) (G hp u)) (G hp p)) (bc hp (bb hp hnd1) 2))
   (bc hp (bb hp hnd2) 2))
 have o:RC p 1 (H2 N) ((5/9:Q)*H2 M-(1/9:Q)*H2 K):=by
  rw[f];have h4:RC p 1 (∑ m∈S1,1/(m:Q)^2) ((1/9:Q)*H2 K):=by rw[t];exact bo p 1 _
  have h5:=br hp (br hp h4 v) w;refine bg hp h5 ?_
  convert bo p 1 ((5/9:Q)*H2 M-(1/9:Q)*H2 K) using 2;ring
 have j:RC p 1 ((5/9:Q)*H2 M-(1/9:Q)*H2 K) 0 :=bg hp (bV o) (fA hp hp3);have h9:=bd hp (G hp 9) j
 have h6:RC p 1 (5*H2 M-H2 K) 0:=by
  convert h9 using 1<;> ring
 exact bV (bi h6)
private lemma e7 {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) : RC p 1 (dO (p/3)) (-(3/2:Q)*H2 (p/3)) := by
 have b:∀ M:ℕ,dO M=H2 M-(1/2:Q)*H2 (M/2):=fun M=> by
  induction M with
  | zero=> simp[dO,H2]
  | succ M ih =>
   have ha:dO (M+1)=dO M+(-1:Q)^M/((M:Q)+1)^2:=by
    unfold dO;rw[sT (by omega)];simp only[aT];push_cast;rfl
   rw[ha,dR,ih];rcases Nat.even_or_odd M with ⟨k,hk⟩ | ⟨k,hk⟩
   · have hd:(M+1)/2=M/2:=(by omega);have he:Even M:=⟨k,hk⟩;rw[hd,he.neg_one_pow];ring
   · have hd:(M+1)/2=M/2+1:=(by omega);have ho:Odd M:=⟨k,hk⟩;have c:M/2=k:=by omega
     rw[hd,dR,ho.neg_one_pow,c,hk];have e:(k:Q)+1≠0:=by positivity
     have d:((2*k+1:ℕ):Q)+1=2*((k:Q)+1):=(by push_cast;ring);rw[d];field_simp;ring
 rw[b (p/3),show p/3/2=p/6 by omega]
 have h1:=bJ hp (bo p 1 (H2 (p/3))) (bd hp (show bq p (1/2:Q) by
  simpa using be (n:=2) hp (bC hp) (J (by omega) (by omega)))
  (fC hp hp3))
 convert h1 using 1
 ring
private lemma dA {p b : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hb1 : 1 ≤ b) (hbp : b < p) :
 RC p 2 (fQ p b) ((∑ k∈Icc 1 (p-1),((b*k/p:ℕ):Q)/((b*k % p:ℕ):Q)) + ((p:Q)/2) *
 ((∑ k∈Icc 1 (p-1), ((b*k/p:ℕ):Q)/((b*k % p:ℕ):Q))^2 - ∑ k∈Icc 1 (p-1),
 (((b*k/p:ℕ):Q)/((b*k % p:ℕ):Q))^2)) := by
 have d:∀ k∈Icc 1 (p-1),1≤ b*k % p∧b*k % p< p:=by
  intro k hk;rcases z1 hk with ⟨h1,l⟩
  refine ⟨?_,Nat.mod_lt _ hp.pos⟩
  by_contra h0
  have hd:p∣b*k:=Nat.dvd_of_mod_eq_zero (by omega);rcases hp.dvd_mul.mp hd with hdb | hdk
  · exact J hb1 hbp hdb
  · exact J h1 (by omega) hdk
 have e:∏ k∈Icc 1 (p-1),(b*k % p) =∏ r∈Icc 1 (p-1),r:=by
  refine prod_bij (fun k _=> b*k % p) ?_ ?_ ?_ ?_
  · intro k hk;exact z2 ⟨(d k hk).1,by have:=(d k hk).2;omega⟩
  · intro k1 i k2 hk2 heq;rcases z1 i with ⟨h1a,h1b⟩
    rcases z1 hk2 with ⟨h2a,h2b⟩
    let _:Fact p.Prime:=⟨hp⟩
    have hz:((b*k1:ℕ):Zp p)=((b*k2:ℕ):Zp p):=by
     exact ZMod.val_injective p (by rw[ZMod.val_natCast,ZMod.val_natCast];exact heq)
    push_cast at hz;have hkz:=mul_left_cancel₀ (bh (J hb1 hbp)) hz;have hv:=cG ZMod.val hkz
    rwa[ZMod.val_natCast_of_lt (by omega),ZMod.val_natCast_of_lt (by omega)] at hv
  · intro r hr;let _:Fact p.Prime:=⟨hp⟩;rcases z1 hr with ⟨hr1,hrp⟩
    let k:=((b:Zp p)⁻¹*(r:Zp p)).val;have hkz:(k:Zp p)=(b:Zp p)⁻¹*(r:Zp p):=ZMod.natCast_zmod_val _
    have j:(k:Zp p)≠0:=by
     rw[hkz];exact mN (iN (bh (J hb1 hbp))) (bh (J hr1 (by omega)))
    have i:1≤ k:=Nat.one_le_iff_ne_zero.mpr fun h0=> by
     have : ((k:ℕ):Zp p)=0:=(by simp[h0]);exact j (by simpa[k] using this)
    have l:k≤ p-1:=(by have:=ZMod.val_lt ((b:Zp p)⁻¹*(r:Zp p));omega);refine ⟨k,z2 ⟨i,l⟩,?_⟩
    have n:((b*k:ℕ):Zp p)=(r:Zp p):=by push_cast;rw[hkz,←mA,mul_inv_cancel₀ (bh (J hb1 hbp)),oM]
    have hv:=cG ZMod.val n;rwa[ZMod.val_natCast,ZMod.val_natCast_of_lt (by omega)] at hv
  · intro _ _;rfl
 have f:(b:Q)^(p-1) =∏ k∈Icc 1 (p-1),(1+(p:Q)*(((b*k/p:ℕ):Q)/((b*k % p:ℕ):Q))):=by
  have g:(∏ r∈Icc 1 (p-1),(r:Q))≠0 :=Finset.prod_ne_zero_iff.mpr fun r hr =>
   z5 (by have:=(z1 hr).1;omega)
  apply mul_right_cancel₀ g
  have o:∏ r∈Icc 1 (p-1),(r:Q) =∏ k∈Icc 1 (p-1),((b*k % p:ℕ):Q):=by
   simpa[Nat.cast_prod] using cG (Nat.cast (R:=Q)) e.symm
  calc (b:Q)^(p-1)*∏ r∈Icc 1 (p-1),(r:Q)
      = ∏ k∈Icc 1 (p-1),((b:Q)*(k:Q)):=by
          rw[pD,prod_const,Nat.card_Icc,show p-1+1-1=p-1 by omega]
    _=∏ k∈Icc 1 (p-1),
          ((1+(p:Q)*(((b*k/p:ℕ):Q)/((b*k % p:ℕ):Q))) *((b*k % p:ℕ):Q)):=by
          refine pG rfl fun k hk => ?_
          have t:((b*k % p:ℕ):Q)≠0 :=z5 (by have:=(d k hk).1;omega)
          have q:p*(b*k/p)+b*k % p=b*k:=Nat.div_add_mod (b*k) p
          have s:(p:Q)*((b*k/p:ℕ):Q)+((b*k % p:ℕ):Q) =(b:Q)*(k:Q):=(by exact_mod_cast q);field_simp
          linarith
    _=_:=by rw[pD,←o]
 let c:ℕ→Q:=fun k=>((b*k/p:ℕ):Q)/((b*k % p:ℕ):Q)
 have hc:∀ k∈Icc 1 (p-1),bq p (c k):=fun k hk=> by
  rcases d k hk with ⟨h1,hlt⟩
  exact be hp (G hp _) (J h1 hlt)
 have h:=b7 hp (by omega) (Icc 1 (p-1)) c hc;rw[←f,bA b hp] at h;have m:=bJ hp h (bo p 3 1)
 refine c2 hp ?_
 convert m using 1<;> ring
private lemma dG {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
 RC p 2 (H ((p-1)/2)) (-2*fQ p 2+(p:Q)*fQ p 2^2) := by
 set N:=(p-1)/2;have y:p % 2=1:=hp.eq_two_or_odd.resolve_left (by omega)
 have d:=dA (p:=p) (b:=2) hp hp3 (by omega) (by omega)
 set S1:=∑ k∈Icc 1 (p-1),((2*k/p:ℕ):Q)/((2*k % p:ℕ):Q)
 set S2:=∑ k∈Icc 1 (p-1),(((2*k/p:ℕ):Q)/((2*k % p:ℕ):Q))^2
 have m:S1=H (p-1)-(1/2:Q)*H N:=by
  have hsplit:Icc 1 (p-1)=Icc 1 N∪Icc (N+1) (p-1):=by ext x;simp only[mI,mU];omega
  have u:S1=∑ k∈Icc (N+1) (p-1),1/((2*k-p:ℕ):Q):=by
   simp only[S1];rw[hsplit,sU (z7 fun x a b=> by simp at a b;omega)]
   have h0:∑ k∈Icc 1 N,((2*k/p:ℕ):Q)/((2*k % p:ℕ):Q)=0 :=sZ fun k hk=> by
    have:=z1 hk;rw[Nat.div_eq_zero_iff.mpr (Or.inr (by omega))];simp
   rw[h0,zA];refine sC rfl fun k hk => ?_
   rcases z1 hk with ⟨hk1,hk2⟩
   have hd:2*k/p=1:=Nat.div_eq_of_lt_le (by omega) (by omega)
   have hm:2*k % p=2*k-p:=(by have:=Nat.div_add_mod (2*k) p;rw[hd] at this;omega);rw[hd,hm];simp
  have e:H (p-1)-(1/2:Q)*H N =∑ k∈Icc (N+1) (p-1),1/((2*k-p:ℕ):Q):=by
   rw[cj,cj];let Sev:=(Icc 1 (p-1)).filter fun r=> r % 2=0
   let Sod:=(Icc 1 (p-1)).filter fun r=> r % 2=1
   have hu:Icc 1 (p-1)=Sev∪Sod:=by
    ext r;simp only[Sev,Sod,mU,mF]
    exact ⟨fun h=> if he:r % 2=0 then Or.inl ⟨h,he⟩ else Or.inr ⟨h,by omega⟩,
     fun h=> h.elim And.left And.left⟩
   have hd:Disjoint Sev Sod:=z7 fun r a b=> by
    simp only[Sev,Sod,mF] at a b;omega
   have hev:∑ r∈Sev,1/(r:Q)=(1/2:Q)*∑ j∈Icc 1 N,1/(j:Q):=by
    rw[mS];symm
    refine sJ (fun j _=> 2*j) ?_ ?_ ?_ ?_
    · intro j hj;have:=z1 hj;simp only[Sev,mF,mI];omega
    · intro _ _ _ _ h;omega
    · intro r hr;simp only[Sev,mF,mI] at hr;refine ⟨r/2,by simp only[mI];omega,by omega⟩
    · intro j _;push_cast;ring
   have hod:∑ r∈Sod,1/(r:Q) =∑ k∈Icc (N+1) (p-1),1/((2*k-p:ℕ):Q):=by
    symm
    refine sJ (fun k _=> 2*k-p) ?_ ?_ ?_ ?_
    · intro k hk;have:=z1 hk;simp only[Sod,mF,mI];omega
    · intro k1 hk1 k2 hk2 h;have:=z1 hk1;have:=z1 hk2;omega
    · intro r hr;simp only[Sod,mF,mI] at hr;refine ⟨(p+r)/2,by simp only[mI];omega,by omega⟩
    · intro _ _;rfl
   rw[hu,sU hd,hev,hod];ring
  rw[u,e]
 have o:S2=H2 (p-1)-(1/4:Q)*H2 N:=by
  have hsplit:Icc 1 (p-1)=Icc 1 N∪Icc (N+1) (p-1):=by ext x;simp only[mI,mU];omega
  have v:S2=∑ k∈Icc (N+1) (p-1),1/((2*k-p:ℕ):Q)^2:=by
   simp only[S2];rw[hsplit,sU (z7 fun x a b=> by simp at a b;omega)]
   have h0:∑ k∈Icc 1 N,(((2*k/p:ℕ):Q)/((2*k % p:ℕ):Q))^2=0 :=sZ fun k hk=> by
    have:=z1 hk;rw[Nat.div_eq_zero_iff.mpr (Or.inr (by omega))];simp
   rw[h0,zA];refine sC rfl fun k hk => ?_
   rcases z1 hk with ⟨hk1,hk2⟩
   have hd:2*k/p=1:=Nat.div_eq_of_lt_le (by omega) (by omega)
   have hm:2*k % p=2*k-p:=(by have:=Nat.div_add_mod (2*k) p;rw[hd] at this;omega);rw[hd,hm];simp
  rw[v];unfold H2;let Sev:=(Icc 1 (p-1)).filter fun r=> r % 2=0
  let Sod:=(Icc 1 (p-1)).filter fun r=> r % 2=1
  have hu:Icc 1 (p-1)=Sev∪Sod:=by
   ext r;simp only[Sev,Sod,mU,mF]
   exact ⟨fun h=> if he:r % 2=0 then Or.inl ⟨h,he⟩ else Or.inr ⟨h,by omega⟩,
    fun h=> h.elim And.left And.left⟩
  have hd:Disjoint Sev Sod:=z7 fun r a b=> by
   simp only[Sev,Sod,mF] at a b;omega
  have hev:∑ r∈Sev,1/(r:Q)^2 =(1/4:Q)*∑ j∈Icc 1 N,1/(j:Q)^2:=by
   rw[mS];symm
   refine sJ (fun j _=> 2*j) ?_ ?_ ?_ ?_
   · intro j hj;have:=z1 hj;simp only[Sev,mF,mI];omega
   · intro _ _ _ _ h;omega
   · intro r hr;simp only[Sev,mF,mI] at hr;refine ⟨r/2,by simp only[mI];omega,by omega⟩
   · intro j _;push_cast;ring
  have hod:∑ r∈Sod,1/(r:Q)^2 =∑ k∈Icc (N+1) (p-1),1/((2*k-p:ℕ):Q)^2:=by
   symm
   refine sJ (fun k _=> 2*k-p) ?_ ?_ ?_ ?_
   · intro k hk;have:=z1 hk;simp only[Sod,mF,mI];omega
   · intro k1 hk1 k2 hk2 h;have:=z1 hk1;have:=z1 hk2;omega
   · intro r hr;simp only[Sod,mF,mI] at hr;refine ⟨(p+r)/2,by simp only[mI];omega,by omega⟩
   · intro _ _;rfl
  rw[hu,sU hd,hev,hod];ring
 have f:RC p 2 S1 (-(1/2:Q)*H N):=by
  rw[m];simpa[sub_eq_add_neg] using bJ hp (cq hp hp3) (bo p 2 ((1/2:Q)*H N))
 have g:RC p 1 S2 0:=by
  rw[o]
  simpa using bJ hp (cn hp hp3) (bd hp (show bq p (1/4:Q) by
   simpa using be (n:=4) hp (bC hp) (J (by omega) (by omega))) (fA hp hp3))
 have q:bq p ((2:Q)⁻¹):=by simpa using bb (n:=2) hp (J (by omega) (by omega))
 have z:bq p (fQ p 2) :=bK hp (J (by omega) (by omega))
 have c:bq p S1 :=bX hp f (V hp (by simpa[one_div] using bl q) (bH hp (by omega)))
 have i:RC p 1 S1 (fQ p 2):=by
  have h1:=bv (by omega:1≤ 2) d;refine bV (bg hp h1 ?_)
  apply bi
  have l:bq p S2:=bX hp g (dx p)
  rw[show S1+(p:Q)/2*(S1^2-S2)-S1 =(p:Q)^1*((2:Q)⁻¹*(S1^2-S2)) by ring]
  exact Y hp 1 (V hp q (bn hp (bc hp c 2) l))
 have h2:RC p 1 (S1^2-S2) (fQ p 2^2):=by simpa[sq] using bJ hp (dg hp c z i i) g
 have s:RC p 2 ((p:Q)/2*(S1^2-S2)) ((p:Q)/2*fQ p 2^2):=by
  have:=bt hp (bd hp q h2)
  convert this using 1<;> ring
 have t:RC p 2 (fQ p 2) (-(1/2:Q)*H N+(p:Q)/2*fQ p 2^2) :=bg hp d (br hp f s)
 have hm:=bd hp (bj hp (-2)) t;have w:=br hp hm (bo p 2 ((p:Q)*fQ p 2^2))
 exact bV (by convert w using 1<;> ring)
private lemma en {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
 RC p 2 (H (p/3)) (-(3/2:Q)*fQ p 3+(3/4:Q)*(p:Q)*fQ p 3^2 - (1/3:Q)*(p:Q)*H2 (p/3)) := by
 set M:=p/3;set L:=2*p/3
 have h6:p % 3≠0:=fun h=> by
  rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h) with h1 | h2<;> omega
 have i:=dA (p:=p) (b:=3) hp hp3 (by omega) hp3
 set S1:=∑ k∈Icc 1 (p-1),((3*k/p:ℕ):Q)/((3*k % p:ℕ):Q)
 set S2:=∑ k∈Icc 1 (p-1),(((3*k/p:ℕ):Q)/((3*k % p:ℕ):Q))^2
 have d:∀ g:ℕ→Q,∑ k∈Icc 1 (p-1),g k =(∑ k∈Icc 1 M,g k)+(∑ k∈Icc (M+1) L,g k) +
  (∑ k∈Icc (L+1) (p-1),g k):=fun g=> by
  have h7:Icc 1 (p-1)=Icc 1 L∪Icc (L+1) (p-1):=by ext x;simp only[mI,mU];omega
  have h8:Icc 1 L=Icc 1 M∪Icc (M+1) L:=by ext x;simp only[mI,mU];omega
  rw[h7,sU (z7 fun x a b=> by simp at a b;omega),h8,sU (z7 fun x a b=> by simp at a b;omega)]
 have c:∀ f:ℕ→Q,∑ r∈Icc 1 (p-1),f r =(∑ j∈Icc 1 M,f (3*j)) +(∑ k∈Icc (M+1) L,f (3*k-p)) +
  (∑ j∈Icc 1 M,f (p-3*j)):=fun f=> by
  let R0:=(Icc 1 (p-1)).filter fun r=> r % 3=0
  let R1:=(Icc 1 (p-1)).filter fun r=> r % 3=(2*p) % 3
  let R2:=(Icc 1 (p-1)).filter fun r=> r % 3=p % 3
  have hu:Icc 1 (p-1)=R0∪(R1∪R2):=by
   ext r;simp only[R0,R1,R2,mU,mF]
   refine ⟨fun hr => ?_,fun h=> by rcases h with ⟨hr,_⟩ | ⟨hr,_⟩ | ⟨hr,_⟩<;> exact hr⟩
   have h3p:p % 3=1∨p % 3=2:=by
    have:=(Nat.Prime.eq_one_or_self_of_dvd hp 3);by_cases h0:p % 3=0
    · exfalso;have:=this (Nat.dvd_of_mod_eq_zero h0);omega
    · omega
   have h9:r % 3=0∨r % 3=2*p % 3∨r % 3=p % 3:=(by omega);rcases h9 with h | h | h
   · exact Or.inl ⟨hr,h⟩
   · exact Or.inr (Or.inl ⟨hr,h⟩)
   · exact Or.inr (Or.inr ⟨hr,h⟩)
  have hA:Disjoint R0 (R1∪R2):=z7 fun r a b=> by
   simp only[R0,R1,R2,mU,mF] at a b;omega
  have hd1:Disjoint R1 R2:=z7 fun r a b=> by
   simp only[R1,R2,mF] at a b;omega
  rw[hu,sU hA,sU hd1,←aA];congr 1
  · congr 1
    · symm;refine sJ (fun j _=> 3*j) ?_ ?_ ?_ ?_
      · intro j hj;have:=z1 hj;simp only[R0,mF,mI];omega
      · intro _ _ _ _ h;omega
      · intro r hr;simp only[R0,mF,mI] at hr;exact ⟨r/3,z2 (by omega),by omega⟩
      · intro _ _;rfl
    · symm;refine sJ (fun k _=> 3*k-p) ?_ ?_ ?_ ?_
      · intro k hk;have:=z1 hk;simp only[R1,mF,mI];omega
      · intro k1 hk1 k2 hk2 h;have:=z1 hk1;have:=z1 hk2;omega
      · intro r hr;simp only[R1,mF,mI] at hr;exact ⟨(p+r)/3,z2 (by omega),by omega⟩
      · intro _ _;rfl
  · symm;refine sJ (fun j _=> p-3*j) ?_ ?_ ?_ ?_
    · intro j hj;have:=z1 hj;simp only[R2,mF,mI];omega
    · intro j1 hj1 j2 hj2 h;have:=z1 hj1;have:=z1 hj2;omega
    · intro r hr;simp only[R2,mF,mI] at hr;exact ⟨(p-r)/3,z2 (by omega),by omega⟩
    · intro _ _;rfl
 have s:S1=H (p-1)-(1/3:Q)*H M +∑ j∈Icc 1 M,1/((p:Q)-3*(j:Q)):=by
  simp only[S1];rw[d,cj (p-1),c (fun r=> 1/(r:Q)),cj M]
  have ha:∑ k∈Icc 1 M,((3*k/p:ℕ):Q)/((3*k % p:ℕ):Q)=0 :=sZ fun k hk=> by
   have:=z1 hk;rw[Nat.div_eq_zero_iff.mpr (Or.inr (by omega))];simp
  have hb:∑ k∈Icc (M+1) L,((3*k/p:ℕ):Q)/((3*k % p:ℕ):Q) =∑ k∈Icc (M+1) L,1/((3*k-p:ℕ):Q) :=
   sC rfl fun k hk=> by
    have:=z1 hk;have hd1:3*k/p=1:=Nat.div_eq_of_lt_le (by omega) (by omega)
    have hm1:3*k % p=3*k-p:=by have:=Nat.div_add_mod (3*k) p;rw[hd1] at this;omega
    rw[hd1,hm1];simp
  have hc:∑ k∈Icc (L+1) (p-1),((3*k/p:ℕ):Q)/((3*k % p:ℕ):Q) =2*∑ j∈Icc 1 M,1/((p-3*j:ℕ):Q):=by
   rw[mS];refine sJ (fun k _=> p-k) ?_ ?_ ?_ ?_
   · intro k hk;have:=z1 hk;simp only[mI];omega
   · intro k1 hk1 k2 hk2 h;have:=z1 hk1;have:=z1 hk2;omega
   · intro j hj;have:=z1 hj;exact ⟨p-j,z2 (by omega),by omega⟩
   · intro k hk;have:=z1 hk;have hd2:3*k/p=2:=Nat.div_eq_of_lt_le (by omega) (by omega)
     have hm2:3*k % p=p-3*(p-k):=by have:=Nat.div_add_mod (3*k) p;rw[hd2] at this;omega
     rw[hd2,hm2];push_cast;ring
  have hd:∑ j∈Icc 1 M,1/((3*j:ℕ):Q) =(1/3:Q)*∑ j∈Icc 1 M,1/(j:Q):=by
   rw[mS];refine sC rfl fun j _=> by push_cast;ring
  have he:∑ j∈Icc 1 M,1/((p-3*j:ℕ):Q) =∑ j∈Icc 1 M,1/((p:Q)-3*(j:Q)) :=sC rfl fun j hj=> by
   have:=z1 hj;rw[cB (by omega:3*j≤ p)];push_cast;rfl
  rw[ha,hb,hc,hd,he];ring
 have l:RC p 2 S1 (-(2/3:Q)*H M-((p:Q)/9)*H2 M):=by
  rw[s]
  have hsum:RC p 2 (∑ j∈Icc 1 M,1/((p:Q)-3*(j:Q))) (-(1/3:Q)*H M-((p:Q)/9)*H2 M):=by
   rw[cj];unfold H2
   have hr : -(1/3:Q)*(∑ j∈Icc 1 M,1/(j:Q)) -((p:Q)/9)*(∑ j∈Icc 1 M,1/(j:Q)^2) =
    ∑ j∈Icc 1 M,(-(1/((3*j:ℕ):Q)) -(p:Q)/((3*j:ℕ):Q)^2):=by
    rw[mS,mS,←sB];refine sC rfl fun j _=> by push_cast;ring
   rw[hr];refine bD hp _ _ _ fun j hj => ?_
   rcases z1 hj with ⟨h1,hjM⟩
   simpa using c3 hp (k:=3*j) (by omega) (by omega)
  have h:=br hp (bJ hp (cq hp hp3) (bo p 2 ((1/3:Q)*H M))) hsum;convert h using 1;ring
 have m:RC p 1 S2 ((2/9:Q)*H2 M):=by
  have t:S2=H2 (p-1)-(1/9:Q)*H2 M +3*∑ j∈Icc 1 M,1/((p-3*j:ℕ):Q)^2:=by
   simp only[S2];rw[d];unfold H2;rw[c (fun r=> 1/(r:Q)^2)]
   have ha:∑ k∈Icc 1 M,(((3*k/p:ℕ):Q)/((3*k % p:ℕ):Q))^2=0 :=sZ fun k hk=> by
    have:=z1 hk;rw[Nat.div_eq_zero_iff.mpr (Or.inr (by omega))];simp
   have hb:∑ k∈Icc (M+1) L,(((3*k/p:ℕ):Q)/((3*k % p:ℕ):Q))^2 =
    ∑ k∈Icc (M+1) L,1/((3*k-p:ℕ):Q)^2 :=
    sC rfl fun k hk=> by
     have:=z1 hk;have hd1:3*k/p=1:=Nat.div_eq_of_lt_le (by omega) (by omega)
     have hm1:3*k % p=3*k-p:=by have:=Nat.div_add_mod (3*k) p;rw[hd1] at this;omega
     rw[hd1,hm1];simp
   have hc:∑ k∈Icc (L+1) (p-1),(((3*k/p:ℕ):Q)/((3*k % p:ℕ):Q))^2 =
    4*∑ j∈Icc 1 M,1/((p-3*j:ℕ):Q)^2:=by
    rw[mS];refine sJ (fun k _=> p-k) ?_ ?_ ?_ ?_
    · intro k hk;have:=z1 hk;simp only[mI];omega
    · intro k1 hk1 k2 hk2 h;have:=z1 hk1;have:=z1 hk2;omega
    · intro j hj;have:=z1 hj;exact ⟨p-j,z2 (by omega),by omega⟩
    · intro k hk;have:=z1 hk;have hd2:3*k/p=2:=Nat.div_eq_of_lt_le (by omega) (by omega)
      have hm2:3*k % p=p-3*(p-k):=by have:=Nat.div_add_mod (3*k) p;rw[hd2] at this;omega
      rw[hd2,hm2];push_cast;ring
   have hd:∑ j∈Icc 1 M,1/((3*j:ℕ):Q)^2 =(1/9:Q)*∑ j∈Icc 1 M,1/(j:Q)^2:=by
    rw[mS];refine sC rfl fun j _=> by push_cast;ring
   rw[ha,hb,hc,hd];ring
  rw[t]
  have hsum:RC p 1 (∑ j∈Icc 1 M,1/((p-3*j:ℕ):Q)^2) ((1/9:Q)*H2 M):=by
   unfold H2;rw[mS];refine bD hp _ _ _ fun j hj => ?_
   rcases z1 hj with ⟨h1,hjM⟩
   have hB:=bv (by omega:1≤ 2) (c3 hp (k:=3*j) (by omega) (by omega))
   have v:RC p 1 (1/((p-3*j:ℕ):Q)) (-(1/((3*j:ℕ):Q))):=by
    rw[cB (by omega:3*j≤ p)];refine bg hp hB ?_
    apply bi
    rw[show -(1/((3*j:ℕ):Q))-(p:Q)/((3*j:ℕ):Q)^2 -
     -(1/((3*j:ℕ):Q))=(p:Q)^1*(-((3*j:ℕ):Q)⁻¹^2) by ring]
    exact Y hp 1 (bl (bc hp (bb (n:=3*j) hp (J (by omega) (by omega))) 2))
   have hsq:=dg hp (by simpa[one_div] using bb (n:=p-3*j) hp (J (by omega) (by omega)))
    (by simpa[one_div] using bl (bb (n:=3*j) hp (J (by omega) (by omega)))) v v
   convert hsq using 1<;>(push_cast;ring)
  have h:=br hp (bJ hp (cn hp hp3) (bo p 1 ((1/9:Q)*H2 M))) (bd hp (G hp 3) hsum)
  have h3:(0:Q)-(1/9:Q)*H2 M+((3:ℕ):Q)*((1/9:Q)*H2 M) =(2/9:Q)*H2 M:=by push_cast;ring
  rwa[h3,cF2] at h
 have w:bq p ((2:Q)⁻¹):=by simpa using bb (n:=2) hp (J (by omega) (by omega))
 have h4:bq p ((3:Q)⁻¹):=by simpa using bb (n:=3) hp (J (by omega) hp3)
 have h5:bq p ((9:Q)⁻¹):=by simpa[show ((3:Q)⁻¹)^2=(9:Q)⁻¹ by norm_num] using bc hp h4 2
 have hC:bq p (fQ p 3):=bK hp (ey hp3)
 have e:bq p S1:=bX hp l (bn hp (V hp (by convert V hp (bj hp (-2)) h4 using 1;push_cast;ring)
  (bH hp (by omega)))
  (V hp (V hp (G hp p) h5) (ca hp (by omega))))
 have o:bq p S2:=bX hp m (V hp (by convert V hp (G hp 2) h5 using 1;push_cast;ring)
  (ca hp (by omega)))
 have q:RC p 1 S1 (fQ p 3):=by
  refine bV (bg hp (bv (by omega:1≤ 2) i) ?_)
  apply bi
  rw[show S1+(p:Q)/2*(S1^2-S2)-S1 =(p:Q)^1*((2:Q)⁻¹*(S1^2-S2)) by ring]
  exact Y hp 1 (V hp w (bn hp (bc hp e 2) o))
 have hsq:RC p 1 (S1^2-S2) (fQ p 3^2-(2/9:Q)*H2 M) :=bJ hp (by simpa[sq] using dg hp e hC q q) m
 have y:RC p 2 ((p:Q)/2*(S1^2-S2)) ((p:Q)/2*(fQ p 3^2-(2/9:Q)*H2 M)):=by
  have:=bt hp (bd hp w hsq)
  convert this using 1<;> ring
 have z:RC p 2 (fQ p 3) (-(2/3:Q)*H M+(p:Q)/2*fQ p 3^2 -(2/9:Q)*(p:Q)*H2 M):=by
  refine bg hp i ?_
  convert br hp l y using 1;ring
 have hm:=bd hp (V hp (bj hp (-3)) w) z
 have u:=br hp hm (bo p 2 ((3/4:Q)*(p:Q)*fQ p 3^2 -(1/3:Q)*(p:Q)*H2 M))
 exact bV (by convert u using 1<;> ring)
private lemma dr {p k : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hk : k < p) :
 RC p 1 (H (p-1-k)) (H k) := by
 induction k with
 | zero=> simpa[dX] using bv (by omega:1≤ 2) (cq hp hp3)
 | succ k ih =>
  have h1:H (p-1-k)=H (p-1-(k+1))+1/((p-(k+1):ℕ):Q):=by
   rw[show p-1-k=(p-1-(k+1))+1 by omega,ci];congr 2
   rw[show p-(k+1)=(p-1-(k+1))+1 by omega];push_cast;rfl
  have b:RC p 1 (1/((p-(k+1):ℕ):Q)) (-(1/((k:Q)+1))):=by
   have hc:=bv (by omega:1≤ 2) (c3 hp (k:=k+1) (by omega) hk);rw[cB (le_of_lt hk)]
   refine bg hp (by simpa using hc) ?_
   apply bi
   have d : -(((k:Q)+1)⁻¹)-(p:Q)/((k:Q)+1)^2 - -(1/((k:Q)+1))=(p:Q)^1*(-(((k+1:ℕ):Q)⁻¹^2)):=by
    have : (k:Q)+1≠0:=(by positivity);push_cast;field_simp;ring
   rw[d];exact Y hp 1 (bl (bc hp (bb hp (J (by omega) hk)) 2))
  have c:=bJ hp (ih (by omega)) b;rw[ci]
  convert c using 1<;> linarith
private lemma bY {p k : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hk : k < p) :
 RC p 3 (choose (p-1) k:Q) ((-1:Q)^k*(1-(p:Q)*H k+(p:Q)^2/2*(H k^2-H2 k))) := by
 have b:(choose (p-1) k:Q) =(-1:Q)^k*∏ j∈Icc 1 k,(1+(p:Q)*(-(1/(j:Q)))):=by
  induction k with
  | zero=> simp
  | succ k ih =>
   have hc:((k+1:ℕ):Q)*(choose (p-1) (k+1):Q) =(((p-1:ℕ):Q)-(k:Q))*(choose (p-1) k:Q):=by
    exact_mod_cast bR (p-1) k
   have c:((k+1:ℕ):Q)≠0:=(by positivity);apply mul_left_cancel₀ c
   rw[hc,ih (by omega),pT (by omega),cB (by omega:1≤ p),pS (-1:Q) k];push_cast;field_simp;ring
 rw[b]
 have hc:=b7 hp (by omega) (Icc 1 k) (fun j => -(1/(j:Q))) fun j hj=> by
  rcases z1 hj with ⟨h1,hjk⟩
  simpa[one_div] using bl (bb hp (J h1 (by omega)))
 have hm:=bd hp (bc hp (bj hp (-1)) k) hc;have d:∑ j∈Icc 1 k,-(1/(j:Q)) = -H k:=by rw[sN,cj]
 have e:∑ j∈Icc 1 k,(-(1/(j:Q)))^2=H2 k:=by unfold H2;refine sC rfl fun j _=> by ring
 rw[d,e] at hm
 have f:((-1:ℤ):Q)^k*(1+(p:Q) * -H k+(p:Q)^2/2*((-H k)^2-H2 k)) =
  (-1:Q)^k*(1-(p:Q)*H k+(p:Q)^2/2*(H k^2-H2 k)):=by
  push_cast;ring
 rwa[f] at hm
private lemma dc {p k : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hk : k < p) :
 RC p 3 (choose (p+k) k:Q) (1+(p:Q)*H k+(p:Q)^2/2*(H k^2-H2 k)) := by
 have b:(choose (p+k) k:Q) =∏ j∈Icc 1 k,(1+(p:Q)*(1/(j:Q))):=by
  induction k with
  | zero=> simp
  | succ k ih =>
   have hc:((k+1:ℕ):Q)*(choose (p+(k+1)) (k+1):Q) =((p+(k+1):ℕ):Q)*(choose (p+k) k:Q):=by
    rw[show p+(k+1)=(p+k)+1 by omega];have h:=(mC (p+k) k).symm;rw[mK] at h;exact_mod_cast h
   apply mul_left_cancel₀ (by positivity:((k+1:ℕ):Q)≠0)
   rw[hc,ih (by omega),pT (by omega)];push_cast;field_simp;ring
 rw[b]
 have hc:=b7 hp (by omega) (Icc 1 k) (fun j=> 1/(j:Q)) fun j hj=> by
  rcases z1 hj with ⟨h1,hjk⟩
  simpa[one_div] using bb hp (J h1 (by omega))
 rw[←cj] at hc;have c:∑ j∈Icc 1 k,(1/(j:Q))^2=H2 k:=by unfold H2;refine sC rfl fun j _=> by ring
 rwa[c] at hc
private lemma fb (k : ℕ) : ∑ j∈Icc 1 k,1/(2*(j:Q)-1)=H (2*k)-(1/2:Q)*H k := by
 induction k with
 | zero=> simp[H]
 | succ k ih =>
  rw[sT (by omega),ih,show 2*(k+1)=(2*k+1)+1 by omega,ci,ci,ci k];have d:(k:Q)+1≠0:=by positivity
  have h2:((2*k+1:ℕ):Q)+1=2*((k:Q)+1):=(by push_cast;ring);have c:2*(k:Q)+1≠0:=by positivity
  have b:(2:Q)*(k:Q)+1≠0:=(by positivity);rw[h2];push_cast
  rw[show (2:Q)*((k:Q)+1)-1=2*(k:Q)+1 by ring];field_simp;ring
private lemma cV {p k : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hk : k ≤ (p - 1) / 2) : RC p 2 ((-4:Q)^k*(choose ((p-1)/2) k:Q))
 ((choose (2*k) k:Q)*(1-(p:Q)*(H (2*k)-(1/2:Q)*H k))) := by
 set N:=(p-1)/2;have f:2*N=p-1:=by rcases hp.odd_of_ne_two (by omega) with ⟨m,hm⟩;omega
 have b:(-4:Q)^k*(choose N k:Q) =(choose (2*k) k:Q) *∏ j∈Icc 1 k,(1+(p:Q)*(-(1/(2*(j:Q)-1)))):=by
  induction k with
  | zero=> simp
  | succ k ih =>
   apply mul_left_cancel₀ (by positivity:((k+1:ℕ):Q)≠0)
   have hc:((k+1:ℕ):Q)*(choose N (k+1):Q) =((N:Q)-(k:Q))*(choose N k:Q):=by exact_mod_cast bR N k
   have c:=b1 k
   have l:2*(N:Q)=(p:Q)-1:=by
    have : ((2*N:ℕ):Q)=((p-1:ℕ):Q):=by exact_mod_cast f
    rw[cB (by omega:1≤ p)] at this;push_cast at this;linarith
   calc ((k+1:ℕ):Q)*((-4:Q)^(k+1)*(choose N (k+1):Q))
       = (-4:Q)*((N:Q)-(k:Q))*((-4:Q)^k*(choose N k:Q)):=by
           rw[pS (-4:Q) k];linear_combination ((-4:Q)^k*(-4))*hc
     _=(2*(2*(k:Q)+1)-2*(p:Q)) *
           ((choose (2*k) k:Q) *∏ j∈Icc 1 k,(1+(p:Q)*(-(1/(2*(j:Q)-1))))):=by
           rw[ih (by omega)];congr 1;linarith
     _=_:=by
           rw[pT (by omega)];have o:2*((k:Q)+1)-1≠0:=by have : (0:Q)≤ k:=Nat.cast_nonneg k;linarith
           have g:2*(2*(k:Q)+1)*(choose (2*k) k:Q) *(1+(p:Q) * -(1/(2*((k:Q)+1)-1))) =
               (2*(2*(k:Q)+1)-2*(p:Q))*(choose (2*k) k:Q):=by
             field_simp;ring
           push_cast at c ⊢;rw[←mA,←mA,c]
           linear_combination -(∏ j∈Icc 1 k,(1+(p:Q) * -(1/(2*(j:Q)-1))))*g
 rw[b];refine bd hp (G hp _) ?_
 have hc:=bv (by omega:2≤ 3) (b7 hp (by omega) (Icc 1 k) (fun j => -(1/(2*(j:Q)-1))) fun j hj=> by
  rcases z1 hj with ⟨h1,hjk⟩
  have h:¬(p∣2*j-1):=J (k:=2*j-1) (by omega) (by omega)
  have hcast:((2*j-1:ℕ):Q)=2*(j:Q)-1:=by rw[cB (by omega:1≤ 2*j)];push_cast;rfl
  simpa[one_div,hcast] using bl (bb hp h))
 refine bg hp hc ?_
 have d:∑ j∈Icc 1 k,-(1/(2*(j:Q)-1)) = -(H (2*k)-(1/2:Q)*H k):=by rw[sN,fb]
 have e:bq p (∑ j∈Icc 1 k,-(1/(2*(j:Q)-1))):=by
  rw[d]
  exact bl (bn hp (bH hp (by omega)) (V hp (be (n:=2) hp (bC hp)
   (J (by omega) (by omega))) (bH hp (by omega))))
 have i:bq p (∑ j∈Icc 1 k,(-(1/(2*(j:Q)-1)))^2) :=bU hp _ _ fun j hj=> by
  rcases z1 hj with ⟨h1,hjk⟩
  have hcast:((2*j-1:ℕ):Q)=2*(j:Q)-1:=by rw[cB (by omega:1≤ 2*j)];push_cast;rfl
  simpa[one_div,hcast,←inv_pow] using bc hp (bb (n:=2*j-1) hp (J (by omega) (by omega))) 2
 apply bi
 set S2:=∑ j∈Icc 1 k,(-(1/(2*(j:Q)-1)))^2;rw[d] at e ⊢
 rw[show 1+(p:Q) * -(H (2*k)-1/2*H k) +(p:Q)^2/2*((-(H (2*k)-1/2*H k))^2-S2) -
  (1-(p:Q)*(H (2*k)-1/2*H k)) =
  (p:Q)^2*((2:Q)⁻¹*((-(H (2*k)-1/2*H k))^2-S2)) by ring]
 exact Y hp 2 (V hp (bb (n:=2) hp (J (by omega) (by omega))) (bn hp (bc hp e 2) i))
private lemma ei {p r : ℕ} (hp : p.Prime) (hr1 : 1 ≤ r)
    (hr : r ≤ (p - 1) / 2) : bq p ((choose (2 * r) r : Q)⁻¹) :=
  bb hp fun hd=> by
    have hd2:p∣(2*r).factorial :=
      dvd_trans (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _)
        (by rw[cF (by omega:r≤ 2*r)])
    exact Nat.not_le.mpr (show 2*r< p by omega) (hp.dvd_factorial.mp hd2)
private lemma d3 {p r : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hr1 : 1 ≤ r) (hr : r ≤ (p - 1) / 2) :
 RC p 2 (choose (2*(p-r)) (p-r):Q) (-2*(p:Q)/((r:Q)*(choose (2*r) r:Q))) := by
 induction r with
 | zero=> omega
 | succ r ihr =>
  rcases r with _ | r
  · simp only[zA,cO,oM]
    have h1:(p:Q)*(choose (2*p-1) (p-1):Q) =(2*(p:Q)-1)*(choose (2*(p-1)) (p-1):Q):=by
     have h0:=mC (2*p-2) (p-1)
     rw[show p-1+1=p by omega,show 2*p-2+1=2*p-1 by omega,show 2*p-2=2*(p-1) by omega] at h0
     have hs:choose (2*p-1) p=choose (2*p-1) (p-1):=by rw[←cY (by omega:p-1≤ 2*p-1)];congr 1;omega
     rw[hs] at h0
     have hq:(p:Q)*(choose (2*p-1) (p-1):Q) =((2*p-1:ℕ):Q)*(choose (2*(p-1)) (p-1):Q):=by
      have q:p*choose (2*p-1) (p-1) =(2*p-1)*choose (2*(p-1)) (p-1):=by linarith [h0]
      exact_mod_cast q
     rwa[cB (by omega:1≤ 2*p),cM] at hq
    have i:RC p 1 (choose (2*p-1) (p-1):Q) 1:=by
     have hc:=bv (by omega:1≤ 3) (dc hp hp3 (k:=p-1) (by omega))
     rw[show p+(p-1)=2*p-1 by omega] at hc;refine bg hp hc (bi ?_)
     rw[show 1+(p:Q)*H (p-1)+(p:Q)^2/2 *(H (p-1)^2-H2 (p-1))-1 =(p:Q)^1*(H (p-1)+(p:Q)*(2:Q)⁻¹ *
      (H (p-1)^2-H2 (p-1))) by ring]
     have s:bq p ((2:Q)⁻¹):=by simpa using bb (n:=2) hp (J (by omega) (by omega))
     exact Y hp 1 (bu hp (bH hp (by omega)) (V hp (V hp (G hp p) s)
      (bn hp (bc hp (bH hp (by omega)) 2) (ca hp (by omega)))))
    have h2:=bt hp i;rw[h1,m1] at h2
    have h3:RC p 2 ((2*(p:Q)-1)*(choose (2*(p-1)) (p-1):Q)) ((2*(p:Q)-1)*(-(p:Q))):=by
     refine bg hp h2 ?_
     apply bi
     rw[show (p:Q)-(2*(p:Q)-1) * -(p:Q)=(p:Q)^2*2 by ring];exact Y hp 2 (G hp 2)
    have t:¬(p∣2*p-1):=fun hd=> by
     have u:p∣1:=by
      have : p∣2*p-(2*p-1) :=Nat.dvd_sub (dvd_mul_left p 2) hd
      simpa[show 2*p-(2*p-1)=1 by omega] using this
     exact hp.not_dvd_one u
    have f:((2*p-1:ℕ):Q)=2*(p:Q)-1:=(by rw[cB (by omega:1≤ 2*p),cM];rfl);rw[←f] at h3
    have h4:=cb hp t h3;convert h4 using 1;norm_num;ring
  · have ih:=ihr (by omega) (by omega);have c:=b1 (r+1);have d:=b1 (p-(r+2))
    rw[show p-(r+2)+1=p-(r+1) by omega] at d
    have j:¬(p∣2*(p-(r+2))+1):=by
     intro hd;have : p∣2*p-(2*(p-(r+2))+1) :=Nat.dvd_sub (dvd_mul_left p 2) hd
     rw[show 2*p-(2*(p-(r+2))+1)=2*r+3 by omega] at this;exact J (by omega) (by omega) this
    have e:=bd hp (G hp (p-(r+1))) ih
    have l:((p-(r+1):ℕ):Q)*(choose (2*(p-(r+1))) (p-(r+1)):Q) =2*((2*(p-(r+2))+1:ℕ):Q) *
     (choose (2*(p-(r+2))) (p-(r+2)):Q):=by
     convert d using 1
     · rw[show p-(r+1)=(p-(r+2))+1 by omega];push_cast;rfl
     · push_cast;ring
    rw[l] at e
    have b:RC p 2 (((p-(r+1):ℕ):Q) *(-2*(p:Q)/(((r+1:ℕ):Q)*(choose (2*(r+1)) (r+1):Q))))
     (2*((2*(p-(r+2))+1:ℕ):Q) *(-2*(p:Q)/(((r+2:ℕ):Q)*(choose (2*(r+2)) (r+2):Q)))):=by
     apply bi
     have x:((r+1:ℕ):Q)≠0:=by positivity
     have m:(choose (2*(r+1)) (r+1):Q)≠0 :=z5 (cP (by omega)).ne'
     have y:((r+2:ℕ):Q)≠0:=by positivity
     have o:(choose (2*(r+2)) (r+2):Q)≠0 :=z5 (cP (by omega)).ne'
     have g:((r+2:ℕ):Q)*(choose (2*(r+2)) (r+2):Q) =
      2*(2*((r+1:ℕ):Q)+1)*(choose (2*(r+1)) (r+1):Q):=by
      push_cast at c ⊢;linarith [c]
     have v:((p-(r+1):ℕ):Q) *(-2*(p:Q)/(((r+1:ℕ):Q)*(choose (2*(r+1)) (r+1):Q))) -
      2*((2*(p-(r+2))+1:ℕ):Q) *(-2*(p:Q)/(((r+2:ℕ):Q)*(choose (2*(r+2)) (r+2):Q))) =
      (p:Q)^2*(-2/(((r+1:ℕ):Q)*((2*r+3:ℕ):Q) *(choose (2*(r+1)) (r+1):Q))):=by
      rw[g,cB (by omega:r+1≤ p)];push_cast;rw[cB (by omega:r+2≤ p)];push_cast
      have z:((2*r+3:ℕ):Q)≠0:=(by positivity);field_simp;ring
     rw[v];refine Y hp 2 ?_
     rw[dI,vM,vM]
     exact V hp (bj hp (-2)) (V hp (V hp (bb (n:=r+1) hp (J (by omega) (by omega)))
      (bb (n:=2*r+3) hp (J (by omega) (by omega))))
      (ei hp (by omega) (by omega)))
    have h:=bg hp e b
    have w:RC p 2 (((2*(p-(r+2))+1:ℕ):Q) *(choose (2*(p-(r+2))) (p-(r+2)):Q))
     (((2*(p-(r+2))+1:ℕ):Q) *(-2*(p:Q)/(((r+2:ℕ):Q)*(choose (2*(r+2)) (r+2):Q)))) :=
     cb hp (J (by omega) (by omega):¬(p∣2)) (by simpa[mul_assoc] using h)
    exact cb hp j w
private lemma df {p u : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hu : u ≤ (p - 1) / 2) :
 RC p 2 (choose (2*(p+u)) (p+u):Q) (2*(choose (2*u) u:Q)*(1+2*(p:Q)*(H (2*u)-H u))) := by
 induction u with
 | zero =>
  simp only[a0,cR,cO,m1,dX,s0,m0]
  have h1:(choose (2*p) p:Q)=2*(choose (2*p-1) (p-1):Q):=by
   have h0:=mC (2*p-1) (p-1);rw[show p-1+1=p by omega,show 2*p-1+1=2*p by omega] at h0
   have m:p*choose (2*p) p=2*p*choose (2*p-1) (p-1):=by linarith
   have hq:(p:Q)*(choose (2*p) p:Q) =(2*(p:Q))*(choose (2*p-1) (p-1):Q):=by exact_mod_cast m
   exact mul_left_cancel₀ (z5 hp.ne_zero) (by linarith)
  rw[h1];have hc:=bv (by omega:2≤ 3) (dc hp hp3 (k:=p-1) (by omega))
  rw[show p+(p-1)=2*p-1 by omega] at hc
  have o:RC p 2 (choose (2*p-1) (p-1):Q) 1:=by
   refine bg hp hc ?_
   have hH:=bv (by omega:1≤ 2) (cq hp hp3);have g:=bt hp hH;rw[m0] at g
   have q:RC p 2 ((p:Q)^2/2*(H (p-1)^2-H2 (p-1))) 0:=by
    rw[show (p:Q)^2/2*(H (p-1)^2-H2 (p-1)) =(p:Q)^2*((2:Q)⁻¹*(H (p-1)^2-H2 (p-1))) by ring]
    exact Y hp 2 (V hp (by
     simpa using bb (n:=2) hp (J (by omega) (by omega)))
     (bn hp (bc hp (bH hp (by omega)) 2) (ca hp (by omega))))
   simpa using br hp (br hp (bo p 2 1) g) q
  simpa using bd hp (G hp 2) o
 | succ u ih =>
  have r:=ih (by omega);have d:=b1 (p+u);have i:=b1 u;rw[show p+u+1=p+(u+1) by omega] at d
  have e:=bd hp (G hp (2*(2*(p+u)+1))) r
  have j:((2*(2*(p+u)+1):ℕ):Q)*(choose (2*(p+u)) (p+u):Q) =
   ((p+(u+1):ℕ):Q)*(choose (2*(p+(u+1))) (p+(u+1)):Q):=by
   convert d.symm using 1<;>(push_cast;ring)
  rw[j] at e
  have s:¬(p∣p+(u+1)):=fun hd => J (by omega) (by omega) ((Nat.dvd_add_right (dvd_refl p)).mp hd)
  refine cb hp s (bg hp e ?_)
  apply bi
  have l:H (2*(u+1)) =H (2*u)+1/((2*u+1:ℕ):Q)+1/(2*((u+1:ℕ):Q)):=by
   rw[show 2*(u+1)=(2*u+1)+1 by omega,ci,ci];push_cast;ring
  have t:H (u+1)=H u+1/((u+1:ℕ):Q):=(by rw[ci];push_cast;rfl);set h:=H (2*u)-H u
  have hh:bq p h:=bn hp (bH hp (by omega)) (bH hp (by omega));have v:((u+1:ℕ):Q)≠0:=by positivity
  have w:((2*u+1:ℕ):Q)≠0:=by positivity
  have b:((2*(2*(p+u)+1):ℕ):Q) *(2*(choose (2*u) u:Q)*(1+2*(p:Q)*(H (2*u)-H u))) -
   ((p+(u+1):ℕ):Q) *(2*(choose (2*(u+1)) (u+1):Q) *(1+2*(p:Q)*(H (2*(u+1))-H (u+1)))) =
   (p:Q)^2*(16*(choose (2*u) u:Q)*h -4*(choose (2*(u+1)) (u+1):Q) *
    (h+((2*u+1:ℕ):Q)⁻¹-(2:Q)⁻¹*((u+1:ℕ):Q)⁻¹)):=by
   rw[l,t];simp only[h]
   have f:((u+1:ℕ):Q)*(choose (2*(u+1)) (u+1):Q) =2*((2*u+1:ℕ):Q)*(choose (2*u) u:Q):=by
    convert i using 1<;>(push_cast;ring)
   have c:(choose (2*(u+1)) (u+1):Q) =2*((2*u+1:ℕ):Q)*(choose (2*u) u:Q)/((u+1:ℕ):Q):=by
    rw[eq_div_iff v];linarith [f]
   rw[c];field_simp;push_cast;ring
  rw[b]
  exact Y hp 2 (bn hp (V hp (V hp (G hp 16) (G hp _)) hh) (V hp (V hp (G hp 4) (G hp _))
   (bn hp (bu hp hh (bb (n:=2*u+1) hp (J (by omega) (by omega)))) (V hp (by
    simpa using bb (n:=2) hp (J (by omega) (by omega)))
    (bb (n:=u+1) hp (J (by omega) (by omega)))))))
private lemma c5 {p k : ℕ} (hp : p.Prime)
    (hk1 : (p - 1) / 2 < k) (hk2 : k < p) : p ∣ choose (2 * k) k := by
 have hd:p∣(2*k).factorial:=hp.dvd_factorial.mpr (by omega)
 rw[←cF (by omega:k≤ 2*k),show 2*k-k=k by omega] at hd
 have b:¬(p∣k.factorial):=fun h=> Nat.not_le.mpr hk2 (hp.dvd_factorial.mp h)
 rcases hp.dvd_mul.mp hd with hd1 | hd2
 · exact (hp.dvd_mul.mp hd1).resolve_right b
 · exact False.elim (b hd2)
private lemma dw {p d j : ℕ} (hp : p.Prime) (_ : 3 < p)
    (hdp : p ≤ d) (hdj : d < p + j) (hj : 3 * j ≤ d) (_hjN : j ≤ (p - 1) / 2) :
 p∣choose (2*j) j*choose (3*j) j*choose d (3*j) := by
 by_cases h3jp:3*j< p
 · refine dvd_mul_of_dvd_right ?_ _
   have hd:p∣d.factorial:=hp.dvd_factorial.mpr hdp;rw[←cF hj] at hd
   have h1:¬(p∣(3*j).factorial):=fun h => Nat.not_le.mpr h3jp (hp.dvd_factorial.mp h)
   have h2:¬(p∣(d-3*j).factorial):=fun h =>
    Nat.not_le.mpr (show d-3*j< p by omega) (hp.dvd_factorial.mp h)
   rcases hp.dvd_mul.mp hd with ha | hb
   · exact (hp.dvd_mul.mp ha).resolve_right h1
   · exact False.elim (h2 hb)
 · have b:p≤ 3*j:=(by omega);have c:2*j< p:=by omega
   have hd:p∣(3*j).factorial:=hp.dvd_factorial.mpr b
   rw[←cF (by omega:j≤ 3*j),show 3*j-j=2*j by omega] at hd
   have h1:¬(p∣j.factorial):=fun h => Nat.not_le.mpr (show j< p by omega) (hp.dvd_factorial.mp h)
   have h2:¬(p∣(2*j).factorial):=fun h => Nat.not_le.mpr c (hp.dvd_factorial.mp h)
   have e:p∣choose (3*j) j:=by
    rcases hp.dvd_mul.mp hd with ha | hb
    · exact (hp.dvd_mul.mp ha).resolve_right h1
    · exact False.elim (h2 hb)
   exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right e _) _
private lemma dE {p j : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hj : j ≤ p / 3) :
 (choose (2*j) j*choose (3*j) j*choose (p-1) (3*j):Q) / (-27:Q)^j =
 (-1:Q)^j*(choose (p/3) j*choose (p/3+j) j:Q) * ∏ i∈Icc 1 j, ((1-(p:Q)/(3*(i:Q))) *
 (1-2*(p:Q)/(3*((p/3:ℕ):Q)+3*(i:Q)))) := by
 set M:=p/3
 have b:∀ m:ℕ,m< M →((p-1-3*m:ℕ):Q)*((p-2-3*m:ℕ):Q)*((p-3-3*m:ℕ):Q) =
  27*((M-m:ℕ):Q)*((m+1:ℕ):Q)*((M+m+1:ℕ):Q) *((1-(p:Q)/(3*((m+1:ℕ):Q))) *
   (1-2*(p:Q)/(3*(M:Q)+3*((m+1:ℕ):Q)))):=by
  intro m hm;have v:(3*((m+1:ℕ):Q))≠0:=by positivity
  have w:3*(M:Q)+3*((m+1:ℕ):Q)≠0:=by positivity
  have hc1:((p-1-3*m:ℕ):Q)=(p:Q)-1-3*(m:Q):=by
   rw[show p-1-3*m=p-(1+3*m) by omega,cB (by omega:1+3*m≤ p)];push_cast;ring
  have hc2:((p-2-3*m:ℕ):Q)=(p:Q)-2-3*(m:Q):=by
   rw[show p-2-3*m=p-(2+3*m) by omega,cB (by omega:2+3*m≤ p)];push_cast;ring
  have o:((p-3-3*m:ℕ):Q)=(p:Q)-3-3*(m:Q):=by
   rw[show p-3-3*m=p-(3+3*m) by omega,cB (by omega:3+3*m≤ p)];push_cast;ring
  have q:((M-m:ℕ):Q)=(M:Q)-(m:Q):=cB (le_of_lt hm);rw[hc1,hc2,o,q];field_simp
  rcases dy hp hp3 with h1 | h2
  · have hpM:(p:Q)=3*(M:Q)+1:=(by exact_mod_cast (show p=3*M+1 by omega));rw[hpM];push_cast;ring
  · have hpM:(p:Q)=3*(M:Q)+2:=(by exact_mod_cast (show p=3*M+2 by omega));rw[hpM];push_cast;ring
 induction j with
 | zero=> simp
 | succ j ih =>
  have r:=ih (by omega)
  have d:(choose (2*(j+1)) (j+1)*choose (3*(j+1)) (j+1) *choose (p-1) (3*(j+1)):Q)*((j+1:ℕ):Q)^3 =
   (choose (2*j) j*choose (3*j) j*choose (p-1) (3*j):Q) *(((p-1-3*j:ℕ):Q)*((p-2-3*j:ℕ):Q) *
    ((p-3-3*j:ℕ):Q)):=by
   have e:choose (2*(j+1)) (j+1)*choose (3*(j+1)) (j+1) *choose (p-1) (3*(j+1))*(j+1)^3 *
    (j.factorial^3*(p-1-3*(j+1)).factorial) =
    choose (2*j) j*choose (3*j) j*choose (p-1) (3*j) *((p-1-3*j)*(p-2-3*j)*(p-3-3*j)) *
     (j.factorial^3*(p-1-3*(j+1)).factorial):=by
    have ha:∀ k:ℕ,3*k≤ p-1 →choose (2*k) k*choose (3*k) k*choose (p-1) (3*k) *
     (k.factorial^3*(p-1-3*k).factorial)=(p-1).factorial:=fun k hk=> by
     have h1:=cF (show k≤ 2*k by omega);have h2:=cF (show k≤ 3*k by omega);have h3:=cF hk
     rw[show 2*k-k=k by omega] at h1;rw[show 3*k-k=2*k by omega] at h2
     calc choose (2*k) k*choose (3*k) k*choose (p-1) (3*k) *
           (k.factorial^3*(p-1-3*k).factorial)
         = choose (p-1) (3*k)*(choose (3*k) k*k.factorial *
             (choose (2*k) k*k.factorial*k.factorial)) *
           (p-1-3*k).factorial:=by ring
       _=(p-1).factorial:=by rw[h1,h2,h3]
    have s:(j+1).factorial=(j+1)*j.factorial:=fS j
    have u:3*(j+1)≤ p-1:=by
     rcases bS hp hp3 with ⟨_,_⟩ | ⟨_,_⟩<;> omega
    have t:(p-1-3*j).factorial =(p-1-3*j)*(p-2-3*j)*(p-3-3*j) *(p-1-3*(j+1)).factorial:=by
     rw[show p-1-3*j=(p-2-3*j)+1 by omega,fS,show p-2-3*j=(p-3-3*j)+1 by omega,fS,
      show p-3-3*j=(p-1-3*(j+1))+1 by omega,fS]
     ring
    calc choose (2*(j+1)) (j+1)*choose (3*(j+1)) (j+1) *
          choose (p-1) (3*(j+1))*(j+1)^3 *
          (j.factorial^3*(p-1-3*(j+1)).factorial)
        = choose (2*(j+1)) (j+1)*choose (3*(j+1)) (j+1) *choose (p-1) (3*(j+1)) *
          ((j+1).factorial^3*(p-1-3*(j+1)).factorial):=by rw[s];ring
      _=(p-1).factorial:=ha (j+1) (by omega)
      _=choose (2*j) j*choose (3*j) j*choose (p-1) (3*j) *
          (j.factorial^3*(p-1-3*j).factorial):=(ha j (by omega)).symm
      _=_:=by rw[t];ring
   exact_mod_cast Nat.eq_of_mul_eq_mul_right (by positivity) e
  have c:(choose M (j+1)*choose (M+(j+1)) (j+1):Q) *((j+1:ℕ):Q)^2 =(choose M j*choose (M+j) j:Q) *
   (((M-j:ℕ):Q)*((M+j+1:ℕ):Q)):=by
   have hc1:((j+1:ℕ):Q)*(choose M (j+1):Q) =((M-j:ℕ):Q)*(choose M j:Q):=by
    have:=bR M j
    have hq:((j+1:ℕ):Q)*(choose M (j+1):Q) =((M:Q)-(j:Q))*(choose M j:Q):=by exact_mod_cast this
    rwa[cB (by omega:j≤ M)]
   have hc2:((j+1:ℕ):Q)*(choose (M+(j+1)) (j+1):Q) =((M+j+1:ℕ):Q)*(choose (M+j) j:Q):=by
    rw[show M+(j+1)=(M+j)+1 by omega];have h:=(mC (M+j) j).symm;rw[mK] at h;exact_mod_cast h
   calc (choose M (j+1)*choose (M+(j+1)) (j+1):Q) *
         ((j+1:ℕ):Q)^2
       = (((j+1:ℕ):Q)*(choose M (j+1):Q)) *(((j+1:ℕ):Q)*(choose (M+(j+1)) (j+1):Q)):=by ring
     _=_:=by rw[hc1,hc2];ring
  apply mul_right_cancel₀ (pN 3 (by positivity:((j+1:ℕ):Q)≠0))
  rw[div_mul_eq_mul_div,d,b j (by omega),pS (-27:Q) j,pS (-1:Q) j,pT (by omega)]
  have g:(-27:Q)^j≠0:=pN j (by norm_num)
  have l:(choose (2*j) j*choose (3*j) j *choose (p-1) (3*j):Q) =
   (-27:Q)^j*((-1:Q)^j*(choose M j*choose (M+j) j:Q) *∏ i∈Icc 1 j,((1-(p:Q)/(3*(i:Q))) *
    (1-2*(p:Q)/(3*(M:Q)+3*(i:Q))))):=by
   have h0:=(div_eq_iff g).mp r;linarith [h0]
  rw[l];set P:=∏ i∈Icc 1 j,((1-(p:Q)/(3*(i:Q)))*(1-2*(p:Q)/(3*(M:Q)+3*(i:Q))))
  set f:=(1-(p:Q)/(3*((j+1:ℕ):Q))) *(1-2*(p:Q)/(3*(M:Q)+3*((j+1:ℕ):Q)))
  have n:(-27:Q)^j*(-27:Q)≠0:=mN g (by norm_num);rw[div_eq_iff n];push_cast at c ⊢
  linear_combination (-((-1:Q)^j*(-27:Q)^j*27*((j:Q)+1)*P*f))*c
private lemma dz {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
 RC p 2 (Ad (p-1)) (jacobiSym (p:ℤ) 3:Q) := by
 set M:=p/3;have hM:(p-1)/3=M:=by have:=dy hp hp3;omega
 rw[←dH (p-1),hM]
 have g:∀ j∈range (M+1),RC p 2 (bN (p-1) j) ((3:Q)^(p-1)*(-1:Q)^M*bI M j *
  (1+(p:Q)*((2/3:Q)*(H j-H (M+j)+H M)))):=by
  intro j hj;have h4:j≤ M:=by simp at hj;omega
  have h5:bN (p-1) j =(3:Q)^(p-1)*(-1:Q)^j *(((choose (2*j) j*choose (3*j) j *
   choose (p-1) (3*j):Q)/(-27:Q)^j) /
   (choose (p-1) j:Q)):=by
   unfold bN
   have hc:(choose (2*j) j*choose (3*j) j *choose (p-1) (3*j):Q) =(choose (p-1) j:Q) *
    (choose (p-1-j) (2*j)*choose (2*j) j:Q):=by
    exact_mod_cast cu (show 3*j≤ p-1 by omega)
   have hcp:(choose (p-1) j:Q)≠0 :=z5 (cP (by omega)).ne'
   have h6:(3:Q)^(p-1)=(3:Q)^(p-1-3*j)*(27:Q)^j:=by
    rw[show (27:Q)^j=(3:Q)^(3*j) by
     rw[show (27:Q)=(3:Q)^3 by norm_num,←pM],
     ←pA,show p-1-3*j+3*j=p-1 by omega]
   have h7:(-27:Q)^j=(-1:Q)^j*(27:Q)^j:=by rw[show (-27:Q)=(-1)*27 by norm_num,mP]
   have hn1:(-1:Q)^j*(-1:Q)^j=1:=(by rw[←pA,←tM,(eT j).neg_one_pow]);rw[hc,h6,h7]
   have h8:(27:Q)^j≠0:=pN j (by norm_num);have h9:(-1:Q)^j≠0:=pN j (by norm_num);field_simp
  rw[h5,dE hp hp3 h4]
  have e:¬(p∣choose (p-1) j):=fun hd=> by
   have hC:p∣(p-1).factorial :=dvd_trans (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _)
    (by rw[cF (show j≤ p-1 by omega)])
   exact Nat.not_le.mpr (by omega:p-1< p) (hp.dvd_factorial.mp hC)
  have h0:(choose (p-1) j:Q)≠0 :=z5 (cP (by omega)).ne';refine cb hp e ?_
  have hl:(choose (p-1) j:Q) *((3:Q)^(p-1)*(-1:Q)^j *((-1:Q)^j*(choose M j*choose (M+j) j:Q) *
   (∏ i∈Icc 1 j,((1-(p:Q)/(3*(i:Q))) *(1-2*(p:Q)/(3*(M:Q)+3*(i:Q))))) /
   (choose (p-1) j:Q))) =
   (3:Q)^(p-1)*(-1:Q)^M*bI M j *((-1:Q)^j*∏ i∈Icc 1 j,((1-(p:Q)/(3*(i:Q))) *
    (1-2*(p:Q)/(3*(M:Q)+3*(i:Q))))):=by
   have hD:(-1:Q)^M*(-1:Q)^(M+j)=(-1:Q)^j:=(by rw[pA,←mA,←pA,←tM,(eT M).neg_one_pow,oM]);unfold bI
   have hN:(choose (p-1) j:Q)≠0:=z5 (cP (by omega)).ne';field_simp
   linear_combination (-(choose M j:Q)*(choose (M+j) j:Q) *∏ x∈Icc 1 j,(3-(p:Q)/(x:Q)) *
    (3-(p:Q)*2/((M:Q)+(x:Q)))/(3:Q)^2)*hD
  rw[hl]
  have b:RC p 2 (∏ i∈Icc 1 j,((1-(p:Q)/(3*(i:Q))) *(1-2*(p:Q)/(3*(M:Q)+3*(i:Q)))))
   (1+(p:Q)*(-(1/3:Q)*H j-(2/3:Q)*(H (M+j)-H M))):=by
   rw[pD]
   have s:∀(c:ℕ→Q),(∀ i∈Icc 1 j,bq p (c i)) →RC p 2 (∏ i∈Icc 1 j,(1+(p:Q)*c i))
    (1+(p:Q)*∑ i∈Icc 1 j,c i):=fun c hc=> by
    refine bg hp (bv (by omega:2≤ 3) (b7 hp (by omega) _ c hc)) ?_
    apply bi
    set s1:=∑ i∈Icc 1 j,c i;set s2:=∑ i∈Icc 1 j,(c i)^2
    rw[show 1+(p:Q)*s1+(p:Q)^2/2*(s1^2-s2)-(1+(p:Q)*s1) =(p:Q)^2*((2:Q)⁻¹*(s1^2-s2)) by ring]
    exact Y hp 2 (V hp (by
     simpa using bb (n:=2) hp (J (by omega) (by omega)))
     (bn hp (bc hp (bU hp _ _ hc) 2) (bU hp _ _ fun i hi=> bc hp (hc i hi) 2)))
   have hE:∀ i∈Icc 1 j,bq p (-(1/(3*(i:Q)))):=fun i hi=> by
    rcases z1 hi with ⟨h1,hij⟩
    have : ((3*i:ℕ):Q)=3*(i:Q):=(by push_cast;rfl);have l:¬(p∣3*i):=J (by omega) (by omega)
    have hpi:=bl (bb hp l);rwa[oD,←this]
   have hF:∀ i∈Icc 1 j,bq p (-(2/(3*(M:Q)+3*(i:Q)))) :=fun i hi=> by
    rcases z1 hi with ⟨h1,hij⟩
    have hG:¬(p∣3*(M+i)):=fun hd=> by
     rcases hp.dvd_mul.mp hd with h3 | hmi
     · exact ey hp3 h3
     · exact J (by omega) (by omega) hmi
    have m:((3*(M+i):ℕ):Q)=3*(M:Q)+3*(i:Q):=(by push_cast;ring);rw[←m];exact bl (be hp (G hp 2) hG)
   have hA:RC p 2 (∏ i∈Icc 1 j,(1-(p:Q)/(3*(i:Q)))) (1+(p:Q)*(-(1/3:Q)*H j)):=by
    have h:=s (fun i => -(1/(3*(i:Q)))) hE
    have h1:(∏ i∈Icc 1 j,(1+(p:Q) * -(1/(3*(i:Q))))) =∏ i∈Icc 1 j,(1-(p:Q)/(3*(i:Q))) :=
     pG rfl fun i _=> by ring
    have h2:(∑ i∈Icc 1 j,-(1/(3*(i:Q)))) = -(1/3:Q)*H j:=by
     rw[cj,mS];exact sC rfl fun i _=> by ring
    rwa[h1,h2] at h
   have hB:RC p 2 (∏ i∈Icc 1 j,(1-2*(p:Q)/(3*(M:Q)+3*(i:Q))))
    (1+(p:Q)*(-(2/3:Q)*(H (M+j)-H M))):=by
    have h:=s (fun i => -(2/(3*(M:Q)+3*(i:Q)))) hF
    have hs:∑ i∈Icc 1 j,-(2/(3*(M:Q)+3*(i:Q))) = -(2/3:Q)*(H (M+j)-H M):=by
     have : ∀ k:ℕ,∑ i∈Icc 1 k,1/((M:Q)+(i:Q)) =H (M+k)-H M:=fun k=> by
      induction k with
      | zero=> simp
      | succ k ihk =>
       rw[sT (by omega),ihk,show M+(k+1)=(M+k)+1 by omega,ci];push_cast;ring
     rw[←this j,mS]
     refine sC rfl fun i _=> by
      have : (M:Q)+(i:Q)≠0:=by
       have:=(z1 ‹_›).1;have : (1:Q)≤(i:Q):=Nat.cast_le.mpr this
       have : (0:Q)≤(M:Q):=Nat.cast_nonneg M;linarith
      field_simp
    have h1:(∏ i∈Icc 1 j,(1+(p:Q) * -(2/(3*(M:Q)+3*(i:Q))))) =
     ∏ i∈Icc 1 j,(1-2*(p:Q)/(3*(M:Q)+3*(i:Q))) :=
     pG rfl fun i _=> by ring
    rwa[h1,hs] at h
   set uA:= -(1/3:Q)*H j;set uB:= -(2/3:Q)*(H (M+j)-H M)
   have t:bq p uA:=V hp (bl (be (n:=3) hp (bC hp) (ey hp3))) (bH hp (by omega))
   have u:bq p uB:=V hp (bl (be (n:=3) hp (G hp 2) (J (by omega) hp3)))
    (bn hp (bH hp (by omega)) (bH hp (by omega)))
   have hH:=dg hp (bX hp hA (bu hp (bC hp) (V hp (G hp p) t)))
    (bu hp (bC hp) (V hp (G hp p) u)) hA hB
   refine bg hp hH ?_
   apply bi
   have hJ:(1+(p:Q)*uA)*(1+(p:Q)*uB) -(1+(p:Q)*(-(1/3:Q)*H j-(2/3:Q)*(H (M+j)-H M))) =
    (p:Q)^2*(uA*uB):=by simp only[uA,uB];ring
   rw[hJ];exact Y hp 2 (V hp t u)
  have o:RC p 2 (choose (p-1) j:Q) ((-1:Q)^j*(1-(p:Q)*H j)):=by
   refine bg hp (bv (by omega:2≤ 3) (bY hp hp3 (by omega))) ?_
   apply bi
   rw[show (-1:Q)^j*(1-(p:Q)*H j+(p:Q)^2/2*(H j^2-H2 j)) -(-1:Q)^j*(1-(p:Q)*H j) =
    (p:Q)^2*((-1:Q)^j*(2:Q)⁻¹*(H j^2-H2 j)) by ring]
   exact Y hp 2 (V hp (V hp (bc hp (bj hp (-1)) j) (by
    simpa using bb (n:=2) hp (J (by omega) (by omega))))
    (bn hp (bc hp (bH hp (by omega)) 2) (ca hp (by omega))))
  set C0:=(3:Q)^(p-1)*(-1:Q)^M*bI M j
  have q:bq p C0:=V hp (V hp (bc hp (G hp 3) (p-1)) (bc hp (bj hp (-1)) M))
   (V hp (bc hp (bj hp (-1)) (M+j)) (V hp (G hp _) (G hp _)))
  have f:RC p 2 ((choose (p-1) j:Q) *(C0*(1+(p:Q)*((2/3:Q)*(H j-H (M+j)+H M))))) (C0*((-1:Q)^j *
   (1+(p:Q)*(-(1/3:Q)*H j-(2/3:Q)*(H (M+j)-H M))))):=by
   set v:=(2/3:Q)*(H j-H (M+j)+H M)
   have hv:bq p v:=V hp (be (n:=3) hp (G hp 2) (J (by omega) hp3))
    (bu hp (bn hp (bH hp (by omega)) (bH hp (by omega))) (bH hp (by omega)))
   have h1:=bE hp o (V hp q (bu hp (bC hp) (V hp (G hp p) hv)));refine bg hp h1 ?_
   apply bi
   rw[show (-1:Q)^j*(1-(p:Q)*H j)*(C0*(1+(p:Q)*v)) -C0*((-1:Q)^j *
    (1+(p:Q)*(-(1/3:Q)*H j-(2/3:Q)*(H (M+j)-H M)))) =
    (p:Q)^2*(-C0*(-1:Q)^j*H j*v) by simp only[v];ring]
   exact Y hp 2 (V hp (V hp (V hp (bl q) (bc hp (bj hp (-1)) j)) (bH hp (by omega))) hv)
  exact bg hp (bd hp q (bd hp (bc hp (bj hp (-1)) j) b)) (bV f)
 refine bg hp (bD hp _ _ _ g) ?_
 rcases d4 M with ⟨hL0,hL1,_⟩
 have d:∑ j∈range (M+1),(3:Q)^(p-1)*(-1:Q)^M*bI M j *(1+(p:Q)*((2/3:Q)*(H j-H (M+j)+H M))) =
  (3:Q)^(p-1)*(-1:Q)^M*(1+(p:Q)*((2/3:Q)*H M)):=by
  have : ∀ j:ℕ,(3:Q)^(p-1)*(-1:Q)^M*bI M j *(1+(p:Q)*((2/3:Q)*(H j-H (M+j)+H M))) =
   (3:Q)^(p-1)*(-1:Q)^M*(1+(p:Q)*((2/3:Q)*H M)) *bI M j +
   (3:Q)^(p-1)*(-1:Q)^M*((2/3:Q)*(p:Q)) *(bI M j*(H j-H (M+j))):=fun j=> by ring
  simp_rw[this,sA,←mS,hL0,hL1,m1,m0,a0]
 rw[d,←b5 hp hp3,show (3:Q)^(p-1)=1+(p:Q)*fQ p 3 from bA 3 hp]
 have hL:RC p 1 ((2/3:Q)*H M) (-fQ p 3):=by
  have h1:=bv (by omega:1≤ 2) (en hp hp3);have hq3:=bK hp (ey hp3);have w:=bb hp (ey hp3)
  have h2:RC p 1 (H M) (-(3/2:Q)*fQ p 3):=by
   refine bg hp h1 ?_
   apply bi
   rw[show -(3/2:Q)*fQ p 3+(3/4:Q)*(p:Q)*fQ p 3^2 -(1/3:Q)*(p:Q)*H2 M - -(3/2:Q)*fQ p 3 =
    (p:Q)^1*(3*(2:Q)⁻¹^2*fQ p 3^2-(3:Q)⁻¹*H2 M) by ring]
   exact Y hp 1 (bn hp (V hp (V hp (G hp 3) (bc hp (by
    simpa using bb (n:=2) hp (J (by omega) (by omega))) 2))
    (bc hp hq3 2)) (V hp w (ca hp (by omega))))
  have h3:=bd hp (V hp (G hp 2) w) h2
  convert h3 using 1<;>(simp only[cF2];ring)
 have y:=bt hp hL;have hq3:=bK hp (ey hp3)
 have z:=bd hp (V hp (bu hp (bC hp) (V hp (G hp p) hq3)) (bj hp (jacobiSym (p:ℤ) 3)))
  (br hp (bo p 2 1) y)
 have r:RC p 2 ((1+(p:Q)*fQ p 3)*(jacobiSym (p:ℤ) 3:Q) *(1+(p:Q)*((2/3:Q)*H M)))
  ((1+(p:Q)*fQ p 3)*(jacobiSym (p:ℤ) 3:Q) *(1+(p:Q) * -fQ p 3)):=z
 exact bg hp r (by
  apply bi
  rw[show (1+(p:Q)*fQ p 3)*(jacobiSym (p:ℤ) 3:Q) *(1+(p:Q) * -fQ p 3)-(jacobiSym (p:ℤ) 3:Q) =
   (p:Q)^2*(-(jacobiSym (p:ℤ) 3:Q)*fQ p 3^2) by ring]
  exact Y hp 2 (V hp (bl (bj hp _)) (bc hp hq3 2)))
private lemma dD {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) : RC p 1 (Gd (p-1)) 0 := by
 rw[←dl (p-1)];have h0:(0:Q)=∑ _j∈range ((p-1)/3+1),(0:Q):=by simp
 rw[h0];refine bD hp _ _ _ fun j hj => ?_
 have c:3*j≤ p-1:=by simp at hj;omega
 have b:RC p 1 (H j-H (p-1-j)) 0:=by
  have h0:=bJ hp (bo p 1 (H j)) (dr (k:=j) hp hp3 (by omega));rwa[s0] at h0
 unfold bN
 simpa[mul_zero] using bd hp (V hp (V hp (G hp (choose (p-1-j) (2*j))) (G hp (choose (2*j) j)))
  (bc hp (G hp 3) (p-1-3*j))) b
private lemma da (n : ℕ) (x : Q) :
 ∑ d∈Icc 1 n,x^d*(choose n d:Q)/(d:Q) = ∑ m∈Icc 1 n,((1+x)^m-1)/(m:Q) := by
 induction n with
 | zero=> simp
 | succ n ih =>
  conv_rhs => rw[sT (by omega),←ih]
  have c:∑ d∈Icc 1 (n+1),x^d*(choose (n+1) d:Q)/(d:Q) -∑ d∈Icc 1 n,x^d*(choose n d:Q)/(d:Q) =
   ∑ d∈Icc 1 (n+1),x^d*(choose n (d-1):Q)/(d:Q):=by
   rw[sT (by omega),sT (by omega)];simp only[cE,aT,cO,m1];rw[add_sub_right_comm,←sB];congr 1
   refine sC rfl fun d hd => ?_
   rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp (z1 hd).1) with
    ⟨t,rfl⟩
   rw[show t.succ=t+1 from rfl,aT,cS,cA];ring
  have e:∑ d∈Icc 1 (n+1),x^d*(choose n (d-1):Q)/(d:Q) =((1+x)^(n+1)-1)/((n+1:ℕ):Q):=by
   have b:∀ d∈Icc 1 (n+1),x^d*(choose n (d-1):Q)/(d:Q) =
    (1/((n+1:ℕ):Q))*(x^d*(choose (n+1) d:Q)):=by
    intro d hd
    rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp (z1 hd).1) with
     ⟨t,rfl⟩
    have hc:((n+1:ℕ):Q)*(choose n t:Q) =((t+1:ℕ):Q)*(choose (n+1) (t+1):Q):=by
     have h:=mC n t;rw[mK _ (t+1)] at h;exact_mod_cast h
    rw[show t.succ=t+1 from rfl];simp only[Nat.add_sub_cancel];have g:((t+1:ℕ):Q)≠0:=by positivity
    have i:((n+1:ℕ):Q)≠0:=(by positivity);field_simp;linear_combination x^(t+1)*hc
   rw[sC rfl b,←mS]
   have f:(1+x)^(n+1) =1+∑ d∈Icc 1 (n+1),x^d*(choose (n+1) d:Q):=by
    rw[aK 1 x,add_pow,rI,Finset.sum_eq_sum_Ico_succ_bot (by omega:0< n+2),zA,c6]
    simp only[pZ,cR,cO,m1,oW]
   have : ∑ d∈Icc 1 (n+1),x^d*(choose (n+1) d:Q) =(1+x)^(n+1)-1:=(by linarith);rw[this];ring
  linarith
private lemma du {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (x : Q) (hx : bq p x) :
 RC p 1 (∑ k∈Icc 1 (p-1),(1-x)^k/(k:Q)) (-((x^p+(1-x)^p-1)/(p:Q))) := by
 have d:Odd p:=hp.odd_of_ne_two (by omega)
 have f : -((x^p+(1-x)^p-1)/(p:Q)) =∑ k∈Icc 1 (p-1),-((-1:Q)^k*((choose p k:Q)/(p:Q)))*(1-x)^k:=by
  have h5:(x:Q)^p=(-(1-x)+1)^p:=by congr 1;ring
  rw[h5,add_pow,sR,rI,Finset.sum_eq_sum_Ico_succ_bot (by omega:0< p),zA,dY (by omega)]
  simp only[pZ,oW,m1,cR,cO,cE]
  have b:(-(1-x))^p = -(1-x)^p:=by rw[show -(1-x)=(-1)*(1-x) by ring,mP,d.neg_one_pow,nO]
  rw[b,show 1+(∑ k∈Icc 1 (p-1),(-(1-x))^k*(choose p k:Q)) + -(1-x)^p+(1-x)^p-1 =
   ∑ k∈Icc 1 (p-1),(-(1-x))^k*(choose p k:Q) by ring,
   sum_div,←sN]
  refine sC rfl fun k _=> by
   rw[show -(1-x)=(-1)*(1-x) by ring,mP];ring
 rw[f];refine bV (bD hp _ _ _ fun k hk => ?_)
 rcases z1 hk with ⟨h1,hkp⟩
 have g:(choose p k:Q)/(p:Q)=(choose (p-1) (k-1):Q)/(k:Q):=by
  have h0:=mC (p-1) (k-1);rw[show k-1+1=k by omega,show p-1+1=p by omega] at h0
  have e:=h0.symm;rw[mK] at e
  have hq:(k:Q)*(choose p k:Q) =(p:Q)*(choose (p-1) (k-1):Q):=by exact_mod_cast e
  have i:(p:Q)≠0:=z5 hp.ne_zero;have j:(k:Q)≠0:=z5 (by omega);field_simp;linarith
 have h:RC p 1 (choose (p-1) (k-1):Q) ((-1:Q)^(k-1)):=by
  refine bg hp (bv (by omega:1≤ 3) (bY hp hp3 (k:=k-1) (by omega))) ?_
  apply bi
  rw[show (-1:Q)^(k-1)*(1-(p:Q)*H (k-1) +(p:Q)^2/2*(H (k-1)^2-H2 (k-1)))-(-1:Q)^(k-1) =
   (p:Q)^1*((-1:Q)^(k-1)*(-H (k-1) +(p:Q)*(2:Q)⁻¹*(H (k-1)^2-H2 (k-1)))) by ring]
  exact Y hp 1 (V hp (bc hp (bj hp (-1)) (k-1)) (bu hp (bl (bH hp (by omega)))
   (V hp (V hp (G hp p) (by
    simpa using bb (n:=2) hp (J (by omega) (by omega))))
    (bn hp (bc hp (bH hp (by omega)) 2) (ca hp (by omega))))))
 rw[g]
 have hm:=bE hp (bd hp (bl (bc hp (bj hp (-1)) k)) (bE hp h (bb hp (J h1 (by omega)))))
  (bc hp (bn hp (bC hp) hx) k)
 have c : -((-1:Q)^k)*((-1:Q)^(k-1)*(k:Q)⁻¹)*(1-x)^k =(1-x)^k/(k:Q):=by
  have : (-1:Q)^k*(-1:Q)^(k-1) = -1:=by
   rw[←pA,show k+(k-1)=2*(k-1)+1 by omega];exact (oT (k-1)).neg_one_pow
  calc -((-1:Q)^k)*((-1:Q)^(k-1)*(k:Q)⁻¹)*(1-x)^k
      = -((-1:Q)^k*(-1:Q)^(k-1))*((1-x)^k*(k:Q)⁻¹):=by ring
    _=(1-x)^k/(k:Q):=by rw[this,dI];ring
 have h1 : -(((-1:ℤ):Q)^k) = -((-1:Q)^k):=(by norm_num);rw[h1,c] at hm;convert hm using 1;ring
private lemma ea {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
 RC p 1 (∑ m∈Icc 1 ((p-1)/2),(9:Q)^m/(m:Q)) (-6*fQ p 2) := by
 set N:=(p-1)/2;have l:2*N=p-1:=by rcases hp.odd_of_ne_two (by omega) with ⟨k,hk⟩;omega
 have f:∑ m∈Icc 1 N,(9:Q)^m/(m:Q) =(∑ k∈Icc 1 (p-1),(3:Q)^k/(k:Q)) +
  (∑ k∈Icc 1 (p-1),(-3:Q)^k/(k:Q)):=by
  rw[←sA];let Sev:=(Icc 1 (p-1)).filter fun k=> k % 2=0
  have e:∑ k∈Icc 1 (p-1),((3:Q)^k/(k:Q)+(-3:Q)^k/(k:Q)) =
   ∑ k∈Sev,((3:Q)^k/(k:Q)+(-3:Q)^k/(k:Q)):=by
   symm
   refine sS (filter_subset _ _) fun k hk hne => ?_
   simp only[Sev,mF] at hne;have ho:Odd k:=Nat.not_even_iff_odd.mp fun ⟨m,hm⟩ => hne ⟨hk,by omega⟩
   rw[show (-3:Q)=(-1)*3 by ring,mP,ho.neg_one_pow];ring
  rw[e];refine sJ (fun m _=> 2*m) ?_ ?_ ?_ ?_
  · intro m hm;have:=z1 hm;simp only[Sev,mF,mI];omega
  · intro _ _ _ _ h;omega
  · intro k hk;simp only[Sev,mF,mI] at hk;exact ⟨k/2,z2 (by omega),by omega⟩
  · intro m hm;have he:Even (2*m):=eT m;have n:(m:Q)≠0:=z5 (by have:=(z1 hm).1;omega)
    rw[show (-3:Q)=(-1)*3 by ring,mP,he.neg_one_pow,oM,pM,show (3:Q)^2=9 by norm_num,cM,cF2]
    field_simp;ring
 have d:=du hp hp3 (-2) (bj hp (-2));rw[show (1:Q)-(-2)=3 by norm_num] at d
 have b:=du hp hp3 4 (G hp 4);rw[show (1:Q)-4 = -3 by norm_num] at b
 have c:Odd p:=hp.odd_of_ne_two (by omega)
 have g : -(((-2:Q)^p+(3:Q)^p-1)/(p:Q)) =2*fQ p 2-3*fQ p 3:=by
  have h2:(-2:Q)^p = -2*(2:Q)^(p-1):=by
   rw[show (-2:Q)=(-1)*2 by ring,mP,c.neg_one_pow]
   (conv_lhs => rw[show p=(p-1)+1 by omega,pS]);ring
  have h3:(3:Q)^p=3*(3:Q)^(p-1):=by (conv_lhs => rw[show p=(p-1)+1 by omega,pS]);ring
  have hp0:(p:Q)≠0:=z5 hp.ne_zero
  rw[h2,h3,show (2:Q)^(p-1)=1+(p:Q)*fQ p 2 from bA 2 hp,show (3:Q)^(p-1)=1+(p:Q)*fQ p 3 from
   bA 3 hp]
  field_simp;ring
 have i:RC p 1 (-(((4:Q)^p+(-3:Q)^p-1)/(p:Q))) (-8*fQ p 2+3*fQ p 3):=by
  have h4:(4:Q)^p=4*((2:Q)^(p-1))^2:=by
   rw[show (4:Q)=(2:Q)^2 by norm_num,←pM,←pM]
   conv_lhs => rw[show 2*p=2+(p-1)*2 by omega,pA]
  have h3:(-3:Q)^p = -3*(3:Q)^(p-1):=by
   rw[show (-3:Q)=(-1)*3 by ring,mP,c.neg_one_pow]
   (conv_lhs => rw[show p=(p-1)+1 by omega,pS]);ring
  have hp0:(p:Q)≠0:=z5 hp.ne_zero;apply bi
  have j : -(((4:Q)^p+(-3:Q)^p-1)/(p:Q)) -(-8*fQ p 2+3*fQ p 3) =(p:Q)^1*(-4*fQ p 2^2):=by
   rw[h4,h3,show (2:Q)^(p-1)=1+(p:Q)*fQ p 2 from bA 2 hp,show (3:Q)^(p-1)=1+(p:Q)*fQ p 3 from
    bA 3 hp]
   field_simp;ring
  rw[j];exact Y hp 1 (V hp (bj hp (-4)) (bc hp (bK hp (J (by omega) (by omega))) 2))
 rw[g] at d;rw[f];convert br hp d (bg hp b i) using 1
 ring
/-- Third conjecture of Sun for `A245329`: for every prime `p`,
`∑_{k=1}^{p-1} (-1)^k a(k) / k ≡ -3 (2^p - 2) / p (mod p)`. -/
theorem alternating_reciprocal_sum_mod_prime :
    ∀ p : ℕ, p.Prime →
      RatCong p 1 (∑ k ∈ Finset.Ico 1 p, ((-1) ^ k * a k : ℚ) / k)
        (-3 * ((2 : ℚ) ^ p - 2) / p) := by
 intro p hp;by_cases hp3:3< p
 · set N:=(p-1)/2;set D:=3*N
   have h2N:2*N=p-1:=by rcases hp.odd_of_ne_two (by omega) with ⟨k,hk⟩;omega
   have v:∑ k∈Ico 1 p,((-1)^k*a k:Q)/(k:Q) =H (p-1)+∑ d∈Icc 1 D,(-2:Q)^d *∑ j∈range (d/3+1),
    (choose (2*j) j*choose (3*j) j*choose d (3*j):Q) *(-3:Q)^(d-3*j) *∑ s∈range (j+1),
     (if j≤ N then (choose j s:Q) *(choose (p-1) (d-s):Q)/((d-s:ℕ):Q) else 0):=by
    have h1:∀ k∈Ico 1 p,((-1)^k*a k:Q)/(k:Q) =1/(k:Q)+∑ d∈Icc 1 D,(-2:Q)^d *∑ j∈range (d/3+1),
     (choose (2*j) j*choose (3*j) j*choose d (3*j):Q) *(-3:Q)^(d-3*j) *
      (if j≤ N then (choose (k+j) d:Q)/(k:Q) else 0):=by
     intro k hk;rcases z6 hk with ⟨hk1,hkp⟩
     have h9:((-1)^k*a k:Q)=∑ d∈range (D+1),(-2:Q)^d *∑ j∈range (d/3+1),
      (choose (2*j) j*choose (3*j) j*choose d (3*j):Q) *
       (-3:Q)^(d-3*j)*(choose (k+j) d:Q):=by
      have u:=cG (Int.cast (R:=Q)) (c7 k D (by omega));push_cast at u;exact u
     rw[h9,rI,Finset.sum_eq_sum_Ico_succ_bot (by omega:0< D+1),zA,c6,add_div];congr 1
     · simp
     · rw[sum_div];refine sC rfl fun d hd => ?_
       rw[mul_div_assoc,sum_div];congr 1
       refine sC rfl fun j hj => ?_
       by_cases c:j≤ N
       · rw[if_pos c];ring
       · rw[if_neg c];have h3j:3*j≤ d:=by simp at hj;omega
         have hA:k+j< d:=(by omega);simp[Nat.choose_eq_zero_of_lt hA]
    rw[sC rfl h1,sA];congr 1
    · rw[cj,show Ico 1 p=Icc 1 (p-1) by ext x;simp;omega]
    · rw[sV];refine sC rfl fun d hd => ?_
      have g:1≤ d:=(z1 hd).1;rw[←mS];congr 1
      rw[sV];refine sC rfl fun j hj => ?_
      have h3j:3*j≤ d:=(by simp at hj;omega);rw[←mS];congr 1
      by_cases c:j≤ N
      · simp_rw[if_pos c]
        have hB:∀ k∈Ico 1 p,(choose (k+j) d:Q)/(k:Q) =∑ s∈range (j+1),(choose j s:Q) *
         (choose (k-1) (d-s-1):Q)/((d-s:ℕ):Q):=by
         intro k hk;rcases z6 hk with ⟨hk1,_⟩
         rw[dh k j d (by omega),Nat.cast_sum,sum_div];refine sC rfl fun s hs => ?_
         have hsj:s≤ j:=(by simp at hs;omega);have hds:1≤ d-s:=by omega
         have hc:((d-s:ℕ):Q)*(choose k (d-s):Q) =(k:Q)*(choose (k-1) (d-s-1):Q):=by
          have h0:=mC (k-1) (d-s-1);rw[show d-s-1+1=d-s by omega,show k-1+1=k by omega] at h0
          have y:=h0.symm;rw[mK] at y;exact_mod_cast y
         have hk0:(k:Q)≠0:=z5 (by omega);have hM:((d-s:ℕ):Q)≠0:=by positivity
         push_cast;field_simp;linear_combination (choose j s:Q)*hc
        rw[sC rfl hB,sV];refine sC rfl fun s hs => ?_
        have hsj:s≤ j:=by simp at hs;omega
        have o:∑ k∈Ico 1 p,(choose (k-1) (d-s-1):Q) =(choose (p-1) (d-s):Q):=by
         have z:∑ k∈Ico 1 p,choose (k-1) (d-s-1) =∑ m∈range (p-1),choose m (d-s-1):=by
          refine sJ (fun k _=> k-1) ?_ ?_ ?_ ?_
          · intro k hk;have:=z6 hk;simp;omega
          · intro k1 hk1 k2 hk2 h;have:=z6 hk1;have:=z6 hk2;omega
          · intro m hm;refine ⟨m+1,?_,by omega⟩;simp at hm ⊢;omega
          · intro _ _;rfl
         have:=fq (p-1) (d-s-1);rw[show d-s-1+1=d-s by omega] at this;exact_mod_cast z.trans this
        rw[←o,mS,sum_div]
      · simp[c]
   rw[v]
   have w:∀ d∈Icc p D,RC p 1 ((-2:Q)^d*∑ j∈range (d/3+1),
    (choose (2*j) j*choose (3*j) j*choose d (3*j):Q) *(-3:Q)^(d-3*j) *∑ s∈range (j+1),
     (if j≤ N then (choose j s:Q) *(choose (p-1) (d-s):Q)/((d-s:ℕ):Q) else 0)) 0:=by
    intro d hd;rcases z1 hd with ⟨hdp,hdD⟩
    suffices hs:∀ j∈range (d/3+1),RC p 1 ((choose (2*j) j*choose (3*j) j*choose d (3*j):Q) *
     (-3:Q)^(d-3*j) *
     ∑ s∈range (j+1),(if j≤ N then (choose j s:Q) *
      (choose (p-1) (d-s):Q)/((d-s:ℕ):Q) else 0)) 0 by
     have h0:=bd hp (bc hp (bj hp (-2)) d) (bD hp _ _ (fun _=>(0:Q)) hs)
     simpa only[sum_const_zero,m0,iC,iF2] using h0
    intro j hj;have h3j:3*j≤ d:=by simp at hj;omega
    by_cases c:j≤ N
    · by_cases h5:d< p+j
      · rcases dw hp hp3 hdp h5 h3j c with ⟨q,hq⟩
        have f:bq p (∑ s∈range (j+1),(if j≤ N then (choose j s:Q) *
         (choose (p-1) (d-s):Q)/((d-s:ℕ):Q) else 0)) :=
         bU hp _ _ fun s hs=> by
          rw[if_pos c];have hsj:s≤ j:=by simp at hs;omega
          by_cases hlt:p-1< d-s
          · simp[Nat.choose_eq_zero_of_lt hlt,dx]
          · exact be hp (V hp (G hp _) (G hp _)) (J (by omega) (by omega))
        have hqq:(choose (2*j) j*choose (3*j) j*choose d (3*j):Q) =
         (p:Q)*(q:Q):=by exact_mod_cast hq
        rw[hqq];have h2:=Y hp 1 (V hp (V hp (G hp q) (bc hp (bj hp (-3)) (d-3*j))) f)
        convert h2 using 1;push_cast;ring
      · have hC:∀ s∈range (j+1),(if j≤ N then (choose j s:Q) *
         (choose (p-1) (d-s):Q)/((d-s:ℕ):Q) else 0)=0:=fun s hs=> by
         have : s≤ j :=(by simp at hs;omega);simp[Nat.choose_eq_zero_of_lt (show p-1< d-s by omega)]
        rw[sZ hC,m0];exact bo p 1 0
    · simp[c,bo]
   have h3:∀ d∈Icc 1 (p-1),RC p 1 ((-2:Q)^d*∑ j∈range (d/3+1),
    (choose (2*j) j*choose (3*j) j*choose d (3*j):Q) *(-3:Q)^(d-3*j) *∑ s∈range (j+1),
     (if j≤ N then (choose j s:Q) *(choose (p-1) (d-s):Q)/((d-s:ℕ):Q) else 0))
    ((3/2:Q)*(-2:Q)^d*(choose (2*d) d:Q)/(d:Q)):=by
    intro d hd;rcases z1 hd with ⟨g,hdp⟩
    have e:RC p 1 (∑ j∈range (d/3+1),(choose (2*j) j*choose (3*j) j*choose d (3*j):Q) *
     (-3:Q)^(d-3*j) *
     ∑ s∈range (j+1),(if j≤ N then (choose j s:Q) *
      (choose (p-1) (d-s):Q)/((d-s:ℕ):Q) else 0))
     (∑ j∈range (d/3+1),bN d j/((d:Q)-(j:Q))):=by
     refine bD hp _ _ _ fun j hj => ?_
     have h3j:3*j≤ d:=(by simp at hj;omega);have c:j≤ N:=by omega
     have h4:RC p 1 (∑ s∈range (j+1),(if j≤ N then (choose j s:Q) *
      (choose (p-1) (d-s):Q)/((d-s:ℕ):Q) else 0))
      ((-1:Q)^d*((-1:Q)^j/(((d:Q)-(j:Q)) *(choose d j:Q)))):=by
      rw[←fm j d (by omega),mS];refine bD hp _ _ _ fun s hs => ?_
      have hsj:s≤ j:=(by simp at hs;omega);rw[if_pos c]
      have hD:RC p 1 (choose (p-1) (d-s):Q) ((-1:Q)^(d-s)):=by
       refine bg hp (bv (by omega:1≤ 3) (bY hp hp3 (k:=d-s) (by omega))) ?_
       apply bi
       rw[show (-1:Q)^(d-s)*(1-(p:Q)*H (d-s) +(p:Q)^2/2*(H (d-s)^2-H2 (d-s)))-(-1:Q)^(d-s) =
        (p:Q)^1*((-1:Q)^(d-s)*(-H (d-s) +(p:Q)*(2:Q)⁻¹*(H (d-s)^2-H2 (d-s)))) by ring]
       exact Y hp 1 (V hp (bc hp (bj hp (-1)) _) (bu hp (bl (bH hp (by omega)))
        (V hp (V hp (G hp p) (by
         simpa using bb (n:=2) hp (J (by omega) (by omega))))
         (bn hp (bc hp (bH hp (by omega)) 2) (ca hp (by omega))))))
      have hm:=bE hp (bd hp (G hp (choose j s)) hD) (bb (n:=d-s) hp (J (by omega) (by omega)))
      have hsign:(-1:Q)^(d-s)=(-1:Q)^d*(-1:Q)^s:=by
       have : (-1:Q)^d=(-1:Q)^(d-s)*(-1:Q)^s:=by rw[←pA,sK (by omega)]
       rw[this,mA,←pA,←tM,(eT s).neg_one_pow,m1]
      convert hm using 1
      · ring
      · rw[hsign,cB (by omega:s≤ d)];ring
     have hE:bq p ((choose (2*j) j:Q)*(choose (3*j) j:Q) *(choose d (3*j):Q)):=V hp
      (V hp (G hp _) (G hp _)) (G hp _)
     have hm:=bd hp (V hp hE (bc hp (bl (bB hp 3)) (d-3*j))) h4;convert hm using 1
     have hc:(choose (2*j) j*choose (3*j) j*choose d (3*j):Q) =
      (choose d j:Q)*(choose (d-j) (2*j)*choose (2*j) j:Q):=by
      exact_mod_cast cu h3j
     have hN:(choose d j:Q)≠0 :=z5 (cP (by omega)).ne'
     have h5:(d:Q)-(j:Q)≠0:=by have : (j:Q)<(d:Q):=Nat.cast_lt.mpr (by omega);linarith
     have hsign:(-3:Q)^(d-3*j)*(-1:Q)^d*(-1:Q)^j =(3:Q)^(d-3*j):=by
      rw[show (-3:Q)=(-1)*3 by ring,mP,show (-1:Q)^(d-3*j)*(3:Q)^(d-3*j)*(-1:Q)^d *
       (-1:Q)^j=((-1:Q)^(d-3*j)*(-1:Q)^d*(-1:Q)^j) *
       (3:Q)^(d-3*j) by ring,←pA,←pA,
       show d-3*j+d+j=2*(d-j) by omega,
       (eT _).neg_one_pow,oM]
     unfold bN;rw[hc];field_simp;rw[←hsign];ring
    rw[em d g] at e;have hm:=bd hp (bc hp (bl (bB hp 2)) d) e;convert hm using 1;ring
   have r:Icc 1 D=Icc 1 (p-1)∪Icc p D:=by ext x;simp only[mI,mU];omega
   rw[r,sU (z7 fun x a b=> by simp at a b;omega)]
   have h1:=br hp (bv (by omega:1≤ 2) (cq hp hp3)) (br hp (bD hp _ _ _ h3) (bD hp _ _ _ w))
   simp only[sum_const_zero,a0,zA] at h1;refine bg hp h1 ?_
   have i:Icc 1 (p-1)=Icc 1 N∪Icc (N+1) (p-1):=by ext x;simp only[mI,mU];omega
   rw[i,sU (z7 fun x a b=> by simp at a b;omega)]
   have h6:RC p 1 (∑ d∈Icc (N+1) (p-1),(3/2:Q)*(-2:Q)^d*(choose (2*d) d:Q)/(d:Q)) 0:=by
    have hF:(0:Q)=∑ _d∈Icc (N+1) (p-1),(0:Q):=(by simp);rw[hF];refine bD hp _ _ _ fun d hd => ?_
    rcases z1 hd with ⟨g,hdp⟩
    rcases c5 hp (k:=d) (by omega) (by omega) with ⟨q,hq⟩
    have hqq:(choose (2*d) d:Q)=(p:Q)*(q:Q):=(by exact_mod_cast hq);rw[hqq]
    rw[show (3/2:Q)*(-2:Q)^d*((p:Q)*(q:Q))/(d:Q) =
     (p:Q)^1*(3*(2:Q)⁻¹*(-2:Q)^d*(q:Q)/(d:Q)) by ring]
    exact Y hp 1 (be hp (V hp (V hp (V hp (G hp 3) (by
     simpa using bb (n:=2) hp (J (by omega) (by omega))))
     (bc hp (bj hp (-2)) d)) (G hp q))
     (J (by omega) (by omega)))
   have l:RC p 1 (∑ d∈Icc 1 N,(3/2:Q)*(-2:Q)^d*(choose (2*d) d:Q)/(d:Q)) ((3/2:Q)*∑ d∈Icc 1 N,
    (8:Q)^d*(choose N d:Q)/(d:Q)):=by
    rw[mS];refine bD hp _ _ _ fun d hd => ?_
    rcases z1 hd with ⟨g,hdN⟩
    have hG:RC p 1 (choose (2*d) d:Q) ((-4:Q)^d*(choose N d:Q)):=by
     refine bV (bg hp (bv (by omega:1≤ 2) (cV hp hp3 hdN)) ?_)
     apply bi
     rw[show (choose (2*d) d:Q)*(1-(p:Q)*(H (2*d)-1/2*H d)) -(choose (2*d) d:Q) =
      (p:Q)^1*(-(choose (2*d) d:Q)*(H (2*d)-(2:Q)⁻¹*H d)) by ring]
     exact Y hp 1 (V hp (bl (G hp _)) (bn hp (bH hp (by omega)) (V hp (by
      simpa using bb (n:=2) hp (J (by omega) (by omega)))
      (bH hp (by omega)))))
    have hm:=bE hp (bd hp (V hp (be (n:=2) hp (G hp 3) (J (by omega) (by omega)))
     (bc hp (bj hp (-2)) d)) hG)
     (bb hp (J g (by omega)))
    convert hm using 1
    · push_cast;ring
    · rw[show (8:Q)^d=(-2:Q)^d*(-4:Q)^d by rw[←mP];norm_num]
      push_cast;ring
   have h7:(3/2:Q)*∑ d∈Icc 1 N,(8:Q)^d*(choose N d:Q)/(d:Q) =
    (3/2:Q)*((∑ m∈Icc 1 N,(9:Q)^m/(m:Q))-H N):=by
    rw[da N 8,show (1:Q)+8=9 by norm_num,cj];congr 1
    rw[←sB];refine sC rfl fun m _=> by ring
   have hH:RC p 1 (H N) (-2*fQ p 2):=by
    refine bg hp (bv (by omega:1≤ 2) (dG hp hp3)) ?_
    apply bi
    rw[show -2*fQ p 2+(p:Q)*fQ p 2^2 - -2*fQ p 2 =(p:Q)^1*fQ p 2^2 by ring]
    exact Y hp 1 (bc hp (bK hp (J (by omega) (by omega))) 2)
   have h8:RC p 1 ((3/2:Q)*((∑ m∈Icc 1 N,(9:Q)^m/(m:Q))-H N)) (-3*((2:Q)^p-2)/(p:Q)):=by
    have hm:=bd hp (be (n:=2) hp (G hp 3) (J (by omega) (by omega))) (bJ hp (ea hp hp3) hH)
    convert hm using 1
    · simp only[cF2];rfl
    · unfold fQ fermatQuot;simp only[cF2]
      have hJ:(2:Q)^p=2*(2:Q)^(p-1):=by (conv_lhs => rw[show p=(p-1)+1 by omega,pS]);ring
      rw[hJ];ring
   exact bg hp (br hp (bg hp l (by rw[h7];exact h8)) h6) (by simp[bo])
 · have t:p=2∨p=3:=(by have:=hp.two_le;omega);rcases t with rfl | rfl
   · have heq:∑ k∈Ico 1 2,((-1)^k*a k:Q)/(k:Q)=7:=by
      rw[show Ico 1 2 = {1} by ext x;simp]
      simp[a,sum_range_succ];norm_num
     rw[heq];apply bi
     push_cast;rw[show (7:Q) - -3*((2:Q)^2-2)/2=(2:Q)^1*5 by norm_num];exact Y hp 1 (G hp 5)
   · have heq:∑ k∈Ico 1 3,((-1)^k*a k:Q)/(k:Q)=(15/2:Q):=by
      have hL:Ico 1 3 = {1,2}:=by ext x;simp only[mO,mem_insert,mem_singleton];omega
      rw[hL,sum_pair (by omega:(1:ℕ)≠2)];simp[a,sum_range_succ];norm_num
     rw[heq];apply bi;push_cast
     rw[show (15/2:Q) - -3*((2:Q)^3-2)/3 =(3:Q)^1*((9:Q)/((2:ℕ):Q)) by norm_num]
     exact Y hp 1 (be (n:=2) hp (G hp 9) (by omega))
private structure K3 (p : ℕ) where
  re : Zp p
  im : Zp p
private lemma K3.ext {p : ℕ} {z w : K3 p} (hre : z.re = w.re) (him : z.im = w.im) : z = w := by
 cases z;cases w;simp_all
private instance (p : ℕ) : Zero (K3 p) := ⟨⟨0, 0⟩⟩
private instance (p : ℕ) : One (K3 p) := ⟨⟨1, 0⟩⟩
private instance (p : ℕ) : Add (K3 p) := ⟨fun z w => ⟨z.re + w.re, z.im + w.im⟩⟩
private instance (p : ℕ) : Neg (K3 p) := ⟨fun z => ⟨-z.re, -z.im⟩⟩
private instance (p : ℕ) : Sub (K3 p) := ⟨fun z w => ⟨z.re - w.re, z.im - w.im⟩⟩
private instance (p : ℕ) : Mul (K3 p) :=
  ⟨fun z w=>⟨z.re*w.re-3*z.im*w.im,z.re*w.im+z.im*w.re⟩⟩
private instance (p : ℕ) : CommRing (K3 p) where
  zero := 0
  one := 1
  add := (· + ·)
  neg := Neg.neg
  sub := (· - ·)
  mul := (· * ·)
  nsmul := nsmulRec
  zsmul := zsmulRec
  npow := npowRec
  natCast n := ⟨(n : Zp p), 0⟩
  intCast z := ⟨(z : Zp p), 0⟩
  add_assoc a b c := K3.ext (aA _ _ _) (aA _ _ _)
  zero_add a := K3.ext (zA _) (zA _)
  add_zero a := K3.ext (a0 _) (a0 _)
  add_comm a b := K3.ext (aK _ _) (aK _ _)
  neg_add_cancel a := K3.ext (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg a b := K3.ext (sE _ _) (sE _ _)
  mul_assoc a b c := K3.ext (by change (a.re * b.re - 3 * a.im * b.im) * c.re -
      3 * (a.re * b.im + a.im * b.re) * c.im = _; change _ = a.re * (b.re * c.re -
      3 * b.im * c.im) - 3 * a.im * (b.re * c.im + b.im * c.re); ring)
    (by change (a.re * b.re - 3 * a.im * b.im) * c.im +
      (a.re * b.im + a.im * b.re) * c.re = a.re * (b.re * c.im + b.im * c.re) +
      a.im * (b.re * c.re - 3 * b.im * c.im); ring)
  one_mul a := K3.ext (by change 1 * a.re - 3 * 0 * a.im = a.re; ring)
    (by change 1 * a.im + 0 * a.re = a.im; ring)
  mul_one a := K3.ext (by change a.re * 1 - 3 * a.im * 0 = a.re; ring)
    (by change a.re * 0 + a.im * 1 = a.im; ring)
  zero_mul a := K3.ext (by change 0 * a.re - 3 * 0 * a.im = 0; ring)
    (by change 0 * a.im + 0 * a.re = 0; ring)
  mul_zero a := K3.ext (by change a.re * 0 - 3 * a.im * 0 = 0; ring)
    (by change a.re * 0 + a.im * 0 = 0; ring)
  left_distrib a b c := K3.ext
    (by change a.re * (b.re + c.re) - 3 * a.im * (b.im + c.im) =
      (a.re * b.re - 3 * a.im * b.im) + (a.re * c.re - 3 * a.im * c.im); ring)
    (by change a.re * (b.im + c.im) + a.im * (b.re + c.re) =
      (a.re * b.im + a.im * b.re) + (a.re * c.im + a.im * c.re); ring)
  right_distrib a b c := K3.ext
    (by change (a.re + b.re) * c.re - 3 * (a.im + b.im) * c.im =
      (a.re * c.re - 3 * a.im * c.im) + (b.re * c.re - 3 * b.im * c.im); ring)
    (by change (a.re + b.re) * c.im + (a.im + b.im) * c.re =
      (a.re * c.im + a.im * c.re) + (b.re * c.im + b.im * c.re); ring)
  mul_comm a b := K3.ext
    (by change a.re * b.re - 3 * a.im * b.im = b.re * a.re - 3 * b.im * a.im; ring)
    (by change a.re * b.im + a.im * b.re = b.re * a.im + b.im * a.re; ring)
  natCast_zero := K3.ext cZ rfl
  natCast_succ n := K3.ext (by change ((n + 1 : ℕ) : Zp p) = (n : Zp p) + 1; simp)
    (by change (0 : Zp p) = 0 + 0; simp)
  intCast_ofNat n := K3.ext (Int.cast_natCast n) rfl
  intCast_negSucc n := K3.ext
    (by change (Int.negSucc n : Zp p) = -(((n + 1 : ℕ) : Zp p)); simp [Int.negSucc_eq])
    (by change (0 : Zp p) = -0; simp)
private lemma K3.zr (p : ℕ) : (0 : K3 p).re = 0 := rfl
private lemma K3.zi (p : ℕ) : (0 : K3 p).im = 0 := rfl
private lemma K3.er (p : ℕ) : (1 : K3 p).re = 1 := rfl
private lemma K3.oi (p : ℕ) : (1 : K3 p).im = 0 := rfl
private lemma K3.ar {p : ℕ} (a b : K3 p) : (a + b).re = a.re + b.re := rfl
private lemma K3.ai {p : ℕ} (a b : K3 p) : (a + b).im = a.im + b.im := rfl
private lemma K3.nr {p : ℕ} (a : K3 p) : (-a).re = -a.re := rfl
private lemma K3.ni {p : ℕ} (a : K3 p) : (-a).im = -a.im := rfl
private lemma K3.sr {p : ℕ} (a b : K3 p) : (a - b).re = a.re - b.re := rfl
private lemma K3.si {p : ℕ} (a b : K3 p) : (a - b).im = a.im - b.im := rfl
private lemma K3.mr {p : ℕ} (a b : K3 p) :
    (a * b).re = a.re * b.re - 3 * a.im * b.im := rfl
private lemma K3.mi {p : ℕ} (a b : K3 p) :
    (a * b).im = a.re * b.im + a.im * b.re := rfl
open K3 (ar ai sr si nr ni mr mi er oi zr zi)
private def ba {p : ℕ} (c : Zp p) : K3 p := ⟨c, 0⟩
private def cx {p : ℕ} (z : K3 p) : K3 p := ⟨z.re, -z.im⟩
private def bW {p : ℕ} (z : K3 p) : Zp p := z.re ^ 2 + 3 * z.im ^ 2
private def bp {p : ℕ} (z : K3 p) : K3 p :=
  ⟨z.re*(bW z)⁻¹,-z.im*(bW z)⁻¹⟩
private def bZ {p : ℕ} (z : K3 p) : Prop := bW z ≠ 0
private def bx (p : ℕ) : K3 p := ⟨0, 1⟩
private def bO (p : ℕ) : K3 p := ⟨(2 : Zp p)⁻¹, (2 : Zp p)⁻¹⟩
private def bs (p : ℕ) : K3 p := ⟨(2 : Zp p)⁻¹, -(2 : Zp p)⁻¹⟩
private lemma ex {p : ℕ} (c : Zp p) : (ba c).re = c := rfl
private lemma dq {p : ℕ} (a b : Zp p) : ba (a + b) = ba a + ba b :=
  K3.ext rfl (by change (0:Zp p)=0+0;ring)
private lemma eL {p : ℕ} (a b : Zp p) : ba (a - b) = ba a - ba b :=
  K3.ext rfl (by change (0:Zp p)=0-0;ring)
private lemma dn {p : ℕ} (a : Zp p) : ba (-a) = -ba a :=
  K3.ext rfl (by change (0:Zp p) = -0;ring)
private lemma bw {p : ℕ} (a b : Zp p) : ba (a * b) = ba a * ba b :=
  K3.ext (by simp only[ba,mr];ring) (by simp only[ba,mi];ring)
private lemma K3.tr {p : ℕ} : (2 : K3 p).re = 2 := by
 change ((2:ℕ):Zp p)=2;norm_num
private lemma K3.ti {p : ℕ} : (2 : K3 p).im = 0 := rfl
private lemma fp {p : ℕ} : ba (0 : Zp p) = 0 := rfl
private lemma fv {p : ℕ} : ba (1 : Zp p) = 1 := rfl
private lemma cs {p : ℕ} : ba (2 : Zp p) = 2 := K3.ext (by simp [ba]; rfl) rfl
private lemma cW {p : ℕ} : ba (3 : Zp p) = 3 := K3.ext (by simp [ba]; rfl) rfl
private lemma e0 {p : ℕ} : ba (4 : Zp p) = 4 := K3.ext (by simp [ba]; rfl) rfl
private lemma cc {p : ℕ} (a : Zp p) (n : ℕ) : ba (a ^ n) = (ba a) ^ n := by
 induction n with
 | zero=> simp[pow_zero];rfl
 | succ n ih=> rw[pS,bw,ih,pS]
private lemma cg {p : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Zp p) :
 ba (∑ i∈s,f i)=∑ i∈s,ba (f i) := by
 classical
 induction s using Finset.induction_on with
 | empty=> exact rfl
 | insert x s hxs ih=> rw[sI hxs,sI hxs,dq,ih]
private lemma eB {p : ℕ} (a b : K3 p) : cx (a + b) = cx a + cx b :=
  K3.ext rfl (by change -(a.im+b.im) = -a.im + -b.im;ring)
private lemma eZ {p : ℕ} (a : K3 p) : cx (-a) = -cx a := K3.ext rfl rfl
private lemma ez {p : ℕ} (a b : K3 p) : cx (a * b) = cx a * cx b :=
  K3.ext (by change a.re*b.re-3*a.im*b.im =
      a.re*b.re-3*(-a.im)*(-b.im);ring)
    (by change -(a.re*b.im+a.im*b.re) =
      a.re*(-b.im)+(-a.im)*b.re;ring)
private lemma e2 {p : ℕ} (a : K3 p) (n : ℕ) : cx (a ^ n) = (cx a) ^ n := by
 induction n with
 | zero=> simp only[pZ];exact K3.ext rfl (by change -(0:Zp p)=0;ring)
 | succ n ih=> rw[pS,ez,ih,pS]
private lemma e6 {p : ℕ} (c : Zp p) : cx (ba c) = ba c :=
  K3.ext rfl (by simp[cx,ba])
private lemma cl {p : ℕ} (hp : p.Prime) {z : K3 p} (hz : bZ z) : z*bp z=1 := by
 let _:Fact p.Prime:=⟨hp⟩;apply K3.ext
 · change z.re*(z.re*(bW z)⁻¹)-3*z.im*(-z.im*(bW z)⁻¹)=1
   have : z.re*(z.re*(bW z)⁻¹)-3*z.im*(-z.im*(bW z)⁻¹) =bW z*(bW z)⁻¹:=by unfold bW;ring
   rw[this,mul_inv_cancel₀ hz]
 · change z.re*(-z.im*(bW z)⁻¹)+z.im*(z.re*(bW z)⁻¹)=0;ring
private lemma cm {p : ℕ} (hp : p.Prime) {z : K3 p} (hz : bZ z) :
    bp z * z = 1 := by rw [mK, cl hp hz]
private lemma bM {p : ℕ} (hp : p.Prime) {z w : K3 p}
    (hz : bZ z) (h : z * w = 1) : bp z = w := by
 calc bp z=bp z*(z*w):=by rw[h,m1]
   _=w:=by rw[←mA,cm hp hz,oM]
private lemma c9 {p : ℕ} (a b : K3 p) : bW (a * b) = bW a * bW b := by
 unfold bW;simp[mr,mi];ring
private lemma eA {p : ℕ} (hp : p.Prime) {a b : K3 p} (ha : bZ a) (hb : bZ b) : bZ (a*b) := by
 let _:Fact p.Prime:=⟨hp⟩;unfold bZ at *;rw[c9];exact mN ha hb
private lemma cv {p : ℕ} (hp : p.Prime) {c : Zp p} (hc : c ≠ 0) : bZ (ba c) := by
 let _:Fact p.Prime:=⟨hp⟩;unfold bZ bW ba;simpa using pN 2 hc
private lemma fn {p : ℕ} (hp : p.Prime) {c : Zp p} (hc : c ≠ 0) : bp (ba c)=ba c⁻¹ := by
 let _:Fact p.Prime:=⟨hp⟩;have h1:=cl hp (cv hp hc)
 have h2:ba c*ba c⁻¹=1:=by rw[←bw,mul_inv_cancel₀ hc];rfl
 have : ba c⁻¹*(ba c*bp (ba c))=ba c⁻¹:=(by rw[h1,m1]);rwa[←mA,mK (ba c⁻¹),h2,oM] at this
private lemma dT {p : ℕ} (hp : p.Prime) {z : K3 p} (hz : bZ z) : bZ (bp z) := by
 let _:Fact p.Prime:=⟨hp⟩;unfold bZ;intro h0;have:=c9 z (bp z);rw[cl hp hz,h0,m0] at this
 simp only[bW,er,oi] at this;norm_num at this
private lemma eK {p : ℕ} (hp : p.Prime) {z : K3 p} (hz : bZ z) : bp (bp z)=z := by
 have h1:=cl hp (dT hp hz);have : z*(bp z*bp (bp z))=z:=by rw[h1,m1]
 rwa[←mA,cl hp hz,oM] at this
private lemma eV {p : ℕ} (hp : p.Prime) {z : K3 p} (hz : bZ z) (n : ℕ) : (bp z)^n*z^n=1 := by
 rw[←mP,cm hp hz,oW]
private lemma dt (p : ℕ) : (bx p) ^ 2 = ba (-3) :=
  K3.ext (by simp only[sq,bx,ba,mr];ring)
    (by simp only[sq,bx,ba,mi];ring)
private lemma eY {p : ℕ} (hp : p.Prime) (a b : K3 p) : (a+b)^p=a^p+b^p := by
 have c:Ico 1 p=Icc 1 (p-1):=by ext k;simp only[mO,mI];omega
 rw[add_pow,sR,rI,Finset.sum_eq_sum_Ico_succ_bot hp.pos,zA,c]
 simp only[pZ,Nat.sub_zero,m1,cR,cO,Nat.sub_self,oM,cE]
 have d:∑ k∈Icc 1 (p-1),a^k*b^(p-k)*(choose p k:K3 p)=0 :=sZ fun k hk=> by
  rcases z1 hk with ⟨h1,hkp⟩
  have h0:(choose p k:K3 p)=0 :=
   K3.ext (by
    change (choose p k:Zp p)=0;rw[ZMod.natCast_eq_zero_iff]
    exact hp.dvd_choose_self (by omega) (by omega)) rfl
  rw[h0,m0]
 rw[d,a0];ring
private lemma cy {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (z : K3 p) :
 z^p=⟨z.re,(jacobiSym (p:ℤ) 3:Zp p)*z.im⟩ := by
 let _:Fact p.Prime:=⟨hp⟩;set N:=(p-1)/2
 have d:p=2*N+1:=by rcases hp.odd_of_ne_two (by omega) with ⟨k,hk⟩;omega
 have b:z=ba z.re+ba z.im*bx p :=K3.ext (by change z.re=z.re+(z.im*0-3*0*1);ring)
  (by change z.im=0+(z.im*1+0*0);ring)
 have c:(bx p)^p=ba (jacobiSym (p:ℤ) 3:Zp p)*bx p:=by
  calc (bx p)^p=(bx p)^(2*N+1):=by congr 1
    _=ba (jacobiSym (p:ℤ) 3:Zp p)*bx p:=by
        rw[pS,pM,dt,←cc,cH hp hp3]
 conv_lhs => rw[b]
 rw[eY hp,mP,←cc,←cc,ZMod.pow_card,ZMod.pow_card,c,←mA,←bw]
 exact K3.ext (by change z.re+(z.im*_*0-3*0*1)=z.re;ring) (by change 0+(z.im*_*1+0*0)=_*z.im;ring)
private lemma dJ {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (c : Zp p) : (ba c)^p=ba c := by
 rw[cy hp hp3];exact K3.ext rfl (m0 _)
private lemma fy {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (a b : K3 p) : (a-b)^p=a^p-b^p := by
 rw[cy hp hp3,cy hp hp3,cy hp hp3]
 exact K3.ext rfl (by
  change _*(a.im-b.im)=_*a.im-_*b.im;ring)
private lemma eD {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
 bO p+bs p=1∧bO p*bs p=1∧(bO p)^2=bO p-1 ∧ (bs p)^2=bs p-1∧(bO p)^3 = -1∧(bs p)^3 = -1 ∧
 cx (bO p)=bs p∧cx (bs p)=bO p ∧ 2*bO p=1+bx p∧2*bs p=1-bx p ∧
 (bO p)^p+(bs p)^p=1∧(bO p)^p*(bs p)^p=1 ∧ (1+(bO p)^p)*(1+(bs p)^p)=3 := by
 let _:Fact p.Prime:=⟨hp⟩;have h2:(2:Zp p)≠0 :=bh (eR hp3)
 have j:(2:Zp p)⁻¹+(2:Zp p)⁻¹=1:=by apply mul_left_cancel₀ h2;rw[mL,mul_inv_cancel₀ h2,m1];norm_num
 have c:bO p+bs p=1 :=K3.ext j (by simp only[bO,bs,ai,oi];ring)
 have b:bO p*bs p=1:=K3.ext (by
  change (2:Zp p)⁻¹*(2:Zp p)⁻¹-3*(2:Zp p)⁻¹ * -(2:Zp p)⁻¹=1;apply mul_left_cancel₀ (pN 2 h2)
  field_simp;ring) (by change (2:Zp p)⁻¹ * -(2:Zp p)⁻¹ +(2:Zp p)⁻¹*(2:Zp p)⁻¹=0;ring)
 have d:(bO p)^2=bO p-1:=by
  have : bO p*(bO p+bs p)=bO p:=(by rw[c,m1]);rw[mL,b,←sq] at this
  exact eq_sub_of_add_eq (by linear_combination this)
 have e:(bs p)^2=bs p-1:=by
  have : bs p*(bO p+bs p)=bs p:=(by rw[c,m1]);rw[mL,mK (bs p) (bO p),b,←sq] at this
  exact (eq_sub_of_add_eq (by rw[aK];exact this))
 have f:(bO p)^3 = -1:=by
  calc (bO p)^3=(bO p)^2*bO p:=by ring
    _=(bO p-1)*bO p:=by rw[d]
    _=(bO p)^2-bO p:=by ring
    _ = -1:=by rw[d];ring
 have g:(bs p)^3 = -1:=by
  calc (bs p)^3=(bs p)^2*bs p:=by ring
    _=(bs p-1)*bs p:=by rw[e]
    _=(bs p)^2-bs p:=by ring
    _ = -1:=by rw[e];ring
 have h:(bO p)^p+(bs p)^p=1:=(by rw[←eY hp,c,oW]);have i:(bO p)^p*(bs p)^p=1:=by rw[←mP,b,oW]
 refine ⟨c,b,d,e,f,g,K3.ext rfl rfl,K3.ext rfl (by simp[cx,bO,bs]),
  K3.ext (by change (2:Zp p)*(2:Zp p)⁻¹-3*0*(2:Zp p)⁻¹=1+0;rw[mul_inv_cancel₀ h2];ring)
   (by
    dsimp[bO,bx];change (2:Zp p)*(2:Zp p)⁻¹+0*(2:Zp p)⁻¹=0+1
    rw[mul_inv_cancel₀ h2];ring),
  K3.ext (by change (2:Zp p)*(2:Zp p)⁻¹-3*0 * -(2:Zp p)⁻¹=1-0;rw[mul_inv_cancel₀ h2];ring)
   (by
    dsimp[bs,bx];change (2:Zp p) * -(2:Zp p)⁻¹+0*(2:Zp p)⁻¹=0-1
    rw[mZ,mul_inv_cancel₀ h2];ring),
  h,i,?_⟩
 calc (1+(bO p)^p)*(1+(bs p)^p)
     = 1+((bO p)^p+(bs p)^p)+(bO p)^p*(bs p)^p:=by ring
   _=3:=by rw[h,i];norm_num
private def cw (p : ℕ) (x : K3 p) : K3 p :=
  ∑ k∈Icc 1 (p-1),x^k*ba ((k:Zp p)⁻¹)
private def bF (p : ℕ) (x : K3 p) : K3 p :=
  ∑ k∈Icc 1 (p-1),x^k*ba (((k:Zp p)^2)⁻¹)
private def cp (p : ℕ) (x y : K3 p) : K3 p :=
  ∑ r∈Icc 1 (p-1),x^r*ba ((r:Zp p)⁻¹) *
    ∑ m∈Icc 1 (r-1),y^m*ba ((m:Zp p)⁻¹)
private lemma fg {p : ℕ} (x : K3 p) : cw p (cx x) = cx (cw p x) := by
 unfold cw
 have hc:∀ s:Finset ℕ,∀ f:ℕ→K3 p,cx (∑ i∈s,f i)=∑ i∈s,cx (f i):=by
  intro s f;induction s using Finset.induction_on with
  | empty=> simp only[sum_empty];exact K3.ext rfl (by change -(0:Zp p)=0;ring)
  | insert a s has ih=> rw[sI has,sI has,eB,ih]
 rw[hc];refine sC rfl fun k _=> by rw[ez,e2,e6]
private lemma fk {p : ℕ} (x : K3 p) : bF p (cx x) = cx (bF p x) := by
 unfold bF
 have hc:∀ s:Finset ℕ,∀ f:ℕ→K3 p,cx (∑ i∈s,f i)=∑ i∈s,cx (f i):=by
  intro s f;induction s using Finset.induction_on with
  | empty=> simp only[sum_empty];exact K3.ext rfl (by change -(0:Zp p)=0;ring)
  | insert a s has ih=> rw[sI has,sI has,eB,ih]
 rw[hc];refine sC rfl fun k _=> by rw[ez,e2,e6]
private lemma c8 {p k : ℕ} (hkp : k ≤ p) : ((p-k:ℕ):Zp p) = -(k:Zp p) := by
 have : ((p-k:ℕ):Zp p)+(k:Zp p)=0:=by rw[←cA,sK hkp,ZMod.natCast_self]
 exact eq_neg_of_add_eq_zero_left this
private lemma ec {p : ℕ} (hp : p.Prime) {x : K3 p} (hx : bZ x) : cw p x = -x^p*cw p (bp x) := by
 let _:Fact p.Prime:=⟨hp⟩;unfold cw;rw[mS];refine sJ (fun k _=> p-k) ?_ ?_ ?_ ?_
 · intro k hk;have:=z1 hk;exact z2 (by omega)
 · intro k1 hk1 k2 hk2 h;have:=z1 hk1;have:=z1 hk2;omega
 · intro m hm;have:=z1 hm;exact ⟨p-m,z2 (by omega),by omega⟩
 · intro k hk;have c:=z1 hk
   have b:x^p*(bp x)^(p-k)=x^k:=by
    rw[show x^p=x^k*x^(p-k) by rw[←pA];congr 1;omega,mA,mK (x^(p-k)),eV hp hx,m1]
   rw[c8 (by omega),inv_neg,dn]
   calc x^k*ba ((k:Zp p)⁻¹)
       = (x^p*(bp x)^(p-k))*ba ((k:Zp p)⁻¹):=by rw[b]
     _ = -x^p*((bp x)^(p-k) * -ba ((k:Zp p)⁻¹)):=by ring
private lemma di {p : ℕ} (hp : p.Prime) {x : K3 p} (hx : bZ x) : bF p x=x^p*bF p (bp x) := by
 let _:Fact p.Prime:=⟨hp⟩;unfold bF;rw[mS];refine sJ (fun k _=> p-k) ?_ ?_ ?_ ?_
 · intro k hk;have:=z1 hk;exact z2 (by omega)
 · intro k1 hk1 k2 hk2 h;have:=z1 hk1;have:=z1 hk2;omega
 · intro m hm;have:=z1 hm;exact ⟨p-m,z2 (by omega),by omega⟩
 · intro k hk;have c:=z1 hk
   have b:x^p*(bp x)^(p-k)=x^k:=by
    rw[show x^p=x^k*x^(p-k) by rw[←pA];congr 1;omega,mA,mK (x^(p-k)),eV hp hx,m1]
   rw[c8 (by omega),neg_sq,←mA,b]
private lemma fr (m K : ℕ) (hm : 1 ≤ m) :
 ∑ s∈Icc m K,(choose (s-1) (m-1):Q)*H (s-1) = (choose K m:Q)*(H K-1/(m:Q)) := by
 induction K with
 | zero=> rw[Icc_eq_empty (by omega),sum_empty,c0 (by omega)];simp
 | succ K ih =>
  by_cases hmK:m≤ K+1
  · rw[sT hmK,ih];simp only[aT]
    have b:(choose (K+1) m:Q) =(choose K m:Q)+(choose K (m-1):Q):=by
     rcases Nat.exists_eq_succ_of_ne_zero (by omega:m≠0) with ⟨t,rfl⟩
     simpa[add_comm] using (show ((K+1).choose (t+1):Q) =(K.choose t:Q)+(K.choose (t+1):Q) by
      exact_mod_cast cS K t)
    have hc:(m:Q)*(choose (K+1) m:Q) =((K+1:ℕ):Q)*(choose K (m-1):Q):=by
     rcases Nat.exists_eq_succ_of_ne_zero (by omega:m≠0) with ⟨t,rfl⟩
     have h0:=(mC K t).symm;rw[mK] at h0;exact_mod_cast h0
    have c:(m:Q)≠0:=z5 (by omega);have d:(K:Q)+1≠0:=by positivity
    rw[ci K];rw[b] at hc ⊢;field_simp;push_cast at hc ⊢;linear_combination -hc
  · rw[Icc_eq_empty (by omega),sum_empty,c0 (by omega)];simp
private lemma dk {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (x : K3 p) : cp p x 1 = -bF p (1-x) := by
 let _:Fact p.Prime:=⟨hp⟩
 have l:∀ r:ℕ,r< p →∑ m∈Icc 1 r,ba ((m:Zp p)⁻¹)=ba (bf p (H r)):=fun r hr=> by
  rw[cj,b3 hp _ _ fun m hm=> by
   rcases z1 hm with ⟨h1,hmr⟩
   simpa[one_div] using bb hp (J h1 (by omega)),cg]
  refine sC rfl fun m hm=> by
   rcases z1 hm with ⟨h1,hmr⟩
   rw[oD,b0 hp (G hp m) (bb hp (J h1 (by omega))),bm]
 set z:K3 p:=1-x;have o:x=1-z:=by simp[z]
 unfold cp;simp only[oW,oM]
 have h1:∑ r∈Icc 1 (p-1),x^r*ba ((r:Zp p)⁻¹) *∑ m∈Icc 1 (r-1),ba ((m:Zp p)⁻¹) =∑ m∈range p,(-z)^m *
  ba (∑ r∈Icc (max 1 m) (p-1),(choose r m:Zp p)*((r:Zp p)⁻¹)*bf p (H (r-1))):=by
  trans ∑ r∈Icc 1 (p-1),∑ m∈range p,(-z)^m*ba ((choose r m:Zp p)*((r:Zp p)⁻¹)*bf p (H (r-1)))
  · refine sC rfl fun r hr => ?_
    rcases z1 hr with ⟨hr1,hrp⟩
    rw[l (r-1) (by omega),o,show (1:K3 p)-z = -z+1 by ring,add_pow]
    have f:∑ m∈range (r+1),(-z)^m*(1:K3 p)^(r-m) *(choose r m:K3 p) =
     ∑ m∈range p,(-z)^m*ba (choose r m:Zp p):=by
     rw[←sS (Finset.range_mono (by omega:r+1≤ p))]
     · refine sC rfl fun m _=> by simp;rfl
     · intro m _ hmr;rw[c0 (by simp at hmr;omega),cZ]
       rw[fp,m0]
    rw[f,sM,sM];refine sC rfl fun m _=> by simp only[mA,←bw]
  · rw[sV];refine sC rfl fun m hm => ?_
    rw[←mS,cg];congr 1
    by_cases d:m=0
    · subst d;rfl
    · rw[max_eq_right (by omega:1≤ m)];symm
      refine sS (fun r hr=> by
       have:=z1 hr;exact z2 (by omega)) fun r hr hrm => ?_
      have q:r< m:=by have:=z1 hr;simp at hrm;omega
      rw[c0 q];simp[ba,show ({re:=(0:Zp p),im:=0} : K3 p)=0 from rfl]
 have g:Ico 1 p=Icc 1 (p-1):=by ext k;simp only[mO,mI];omega
 rw[h1,rI,Finset.sum_eq_sum_Ico_succ_bot hp.pos,zA,g]
 have d:(-z)^0*ba (∑ r∈Icc (max 1 0) (p-1),(choose r 0:Zp p)*((r:Zp p)⁻¹)*bf p (H (r-1)))=0:=by
  have s:2*∑ r∈Icc 1 (p-1),H (r-1)/(r:Q) =H (p-1)^2-H2 (p-1):=by
   have : ∀ K:ℕ,2*∑ r∈Icc 1 K,H (r-1)/(r:Q)=H K^2-H2 K:=by
    intro K;induction K with
    | zero=> simp[H,H2]
    | succ K ih => rw[sT (by omega),mL,ih,aT,ci,dR];push_cast;field_simp;ring
   exact this (p-1)
  have t:RC p 1 (∑ r∈Icc 1 (p-1),H (r-1)/(r:Q)) 0:=by
   refine cb hp (J (by omega) (by omega):¬(p∣2)) ?_
   rw[m0,cF2,s];have h:=bv (by omega:1≤ 2) (cq hp hp3)
   simpa[sq] using bJ hp (dg hp (bH hp (by omega)) (dx p) h h) (cn hp hp3)
  have c:∑ r∈Icc 1 (p-1),((r:Zp p)⁻¹)*bf p (H (r-1))=0:=by
   have hint:∀ r∈Icc 1 (p-1),bq p (H (r-1)/(r:Q)):=fun r hr =>
    be hp (bH hp (by have:=z1 hr;omega)) (J (z1 hr).1 (by have:=z1 hr;omega))
   have hz:=(b2 hp (bU hp _ _ hint)).mpr t;rw[b3 hp _ _ hint] at hz
   rw[←hz];refine sC rfl fun r hr=> by
    rw[bP hp (bH hp (by have:=z1 hr;omega)) (J (z1 hr).1 (by have:=z1 hr;omega)),mK]
  simp only[pZ,oM,show max 1 0=1 by omega,cR,cO];rw[c];rfl
 rw[d,zA];unfold bF;rw[←sN];refine sC rfl fun m hm => ?_
 rcases z1 hm with ⟨hm1,hmp⟩
 rw[max_eq_right hm1]
 have i:∑ r∈Icc m (p-1),(choose r m:Zp p)*((r:Zp p)⁻¹)*bf p (H (r-1)) =
  -((-1:Zp p)^m*(((m:Zp p)^2)⁻¹)):=by
  have e:∑ r∈Icc m (p-1),(choose r m:Q)/(r:Q)*H (r-1) =
   (1/(m:Q))*((choose (p-1) m:Q)*(H (p-1)-1/(m:Q))):=by
   rw[←fr m (p-1) hm1,mS];refine sC rfl fun r hr => ?_
   rcases z1 hr with ⟨hmr,_⟩
   have hc:(m:Q)*(choose r m:Q) =(r:Q)*(choose (r-1) (m-1):Q):=by
    have h0:=mC (r-1) (m-1);rw[show m-1+1=m by omega,show r-1+1=r by omega,mK (r.choose m)] at h0
    exact_mod_cast h0.symm
   have y:(m:Q)≠0:=z5 (by omega);have h2:(r:Q)≠0:=z5 (by omega)
   field_simp;linear_combination H (r-1)*hc
  have u:bf p (choose (p-1) m:Q)=(-1:Zp p)^m:=by
   have hc:=bv (by omega:1≤ 3) (bY hp hp3 (k:=m) (by omega))
   have v:RC p 1 (choose (p-1) m:Q) ((-1:Q)^m):=by
    refine bg hp hc ?_;apply bi
    rw[show (-1:Q)^m*(1-(p:Q)*H m+(p:Q)^2/2*(H m^2-H2 m)) -(-1:Q)^m=(p:Q)^1*((-1:Q)^m*(-H m +
     (p:Q)*(2:Q)⁻¹*(H m^2-H2 m))) by ring]
    exact Y hp 1 (V hp (bc hp (bl (bC hp)) m) (bu hp (bl (bH hp (by omega)))
     (V hp (V hp (G hp p) (by simpa using bb (n:=2) hp (J (by omega) (by omega))))
      (bn hp (bc hp (bH hp (by omega)) 2) (ca hp (by omega))))))
   have hz:=(bG hp (G hp _) (bc hp (bl (bC hp)) m)).mp v
   rwa[bQ hp (bl (bC hp)) m,b6,show bf p 1=1 by
    simpa using bm p 1] at hz
  have w:bf p (H (p-1))=0 :=(b2 hp (bH hp (by omega))).mpr (bv (by omega:1≤ 2) (cq hp hp3))
  have b:bq p ((m:Q)⁻¹):=bb hp (J hm1 (by omega))
  have hint:∀ r∈Icc m (p-1),bq p ((choose r m:Q)/(r:Q)*H (r-1)):=fun r hr =>
   V hp (be hp (G hp _) (J (by have:=z1 hr;omega) (by have:=z1 hr;omega)))
    (bH hp (by have:=z1 hr;omega))
  have j:bf p (∑ r∈Icc m (p-1),(choose r m:Q)/(r:Q)*H (r-1)) =∑ r∈Icc m (p-1),
   (choose r m:Zp p)*((r:Zp p)⁻¹)*bf p (H (r-1)):=by
   rw[b3 hp _ _ hint]
   refine sC rfl fun r hr=> by
    rcases z1 hr with ⟨hmr,hrp⟩
    rw[bz hp (be hp (G hp _) (J (by omega) (by omega))) (bH hp (by omega)),
     bP hp (G hp _) (J (by omega) (by omega)),
     bm]
  rw[←j,e,oD,bz hp b (V hp (G hp _) (bn hp (bH hp (by omega)) b)),
   bz hp (G hp _) (bn hp (bH hp (by omega)) b),
   ck hp (bH hp (by omega)) b,
   b0 hp (G hp m) b,bm,u,w,sq,vM]
  ring
 rw[i,dn,bw,show (-z)^m=z^m*ba ((-1:Zp p)^m) by
  rw[cc,show ba (-1:Zp p)=(-1:K3 p) from K3.ext rfl (by change (0:Zp p) = -0;ring),
   show -z=z*(-1:K3 p) by ring,mP]]
 have h1:ba ((-1:Zp p)^m)*ba ((-1:Zp p)^m)=1:=by rw[←bw,←pA,←tM,(eT m).neg_one_pow];rfl
 calc z^m*ba ((-1:Zp p)^m) *
       -(ba ((-1:Zp p)^m)*ba (((m:Zp p)^2)⁻¹))
     = -((ba ((-1:Zp p)^m)*ba ((-1:Zp p)^m)) *(z^m*ba (((m:Zp p)^2)⁻¹))):=by ring
   _ = -(z^m*ba (((m:Zp p)^2)⁻¹)):=by rw[h1,oM]
private lemma cC {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) {x : K3 p} (hx : bZ x) :
 bF p x=bF p (1-x)+x^p*bF p (1-bp x) := by
 let _:Fact p.Prime:=⟨hp⟩
 have b:cp p x 1 = -x^p*cp p (bp x) 1-bF p x:=by
  have h1:cp p x 1 = -x^p*(cp p (bp x) 1+bF p (bp x)):=by
   unfold cp bF;simp only[oW,oM];rw[←sA,mS];refine sJ (fun r _=> p-r) ?_ ?_ ?_ ?_
   · intro r hr;have:=z1 hr;exact z2 (by omega)
   · intro r1 hr1 r2 hr2 h;have:=z1 hr1;have:=z1 hr2;omega
   · intro s hs;have:=z1 hs;exact ⟨p-s,z2 (by omega),by omega⟩
   · intro r hr;rcases z1 hr with ⟨hr1,hrp⟩
     have d:x^p*(bp x)^(p-r)=x^r:=by
      rw[show x^p=x^r*x^(p-r) by rw[←pA];congr 1;omega,mA,mK (x^(p-r)),eV hp hx,m1]
     have hH:∑ m∈Icc 1 (r-1),ba ((m:Zp p)⁻¹) =(∑ m∈Icc 1 (p-r-1),ba ((m:Zp p)⁻¹)) +
      ba (((p-r:ℕ):Zp p)⁻¹):=by
      have hz:∀ k:ℕ,k< p →∑ m∈Icc 1 k,ba ((m:Zp p)⁻¹)=ba (bf p (H k)):=fun k hk=> by
       rw[cj,b3 hp _ _ fun m hm=> by
        rcases z1 hm with ⟨h1,_⟩
        simpa[one_div] using bb hp (J h1 (by omega)),cg]
       refine sC rfl fun m hm=> by
        rcases z1 hm with ⟨h1,_⟩
        rw[oD,b0 hp (G hp m) (bb hp (J h1 (by omega))),bm]
      have e:H (p-r)=H (p-r-1)+1/((p-r:ℕ):Q):=by
       conv_lhs => rw[show p-r=(p-r-1)+1 by omega,ci]
       congr 2;rw[show p-r=(p-r-1)+1 by omega];push_cast;rfl
      have hc:=(bG hp (bH hp (by omega)) (bH hp (by omega))).mp (dr hp hp3 (k:=p-r) (by omega))
      rw[show p-1-(p-r)=r-1 by omega] at hc;have c:=bb hp (J (by omega) (by omega):¬(p∣p-r))
      rw[hz (r-1) (by omega),hz (p-r-1) (by omega),hc,e,
       b8 hp (bH hp (by omega)) (by simpa[one_div] using c),dq,
       oD,b0 hp (G hp _) c,bm]
     rw[hH,c8 (by omega),inv_neg,neg_sq,sq ((r:Zp p)),vM,dn,bw]
     calc x^r*ba ((r:Zp p)⁻¹) *
           ((∑ m∈Icc 1 (p-r-1),ba ((m:Zp p)⁻¹)) + -ba ((r:Zp p)⁻¹))
         = (x^p*(bp x)^(p-r))*ba ((r:Zp p)⁻¹) *((∑ m∈Icc 1 (p-r-1),ba ((m:Zp p)⁻¹)) -
             ba ((r:Zp p)⁻¹)):=by rw[d];ring
       _=_:=by ring
  rw[h1,nK,mL,←di hp hx];ring
 rw[dk hp hp3 x,dk hp hp3 (bp x)] at b;linear_combination b
private lemma eJ {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) {x : K3 p} (hx : bZ x) :
 (cw p x)^2 = -2*x^p*bF p x-2*(1-x^p)*bF p (1-x) := by
 let _:Fact p.Prime:=⟨hp⟩
 have e:∀ k:ℕ,1≤ k→k< p →∑ i∈Icc 1 (k-1),((i:Zp p)⁻¹*((k-i:ℕ):Zp p)⁻¹) =
  2*(k:Zp p)⁻¹*∑ i∈Icc 1 (k-1),(i:Zp p)⁻¹:=by
  intro k hk1 hkp;have n:(k:Zp p)≠0:=bh (J hk1 hkp)
  have h1:∀ i∈Icc 1 (k-1),(k:Zp p)*((i:Zp p)⁻¹*((k-i:ℕ):Zp p)⁻¹) =
   (i:Zp p)⁻¹+((k-i:ℕ):Zp p)⁻¹:=fun i hi=> by
   rcases z1 hi with ⟨h1,hik⟩
   have y:(i:Zp p)≠0:=bh (J h1 (by omega))
   have w:((k-i:ℕ):Zp p)≠0 :=bh (J (k:=k-i) (by omega) (by omega))
   have f:(i:Zp p)+((k-i:ℕ):Zp p)=(k:Zp p):=by rw[←cA,Nat.add_sub_cancel' (by omega)]
   field_simp;rw[aK,f]
  have g:∑ i∈Icc 1 (k-1),((k-i:ℕ):Zp p)⁻¹ =∑ i∈Icc 1 (k-1),(i:Zp p)⁻¹:=by
   refine sJ (fun i _=> k-i) ?_ ?_ ?_ ?_
   · intro i hi;have:=z1 hi;exact z2 (by omega)
   · intro a ha b hb h;have:=z1 ha;have:=z1 hb;omega
   · intro j hj;have:=z1 hj;exact ⟨k-j,z2 (by omega),by omega⟩
   · intro _ _;rfl
  apply mul_left_cancel₀ n
  rw[mS,sC rfl h1,sA,g,←tM];field_simp
 let P:=Icc 1 (p-1) ×ˢ Icc 1 (p-1);let Plt:=P.filter fun ij=> ij.1+ij.2< p
 let Peq:=P.filter fun ij=> ij.1+ij.2=p
 let Pgt:=P.filter fun ij=> p< ij.1+ij.2
 have c:(cw p x)^2 =(∑ ij∈Plt,x^(ij.1+ij.2)*ba ((ij.1:Zp p)⁻¹*(ij.2:Zp p)⁻¹)) +
  (∑ ij∈Peq,x^(ij.1+ij.2)*ba ((ij.1:Zp p)⁻¹*(ij.2:Zp p)⁻¹)) +
  (∑ ij∈Pgt,x^(ij.1+ij.2)*ba ((ij.1:Zp p)⁻¹*(ij.2:Zp p)⁻¹)):=by
  have hu:P=Plt∪(Peq∪Pgt):=by
   ext ij;simp only[Plt,Peq,Pgt,mU,mF]
   refine ⟨fun h => ?_,fun h=> by
    rcases h with ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩<;> exact h⟩
   rcases lt_trichotomy (ij.1+ij.2) p with h1 | h1 | h1
   · exact Or.inl ⟨h,h1⟩
   · exact Or.inr (Or.inl ⟨h,h1⟩)
   · exact Or.inr (Or.inr ⟨h,h1⟩)
  have o:Disjoint Plt (Peq∪Pgt):=z7 fun _ a b=> by
   simp only[Plt,Peq,Pgt,mU,mF] at a b;omega
  have q:Disjoint Peq Pgt:=z7 fun _ a b=> by
   simp only[Peq,Pgt,mF] at a b;omega
  rw[sq];unfold cw;rw[Finset.sum_mul_sum,←sum_product'];change ∑ ij∈P,_=_
  have r:∀ ij∈P,(x^ij.1*ba ((ij.1:Zp p)⁻¹)) *(x^ij.2*ba ((ij.2:Zp p)⁻¹)) =
   x^(ij.1+ij.2)*ba ((ij.1:Zp p)⁻¹*(ij.2:Zp p)⁻¹):=fun _ _=> by
   rw[pA,bw];ring
  rw[sC rfl r,hu,sU o,sU q,aA]
 have s:∑ ij∈Plt,x^(ij.1+ij.2)*ba ((ij.1:Zp p)⁻¹*(ij.2:Zp p)⁻¹) =2*cp p x 1:=by
  unfold cp;simp only[oW,oM]
  trans ∑ k∈Icc 1 (p-1),x^k *ba (∑ i∈Icc 1 (k-1),(i:Zp p)⁻¹*((k-i:ℕ):Zp p)⁻¹)
  · simp_rw[cg,mS];rw[sum_sigma'];refine sJ (fun ij _=>⟨ij.1+ij.2,ij.1⟩) ?_ ?_ ?_ ?_
    · intro ⟨i,j⟩ h;simp only[Plt,P,mF,mem_product,mI,mem_sigma] at h ⊢;omega
    · intro ⟨i1,j1⟩ _ ⟨i2,j2⟩ _ h;rcases Sigma.mk.inj_iff.mp h with ⟨h1,h2⟩
      cases heq_iff_eq.mp h2;dsimp at h1;exact Prod.ext rfl (by dsimp;omega)
    · intro ⟨k,i⟩ h;simp only[mem_sigma,mI,Plt,P,mF,mem_product] at h ⊢
      exact ⟨(i,k-i),by omega,Sigma.ext (by dsimp;omega) (heq_of_eq rfl)⟩
    · intro ⟨i,j⟩ _;simp
  · rw[mS]
    refine sC rfl fun k hk=> by
     rcases z1 hk with ⟨hk1,hkp⟩
     rw[e k hk1 (by omega),bw,bw,cg];have : ba (2:Zp p)=(2:K3 p):=rfl;rw[this];ring
 have t:∑ ij∈Peq,x^(ij.1+ij.2) *ba ((ij.1:Zp p)⁻¹*(ij.2:Zp p)⁻¹)=0:=by
  have hbij:∑ ij∈Peq,x^(ij.1+ij.2) *ba ((ij.1:Zp p)⁻¹*(ij.2:Zp p)⁻¹) =
   -x^p*ba (∑ i∈Icc 1 (p-1),((i:Zp p)^2)⁻¹):=by
   rw[cg,mS];refine sJ (fun ij _=> ij.1) ?_ ?_ ?_ ?_
   · intro ⟨i,j⟩ h;simp only[Peq,P,mF,mem_product] at h;exact h.1.1
   · intro ⟨i1,j1⟩ h1 ⟨i2,j2⟩ h2 he;simp only[Peq,P,mF,mem_product,mI] at h1 h2
     ext<;> dsimp at he ⊢<;> omega
   · intro i hi;have:=z1 hi;refine ⟨(i,p-i),?_,rfl⟩
     simp only[Peq,P,mF,mem_product,mI];omega
   · intro ⟨i,j⟩ h;simp only[Peq,P,mF,mem_product,mI] at h;have hj:j=p-i:=by omega
     rw[h.2,hj,c8 (by omega),inv_neg,mZ,dn,←sq];ring_nf
  have hw:∑ i∈Icc 1 (p-1),((i:Zp p)^2)⁻¹=0:=by
   have hz:=(b2 hp (ca hp (by omega))).mpr (cn hp hp3);unfold H2 at hz
   rw[b3 hp _ _ fun i hi=> by
    rcases z1 hi with ⟨h1,_⟩
    simpa[one_div,inv_pow] using bc hp (bb hp (J h1 (by omega))) 2] at hz
   rw[←hz];refine sC rfl fun i hi=> by
    rcases z1 hi with ⟨h1,_⟩
    have l:=bb hp (J h1 (by omega))
    rw[show (1:Q)/(i:Q)^2=((i:Q)⁻¹)^2 by field_simp,bQ hp l 2,b0 hp (G hp i) l,bm,iP]
  rw[hbij,hw];simp[ba,show ({re:=(0:Zp p),im:=0}:K3 p)=0 from rfl]
 have u:∑ ij∈Pgt,x^(ij.1+ij.2)*ba ((ij.1:Zp p)⁻¹*(ij.2:Zp p)⁻¹) =2*(x^p)^2*cp p (bp x) 1:=by
  have hbij:∑ ij∈Pgt,x^(ij.1+ij.2) *ba ((ij.1:Zp p)⁻¹*(ij.2:Zp p)⁻¹) =
   (x^p)^2*∑ ab∈Plt,(bp x)^(ab.1+ab.2) *ba ((ab.1:Zp p)⁻¹*(ab.2:Zp p)⁻¹):=by
   rw[mS];refine sJ (fun ij _=>(p-ij.1,p-ij.2)) ?_ ?_ ?_ ?_
   · intro ⟨i,j⟩ h;simp only[Pgt,Plt,P,mF,mem_product,mI] at h ⊢;omega
   · intro ⟨i1,j1⟩ h1 ⟨i2,j2⟩ h2 he;simp only[Pgt,P,mF,mem_product,mI] at h1 h2
     simp only[Prod.mk.injEq] at he;ext<;> dsimp<;> omega
   · intro ⟨a,b⟩ h;simp only[Pgt,Plt,P,mF,mem_product,mI] at h ⊢
     exact ⟨(p-a,p-b),by omega,by simp only[Prod.mk.injEq];omega⟩
   · intro ⟨i,j⟩ h;simp only[Pgt,P,mF,mem_product,mI] at h
     have m:(x^p)^2*(bp x)^(p-i+(p-j))=x^(i+j):=by
      rw[←pM,show p*2=(i+j)+(p-i+(p-j)) by omega,pA,mA,mK (x^(p-i+(p-j))),eV hp hx,m1]
     rw[c8 (by omega),c8 (by omega),inv_neg,inv_neg,nM,←mA,m]
  have d:∑ ab∈Plt,(bp x)^(ab.1+ab.2) *ba ((ab.1:Zp p)⁻¹*(ab.2:Zp p)⁻¹)=2*cp p (bp x) 1:=by
   unfold cp;simp only[oW,oM]
   trans ∑ k∈Icc 1 (p-1),(bp x)^k *ba (∑ i∈Icc 1 (k-1),(i:Zp p)⁻¹*((k-i:ℕ):Zp p)⁻¹)
   · simp_rw[cg,mS];rw[sum_sigma'];refine sJ (fun ij _=>⟨ij.1+ij.2,ij.1⟩) ?_ ?_ ?_ ?_
     · intro ⟨i,j⟩ h;simp only[Plt,P,mF,mem_product,mI,mem_sigma] at h ⊢;omega
     · intro ⟨i1,j1⟩ _ ⟨i2,j2⟩ _ h;rcases Sigma.mk.inj_iff.mp h with ⟨h1,h2⟩
       cases heq_iff_eq.mp h2;dsimp at h1;exact Prod.ext rfl (by dsimp;omega)
     · intro ⟨k,i⟩ h;simp only[mem_sigma,mI,Plt,P,mF,mem_product] at h ⊢
       exact ⟨(i,k-i),by omega,Sigma.ext (by dsimp;omega) (heq_of_eq rfl)⟩
     · intro _ _;simp
   · rw[mS]
     refine sC rfl fun k hk=> by
      rcases z1 hk with ⟨hk1,hkp⟩
      rw[e k hk1 (by omega),bw,bw,cg];have : ba (2:Zp p)=(2:K3 p):=rfl;rw[this];ring
  rw[hbij,d];ring
 rw[c,s,t,u,a0,dk hp hp3 x,dk hp hp3 (bp x)]
 have v:x^p*bF p (1-bp x)=bF p x-bF p (1-x):=by linear_combination -(cC hp hp3 hx)
 calc 2 * -bF p (1-x)+2*(x^p)^2 * -bF p (1-bp x)
     = -2*bF p (1-x)-2*x^p*(x^p*bF p (1-bp x)):=by ring
   _ = -2*x^p*bF p x-2*(1-x^p)*bF p (1-x):=by rw[v];ring
private lemma fs {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (x : K3 p) :
 bF p (x^2)=2*(1+x^p)*bF p x+2*(1-x^p)*bF p (-x) := by
 let _:Fact p.Prime:=⟨hp⟩;set N:=(p-1)/2;have q:2*N=p-1:=d0 hp hp3
 have o:Odd p:=hp.odd_of_ne_two (by omega)
 have c:(1+x^p)*bF p x+(1-x^p)*bF p (-x) =2*(∑ m∈Icc 1 N,x^(2*m)*ba ((((2*m:ℕ):Zp p)^2)⁻¹)) +
  2*x^p*∑ m∈Icc (N+1) (p-1),x^(2*m-p)*ba ((((2*m-p:ℕ):Zp p)^2)⁻¹):=by
  have j:(1+x^p)*bF p x+(1-x^p)*bF p (-x) =(bF p x+bF p (-x))+x^p*(bF p x-bF p (-x)):=by ring
  rw[j]
  have i:bF p x+bF p (-x) =2*∑ m∈Icc 1 N,x^(2*m)*ba ((((2*m:ℕ):Zp p)^2)⁻¹):=by
   unfold bF;rw[←sA,mS];let Sev:=(Icc 1 (p-1)).filter fun k=> k % 2=0
   have d:∑ k∈Sev,(x^k*ba (((k:Zp p)^2)⁻¹) +(-x)^k*ba (((k:Zp p)^2)⁻¹)) =
    ∑ k∈Icc 1 (p-1),(x^k*ba (((k:Zp p)^2)⁻¹) +(-x)^k*ba (((k:Zp p)^2)⁻¹)) :=
    sS (filter_subset _ _) fun k hk hne=> by
     simp only[Sev,mF] at hne;have h1:k % 2≠0:=fun h0=> hne ⟨hk,h0⟩
     have ho:Odd k:=⟨k/2,by omega⟩;rw[show -x=(-1)*x by ring,mP,ho.neg_one_pow];ring
   rw[←d];symm;refine sJ (fun m _=> 2*m) ?_ ?_ ?_ ?_
   · intro m hm;have:=z1 hm;simp only[Sev,mF,mI];omega
   · intro _ _ _ _ h;omega
   · intro k hk;simp only[Sev,mF,mI] at hk;exact ⟨k/2,z2 (by omega),by omega⟩
   · intro m _;rw[show -x=(-1)*x by ring,mP,(eT m).neg_one_pow];ring
  have e:bF p x-bF p (-x) =2*∑ m∈Icc (N+1) (p-1),x^(2*m-p)*ba ((((2*m-p:ℕ):Zp p)^2)⁻¹):=by
   unfold bF;rw[←sB,mS];let Sod:=(Icc 1 (p-1)).filter fun k=> k % 2=1
   have f:∑ k∈Sod,(x^k*ba (((k:Zp p)^2)⁻¹) -(-x)^k*ba (((k:Zp p)^2)⁻¹)) =
    ∑ k∈Icc 1 (p-1),(x^k*ba (((k:Zp p)^2)⁻¹) -(-x)^k*ba (((k:Zp p)^2)⁻¹)) :=
    sS (filter_subset _ _) fun k hk hne=> by
     simp only[Sod,mF] at hne;have h1:k % 2≠1:=fun h0=> hne ⟨hk,h0⟩
     have he:Even k:=⟨k/2,by omega⟩;rw[show -x=(-1)*x by ring,mP,he.neg_one_pow];ring
   rw[←f];symm;refine sJ (fun m _=> 2*m-p) ?_ ?_ ?_ ?_
   · intro m hm;have:=z1 hm;simp only[Sod,mF,mI];omega
   · intro a ha b hb h;have:=z1 ha;have:=z1 hb;omega
   · intro k hk;simp only[Sod,mF,mI] at hk;exact ⟨(p+k)/2,z2 (by omega),by omega⟩
   · intro m hm;have:=z1 hm;have ho:Odd (2*m-p):=⟨m-N-1,by omega⟩
     rw[show -x=(-1)*x by ring,mP,ho.neg_one_pow];ring
  rw[i,e];ring
 have g:2*((1+x^p)*bF p x+(1-x^p)*bF p (-x))=bF p (x^2):=by
  rw[c];unfold bF;have l:Icc 1 (p-1)=Icc 1 N∪Icc (N+1) (p-1):=by ext m;simp only[mI,mU];omega
  rw[l,sU (z7 fun _ a b=> by simp at a b;omega),mL]
  have h4:(4:K3 p)=ba ((2:Zp p)^2) :=K3.ext (by change (4:Zp p)=2^2;norm_num) rfl
  congr 1
  · rw[show 2*(2*∑ m∈Icc 1 N,x^(2*m)*ba ((((2*m:ℕ):Zp p)^2)⁻¹)) =(4:K3 p)*∑ m∈Icc 1 N,
     x^(2*m)*ba ((((2*m:ℕ):Zp p)^2)⁻¹) by ring,h4,mS]
    refine sC rfl fun m _=> by
     have h2z:(2:Zp p)^2≠0 :=pN 2 (bh (eR hp3))
     rw[←pM,mL2,←bw,cM,mP,vM,←mA,cF2,mul_inv_cancel₀ h2z,oM]
  · rw[show 2*(2*x^p*∑ m∈Icc (N+1) (p-1),x^(2*m-p)*ba ((((2*m-p:ℕ):Zp p)^2)⁻¹)) =
     (4:K3 p)*(x^p*∑ m∈Icc (N+1) (p-1),x^(2*m-p)*ba ((((2*m-p:ℕ):Zp p)^2)⁻¹)) by ring,
     h4,mS,mS]
    refine sC rfl fun m hm=> by
     have:=z1 hm
     have n:((2*m-p:ℕ):Zp p)=(2:Zp p)*(m:Zp p):=by
      have : ((2*m-p:ℕ):Zp p)+(p:Zp p)=((2*m:ℕ):Zp p):=by rw[←cA,sK (by omega)]
      rw[ZMod.natCast_self,a0,cM,cF2] at this;exact this
     have h2z:(2:Zp p)^2≠0 :=pN 2 (bh (eR hp3))
     rw[n,mP,vM,←mA (x^p),←pA,show p+(2*m-p)=2*m by omega,pM,mL2,←bw,←mA,mul_inv_cancel₀ h2z,oM]
 linear_combination -g
private lemma cX {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (x y : K3 p)
    (hy1 : bZ (1 - y)) :
 cp p x y=bF p (1-y)-bF p y+cw p y*cw p x - (1-y)^p*bF p (y*(1-x)*bp (y-1))-y^p*bF p (1-x) := by
 let _:Fact p.Prime:=⟨hp⟩;set z:K3 p:=1-x
 have d:∀ m:ℕ,m< p →∑ r∈Icc 1 m,x^r*ba ((r:Zp p)⁻¹) =(∑ r∈Icc 1 m,ba ((r:Zp p)⁻¹)) +
  ∑ k∈Icc 1 m,(-z)^k*ba ((choose m k:Zp p)*(k:Zp p)⁻¹):=by
  intro m hm;induction m with
  | zero=> simp
  | succ m ih =>
   rw[sT (by omega),sT (by omega),ih (by omega)]
   have f:∑ k∈Icc 1 (m+1),(-z)^k*ba ((choose (m+1) k:Zp p)*(k:Zp p)⁻¹) -∑ k∈Icc 1 m,
    (-z)^k*ba ((choose m k:Zp p)*(k:Zp p)⁻¹) =
    (x^(m+1)-1)*ba ((((m+1:ℕ):Zp p)⁻¹)):=by
    have h1:∑ k∈Icc 1 (m+1),(-z)^k*ba ((choose (m+1) k:Zp p)*(k:Zp p)⁻¹) -∑ k∈Icc 1 m,
     (-z)^k*ba ((choose m k:Zp p)*(k:Zp p)⁻¹) =
     (∑ k∈Icc 1 (m+1),(-z)^k*ba (choose (m+1) k:Zp p)) *ba ((((m+1:ℕ):Zp p)⁻¹)):=by
     rw[sM,sT (by omega),sT (by omega)];simp only[cE,cO,show ba (1:Zp p)=1 from rfl,m1,oM]
     rw[add_sub_right_comm,←sB];congr 1;refine sC rfl fun k hk => ?_
     rcases z1 hk with ⟨hk1,hkm⟩
     have hc:((m+1:ℕ):Zp p)*(choose m (k-1):Zp p) =(k:Zp p)*(choose (m+1) k:Zp p):=by
      have h0:=mC m (k-1);rw[show k-1+1=k by omega] at h0
      have h0':(m+1)*choose m (k-1)=k*choose (m+1) k:=by linarith
      simpa only[cM] using cG (Nat.cast:ℕ→Zp p) h0'
     have hpas:(choose (m+1) k:Zp p)-(choose m k:Zp p) =(choose m (k-1):Zp p):=by
      rcases Nat.exists_eq_succ_of_ne_zero (by omega:k≠0) with ⟨t,rfl⟩
      simp[Nat.choose_succ_succ]
     have hkz:(k:Zp p)≠0:=bh (J hk1 (by omega));have hmz:((m+1:ℕ):Zp p)≠0 :=bh (J (by omega) hm)
     rw[←mB,←eL,mA,←bw];congr 2;rw[←sub_mul,hpas];field_simp;linear_combination hc
    have q:x^(m+1) =1+∑ k∈Icc 1 (m+1),(-z)^k*ba (choose (m+1) k:Zp p):=by
     rw[show x = -z+1 by simp[z],add_pow,rI,Finset.sum_eq_sum_Ico_succ_bot (by omega:0< m+2),zA]
     simp only[pZ,oW,m1,cR,cO]
     rw[show Ico 1 (m+1+1)=Icc 1 (m+1) by
      ext k;simp only[mO,mI];omega]
     refine cG (1 + ·) (sC rfl fun k _ => ?_)
     have h6:∀ t:ℕ,(t:K3 p)=ba (t:Zp p):=fun t=> by
      induction t with
      | zero=> rfl
      | succ t iht=> rw[Nat.cast_succ,Nat.cast_succ,iht];exact K3.ext rfl (a0 0)
     rw[h6]
    rw[h1,q];ring
   linear_combination -f
 have h7:∀ k:ℕ,1≤ k→k< p →∑ m∈Icc k (p-1),y^m*ba (choose (m-1) (k-1):Zp p) =
  (1-y)^p*(y*bp (1-y))^k+ba ((-1:Zp p)^k)*y^p:=by
  intro k hk1 hkp;have h8:(1-y)^p=1-y^p:=by rw[fy hp hp3,oW]
  induction k with
  | zero=> omega
  | succ k ih =>
   rcases k with _ | k
   · simp only[zA,Nat.sub_self,cR,cO,p1];have : ba (1:Zp p)=1:=rfl;simp_rw[this,m1]
     have g:(1-y)*∑ m∈Icc 1 (p-1),y^m=y-y^p:=by
      have : ∀ K:ℕ,1≤ K→(1-y)*∑ m∈Icc 1 K,y^m=y-y^(K+1):=by
       intro K hK;induction K with
       | zero=> omega
       | succ K ihK =>
        rcases K with _ | K
        · simp[pow_succ];ring
        · rw[sT (by omega),mL,ihK (by omega),pS y (K+2)];ring
      simpa[show p-1+1=p by omega] using this (p-1) (by omega)
     have h1:(1-y)*((1-y)^p*(y*bp (1-y))+ba (-1)*y^p) =y-y^p:=by
      have s:ba (-1:Zp p) = -1:=K3.ext rfl (by change (0:Zp p) = -0;ring)
      rw[h8,s,show (1-y)*((1-y^p)*(y*bp (1-y)) + -1*y^p) =
       (1-y^p)*y*((1-y)*bp (1-y))-(1-y)*y^p by ring,
       cl hp hy1];ring
     have heq:(1-y)*∑ m∈Icc 1 (p-1),y^m =(1-y)*((1-y)^p*(y*bp (1-y))+ba ((-1:Zp p)^1)*y^p):=by
      rw[p1,g,h1]
     have:=cG (bp (1-y) * ·) heq;simpa[←mul_assoc,cm hp hy1] using this
   · have u:=ih (by omega) (by omega);set S:=∑ m∈Icc (k+2) (p-1),y^m*ba (choose (m-1) (k+1):Zp p)
     set Sp:=∑ m∈Icc (k+1) (p-1),y^m*ba (choose (m-1) k:Zp p)
     have j:(1-y)*S=y*Sp-ba ((-1:Zp p)^(k+1))*y^p:=by
      have v:y*Sp=(∑ m∈Icc (k+2) (p-1),y^m*ba (choose (m-2) k:Zp p)) +
       y^p*ba (choose (p-2) k:Zp p):=by
       simp only[Sp]
       conv_lhs => rw[show p-1=(p-2)+1 by omega,sT (by omega)]
       rw[show p-2+1=p-1 by omega,mL,show y*(y^(p-1)*ba (choose (p-1-1) k:Zp p)) =
        y^p*ba (choose (p-2) k:Zp p) by
        rw[←mA,←pow_succ',show p-1+1=p by omega,show p-1-1=p-2 by omega]]
       congr 1;rw[mS];refine sJ (fun m _=> m+1) ?_ ?_ ?_ ?_
       · intro m hm;have:=z1 hm;exact z2 (by omega)
       · intro _ _ _ _ h;omega
       · intro r hr;have:=z1 hr;exact ⟨r-1,z2 (by omega),by omega⟩
       · intro m hm;have:=z1 hm;rw[←mA,←pow_succ',show m+1-2=m-1 by omega]
      have h9:y*S=(∑ m∈Icc (k+2) (p-1),y^m*ba (choose (m-2) (k+1):Zp p)) +
       y^p*ba (choose (p-2) (k+1):Zp p):=by
       by_cases hle:k+2≤ p-1
       · simp only[S]
         conv_lhs => rw[show p-1=(p-2)+1 by omega,sT (by omega)]
         rw[show p-2+1=p-1 by omega,mL,show y*(y^(p-1)*ba (choose (p-1-1) (k+1):Zp p)) =
          y^p*ba (choose (p-2) (k+1):Zp p) by
          rw[←mA,←pow_succ',show p-1+1=p by omega,show p-1-1=p-2 by omega]]
         congr 1;rw[mS]
         trans ∑ r∈Icc (k+3) (p-1),y^r*ba (choose (r-2) (k+1):Zp p)
         · refine sJ (fun m _=> m+1) ?_ ?_ ?_ ?_
           · intro m hm;have:=z1 hm;exact z2 (by omega)
           · intro _ _ _ _ h;omega
           · intro r hr;have:=z1 hr;exact ⟨r-1,z2 (by omega),by omega⟩
           · intro m hm;have:=z1 hm;rw[←mA,←pow_succ',show m+1-2=m-1 by omega]
         · refine sS (fun r hr=> by
            have:=z1 hr;exact z2 (by omega))
            fun r hr hne => ?_
           have hA:r=k+2:=by have:=z1 hr;simp at hne;omega
           rw[hA,show k+2-2=k by omega,cD];simp[ba,show ({re:=(0:Zp p),im:=0}:K3 p)=0 from rfl]
       · have heq:k+2=p:=(by omega);simp only[S,Icc_eq_empty hle,sum_empty,m0,zA]
         rw[show p-2=k by omega,cD,cZ,fp,m0]
      have hpas:S=(∑ m∈Icc (k+2) (p-1),y^m*ba (choose (m-2) (k+1):Zp p)) +(∑ m∈Icc (k+2) (p-1),
       y^m*ba (choose (m-2) k:Zp p)):=by
       rw[←sA]
       refine sC rfl fun m hm=> by
        have:=z1 hm;rw[←mL,←dq,show m-1=(m-2)+1 by omega,cS (m-2) k,cA,aK]
      have hB:(choose (p-1) (k+1):Zp p)=(-1:Zp p)^(k+1):=by
       have hc:=bv (by omega:1≤ 3) (bY hp hp3 (k:=k+1) (by omega))
       have hC:RC p 1 (choose (p-1) (k+1):Q) ((-1:Q)^(k+1)):=by
        refine bg hp hc ?_;apply bi
        rw[show (-1:Q)^(k+1)*(1-(p:Q)*H (k+1) +(p:Q)^2/2*(H (k+1)^2-H2 (k+1)))-(-1:Q)^(k+1) =
         (p:Q)^1*((-1:Q)^(k+1)*(-H (k+1) +(p:Q)*(2:Q)⁻¹*(H (k+1)^2-H2 (k+1)))) by ring]
        exact Y hp 1 (V hp (bc hp (bl (bC hp)) _) (bu hp (bl (bH hp (by omega)))
         (V hp (V hp (G hp p) (by simpa using bb (n :=2) hp (J (by omega) (by omega))))
          (bn hp (bc hp (bH hp (by omega)) 2) (ca hp (by omega))))))
       have hz:=(bG hp (G hp _) (bc hp (bl (bC hp)) _)).mp hC
       rwa[bm,bQ hp (bl (bC hp)),b6,show bf p 1=1 by
      simpa using bm p 1] at hz
      have w:ba (choose (p-2) k:Zp p) +ba (choose (p-2) (k+1):Zp p) =ba ((-1:Zp p)^(k+1)):=by
       rw[←dq,←cA,←cS,show (p-2).succ=p-1 by omega,show k.succ=k+1 from rfl,hB]
      rw[sub_mul,oM,h9,v];conv_lhs => rw[hpas]
      linear_combination -(y^p)*w
     have h3:(1-y)*((1-y)^p*(y*bp (1-y))^(k+2) +ba ((-1:Zp p)^(k+2))*y^p) =
      y*Sp-ba ((-1:Zp p)^(k+1))*y^p:=by
      have hD:(y*bp (1-y))^(k+2) =(y*bp (1-y))^(k+1)*(y*bp (1-y)):=pS _ (k+1)
      have hE:(-1:Zp p)^(k+2)=(-1:Zp p)^(k+1)*(-1) :=pS _ (k+1)
      have hF:ba (-1:Zp p) = -1:=K3.ext rfl (by change (0:Zp p) = -0;ring)
      calc (1-y)*((1-y)^p*(y*bp (1-y))^(k+2) +
            ba ((-1:Zp p)^(k+2))*y^p)
          = (1-y)^p*(y*bp (1-y))^(k+1)*y*((1-y)*bp (1-y)) +(y-1)*ba ((-1:Zp p)^(k+1))*y^p:=by
              rw[hD,hE,bw,hF];ring
        _=y*((1-y)^p*(y*bp (1-y))^(k+1) +
            ba ((-1:Zp p)^(k+1))*y^p) -
            ba ((-1:Zp p)^(k+1))*y^p:=by rw[cl hp hy1];ring
        _=_:=by simp only[Nat.add_sub_cancel] at u;rw[←u]
     have:=cG (bp (1-y) * ·) (j.trans h3.symm);simpa[←mul_assoc,cm hp hy1] using this
 have l:cp p x y =∑ m∈Icc 1 (p-1),y^m*ba ((m:Zp p)⁻¹) *(cw p x-∑ r∈Icc 1 m,x^r*ba ((r:Zp p)⁻¹)):=by
  unfold cp cw
  have e:∀ m∈Icc 1 (p-1),(∑ r∈Icc 1 (p-1),x^r*ba ((r:Zp p)⁻¹)) -
   (∑ r∈Icc 1 m,x^r*ba ((r:Zp p)⁻¹)) =
   ∑ r∈Icc (m+1) (p-1),x^r*ba ((r:Zp p)⁻¹):=fun m hm=> by
   have:=z1 hm;have hu:Icc 1 (p-1)=Icc 1 m∪Icc (m+1) (p-1):=by ext r;simp only[mI,mU];omega
   rw[hu,sU (z7 fun _ a b=> by simp at a b;omega)]
   ring
  trans ∑ m∈Icc 1 (p-1),y^m*ba ((m:Zp p)⁻¹) *∑ r∈Icc (m+1) (p-1),x^r*ba ((r:Zp p)⁻¹)
  · simp_rw[mS];rw[sum_sigma',sum_sigma'];refine sJ (fun rm _=>⟨rm.2,rm.1⟩) ?_ ?_ ?_ ?_
    · intro ⟨r,m⟩ h;simp only[mem_sigma,mI] at h ⊢;omega
    · intro ⟨r1,m1⟩ _ ⟨r2,m2⟩ _ h
      rcases Sigma.mk.inj_iff.mp h with ⟨h1,h2⟩;cases h1;cases heq_iff_eq.mp h2;rfl
    · intro ⟨m,r⟩ h;simp only[mem_sigma,mI] at h;rcases h with ⟨⟨_,_⟩,⟨_,_⟩⟩
      exact ⟨⟨r,m⟩,mem_sigma.mpr ⟨z2 ⟨by dsimp;omega,by dsimp;omega⟩,
       z2 ⟨by dsimp;omega,by dsimp;omega⟩⟩,rfl⟩
    · intro ⟨r,m⟩ _;dsimp;ring
  · refine sC rfl fun m hm=> by rw[e m hm]
 rw[l]
 have h1:∑ m∈Icc 1 (p-1),y^m*ba ((m:Zp p)⁻¹) *(cw p x-∑ r∈Icc 1 m,x^r*ba ((r:Zp p)⁻¹)) =
  cw p y*cw p x-(cp p y 1+bF p y) -
  ∑ k∈Icc 1 (p-1),(-z)^k*ba (((k:Zp p)^2)⁻¹) *
   ∑ m∈Icc k (p-1),y^m*ba (choose (m-1) (k-1):Zp p):=by
  have hG:∀ m∈Icc 1 (p-1),y^m*ba ((m:Zp p)⁻¹) *(cw p x-∑ r∈Icc 1 m,x^r*ba ((r:Zp p)⁻¹)) =
   (y^m*ba ((m:Zp p)⁻¹)*cw p x) -
   (y^m*ba ((m:Zp p)⁻¹)*∑ r∈Icc 1 (m-1),ba ((r:Zp p)⁻¹) +y^m*ba (((m:Zp p)^2)⁻¹)) -
   (y^m*ba ((m:Zp p)⁻¹) *∑ k∈Icc 1 m,(-z)^k*ba ((choose m k:Zp p)*(k:Zp p)⁻¹)):=by
   intro m hm;rcases z1 hm with ⟨hm1,hmp⟩
   rw[d m (by omega)]
   have hH:∑ r∈Icc 1 m,ba ((r:Zp p)⁻¹) =(∑ r∈Icc 1 (m-1),ba ((r:Zp p)⁻¹))+ba ((m:Zp p)⁻¹):=by
    conv_lhs => rw[show m=(m-1)+1 by omega,sT (by omega:1≤(m-1)+1),show (m-1)+1=m by omega]
   rw[hH,sq ((m:Zp p)),vM,bw];ring
  rw[sC rfl hG,sB,sB,sA,←sM]
  have hJ:(∑ i∈Icc 1 (p-1),y^i*ba ((i:Zp p)⁻¹))*cw p x =cw p y*cw p x:=rfl
  have hL:∑ x_1∈Icc 1 (p-1),y^x_1*ba (((x_1:Zp p)^2)⁻¹) =bF p y:=rfl
  have hM:∑ x_1∈Icc 1 (p-1),y^x_1*ba ((x_1:Zp p)⁻¹) *
   ∑ r∈Icc 1 (x_1-1),ba ((r:Zp p)⁻¹)=cp p y 1:=by
   unfold cp;exact sC rfl fun m _=> by
    exact cG (y^m*ba ((m:Zp p)⁻¹) * ·) (sC rfl fun r _=> by rw[oW,oM])
  rw[hJ,hL,hM]
  have h4:∑ x_1∈Icc 1 (p-1),y^x_1*ba ((x_1:Zp p)⁻¹) *∑ k∈Icc 1 x_1,(-z)^k *
   ba ((choose x_1 k:Zp p)*(k:Zp p)⁻¹) =
   ∑ k∈Icc 1 (p-1),(-z)^k*ba (((k:Zp p)^2)⁻¹) *
    ∑ m∈Icc k (p-1),y^m*ba (choose (m-1) (k-1):Zp p):=by
   simp_rw[mS];rw[sum_sigma',sum_sigma'];refine sJ (fun mk _=>⟨mk.2,mk.1⟩) ?_ ?_ ?_ ?_
   · intro ⟨m,k⟩ h;simp only[mem_sigma,mI] at h ⊢;omega
   · intro ⟨m1,k1⟩ _ ⟨m2,k2⟩ _ h
     rcases Sigma.mk.inj_iff.mp h with ⟨h1,h2⟩;cases h1;cases heq_iff_eq.mp h2;rfl
   · intro ⟨k,m⟩ h;simp only[mem_sigma,mI] at h;rcases h with ⟨⟨_,_⟩,⟨_,_⟩⟩
     exact ⟨⟨m,k⟩,mem_sigma.mpr ⟨z2 ⟨by dsimp;omega,by dsimp;omega⟩,
      z2 ⟨by dsimp;omega,by dsimp;omega⟩⟩,rfl⟩
   · intro ⟨m,k⟩ h;simp only[mem_sigma,mI] at h
     have hc:(m:Zp p)⁻¹*(choose m k:Zp p) =(k:Zp p)⁻¹*(choose (m-1) (k-1):Zp p):=by
      have h0:=mC (m-1) (k-1);rw[show k-1+1=k by omega,show m-1+1=m by omega] at h0
      have h0':k*choose m k=m*choose (m-1) (k-1):=by linarith
      have hz:(k:Zp p)*(choose m k:Zp p) =(m:Zp p)*(choose (m-1) (k-1):Zp p):=by
       simpa only[cM] using cG (Nat.cast:ℕ→Zp p) h0'
      have hmz:=bh (J (by omega) (by omega):¬(p∣m));have hkz:=bh (J (by omega) (by omega):¬(p∣k))
      field_simp;linear_combination hz
     have h5:ba ((m:Zp p)⁻¹) *ba ((choose m k:Zp p)*(k:Zp p)⁻¹) =
      ba (((k:Zp p)^2)⁻¹)*ba (choose (m-1) (k-1):Zp p):=by
      rw[←bw,←bw,←mA,hc,sq,vM];congr 1;ring
     calc y^m*ba ((m:Zp p)⁻¹) *
           ((-z)^k*ba ((choose m k:Zp p)*(k:Zp p)⁻¹))
         = (-z)^k*y^m*(ba ((m:Zp p)⁻¹) *ba ((choose m k:Zp p)*(k:Zp p)⁻¹)):=by ring
       _=_:=by rw[h5,←iP];ring
  rw[h4]
 rw[h1,dk hp hp3 y]
 have o:∑ k∈Icc 1 (p-1),(-z)^k*ba (((k:Zp p)^2)⁻¹) *
  ∑ m∈Icc k (p-1),y^m*ba (choose (m-1) (k-1):Zp p) =
  (1-y)^p*bF p (y*z*bp (y-1))+y^p*bF p z:=by
  have c:bp (y-1) = -bp (1-y):=by
   have hn:bW (y-1)=bW (1-y):=by unfold bW;simp only[sr,si,er,oi];ring
   apply K3.ext<;>(simp only[bp,hn,sr,si,nr,ni,er,oi];ring)
  unfold bF;rw[mS,mS,←sA];refine sC rfl fun k hk => ?_
  rcases z1 hk with ⟨hk1,hkp⟩
  rw[h7 k hk1 (by omega),c,show y*z * -bp (1-y)=(-z)*(y*bp (1-y)) by ring,mP,mL]
  have hN:(-z)^k*ba ((-1:Zp p)^k)=z^k:=by
   rw[cc,←mP,show ba (-1:Zp p) = -1 from K3.ext rfl (by change (0:Zp p) = -0;ring)];congr 1;ring
  rw[←mP y (bp (1-y)) k]
  have hP:(-z)^k*ba (((k:Zp p)^2)⁻¹) *((1-y)^p*(y*bp (1-y))^k) +
   (-z)^k*ba (((k:Zp p)^2)⁻¹)*(ba ((-1:Zp p)^k)*y^p) =
   (1-y)^p*((-z)^k*((y*bp (1-y))^k*ba (((k:Zp p)^2)⁻¹))) +
   y^p*(((-z)^k*ba ((-1:Zp p)^k))*ba (((k:Zp p)^2)⁻¹)):=by ring
  rw[hP,hN];ring_nf
 rw[o];simp only[z];ring
private lemma eC {p : ℕ} (hp : p.Prime) (x y : K3 p) :
 cp p x y+cp p y x=cw p x*cw p y-bF p (x*y) := by
 let P:=Icc 1 (p-1) ×ˢ Icc 1 (p-1);let Plt:=P.filter fun rm=> rm.2< rm.1
 let Pgt:=P.filter fun rm=> rm.1< rm.2
 let Peq:=P.filter fun rm=> rm.1=rm.2
 have hu:P=(Plt∪Pgt)∪Peq:=by
  ext rm;simp only[Plt,Pgt,Peq,mU,mF]
  refine ⟨fun h => ?_,fun h=> by rcases h with (⟨h,_⟩ | ⟨h,_⟩) | ⟨h,_⟩<;> exact h⟩
  rcases lt_trichotomy rm.2 rm.1 with h1 | h1 | h1
  · exact Or.inl (Or.inl ⟨h,h1⟩)
  · exact Or.inr ⟨h,h1.symm⟩
  · exact Or.inl (Or.inr ⟨h,h1⟩)
 have d:Disjoint (Plt∪Pgt) Peq:=z7 fun _ a b=> by
  simp only[Plt,Pgt,Peq,mU,mF] at a b;omega
 have e:Disjoint Plt Pgt:=z7 fun _ a b=> by
  simp only[Plt,Pgt,mF] at a b;omega
 have c:cw p x*cw p y =∑ rm∈P,(x^rm.1*ba ((rm.1:Zp p)⁻¹)) *(y^rm.2*ba ((rm.2:Zp p)⁻¹)):=by
  unfold cw;rw[Finset.sum_mul_sum,←sum_product']
 have h1:∑ rm∈Plt,(x^rm.1*ba ((rm.1:Zp p)⁻¹)) *(y^rm.2*ba ((rm.2:Zp p)⁻¹))=cp p x y:=by
  unfold cp;simp_rw[mS];rw[sum_sigma'];refine sJ (fun rm _=>⟨rm.1,rm.2⟩) ?_ ?_ ?_ ?_
  · intro ⟨r,m⟩ h;simp only[Plt,P,mF,mem_product,mI,mem_sigma] at h ⊢;omega
  · intro ⟨r1,m1⟩ _ ⟨r2,m2⟩ _ h
    rcases Sigma.mk.inj_iff.mp h with ⟨h1,h2⟩;cases h1;cases heq_iff_eq.mp h2;rfl
  · intro ⟨r,m⟩ h;simp only[Plt,P,mF,mem_product,mI,mem_sigma] at h ⊢;exact ⟨(r,m),by omega,rfl⟩
  · intro _ _;rfl
 have h2:∑ rm∈Pgt,(x^rm.1*ba ((rm.1:Zp p)⁻¹)) *(y^rm.2*ba ((rm.2:Zp p)⁻¹))=cp p y x:=by
  unfold cp;simp_rw[mS];rw[sum_sigma'];refine sJ (fun rm _=>⟨rm.2,rm.1⟩) ?_ ?_ ?_ ?_
  · intro ⟨r,m⟩ h;simp only[Pgt,P,mF,mem_product,mI,mem_sigma] at h ⊢;omega
  · intro ⟨r1,m1⟩ _ ⟨r2,m2⟩ _ h
    rcases Sigma.mk.inj_iff.mp h with ⟨h1,h2⟩;cases h1;cases heq_iff_eq.mp h2;rfl
  · intro ⟨m,r⟩ h;simp only[Pgt,P,mF,mem_product,mI,mem_sigma] at h ⊢;exact ⟨(r,m),by omega,rfl⟩
  · intro _ _;ring
 have h3:∑ rm∈Peq,(x^rm.1*ba ((rm.1:Zp p)⁻¹)) *(y^rm.2*ba ((rm.2:Zp p)⁻¹))=bF p (x*y):=by
  unfold bF;refine sJ (fun rm _=> rm.1) ?_ ?_ ?_ ?_
  · intro ⟨r,_⟩ h;simp only[Peq,P,mF,mem_product] at h;exact h.1.1
  · intro ⟨r1,m1⟩ h1 ⟨r2,m2⟩ h2 he
    simp only[Peq,mF] at h1 h2;ext<;> dsimp at he ⊢<;> omega
  · intro r hr;exact ⟨(r,r),mem_filter.mpr ⟨mem_product.mpr ⟨hr,hr⟩,rfl⟩,rfl⟩
  · intro ⟨r,m⟩ h;simp only[Peq,mF] at h
    dsimp at h ⊢;rw[←h.2,show ((r:Zp p)^2)⁻¹=(r:Zp p)⁻¹*(r:Zp p)⁻¹ by
     let _:Fact p.Prime:=⟨hp⟩;rw[←iP,sq],bw,
     mP];ring
 rw[c,hu,sU d,sU e,h1,h2,h3];ring
private structure KR where
  re : Q
  im : Q
private theorem KR.ext {a b : KR} (h1 : a.re = b.re) (h2 : a.im = b.im) : a = b := by
 cases a;cases b;cases h1;cases h2;rfl
private instance : Zero KR := ⟨⟨0, 0⟩⟩
private instance : One KR := ⟨⟨1, 0⟩⟩
private instance : Add KR := ⟨fun u v => ⟨u.re + v.re, u.im + v.im⟩⟩
private instance : Neg KR := ⟨fun u => ⟨-u.re, -u.im⟩⟩
private instance : Sub KR := ⟨fun u v => ⟨u.re - v.re, u.im - v.im⟩⟩
private instance : Mul KR :=
  ⟨fun u v=>⟨u.re*v.re-3*u.im*v.im,u.re*v.im+u.im*v.re⟩⟩
private instance : NatCast KR := ⟨fun n => ⟨n, 0⟩⟩
private instance : IntCast KR := ⟨fun n => ⟨n, 0⟩⟩
private instance : CommRing KR where
  add_assoc a b c := KR.ext (aA _ _ _) (aA _ _ _)
  zero_add a := KR.ext (zA _) (zA _)
  add_zero a := KR.ext (a0 _) (a0 _)
  add_comm a b := KR.ext (aK _ _) (aK _ _)
  left_distrib a b c := KR.ext
    (by change a.re * (b.re + c.re) - 3 * a.im * (b.im + c.im) =
          (a.re * b.re - 3 * a.im * b.im) + (a.re * c.re - 3 * a.im * c.im); ring)
    (by change a.re * (b.im + c.im) + a.im * (b.re + c.re) =
          (a.re * b.im + a.im * b.re) + (a.re * c.im + a.im * c.re); ring)
  right_distrib a b c := KR.ext
    (by change (a.re + b.re) * c.re - 3 * (a.im + b.im) * c.im =
          (a.re * c.re - 3 * a.im * c.im) + (b.re * c.re - 3 * b.im * c.im); ring)
    (by change (a.re + b.re) * c.im + (a.im + b.im) * c.re =
          (a.re * c.im + a.im * c.re) + (b.re * c.im + b.im * c.re); ring)
  zero_mul a := KR.ext (by change 0 * a.re - 3 * 0 * a.im = 0; ring)
    (by change 0 * a.im + 0 * a.re = 0; ring)
  mul_zero a := KR.ext (by change a.re * 0 - 3 * a.im * 0 = 0; ring)
    (by change a.re * 0 + a.im * 0 = 0; ring)
  mul_assoc a b c := KR.ext
    (by change (a.re * b.re - 3 * a.im * b.im) * c.re -
          3 * (a.re * b.im + a.im * b.re) * c.im =
          a.re * (b.re * c.re - 3 * b.im * c.im) -
          3 * a.im * (b.re * c.im + b.im * c.re); ring)
    (by change (a.re * b.re - 3 * a.im * b.im) * c.im +
          (a.re * b.im + a.im * b.re) * c.re =
          a.re * (b.re * c.im + b.im * c.re) +
          a.im * (b.re * c.re - 3 * b.im * c.im); ring)
  one_mul a := KR.ext (by change 1 * a.re - 3 * 0 * a.im = a.re; ring)
    (by change 1 * a.im + 0 * a.re = a.im; ring)
  mul_one a := KR.ext (by change a.re * 1 - 3 * a.im * 0 = a.re; ring)
    (by change a.re * 0 + a.im * 1 = a.im; ring)
  mul_comm a b := KR.ext
    (by change a.re * b.re - 3 * a.im * b.im = b.re * a.re - 3 * b.im * a.im; ring)
    (by change a.re * b.im + a.im * b.re = b.re * a.im + b.im * a.re; ring)
  sub_eq_add_neg a b := KR.ext (sE _ _) (sE _ _)
  neg_add_cancel a := KR.ext (neg_add_cancel _) (neg_add_cancel _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  natCast_zero := KR.ext cZ rfl
  natCast_succ n := KR.ext (Nat.cast_succ n) (a0 0).symm
  intCast_ofNat n := KR.ext (Int.cast_natCast n) rfl
  intCast_negSucc n := KR.ext (Int.cast_negSucc n) neg_zero.symm
private lemma KR.ar (a b : KR) : (a + b).re = a.re + b.re := rfl
private lemma KR.ai (a b : KR) : (a + b).im = a.im + b.im := rfl
private lemma KR.sr (a b : KR) : (a - b).re = a.re - b.re := rfl
private lemma KR.si (a b : KR) : (a - b).im = a.im - b.im := rfl
private lemma KR.nr (a : KR) : (-a).re = -a.re := rfl
private lemma KR.ni (a : KR) : (-a).im = -a.im := rfl
private lemma KR.mr (a b : KR) : (a * b).re = a.re * b.re - 3 * a.im * b.im := rfl
private lemma KR.mi (a b : KR) : (a * b).im = a.re * b.im + a.im * b.re := rfl
private lemma KR.zr : (0 : KR).re = 0 := rfl
private lemma KR.zi : (0 : KR).im = 0 := rfl
private lemma KR.er : (1 : KR).re = 1 := rfl
private lemma KR.oi : (1 : KR).im = 0 := rfl
private lemma eX {ι : Type*} (s : Finset ι) (f : ι → KR) : (∑ i∈s,f i).re=∑ i∈s,(f i).re := by
 classical
 exact Finset.induction_on s rfl fun a t h ih=> by
  rw[sI h,sI h,←ih];rfl
private lemma eS {ι : Type*} (s : Finset ι) (f : ι → KR) : (∑ i∈s,f i).im=∑ i∈s,(f i).im := by
 classical
 exact Finset.induction_on s rfl fun a t h ih=> by
  rw[sI h,sI h,←ih];rfl
private lemma eI {p : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (a b : Q) (ha : bq p a) (hb : bq p b) :
 let Ar:Q:=∑ k∈range (p+1), if k % 2=0 then (choose p k:Q)*a^(p-k)*b^k*(-3:Q)^(k/2) else 0;
 let Ai:Q:=∑ k∈range (p+1), if k % 2=1 then (choose p k:Q)*a^(p-k)*b^k*(-3:Q)^(k/2) else 0;
 let Br:Q:=∑ k∈range (p+1),if k % 2=0 then
 (choose p k:Q)*(1-a)^(p-k)*(-b)^k*(-3:Q)^(k/2) else 0;
 let Bi:Q:=∑ k∈range (p+1),if k % 2=1 then
 (choose p k:Q)*(1-a)^(p-k)*(-b)^k*(-3:Q)^(k/2) else 0;
 bq p ((Ar+Br-1)/(p:Q))∧bq p ((Ai+Bi)/(p:Q)) ∧ cw p ⟨bf p (1-a),bf p (-b)⟩ =
 ⟨bf p ((1-Ar-Br)/(p:Q)),bf p (-(Ai+Bi)/(p:Q))⟩ := by
 let _:Fact p.Prime:=⟨hp⟩;intro Ar Ai Br Bi
 have g:∀ k:ℕ,(⟨0,1⟩:KR)^k =if k % 2=0 then ⟨(-3:Q)^(k/2),0⟩ else ⟨0,(-3:Q)^(k/2)⟩:=fun k=> by
  induction k with
  | zero=> rfl
  | succ k ih =>
   rw[pS,ih];by_cases hk:k % 2=0
   · rw[if_pos hk,if_neg (by omega),show (k+1)/2=k/2 by omega]
     exact KR.ext (by change _*0-3*0*1=0;ring) (by change _*1+0*0=_;ring)
   · rw[if_neg hk,if_pos (by omega),show (k+1)/2=k/2+1 by omega,pS]
     exact KR.ext (by change 0*0-3*_*1=_;ring) (by change 0*1+_*0=0;ring)
 have y:∀ c d:Q,(⟨c,d⟩:KR)^p =⟨∑ k∈range (p+1),if k % 2=0 then
  (choose p k:Q)*c^(p-k)*d^k*(-3:Q)^(k/2) else 0,
  ∑ k∈range (p+1),if k % 2=1 then
   (choose p k:Q)*c^(p-k)*d^k*(-3:Q)^(k/2) else 0⟩ :=
  fun c d=> by
   have hF:(⟨c,d⟩:KR)=⟨0,1⟩*⟨d,0⟩+⟨c,0⟩ :=KR.ext (by simp only[KR.ar,KR.mr];ring)
    (by simp only[KR.ai,KR.mi];ring)
   have x:∀(r:Q) (n:ℕ),(⟨r,0⟩:KR)^n=⟨r^n,0⟩:=fun r n=> by
    induction n with
    | zero=> rw[pZ,pZ];rfl
    | succ n ih =>
     rw[pS,ih,pS];exact KR.ext (by change _*r-3*0*0=_;ring) (by change _*0+0*r=0;ring)
   have q:∀(u:KR) (r:Q),(u*⟨r,0⟩).re=u.re*r∧(u*⟨r,0⟩).im=u.im*r:=fun u r =>
    ⟨by change u.re*r-3*u.im*0=_;ring,by change u.re*0+u.im*r=_;ring⟩
   have h6:∀ m:ℕ,(m:KR)=⟨(m:Q),0⟩:=fun _=> rfl
   rw[hF,add_pow];refine KR.ext ?_ ?_
   · rw[eX];refine sC rfl fun k _=> by
      rw[mP,g k,x,x,h6,(q _ _).1,(q _ _).1,(q _ _).1];by_cases hk:k % 2=0
      · rw[if_pos hk,if_pos hk];dsimp;ring
      · rw[if_neg hk,if_neg hk];dsimp;ring
   · rw[eS];refine sC rfl fun k _=> by
      rw[mP,g k,x,x,h6,(q _ _).2,(q _ _).2,(q _ _).2];by_cases hk:k % 2=1
      · rw[if_pos hk,if_neg (by omega)];dsimp;ring
      · rw[if_neg hk,if_pos (by omega)];dsimp;ring
 let w:KR:=⟨1-a,-b⟩
 have e:∀ n:ℕ,bq p (w^n).re∧bq p (w^n).im ∧(⟨bf p w.re,bf p w.im⟩:K3 p)^n =
  ⟨bf p (w^n).re,bf p (w^n).im⟩:=fun n=> by
  have t:bq p w.re:=bn hp (bC hp) ha;have j:bq p w.im:=bl hb
  induction n with
  | zero =>
   rw[pZ,pZ];exact ⟨bC hp,dx p,K3.ext (dV p).symm (ew p).symm⟩
  | succ n ih =>
   rcases ih with ⟨h1,h2,he⟩
   have hG:=V hp (G hp 3) h2
   have hH:bq p ((w^n).re*w.re-3*(w^n).im*w.im):=by
    simpa only[cF2] using bn hp (V hp h1 t) (V hp hG j)
   have hJ:bq p ((w^n).re*w.im+(w^n).im*w.re) :=bu hp (V hp h1 j) (V hp h2 t);rw[pS,pS]
   refine ⟨hH,hJ,?_⟩
   rw[he];refine K3.ext ?_ ?_
   · change bf p (w^n).re*bf p w.re-3*bf p (w^n).im*bf p w.im =
      bf p ((w^n).re*w.re-3*(w^n).im*w.im)
     have hL:(3:Q)=((3:ℕ):Q):=by norm_num
     rw[hL,mA ((3:ℕ):Q),ck hp (V hp h1 t) (V hp (G hp 3) (V hp h2 j)),
      bz hp h1 t,bz hp (G hp 3) (V hp h2 j),
      bz hp h2 j,bm];push_cast;ring
   · change bf p (w^n).re*bf p w.im+bf p (w^n).im*bf p w.re =bf p ((w^n).re*w.im+(w^n).im*w.re)
     rw[b8 hp (V hp h1 j) (V hp h2 t),bz hp h1 j,bz hp h2 t]
 have z:(⟨a,b⟩:KR)^p+w^p-1 =∑ k∈Icc 1 (p-1),(-w)^k*(choose p k:KR):=by
  have hM:(⟨a,b⟩:KR) = -w+1 :=KR.ext (by change a = -(1-a)+1;ring) (by change b = - -b+0;ring)
  have h7:Ico 1 p=Icc 1 (p-1):=by ext k;simp only[mO,mI];omega
  rw[hM,add_pow,sR,rI,Finset.sum_eq_sum_Ico_succ_bot hp.pos,zA,h7];simp only[pZ,oW,m1,cR,cO,cE]
  rw[show (-w)^p = -(w^p) by
   rw[neg_pow,(hp.odd_of_ne_two (by omega)).neg_one_pow];ring];ring
 have hA:=y a b;have hB:=y (1-a) (-b)
 have l:(Ar+Br-1)/(p:Q)=∑ k∈Icc 1 (p-1),((-1:Q)^k*((choose p k:Q)/(p:Q)))*(w^k).re:=by
  have hr:=cG KR.re z;change ((⟨a,b⟩:KR)^p).re+(w^p).re-1=_ at hr
  rw[hA,show w=⟨1-a,-b⟩ from rfl,hB,eX] at hr;dsimp only[Ar,Br];rw[hr,sum_div]
  refine sC rfl fun k _=> by
   have : ((-w)^k*(choose p k:KR)).re =(-1:Q)^k*(w^k).re*(choose p k:Q):=by
    rw[show (-w:KR)=(-1)*w by ring,mP];rcases Nat.even_or_odd k with he | ho
    · rw[he.neg_one_pow,he.neg_one_pow,oM,oM];have hcr:((p.choose k:KR)).re=(p.choose k:Q):=rfl
      have hci:((p.choose k:KR)).im=0:=rfl;dsimp only[KR.mr,KR.mi];rw[hcr,hci];ring
    · rw[ho.neg_one_pow,ho.neg_one_pow,nO,nO];have hcr:((p.choose k:KR)).re=(p.choose k:Q):=rfl
      have hci:((p.choose k:KR)).im=0:=rfl;dsimp only[KR.mr,KR.mi,KR.nr,KR.ni];rw[hcr,hci];ring
   rw[this];ring
 have o:(Ai+Bi)/(p:Q)=∑ k∈Icc 1 (p-1),((-1:Q)^k*((choose p k:Q)/(p:Q)))*(w^k).im:=by
  have hi:=cG KR.im z;change ((⟨a,b⟩:KR)^p).im+(w^p).im-0=_ at hi
  rw[sZ2,hA,show w=⟨1-a,-b⟩ from rfl,hB,eS] at hi;dsimp only[Ai,Bi];rw[hi,sum_div]
  refine sC rfl fun k _=> by
   have : ((-w)^k*(choose p k:KR)).im =(-1:Q)^k*(w^k).im*(choose p k:Q):=by
    rw[show (-w:KR)=(-1)*w by ring,mP];rcases Nat.even_or_odd k with he | ho
    · rw[he.neg_one_pow,he.neg_one_pow,oM,oM];have hcr:((p.choose k:KR)).re=(p.choose k:Q):=rfl
      have hci:((p.choose k:KR)).im=0:=rfl;dsimp only[KR.mr,KR.mi];rw[hcr,hci];ring
    · rw[ho.neg_one_pow,ho.neg_one_pow,nO,nO];have hcr:((p.choose k:KR)).re=(p.choose k:Q):=rfl
      have hci:((p.choose k:KR)).im=0:=rfl;dsimp only[KR.mr,KR.mi,KR.nr,KR.ni];rw[hcr,hci];ring
   rw[this];ring
 have v:∀ k∈Icc 1 (p-1),bq p ((-1:Q)^k*((choose p k:Q)/(p:Q))) ∧
  bf p ((-1:Q)^k*((choose p k:Q)/(p:Q))) = -((k:Zp p)⁻¹) :=
  fun k hk=> by
   rcases z1 hk with ⟨hk1,hkp⟩
   have h4:=J (p:=p) (k:=k) hk1 (by omega)
   have h8:(choose p k:Q)/(p:Q) =(choose (p-1) (k-1):Q)/(k:Q):=by
    have h0:=(mC (p-1) (k-1)).symm;rw[show p-1+1=p by omega,show k-1+1=k by omega] at h0
    have hq:(choose p k:Q)*(k:Q) =(p:Q)*(choose (p-1) (k-1):Q):=by exact_mod_cast h0
    have hp0:(p:Q)≠0:=z5 hp.ne_zero;have hk0:(k:Q)≠0:=by positivity
    field_simp;linarith
   have h3:=bc hp (bj hp (-1)) k
   have hN:bq p ((-1:Q)^k*((choose p k:Q)/(p:Q))):=by
    rw[h8];simpa only[iC,iO] using V hp h3 (be hp (G hp _) h4)
   refine ⟨hN,?_⟩
   have hP:RC p 1 (choose (p-1) (k-1):Q) ((-1:Q)^(k-1)):=by
    refine bg hp (bv (by omega:1≤ 3) (bY hp hp3 (k:=k-1) (by omega))) (bi ?_)
    have hR:bq p ((2:Q)⁻¹):=by simpa using bb (n:=2) hp (J (by omega) (by omega))
    rw[show (-1:Q)^(k-1)*(1-(p:Q)*H (k-1) +(p:Q)^2/2*(H (k-1)^2-H2 (k-1)))-(-1:Q)^(k-1) =
     (p:Q)^1*((-1:Q)^(k-1)*(-H (k-1)+(p:Q)*(2:Q)⁻¹ *(H (k-1)^2-H2 (k-1)))) by ring]
    exact Y hp 1 (V hp (bc hp (bj hp (-1)) (k-1)) (bu hp (bl (bH hp (by omega))) (V hp
     (V hp (G hp p) hR)
     (bn hp (bc hp (bH hp (by omega)) 2) (ca hp (by omega))))))
   have hz:=(bG hp (G hp _) (bc hp (bj hp (-1)) (k-1))).mp hP
   have h5:bq p ((-1:Q)^k):=by simpa using h3
   rw[h8,bz hp h5 (be hp (G hp _) h4),bP hp (G hp _) h4,hz,bQ hp (bl (bC hp)) k,
    bQ hp (bj hp (-1)) (k-1),bT,b6,
    dV,iC,iO,
    ←mA,←pA,show k+(k-1)=2*(k-1)+1 by omega]
   rw[(oT (k-1)).neg_one_pow];ring
 have h9:∀ k∈Icc 1 (p-1),bq p (((-1:Q)^k*((choose p k:Q)/(p:Q)))*(w^k).re) :=
  fun k hk=> V hp (v k hk).1 (e k).1
 have hC:∀ k∈Icc 1 (p-1),bq p (((-1:Q)^k*((choose p k:Q)/(p:Q)))*(w^k).im) :=
  fun k hk=> V hp (v k hk).1 (e k).2.1
 refine ⟨l ▸ bU hp _ _ h9,o ▸ bU hp _ _ hC,?_⟩
 have hD:∀(s:Finset ℕ) (f:ℕ→K3 p),(∑ i∈s,f i).re=∑ i∈s,(f i).re :=
  fun s f=> Finset.induction_on s rfl fun _ _ h ih=> by
   rw[sI h,sI h,←ih];rfl
 have hE:∀(s:Finset ℕ) (f:ℕ→K3 p),(∑ i∈s,f i).im=∑ i∈s,(f i).im :=
  fun s f=> Finset.induction_on s rfl fun _ _ h ih=> by
   rw[sI h,sI h,←ih];rfl
 unfold cw;refine K3.ext ?_ ?_
 · rw[hD,show (1-Ar-Br)/(p:Q) = -((Ar+Br-1)/(p:Q)) by ring,b6 ((Ar+Br-1)/(p:Q)),l,b3 hp _ _ h9]
   symm;rw[neg_eq_iff_eq_neg,←sN];symm
   refine sC rfl fun k hk=> by
    have hwe:(⟨bf p (1-a),bf p (-b)⟩:K3 p) =⟨bf p w.re,bf p w.im⟩:=rfl
    rw[hwe,(e k).2.2,bz hp (v k hk).1 (e k).1,(v k hk).2];dsimp only[ba,mr,nr];ring
 · rw[hE,neg_div,b6 ((Ai+Bi)/(p:Q)),o,
   b3 hp _ _ hC];symm;rw[neg_eq_iff_eq_neg,←sN];symm
   refine sC rfl fun k hk=> by
    have hwe:(⟨bf p (1-a),bf p (-b)⟩:K3 p) =⟨bf p w.re,bf p w.im⟩:=rfl
    rw[hwe,(e k).2.2,bz hp (v k hk).1 (e k).2.1,(v k hk).2];dsimp only[ba,mi,ni];ring
private lemma eM {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (x : Q) (hx : bq p x) :
 cw p (ba (bf p (1-x))) = ba (bf p (-((x^p+(1-x)^p-1)/(p:Q)))) := by
 have hc:=du hp hp3 x hx
 have b:∀ k∈Icc 1 (p-1),bq p ((1-x)^k/(k:Q)):=fun k hk =>
  be hp (bc hp (bn hp (bC hp) hx) k) (J (z1 hk).1 (by have:=z1 hk;omega))
 have hl:bq p (∑ k∈Icc 1 (p-1),(1-x)^k/(k:Q)):=bU hp _ _ b
 have hr:bq p (-((x^p+(1-x)^p-1)/(p:Q))) :=bX hp (bV hc) hl;rw[←(bG hp hl hr).mp hc,b3 hp _ _ b,cg]
 unfold cw
 refine sC rfl fun k hk=> by
  rcases z1 hk with ⟨h1,hkp⟩
  rw[bP hp (bc hp (bn hp (bC hp) hx) k) (J h1 (by omega)),bQ hp (bn hp (bC hp) hx) k,bw,cc]
private lemma cK {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
 let q2:=bf p (fQ p 2);let q3:=bf p (fQ p 3);let j3:=(jacobiSym (p:ℤ) 3:Zp p);
 cw p (-1)=ba (-2*q2) ∧ cw p 2=ba (-2*q2) ∧ cw p 3=ba (2*q2-3*q3) ∧
 cw p (-3)=ba (-8*q2+3*q3) ∧ cw p (ba ((3:Zp p)⁻¹))=ba (-(2*(3:Zp p)⁻¹)*q2+q3) ∧
 cw p (ba (-(3:Zp p)⁻¹))=ba (-(8*(3:Zp p)⁻¹)*q2+q3) ∧ cw p (bO p)=0∧cw p (bs p)=0 ∧
 cw p (-bO p)=ba (-((2:Zp p)⁻¹)*q3)*(1+(bO p)^p) ∧
 cw p (-bs p)=ba (-((2:Zp p)⁻¹)*q3)*(1+(bs p)^p) ∧ cw p (bx p)=⟨-q2,j3*(q2-(2:Zp p)⁻¹*q3)⟩ ∧
 cw p (-bx p)=⟨-q2,-j3*(q2-(2:Zp p)⁻¹*q3)⟩ ∧
 cw p (bp (bx p))+cw p (-bp (bx p))=ba (-2*q2+q3) := by
 let _:Fact p.Prime:=⟨hp⟩;intro q2 q3 j3;have f:Odd p:=hp.odd_of_ne_two (by omega)
 have uL:(p:Q)≠0:=z5 hp.ne_zero;have l:=bK hp (eR hp3);have o:=bK hp (ey hp3)
 have u1:(2:Zp p)≠0:=bh (J (k :=2) (by omega) (by omega));have hH:(3:Zp p)≠0:=bh (ey hp3)
 have hS:(2:Q)^p=2*(1+(p:Q)*fQ p 2):=by
  conv_lhs => rw[show p=(p-1)+1 by omega,pS]
  rw[show (2:Q)^(p-1)=1+(p:Q)*fQ p 2 by
   simpa using bA 2 hp];ring
 have u2:(3:Q)^p=3*(1+(p:Q)*fQ p 3):=by
  conv_lhs => rw[show p=(p-1)+1 by omega,pS]
  rw[show (3:Q)^(p-1)=1+(p:Q)*fQ p 3 by
   simpa using bA 3 hp];ring
 have uM:cw p (-1)=ba (-2*q2):=by
  have h:=eM hp hp3 2 (bB hp 2)
  have he : -(((2:Q)^p+(1-2)^p-1)/(p:Q)) = -2*fQ p 2:=by
   rw[show (1:Q)-2 = -1 by norm_num,f.neg_one_pow,hS];field_simp;ring
  rw[he,show (-2:Q)=((-2:ℤ):Q) by norm_num,bz hp (bj hp (-2)) l,bT] at h;push_cast at h
  rwa[show (1-2:Q)=((-1:ℤ):Q) by norm_num,bT,iC,iO,
   show ba (-1:Zp p) = -1 from K3.ext rfl (by change (0:Zp p) = -0;ring)] at h
 have h2:cw p 2=ba (-2*q2):=by
  have h:=ec hp (x:=(2:K3 p)) (by
   change bZ (ba 2);exact cv hp u1)
  have hJ:=eM hp hp3 (1/2) (by simpa[one_div] using bb (n:=2) hp (J (by omega) (by omega)))
  rw[show (1:Q)-1/2=1/2 by norm_num] at hJ
  have hq:RC p 1 (-(((1/2:Q)^p+(1/2:Q)^p-1)/(p:Q))) (fQ p 2):=by
   have u3:(1/2:Q)^p=((2:Q)^p)⁻¹:=(by simp[one_div]);apply bi
   have uN : -(((1/2:Q)^p+(1/2:Q)^p-1)/(p:Q))-fQ p 2 =(p:Q)^1*(-fQ p 2^2*((2:Q)^(p-1))⁻¹):=by
    rw[u3,hS]
    have u4:1+(p:Q)*fQ p 2≠0:=by
     rw[←show (2:Q)^(p-1)=1+(p:Q)*fQ p 2 by
   simpa using bA 2 hp];positivity
    rw[show (2:Q)^(p-1)=1+(p:Q)*fQ p 2 by
   simpa using bA 2 hp];field_simp;ring
   rw[uN];exact Y hp 1 (V hp (bl (bc hp l 2)) (by
    have hi:=bc hp (bb (n:=2) hp (J (by omega) (by omega))) (p-1)
    simpa[inv_pow] using hi))
  have hz:bf p (-(((1/2:Q)^p+(1/2:Q)^p-1)/(p:Q)))=q2 :=(bG hp (bX hp hq l) l).mp hq
  have hY:(2:K3 p)=ba 2:=cs.symm
  have hinv:bp (2:K3 p)=ba (bf p (1/2)):=by
   have u5:bq p ((2:Q)⁻¹):=by simpa using bb (n:=2) hp (J (by omega) (by omega))
   rw[hY,fn hp u1,oD,b0 hp (by simpa using G hp 2) u5,show bf p (2:Q)=2 by simpa using bm p 2]
  rw[h,hinv,hJ,hz,hY,dJ hp hp3,←dn,←bw]
 have h3:cw p 3=ba (2*q2-3*q3):=by
  have h:=eM hp hp3 (-2) (bj hp (-2))
  have he : -(((-2:Q)^p+(1 - -2)^p-1)/(p:Q)) =2*fQ p 2-3*fQ p 3:=by
   have uP:(-2:Q)^p = -(2:Q)^p:=by rw[show (-2:Q)=(-1)*2 by ring,mP,f.neg_one_pow,nO]
   rw[show (1:Q) - -2=3 by norm_num,uP,hS,u2];field_simp;ring
  rw[he,ck hp (V hp (bB hp 2) l) (V hp (bB hp 3) o),bz hp (bB hp 2) l,bz hp (bB hp 3) o] at h
  rwa[show (1 - -2:Q)=((3:ℕ):Q) by norm_num,bm,show ba ((3:ℕ):Zp p)=3 from cW,
   show bf p (2:Q)=2 by simpa using bm p 2,
   show bf p (3:Q)=3 by simpa using bm p 3] at h
 have u6:cw p (-3)=ba (-8*q2+3*q3):=by
  have h:=eM hp hp3 4 (G hp 4)
  have hq:RC p 1 (-(((4:Q)^p+(1-4)^p-1)/(p:Q))) (-8*fQ p 2+3*fQ p 3):=by
   have h4:(4:Q)^p=4*(1+(p:Q)*fQ p 2)^2:=by rw[show (4:Q)=2*2 by norm_num,mP,hS];ring
   have u7:(-3:Q)^p = -(3:Q)^p:=(by rw[show (-3:Q)=(-1)*3 by ring,mP,f.neg_one_pow,nO]);apply bi
   rw[show (1:Q)-4 = -3 by norm_num,h4,u7,u2,show -((4*(1+(p:Q)*fQ p 2)^2 +
    -(3*(1+(p:Q)*fQ p 3))-1)/(p:Q)) -
    (-8*fQ p 2+3*fQ p 3) =
    (p:Q)^1*(-4*fQ p 2^2) by field_simp;ring]
   exact Y hp 1 (V hp (bl (bB hp 4)) (bc hp l 2))
  have hr:=bu hp (V hp (bl (bB hp 8)) l) (V hp (bB hp 3) o)
  rw[(bG hp (bX hp hq hr) hr).mp hq,b8 hp (V hp (bl (bB hp 8)) l) (V hp (bB hp 3) o),
   bz hp (bl (bB hp 8)) l,
   bz hp (bB hp 3) o] at h
  rwa[show (1-4:Q)=((-3:ℤ):Q) by norm_num,bT,show ba ((-3:ℤ):Zp p) = -3 from
   K3.ext (by push_cast;rfl) (by change (0:Zp p) = -0;ring),
   show bf p (-8:Q) = -8 by simpa using bT p (-8),
   show bf p (3:Q)=3 by simpa using bm p 3] at h
 have uR:cw p (ba ((3:Zp p)⁻¹))=ba (-(2*(3:Zp p)⁻¹)*q2+q3):=by
  have h:=ec hp (cv hp (iN hH));rw[fn hp (iN hH),inv_inv,cW,h3,dJ hp hp3,←dn,←bw] at h
  rw[h];congr 1;field_simp;ring
 have u8:cw p (ba (-(3:Zp p)⁻¹))=ba (-(8*(3:Zp p)⁻¹)*q2+q3):=by
  have u9 : -(3:Zp p)⁻¹≠0:=z8 (iN hH);have h:=ec hp (cv hp u9)
  have hinv:(-(3:Zp p)⁻¹)⁻¹ = -3:=by rw[inv_neg,inv_inv]
  rw[fn hp u9,hinv,show ba (-3:Zp p) =
   -3 from K3.ext rfl (by change (0:Zp p) = -0;ring),u6,dJ hp hp3,←dn,←bw] at h
  rw[h];congr 1;field_simp
 rcases eD hp hp3 with
  ⟨hws,hwp,hws1,hws2,hwc1,hwc2,hwcj1,hwcj2,h2w6,h2w6i,hwps,hwpp,hwp3⟩
 have hA:=bb hp (eR hp3);have uS:=bb hp (ey hp3)
 have hD:j3^2=1:=by
  rcases bS hp hp3 with ⟨_,h⟩ | ⟨_,h⟩<;> simp[j3,h]
 let i (c d:Q):=∑ k∈range ((p-1)/2+1),(choose p (2*k):Q)*c^(p-2*k)*d^(2*k)*(-3:Q)^k
 let g (c d:Q):=∑ k∈range ((p-1)/2+1),(choose p (2*k+1):Q)*c^(p-(2*k+1))*d^(2*k+1)*(-3:Q)^k
 let qm:Q×Q→Q×Q→Q×Q:=fun u v=>(u.1*v.1-3*u.2*v.2,u.1*v.2+u.2*v.1)
 let qp:Q×Q → ℕ→Q×Q:=fun u n=> Nat.rec (1,0) (fun _ acc=> qm acc u) n
 have y:∀ u n,qp u (n+1)=qm (qp u n) u:=fun _ _=> rfl
 have uA:∀ u v n,qp (qm u v) n=qm (qp u n) (qp v n):=fun u v n=> by
  induction n with
  | zero=> simp[qp,qm]
  | succ n ih=> rw[y,y,y,ih];ext<;>(dsimp only[qm];ring)
 have hE:∀ c d:Q,qp (c,d) p=(i c d,g c d):=fun c d=> by
  have uB:∀ n:ℕ,qp (c,d) n =(∑ j∈range (n+1),if j % 2=0 then
   (choose n j:Q)*c^(n-j)*d^j*(-3:Q)^(j/2) else 0,
   ∑ j∈range (n+1),if j % 2=1 then
    (choose n j:Q)*c^(n-j)*d^j*(-3:Q)^(j/2) else 0):=by
   intro n;induction n with
   | zero=> simp[qp]
   | succ n ih =>
    rw[y,ih];dsimp only[qm];ext<;> dsimp
    · rw[sM,mS,sM,←sB,sP _ (n+1)]
      simp only[Nat.add_sub_add_right,cR,cO,Nat.sub_zero,pZ,m1,↓reduceIte]
      have h1:=sP (fun j=>(if j % 2=0 then
       (choose n j:Q)*c^(n-j)*d^j*(-3:Q)^(j/2) else 0)*c) (n+1)
      rw[sR,cD] at h1;simp only[cZ,zM,ite_self,a0,cR,cO,Nat.sub_zero,pZ,↓reduceIte] at h1
      rw[show (1:Q)*c^n*1*(-3)^(0/2)*c=c^(n+1) by
       simp[pow_succ]] at h1
      rw[sB,h1,pS c n]
      suffices hs:(∑ k∈range (n+1),(if (k+1) % 2=0 then (choose n (k+1):Q)*c^(n-(k+1)) *
       d^(k+1)*(-3:Q)^((k+1)/2) else 0)*c) -
       (∑ x∈range (n+1),(3*if x % 2=1 then (choose n x:Q) *
        c^(n-x)*d^x*(-3:Q)^(x/2) else 0)*d) =
       ∑ x∈range (n+1),if (x+1) % 2=0 then
        (choose (n+1) (x+1):Q)*c^(n-x)*d^(x+1) *
        (-3:Q)^((x+1)/2) else 0 by linarith [hs]
      rw[←sB]
      refine sC rfl fun k _=> by
       by_cases hk:k % 2=1
       · rw[if_pos hk,if_pos (by omega),if_pos (by omega),cS,
          cA,show (k+1)/2=k/2+1 by omega,pS (-3:Q),
          pS d k]
         by_cases hkn:k< n
         · rw[show n-k=(n-(k+1))+1 by omega,pS c];ring
         · rw[c0 (by omega:n< k+1)];simp;ring
       · rw[if_neg hk,if_neg (by omega),if_neg (by omega)];ring
    · rw[sM,sM,sP _ (n+1),if_neg (by omega:¬(0 % 2=1)),a0];simp only[Nat.add_sub_add_right]
      have h1:=sP (fun j=>(if j % 2=1 then
       (choose n j:Q)*c^(n-j)*d^j*(-3:Q)^(j/2) else 0)*c) (n+1)
      rw[sR,cD,if_neg (by omega:¬(0 % 2=1))] at h1;simp only[cZ,zM,ite_self,a0] at h1;rw[h1,←sA]
      refine sC rfl fun k _=> by
       by_cases hk:k % 2=0
       · rw[if_pos hk,if_pos (by omega),if_pos (by omega),cS,
          cA,show (k+1)/2=k/2 by omega,pS d k]
         by_cases hkn:k< n
         · rw[show n-k=(n-(k+1))+1 by omega,pS c];ring
         · rw[c0 (by omega:n< k+1)];simp;ring
       · rw[if_neg hk,if_neg (by omega),if_neg (by omega)];ring
  have hpN:2*((p-1)/2)+1=p:=by rcases f with ⟨k,hk⟩;omega
  rw[uB p];ext<;> dsimp[i,g]<;>(rw[←sF];symm)
  · refine sJ (fun k _=> 2*k) (fun k hk=> by simp at hk ⊢;omega) (fun _ _ _ _ h=> by omega)
     (fun j hj=>⟨j/2,by simp at hj ⊢;omega,by simp at hj;omega⟩)
     (fun k _=> by rw[show 2*k/2=k by omega])
  · refine sJ (fun k _=> 2*k+1) (fun k hk=> by simp at hk ⊢;omega) (fun _ _ _ _ h=> by omega)
     (fun j hj=>⟨j/2,by simp at hj ⊢;omega,by simp at hj;omega⟩)
     (fun k _=> by rw[show (2*k+1)/2=k by omega])
 have e:i (1/2) (1/2)=1/2 ∧g (1/2) (1/2)=(1/2:Q)*(jacobiSym (p:ℤ) 3:Q):=by
  have h6:∀ m:ℕ,qp (1/2,1/2) (6*m)=(1,0):=fun m=> by
   induction m with
   | zero=> rfl
   | succ m ih =>
    rw[show 6*(m+1)=6*m+6 by omega];simp only[y,ih,qm];norm_num
  have hT:qp (1/2,1/2) p=(1/2,(1/2:Q)*(jacobiSym (p:ℤ) 3:Q)):=by
   rcases bS hp hp3 with ⟨h1,hj⟩ | ⟨h2,hj⟩
   · have hp6:p=6*(p/6)+1:=(by rcases f with ⟨m,hm⟩;omega);rw[hj,hp6,y,h6];simp[qm]
   · have hp6:p=6*(p/6)+5:=(by rcases f with ⟨m,hm⟩;omega);rw[hj,hp6];simp only[y,h6,qm];norm_num
  have h:=(hE (1/2) (1/2)).symm.trans hT;exact ⟨cG Prod.fst h,cG Prod.snd h⟩
 have r:∀ c d:Q,i c (-d)=i c d∧g c (-d) = -g c d:=fun c d=> by
  refine ⟨sC rfl fun k _=> by rw[pM (-d),neg_sq,←pM],?_⟩
  dsimp only[g];rw[←sN]
  refine sC rfl fun k _=> by
   rw[pS (-d),pM (-d),neg_sq,←pM];ring
 have h5:∀ s c d:Q,i (s*c) (s*d)=s^p*i c d∧g (s*c) (s*d)=s^p*g c d :=fun s c d=> by
  have ha:∀ j:ℕ,j≤ p→(s*c)^(p-j)*(s*d)^j =s^p*(c^(p-j)*d^j):=fun j hj=> by
   rw[mP,mP,show s^(p-j)*c^(p-j)*(s^j*d^j) =(s^(p-j)*s^j)*(c^(p-j)*d^j) by ring,←pA,sK hj]
  refine ⟨?_,?_⟩<;> dsimp only[i,g]<;> rw[mS]<;>
   refine sC rfl fun k hk => ?_
  · have hk':2*k≤ p:=by have:=z3 hk;omega
    have:=ha (2*k) hk';linear_combination (choose p (2*k):Q)*(-3:Q)^k*this
  · have hk':2*k+1≤ p:=(by rcases f with ⟨m,hm⟩;have:=z3 hk;omega);have:=ha (2*k+1) hk'
    linear_combination (choose p (2*k+1):Q)*(-3:Q)^k*this
 have hL:i (3/2) (1/2) =(-3:Q)^((p-1)/2)*(3/2:Q)*(jacobiSym (p:ℤ) 3:Q) ∧
  g (3/2) (1/2)=(-3:Q)^((p-1)/2)*(1/2:Q):=by
  have uC:((3/2:Q),(1/2:Q))=qm (0,1) (1/2,-1/2):=by simp[qm];norm_num
  have uD:qp (0,1) p=(0,(-3:Q)^((p-1)/2)):=by
   rw[hE];ext<;> dsimp[i,g]
   · refine sZ fun k hk=> by
      have : p-2*k≠0 :=(by rcases f with ⟨m,hm⟩;simp at hk;omega);simp[zero_pow this]
   · rw[sum_eq_single ((p-1)/2)]
     · have : 2*((p-1)/2)+1=p:=(by rcases f with ⟨m,hm⟩;omega);simp[this]
     · intro k hk u4;have : p-(2*k+1)≠0 :=by rcases f with ⟨m,hm⟩;simp at hk;omega
       simp[zero_pow this]
     · intro h;exact False.elim (h (z4 (by omega)))
  have hZ:qp (1/2,-1/2) p =(1/2,-(1/2:Q)*(jacobiSym (p:ℤ) 3:Q)):=by
   rw[hE,show (-1/2:Q) = -(1/2:Q) by norm_num,(r (1/2) (1/2)).1,(r (1/2) (1/2)).2,e.1,e.2]
   ext<;> dsimp;ring
  have h:=(hE (3/2) (1/2)).symm.trans (by rw[uC,uA,uD,hZ])
  exact ⟨by have:=cG Prod.fst h;dsimp[qm] at this;linarith,
   by have:=cG Prod.snd h;dsimp[qm] at this;linarith⟩
 have q:bf p (1/2:Q)=(2:Zp p)⁻¹:=by
  have h0:=b0 hp (G hp 2) hA;rw[bm] at h0;simpa[one_div] using h0
 have hB:i 0 1=0∧g 0 1=(-3:Q)^((p-1)/2):=by
  refine ⟨sZ fun k hk=> by
   have : p-2*k≠0 :=by rcases f with ⟨m,hm⟩;simp at hk;omega
   simp[zero_pow this],?_⟩
  dsimp only[g];rw[sum_eq_single ((p-1)/2)]
  · have : 2*((p-1)/2)+1=p:=(by rcases f with ⟨m,hm⟩;omega);simp[this]
  · intro k hk u4;have : p-(2*k+1)≠0 :=by rcases f with ⟨m,hm⟩;simp at hk;omega
    simp[zero_pow this]
  · intro h;exact False.elim (h (z4 (by omega)))
 have u0:∀ a b:Q,bq p a→bq p b →cw p ⟨bf p (1-a),bf p (-b)⟩ =
  -⟨bf p ((i a b+i (1-a) (-b)-1)/(p:Q)),bf p ((g a b+g (1-a) (-b))/(p:Q))⟩:=fun a b ha hb=> by
  have hM:∀ c d:Q,(∑ k∈range (p+1),if k % 2=0 then (choose p k:Q)*c^(p-k)*d^k*(-3:Q)^(k/2)
   else 0)=i c d:=fun c d=> by
   have : 2*((p-1)/2)+1=p:=(by rcases f with ⟨m,hm⟩;omega);dsimp only[i];rw[←sF];symm
   refine sJ (fun k _=> 2*k) (fun k hk=> by simp at hk ⊢;omega) (fun _ _ _ _ h=> by omega)
    (fun j hj=>⟨j/2,by simp at hj ⊢;omega,by simp at hj;omega⟩)
    (fun k _=> by rw[show 2*k/2=k by omega])
  have hN:∀ c d:Q,(∑ k∈range (p+1),if k % 2=1 then (choose p k:Q)*c^(p-k)*d^k*(-3:Q)^(k/2)
   else 0)=g c d:=fun c d=> by
   have : 2*((p-1)/2)+1=p:=(by rcases f with ⟨m,hm⟩;omega);dsimp only[g];rw[←sF];symm
   refine sJ (fun k _=> 2*k+1) (fun k hk=> by simp at hk ⊢;omega) (fun _ _ _ _ h=> by omega)
    (fun j hj=>⟨j/2,by simp at hj ⊢;omega,by simp at hj;omega⟩)
    (fun k _=> by rw[show (2*k+1)/2=k by omega])
  have hg:=(eI hp hp3 a b ha hb).2.2;rw[hM,hM,hN,hN] at hg;rw[hg]
  rw[show (1-i a b-i (1-a) (-b))/(p:Q) = -((i a b+i (1-a) (-b)-1)/(p:Q)) by ring,
   show -(g a b+g (1-a) (-b))/(p:Q) = -((g a b+g (1-a) (-b))/(p:Q)) by ring,
   b6,b6];rfl
 have h7:cw p (bs p)=0:=by
  have hg:=u0 (1/2) (1/2) (by simpa[one_div] using hA) (by simpa[one_div] using hA)
  rw[show (1:Q)-1/2=1/2 by norm_num,(r _ _).1,(r _ _).2,e.1,e.2,b6,q] at hg
  have uT:((1/2:Q)+1/2-1)/(p:Q)=0:=by ring
  have uU:((1/2:Q)*(jacobiSym (p:ℤ) 3:Q) + -((1/2:Q)*(jacobiSym (p:ℤ) 3:Q)))/(p:Q)=0:=by ring
  rw[uT,uU,ew] at hg
  exact hg.trans (K3.ext (by change -(0:Zp p)=0;ring) (by change -(0:Zp p)=0;ring))
 have hP:cw p (bO p)=0:=by rw[←hwcj2,fg,h7];exact K3.ext rfl (by simp[cx,zi])
 have w:bq p (1/2:Q):=by simpa[one_div] using hA
 have t:RC p 1 (((-3:Q)^((p-1)/2)*(jacobiSym (p:ℤ) 3:Q)-1)/(p:Q)) ((1/2:Q)*fQ p 3):=by
  refine c2 hp ?_
  rw[mul_div_cancel₀ _ uL];have hm:=bE hp (b9 hp hp3) (bj hp (jacobiSym (p:ℤ) 3))
  convert bJ hp hm (bo p 2 1) using 1
  rw[show (jacobiSym (p:ℤ) 3:Q)*(1+(p:Q)/2*fQ p 3) *(jacobiSym (p:ℤ) 3:Q)-1 =
   (jacobiSym (p:ℤ) 3:Q)^2*(1+(p:Q)/2*fQ p 3)-1 by ring,
   cr hp hp3];ring
 have h8:cw p (-bO p)=ba (-(2:Zp p)⁻¹*q3)*(1+(bO p)^p):=by
  have hg:=u0 (3/2) (1/2) (be (n:=2) hp (bB hp 3) (J (by omega) (by omega))) w
  have uE:i (-1/2) (-(1/2)) = -1/2 ∧g (-1/2) (-(1/2)) = -(1/2:Q)*(jacobiSym (p:ℤ) 3:Q):=by
   have hs:=h5 (-1) (1/2) (1/2);rw[f.neg_one_pow,e.1,e.2] at hs
   rw[show (-1:Q)*(1/2) = -(1/2) by ring] at hs;rw[show (-1/2:Q) = -(1/2:Q) by ring]
   exact ⟨by linarith [hs.1],by linarith [hs.2]⟩
  rw[show (1:Q)-3/2 = -1/2 by norm_num,hL.1,hL.2,uE.1,uE.2] at hg
  have hlhs:(⟨bf p (-1/2:Q),bf p (-(1/2:Q))⟩:K3 p) = -bO p:=by
   rw[show (-1/2:Q) = -(1/2:Q) by norm_num,b6,q];rfl
  set d:Q:=((-3:Q)^((p-1)/2)*(jacobiSym (p:ℤ) 3:Q)-1)/(p:Q);have hdi:bq p d:=bX hp t (V hp w o)
  have hdz:bf p d=(2:Zp p)⁻¹*q3:=by rw[(bG hp hdi (V hp w o)).mp t,bz hp w o,q]
  have hU:((-3:Q)^((p-1)/2)*(3/2)*(jacobiSym (p:ℤ) 3:Q) +
   -1/2-1)/(p:Q)=(3/2:Q)*d:=by simp only[d];ring
  have hV:((-3:Q)^((p-1)/2)*(1/2) + -(1/2:Q)*(jacobiSym (p:ℤ) 3:Q))/(p:Q) =
   (1/2:Q)*(jacobiSym (p:ℤ) 3:Q)*d:=by
   have hjs:(-3:Q)^((p-1)/2) =(-3:Q)^((p-1)/2)*(jacobiSym (p:ℤ) 3:Q)^2:=by rw[cr hp hp3,m1]
   (conv_lhs => rw[hjs]);simp only[d];ring
  have uF:bq p (3/2:Q):=by simpa using be hp (G hp 3) (eR hp3)
  have uG:bf p (3/2:Q)=3*(2:Zp p)⁻¹:=by
   rw[show (3/2:Q)=((3:ℕ):Q)/((2:ℕ):Q) by norm_num,bP hp (G hp 3) (J (by omega) (by omega)),
    bm];norm_num
  rw[hlhs,hU,hV,bz hp uF hdi,uG,bz hp (V hp w (bj hp (jacobiSym (p:ℤ) 3))) hdi,
   bz hp w (bj hp (jacobiSym (p:ℤ) 3)),
   q,bT,hdz] at hg
  rw[hg,cy hp hp3 (bO p)]
  apply K3.ext<;>(
   dsimp[ba,bO,j3,nr,ni,mr,mi,
   ar,ai,er,oi];field_simp;ring)
 have hC:cw p (-bs p)=ba (-(2:Zp p)⁻¹*q3)*(1+(bs p)^p):=by
  have hc:=cG cx h8
  rw[←fg,eZ,hwcj1,ez,e6,eB,show cx (1:K3 p)=1 from K3.ext rfl (by simp[cx,oi]),e2,hwcj1] at hc
  exact hc
 have z:cw p (bx p)=⟨-q2,j3*(q2-(2:Zp p)⁻¹*q3)⟩:=by
  have hg:=u0 1 (-1) (bC hp) (bl (bC hp))
  have uH:i 1 (-1)=(2:Q)^(p-1) ∧g 1 (-1) = -(2:Q)^(p-1)*(jacobiSym (p:ℤ) 3:Q):=by
   have hs:=h5 2 (1/2) (-(1/2))
   rw[(r _ _).1,(r _ _).2,e.1,e.2,
    show (2:Q)*(1/2)=1 by norm_num,show (2:Q) * -(1/2) = -1 by norm_num,
    show (2:Q)^p=2*(2:Q)^(p-1) by
     (conv_lhs => rw[show p=(p-1)+1 by omega,pS]);ring] at hs
   exact ⟨by linarith [hs.1],by linarith [hs.2]⟩
  rw[show (1:Q)-1=0 by norm_num,show -(-1:Q)=1 by norm_num,uH.1,uH.2,hB.1,hB.2] at hg
  have hlhs:(⟨bf p (0:Q),-bf p (-1:Q)⟩:K3 p)=bx p :=K3.ext (by simp[bf,bx]) (by simp[bf,bx])
  have uV:((2:Q)^(p-1)+0-1)/(p:Q)=fQ p 2:=by unfold fQ fermatQuot;ring
  set d:Q:=((-3:Q)^((p-1)/2)*(jacobiSym (p:ℤ) 3:Q)-1)/(p:Q);have hdi:bq p d:=bX hp t (V hp w o)
  have hdz:bf p d=(2:Zp p)⁻¹*q3:=by rw[(bG hp hdi (V hp w o)).mp t,bz hp w o,q]
  have uY:(-(2:Q)^(p-1)*(jacobiSym (p:ℤ) 3:Q) +(-3:Q)^((p-1)/2))/(p:Q) =
   (jacobiSym (p:ℤ) 3:Q)*(d-fQ p 2):=by
   have hjs:(-3:Q)^((p-1)/2) =(-3:Q)^((p-1)/2)*(jacobiSym (p:ℤ) 3:Q)^2:=by rw[cr hp hp3,m1]
   (conv_lhs => rw[hjs]);simp only[d,fQ,fermatQuot];field_simp;ring
  rw[show (⟨bf p 0,bf p 1⟩:K3 p)=bx p by
   simp[bx,ew,dV],
   uV,uY,bz hp (bj hp (jacobiSym (p:ℤ) 3)) (bn hp hdi l),
   ck hp hdi l,hdz,bT] at hg
  rw[hg];exact K3.ext (by dsimp only[nr,q2]) (by dsimp only[ni,q2,j3];ring)
 have h9:cw p (-bx p)=⟨-q2,-j3*(q2-(2:Zp p)⁻¹*q3)⟩:=by
  have : -bx p=cx (bx p) :=K3.ext (by simp[cx,bx,nr]) (by simp[cx,bx,ni])
  rw[this,fg,z];exact K3.ext rfl (by simp[cx])
 have hF:cw p (bp (bx p))+cw p (-bp (bx p))=ba (-2*q2+q3):=by
  have hu:bZ (bx p):=by unfold bZ bW bx;simpa using hH
  have uJ:bZ (-bx p):=(by unfold bZ bW bx;simpa[nr,ni] using hH);have h1:=ec hp (dT hp hu)
  have h2:=ec hp (dT hp uJ)
  have hG:bp (-bx p) = -bp (bx p):=by
   apply K3.ext<;> simp[bp,bW,bx,nr,ni]
  have hR:bp (bx p)=⟨0,-(3:Zp p)⁻¹⟩:=by
   apply K3.ext<;>(simp[bp,bW,bx])
  rw[eK hp hu,z] at h1;rw[eK hp uJ,h9,hG] at h2
  rw[h1,h2,hR,cy hp hp3,show (-⟨(0:Zp p),-(3:Zp p)⁻¹⟩:K3 p)=⟨0,(3:Zp p)⁻¹⟩ from
   K3.ext (by simp[nr]) (by simp[ni]),cy hp hp3]
  apply K3.ext
  · simp only[ar,mr,nr,ni,ex];dsimp only[j3] at hD ⊢
    field_simp;rw[show (jacobiSym (p:ℤ) 3:Zp p)^2=1 from hD];ring
  · simp[ba,ai,mi,ni]
 exact ⟨uM,h2,h3,u6,uR,u8,hP,h7,h8,hC,z,h9,hF⟩
private lemma cf {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
 let q2:=bf p (fQ p 2);let q3:=bf p (fQ p 3);let hm:=bf p (H2 (p/3));let l23:=(bF p 3).re;
 let j3:=(jacobiSym (p:ℤ) 3:Zp p);bF p (-1)=0 ∧ bF p 2=ba (-(q2^2)) ∧ bF p 3=ba l23 ∧
 bF p (-2)=ba (3*(2:Zp p)⁻¹*l23+q2^2-3*q2*q3 + 9*(4:Zp p)⁻¹*q3^2) ∧
 bF p (-3)=ba (-4*l23-9*(2:Zp p)⁻¹*q3^2) ∧
 bF p 4=ba (-3*l23-8*q2^2+6*q2*q3-9*(2:Zp p)⁻¹*q3^2) ∧
 bF p (-bO p)=⟨(6:Zp p)⁻¹*hm,-(6:Zp p)⁻¹*j3*hm⟩ ∧
 bF p (-bs p)=⟨(6:Zp p)⁻¹*hm,(6:Zp p)⁻¹*j3*hm⟩ ∧
 bF p (bO p)+bF p (bs p)=ba ((2:Zp p)⁻¹*hm) ∧
 bF p (1+bO p)=⟨(6:Zp p)⁻¹*hm-3*(16:Zp p)⁻¹*q3^2, j3*(-(18:Zp p)⁻¹*hm-(16:Zp p)⁻¹*q3^2)⟩ ∧
 bF p (1+bs p)=⟨(6:Zp p)⁻¹*hm-3*(16:Zp p)⁻¹*q3^2, -j3*(-(18:Zp p)⁻¹*hm-(16:Zp p)⁻¹*q3^2)⟩ ∧
 bF p (2*bO p)+bF p (2*bs p)=ba (5*(6:Zp p)⁻¹*hm-q2^2) := by
 let _:Fact p.Prime:=⟨hp⟩;intro q2 q3 hm l23 j3
 have l:(2:Zp p)≠0:=bh (J (k :=2) (by omega) (by omega));have w:(3:Zp p)≠0:=bh (ey hp3)
 have v6:∀ n:ℕ,(n:Zp p)=2^(if n=2 then 1 else if n=4 then 2 else
  if n=8 then 3 else if n=16 then 4 else 0) *
  3^(if n=3 then 1 else if n=6 then 1 else if n=9 then 2 else if n=18 then 2 else 0) →
  (n:Zp p)≠0:=fun _ h=> h ▸ mN (pN _ l) (pN _ w)
 have u7:(6:Zp p)≠0:=by rw[show (6:Zp p)=2*3 by norm_num];exact mN l w
 have uH:(4:Zp p)≠0:=by rw[show (4:Zp p)=2*2 by norm_num];exact mN l l
 have h8z:(8:Zp p)≠0:=by rw[show (8:Zp p)=2*4 by norm_num];exact mN l uH
 have h9z:(9:Zp p)≠0:=(by rw[show (9:Zp p)=3*3 by norm_num];exact mN w w);have v7:=cK hp hp3
 rcases v7 with ⟨hl1_m1,hl1_2,hl1_3,hl1_m3,_,_,hl1_w6,_,hl1_mw6,_,_,_,_⟩
 rcases eD hp hp3 with
  ⟨hws,hwp,hws1,hws2,hwc1,hwc2,hwcj1,hwcj2,_,_,hwps,hwpp,hwp3⟩
 have g:∀ z:ℤ,((z:K3 p))^p=(z:K3 p):=fun z=> by
  have : (z:K3 p)=ba (z:Zp p):=rfl;rw[this,dJ hp hp3]
 have u8:∀ z:ℤ,(z:Zp p)≠0→bZ (z:K3 p):=fun z hz => cv hp hz
 have u9:bF p 1=0:=by
  have hz:=(b2 hp (ca hp (by omega))).mpr (cn hp hp3);unfold H2 at hz;unfold bF
  rw[b3 hp _ _ fun k hk=> by
   rcases z1 hk with ⟨h1,_⟩
   simpa[one_div,inv_pow] using bc hp (bb hp (J h1 (by omega))) 2] at hz
  simp only[oW,oM,←cg];convert (show ba (0:Zp p)=0 from rfl)
  rw[←hz];refine sC rfl fun k hk=> by
   rcases z1 hk with ⟨h1,_⟩
   have hP:=bb hp (J h1 (by omega))
   rw[show (1:Q)/(k:Q)^2=((k:Q)⁻¹)^2 by field_simp,bQ hp hP 2,b0 hp (G hp k) hP,bm,iP]
 have hR:bF p (-1)=0:=by
  have u2:bZ (-1:K3 p):=by
   rw[show (-1:K3 p)=ba (-1) from K3.ext rfl (by simp[ba,ni,oi])];exact cv hp (z8 one_ne_zero)
  have hi:=di hp u2;rw[bM hp u2 (by ring:(-1:K3 p) * -1=1),nP (hp.odd_of_ne_two (by omega))] at hi
  have uJ:(2:Zp p)*(bF p (-1)).re=0∧(2:Zp p)*(bF p (-1)).im=0:=by
   have hr:=cG K3.re hi;have uL:=cG K3.im hi;simp only[mr,mi,nr,ni,er,oi] at hr uL
   exact ⟨by linear_combination hr,by linear_combination uL⟩
  exact K3.ext ((z9 uJ.1).resolve_left l) ((z9 uJ.2).resolve_left l)
 have d:∀ c:Zp p,bF p (ba c)=ba (bF p (ba c)).re:=fun c=> by
  unfold bF;refine K3.ext rfl ?_
  have : ∀ s:Finset ℕ,∀ f:ℕ→Zp p,(∑ i∈s,ba (f i)).im=0:=fun s f=> by
   rw[←cg];rfl
  simp_rw[←cc,←bw];exact this _ _
 have h4:bF p 2=ba (-(q2^2)):=by
  have h:=eJ hp hp3 (x :=(-1:K3 p)) (by
   change (-1:Zp p)^2+3*(-(0:Zp p))^2≠0;simp)
  have uM:(1:K3 p) - -1=2:=by
   rw[←cs];exact K3.ext (by dsimp[ba,sr,nr,er];ring) (by dsimp[ba,si,ni,oi];ring)
  rw[hl1_m1,show (-1:K3 p)^p = -1 from nP (hp.odd_of_ne_two (by omega)),hR,uM,←cc] at h
  have h2r:bF p 2=ba (bF p 2).re:=d 2;rw[h2r] at h ⊢;congr 1
  have hr:=cG K3.re h;rw[show (2:K3 p)=ba 2 from cs.symm] at hr
  simp only[ba,sr,nr,mr,er,oi,zr,zi,ni,mi] at hr
  dsimp only[q2] at hr ⊢;apply mul_left_cancel₀ uH;linear_combination hr
 have hC:bF p 3=ba l23:=d 3;have e:(2:K3 p)=ba 2:=cs.symm;have m:(3:K3 p)=ba 3:=cW.symm
 have h6:(4:K3 p)=ba 4:=e0.symm
 have h7:(-2:K3 p)=ba (-2):=by rw[e];exact K3.ext rfl (by simp[ba,ni])
 have h8:(-3:K3 p)=ba (-3):=by rw[m];exact K3.ext rfl (by simp[ba,ni])
 have uN:(2:K3 p)^2=4:=by rw[e,h6,←cc];congr 1;norm_num
 have h9:bF p (-2)=ba (3*(2:Zp p)⁻¹*l23+q2^2 -3*q2*q3+9*(4:Zp p)⁻¹*q3^2):=by
  have h:=eJ hp hp3 (x:=(3:K3 p)) (by rw[m];exact cv hp w)
  have uP:(1:K3 p)-3 = -2:=by
   rw[m,h7];exact K3.ext (by dsimp[ba,sr,er];ring) (by dsimp[ba,si,oi];ring)
  have h2r:bF p (-2)=ba (bF p (-2)).re:=by rw[h7];exact d (-2)
  rw[hl1_3,show (3:K3 p)^p=3 by
   simpa only[iF2] using g 3,
   hC,uP,←cc,h2r] at h;rw[h2r]
  congr 1;have hr:=cG K3.re h;rw[e,m] at hr;simp only[ba,sr,nr,mr] at hr
  rw[show (4:Zp p)=2*2 by norm_num];field_simp;linear_combination -hr
 have hD:bF p 4=ba (-3*l23-8*q2^2+6*q2*q3 -9*(2:Zp p)⁻¹*q3^2):=by
  have h2:=fs hp hp3 2;have uR:bF p 4=ba (bF p 4).re:=by rw[h6];exact d 4
  rw[uN,show (2:K3 p)^p=2 by simpa only[iF2] using g 2,h4,h9,uR] at h2;rw[uR]
  congr 1;have hr:=cG K3.re h2;rw[e] at hr;simp only[ba,ar,sr,mr,er] at hr
  rw[show (4:Zp p)=2*2 by norm_num] at hr;field_simp at hr ⊢
  apply mul_left_cancel₀ l;linear_combination hr
 have hS:bF p (-3)=ba (-4*l23-9*(2:Zp p)⁻¹*q3^2):=by
  have h1:=eJ hp hp3 (x:=(-3:K3 p)) (by rw[h8];exact cv hp (z8 w))
  have uS:(1:K3 p) - -3=4:=by
   rw[h8,h6];exact K3.ext (by dsimp[ba,sr,er];ring) (by dsimp[ba,si,oi];ring)
  have u3:bF p (-3)=ba (bF p (-3)).re:=by rw[h8];exact d (-3)
  have uA:(-3:K3 p)^p = -3:=(by simpa only[iC,iF2] using g (-3));set vm3:=(bF p (-3)).re
  rw[hl1_m3,uA,uS,hD,←cc,u3] at h1;rw[u3];congr 1;have hr:=cG K3.re h1;rw[e,h6,h8] at hr
  simp only[ba,sr,nr,mr] at hr;field_simp at hr ⊢;apply mul_left_cancel₀ (mN w l)
  linear_combination -hr
 have o:bF p (-bO p)+bF p (-bs p)=ba ((3:Zp p)⁻¹*hm):=by
  have q:=eD hp hp3
  have v8:∀ k:ℕ,(1:K3 p)^k+(-bO p)^k+(-bs p)^k =if k % 3=0 then ba 3 else 0:=fun k=> by
   have v9:(-bO p)^3=1:=by rw[show (-bO p)^3 = -(bO p^3) by ring,q.2.2.2.2.1,neg_neg]
   have vA:(-bs p)^3=1:=by rw[show (-bs p)^3 = -(bs p^3) by ring,q.2.2.2.2.2.1,neg_neg]
   rw[oW];(conv_lhs => rw[←Nat.div_add_mod k 3])
   rw[pA,pA,pM,pM,v9,vA,oW,oM,oM];have vB:k % 3=0∨k % 3=1∨k % 3=2:=by omega
   rcases vB with hr | hr | hr<;> rw[hr]
   · simp only[if_true,pZ]
     exact K3.ext (by change (1:Zp p)+1+1=3;norm_num) (by change (0:Zp p)+0+0=0;ring)
   · simp only[show ¬(1=0) by omega,if_false,p1]
     calc (1:K3 p) + -bO p + -bs p=1-(bO p+bs p):=by ring
       _=0:=by rw[q.1,s0]
   · simp only[show ¬(2=0) by omega,if_false];rw[neg_sq,neg_sq,q.2.2.1,q.2.2.2.1]
     calc (1:K3 p)+(bO p-1)+(bs p-1)=(bO p+bs p)-1:=by ring
       _=0:=by rw[q.1,s0]
  have uB:bF p 1+bF p (-bO p)+bF p (-bs p) =ba ((3:Zp p)⁻¹*hm):=by
   simp only[bF,←sA]
   have uT:∑ k∈Icc 1 (p-1),(1^k*ba (((k:Zp p)^2)⁻¹) +(-bO p)^k*ba (((k:Zp p)^2)⁻¹) +
    (-bs p)^k*ba (((k:Zp p)^2)⁻¹)) =
    ∑ k∈(Icc 1 (p-1)).filter (fun k=> k % 3=0),ba (3*((k:Zp p)^2)⁻¹):=by
    rw[sF];refine sC rfl fun k _ => ?_
    rw[←aM,←aM,v8 k];by_cases h3k:k % 3=0
    · rw[if_pos h3k,if_pos h3k,bw]
    · rw[if_neg h3k,if_neg h3k,zM]
   rw[uT]
   have uU:∑ k∈(Icc 1 (p-1)).filter (fun k=> k % 3=0),ba (3*((k:Zp p)^2)⁻¹) =
    ∑ j∈Icc 1 (p/3),ba ((3:Zp p)⁻¹*((j:Zp p)^2)⁻¹):=by
    have vH:p % 3≠0:=fun h0=> by
     have:=hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0);omega
    refine (sJ (fun j _=> 3*j) ?_ ?_ ?_ ?_).symm
    · intro j hj;have:=z1 hj;exact mem_filter.mpr ⟨z2 ⟨by omega,by omega⟩,by omega⟩
    · intro a _ b _ h;omega
    · intro k hk;rcases mem_filter.mp hk with ⟨hP,hkm⟩
      have:=z1 hP;exact ⟨k/3,z2 ⟨by omega,by omega⟩,by omega⟩
    · intro j _;congr 1;push_cast;field_simp
   have vC:hm=∑ j∈Icc 1 (p/3),((j:Zp p)^2)⁻¹:=by
    dsimp only[hm];unfold H2
    rw[b3 hp _ _ fun j hj=> by
     rcases z1 hj with ⟨h1,_⟩
     have hji:=bb hp (J h1 (by omega))
     simpa[one_div,inv_pow] using bc hp hji 2]
    refine sC rfl fun j hj => ?_
    rcases z1 hj with ⟨h1,_⟩
    have hji:=bb hp (J h1 (by omega))
    rw[show (1:Q)/(j:Q)^2=((j:Q)⁻¹)^2 by field_simp,bQ hp hji 2,b0 hp (G hp j) hji,bm,iP]
   rw[uU,vC,mS,cg]
  rwa[u9,zA] at uB
 have hB:bF p (-bO p)=⟨(6:Zp p)⁻¹*hm,-(6:Zp p)⁻¹*j3*hm⟩:=by
  set u:=(bF p (-bO p)).re;set v:=(bF p (-bO p)).im
  have uV:bF p (-bs p)=⟨u,-v⟩:=by rw[←hwcj1,←eZ,fk (-bO p)];rfl
  have hu:u=(6:Zp p)⁻¹*hm:=by
   have hr:u+u=(3:Zp p)⁻¹*hm:=by have h0:=cG K3.re o;rw[uV] at h0;exact h0
   rw[show (6:Zp p)=2*3 by norm_num];field_simp at hr ⊢;linear_combination hr
  have hE:bp (-bO p) = -bs p:=by
   have vD:bZ (-bO p):=by
    unfold bZ;intro h0;have:=c9 (-bO p) (-bs p)
    rw[show (-bO p)*(-bs p)=bO p*bs p by ring,hwp,h0,zM] at this;simp[bW,er,oi] at this
   exact bM hp vD (by rw[nM,hwp])
  have uY:=di hp (x:= -bO p) (by
   unfold bZ;intro h0;have:=c9 (-bO p) (-bs p);rw[nM,hwp,h0,zM] at this
   simp[bW,er,oi] at this)
  rw[hE,uV,cy hp hp3 (-bO p)] at uY;have hi:=cG K3.im uY
  change v = -(2:Zp p)⁻¹ * -v+j3 * -(2:Zp p)⁻¹*u at hi
  have hv:v = -(6:Zp p)⁻¹*j3*hm:=by
   rw[hu] at hi;rw[show (6:Zp p)=2*3 by norm_num] at hi ⊢;field_simp at hi ⊢;linear_combination hi
  exact K3.ext hu hv
 have hF:bF p (-bs p)=⟨(6:Zp p)⁻¹*hm,(6:Zp p)⁻¹*j3*hm⟩:=by
  rw[←hwcj1,←eZ,fk,hB];exact K3.ext rfl (by simp[cx])
 have y:bF p (bO p)+bF p (bs p)=ba ((2:Zp p)⁻¹*hm):=by
  have h1:=fs hp hp3 (bO p);have h2:=fs hp hp3 (bs p)
  have uZ:(bO p)^2 = -bs p:=by linear_combination hws1+hws
  have v0:(bs p)^2 = -bO p:=(by linear_combination hws2+hws);rw[uZ] at h1;rw[v0] at h2
  have hc4:=eJ hp hp3 (x:=bO p) (by
   unfold bZ;intro h0;have:=c9 (bO p) (bs p)
   rw[hwp,h0,zM] at this;simp[bW,er,oi] at this)
  rw[hl1_w6,show 1-bO p=bs p by linear_combination -hws,
   show 1-(bO p)^p=(bs p)^p by linear_combination -hwps] at hc4
  have r:bF p (-bs p)+bF p (-bO p) =2*(bF p (bO p)+bF p (bs p)) +
   (-(-2*(bO p)^p*bF p (bO p)-2*(bs p)^p*bF p (bs p))) +
   2*(bF p (-bO p)+bF p (-bs p)) -
   2*((bO p)^p*bF p (-bO p)+(bs p)^p*bF p (-bs p)):=by
   linear_combination h1+h2
  rw[←hc4,zW (by omega),neg_zero,a0,hB,hF,cy hp hp3 (bO p),cy hp hp3 (bs p)] at r
  have hj3_sq:j3*j3=1:=by
   rcases bS hp hp3 with ⟨_,h⟩ | ⟨_,h⟩<;> simp[j3,h]
  apply K3.ext
  · have hr:=cG K3.re r;rw[e] at hr;simp only[bO,bs,ba,ar,sr,mr] at hr
    change (6:Zp p)⁻¹*hm+(6:Zp p)⁻¹*hm =2*((bF p (bO p)).re+(bF p (bs p)).re)-3*0*_ +
     (2*((6:Zp p)⁻¹*hm+(6:Zp p)⁻¹*hm)-3*0*_) -
     (2*((2:Zp p)⁻¹*((6:Zp p)⁻¹*hm) -3*(j3*(2:Zp p)⁻¹)*(-(6:Zp p)⁻¹*j3*hm) +
      ((2:Zp p)⁻¹*((6:Zp p)⁻¹*hm) -3*(j3 * -(2:Zp p)⁻¹)*((6:Zp p)⁻¹*j3*hm)))-3*0*_) at hr
    change (bF p (bO p)).re+(bF p (bs p)).re=(2:Zp p)⁻¹*hm;rw[show (6:Zp p)=2*3 by norm_num] at hr
    field_simp at hr ⊢;apply mul_left_cancel₀ (show (6:Zp p)≠0 from u7)
    linear_combination -hr+6*hm*hj3_sq
  · have hi:=cG K3.im r;rw[e] at hi
    dsimp only[ba,ai,si,ni,mi,ar,sr,nr,mr] at hi
    change (bF p (bO p)).im+(bF p (bs p)).im=0
    generalize (bF p (bO p)).im=wi,(bF p (bs p)).im=wii,
     (bF p (bO p)).re=wr,(bF p (bs p)).re=wri at hi ⊢
    dsimp only[bO,bs] at hi;apply mul_left_cancel₀ l;linear_combination -hi
 have hG:bF p (1+bO p) =⟨(6:Zp p)⁻¹*hm-3*(16:Zp p)⁻¹*q3^2,
  j3*(-(18:Zp p)⁻¹*hm-(16:Zp p)⁻¹*q3^2)⟩:=by
  have hc4:=eJ hp hp3 (x:= -bO p) (by
   unfold bZ;intro h0;have:=c9 (-bO p) (-bs p)
   rw[nM,hwp,h0,zM] at this;simp[bW,er,oi] at this)
  have uC:(-bO p)^p = -(bO p)^p:=by
   rw[show -bO p=(-1)*bO p by ring,mP,(hp.odd_of_ne_two (by omega)).neg_one_pow,nO]
  rw[uC,show 1 - -bO p=1+bO p by ring,show 1 - -(bO p)^p=1+(bO p)^p by ring,hl1_mw6] at hc4
  have v1:=cG ((1+(bs p)^p) * ·) hc4
  have hH:(6:K3 p)*bF p (1+bO p) =2*(1+(bs p)^p)*(bO p)^p*bF p (-bO p) -
   (1+(bs p)^p)*(ba (-(2:Zp p)⁻¹*q3)*(1+(bO p)^p))^2:=by
   rw[show (6:K3 p)=2*3 by norm_num];linear_combination v1-2*bF p (1+bO p)*hwp3
  have hT:(1+(bs p)^p)*(bO p)^p=1+(bO p)^p:=by rw[aM,oM,mK,hwpp,aK]
  have hU:(1+(bs p)^p)*(1+(bO p)^p)^2=3*(1+(bO p)^p):=by rw[sq,←mA,mK (1+(bs p)^p),hwp3]
  rw[show 2*(1+(bs p)^p)*(bO p)^p=2*((1+(bs p)^p)*(bO p)^p) by
   ring,hT,mP,
   show (1+(bs p)^p)*(ba (-(2:Zp p)⁻¹*q3)^2*(1+(bO p)^p)^2) =
    ba (-(2:Zp p)⁻¹*q3)^2*((1+(bs p)^p)*(1+(bO p)^p)^2) by ring,
   hU,hB,cy hp hp3 (bO p),
   show (6:K3 p)=ba 6 by
    rw[show (6:K3 p)=2*3 by norm_num,e,m,←bw];norm_num,
   e,m] at hH
  have hj3_sq:j3*j3=1:=by
   rcases bS hp hp3 with ⟨_,h⟩ | ⟨_,h⟩<;> simp[j3,h]
  have v2:(16:Zp p)=2^4:=(by norm_num);have vE:(18:Zp p)=2*3^2:=by norm_num
  have hV:(6:Zp p)=2*3:=(by norm_num);apply K3.ext
  · set ur:=(bF p (1+bO p)).re;have hr:=cG K3.re hH;change 6*ur-3*0*_=_ at hr
    simp only[bO,ba,ar,sr,mr,er,oi,ai,mi,sq] at hr
    rw[show (jacobiSym (p:ℤ) 3:Zp p)=j3 from rfl] at hr
    have vF:(6:Zp p)*ur=hm-9*(8:Zp p)⁻¹*q3^2:=by
     rw[hV] at hr ⊢;rw[show (8:Zp p)=2^3 by norm_num];field_simp at hr ⊢;apply mul_left_cancel₀ w
     linear_combination hr+12*hm*hj3_sq
    apply mul_left_cancel₀ u7;rw[vF,hV,v2,show (8:Zp p)=2^3 by norm_num];field_simp;ring
  · set ui:=(bF p (1+bO p)).im;have hi:=cG K3.im hH;change 6*ui+0*_=_ at hi
    simp only[bO,ba,ar,mr,er,oi,ai,si,mi,sq] at hi
    rw[show (jacobiSym (p:ℤ) 3:Zp p)=j3 from rfl] at hi;apply mul_left_cancel₀ u7
    have vG:(6:Zp p)*ui =j3*(-(3:Zp p)⁻¹*hm-3*(8:Zp p)⁻¹*q3^2):=by
     rw[hV] at hi ⊢;rw[show (8:Zp p)=2^3 by norm_num];field_simp at hi ⊢;linear_combination hi
    rw[vG,hV,vE,v2,show (8:Zp p)=2^3 by norm_num];field_simp
 have hY:bF p (1+bs p) =⟨(6:Zp p)⁻¹*hm-3*(16:Zp p)⁻¹*q3^2,
  -j3*(-(18:Zp p)⁻¹*hm-(16:Zp p)⁻¹*q3^2)⟩:=by
  have : 1+bs p=cx (1+bO p):=by
   rw[eB,hwcj1];exact K3.ext (by simp[cx,ar,er]) (by simp[cx,ai,oi])
  rw[this,fk,hG];exact K3.ext rfl (by simp[cx])
 have hA:bF p (2*bO p)+bF p (2*bs p)=ba (5*(6:Zp p)⁻¹*hm-q2^2):=by
  have h3:bZ (2:K3 p):=(by rw[e];exact cv hp l);have u4:bZ (-2:K3 p):=by rw[h7];exact cv hp (z8 l)
  have hJ:(1:K3 p) - -1=2:=by
   rw[e];exact K3.ext (by dsimp[ba,sr,nr,er];ring) (by dsimp[ba,si,ni,oi];ring)
  have hL:(-1:K3 p)-1 = -2:=by
   rw[h7];exact K3.ext (by dsimp[ba,sr,nr,er];ring)
    (by dsimp[ba,si,ni,oi];ring)
  have u5:bZ (1-(-1:K3 p)):=by rw[hJ];exact h3
  have t:bZ (1-bO p):=by
   rw[show 1-bO p=bs p by linear_combination -hws];unfold bZ;intro h0;have:=c9 (bO p) (bs p)
   rw[hwp,h0,m0] at this;simp[bW,er,oi] at this
  have h5:bZ (1-bs p):=by
   rw[show 1-bs p=bO p by linear_combination -hws];unfold bZ;intro h0;have:=c9 (bO p) (bs p)
   rw[hwp,h0,zM] at this;simp[bW,er,oi] at this
  have uD:=eC hp (bO p) (-1);have uE:=eC hp (bs p) (-1)
  rw[cX hp hp3 (bO p) (-1) u5,cX hp hp3 (-1) (bO p) t,hl1_w6,zM,zero_sub,m0,a0,mul_neg_one] at uD
  rw[cX hp hp3 (bs p) (-1) u5,cX hp hp3 (-1) (bs p) h5,
   (cK hp hp3).2.2.2.2.2.2.2.1,zM,zero_sub,m0,a0,
   mul_neg_one] at uE
  have uF:(-1:K3 p)*(1-bO p)*bp (-1-1)=bp (2*bO p):=by
   have huw:bZ (bO p):=by rwa[show 1-bs p=bO p by linear_combination -hws] at h5
   exact (bM hp (eA hp h3 huw) (by
    rw[hL,show 1-bO p=bs p by linear_combination -hws,show 2*bO p*(-1*bs p*bp (-2)) =
     (bO p*bs p)*((-2:K3 p)*bp (-2)) by ring,
     hwp,oM,cl hp u4])).symm
  have hZ:(-1:K3 p)*(1-bs p)*bp (-1-1)=bp (2*bs p):=by
   have huwi:bZ (bs p):=by rwa[show 1-bO p=bs p by linear_combination -hws] at t
   exact (bM hp (eA hp h3 huwi) (by
    rw[hL,show 1-bs p=bO p by linear_combination -hws,show 2*bs p*(-1*bO p*bp (-2)) =
     (bO p*bs p)*((-2:K3 p)*bp (-2)) by ring,
     hwp,oM,cl hp u4])).symm
  have uG:bO p*(1 - -1)*bp (bO p-1)=2*bs p:=by
   have hM:bZ (bO p-1):=by
    rw[show bO p-1 = -bs p by linear_combination hws];unfold bZ;intro h0;have:=c9 (-bO p) (-bs p)
    rw[nM,hwp,h0,m0] at this;simp[bW,er,oi] at this
   have h:(bO p-1)*(2*bs p)=bO p*(1 - -1):=by
    have : bO p-1=(bO p)^2:=hws1.symm;rw[this,show (bO p)^2*(2*bs p)=2*bO p*(bO p*bs p) by ring,hwp]
    ring
   have:=cG (bp (bO p-1) * ·) h;rw[←mA,cm hp hM,oM] at this;rw[this];ring
  have u0:bs p*(1 - -1)*bp (bs p-1)=2*bO p:=by
   have u1:bZ (bs p-1):=by
    rw[show bs p-1 = -bO p by linear_combination hws];unfold bZ;intro h0;have:=c9 (-bO p) (-bs p)
    rw[nM,hwp,h0,zM] at this;simp[bW,er,oi] at this
   have h:(bs p-1)*(2*bO p)=bs p*(1 - -1):=by
    rw[←hws2,show (bs p)^2*(2*bO p)=2*bs p*(bO p*bs p) by ring,hwp];ring
   have:=cG (bp (bs p-1) * ·) h;rw[←mA,cm hp u1,oM] at this;rw[this];ring
  have v3:(2:K3 p)*bF p (bp (2*bO p))=(bs p)^p*bF p (2*bO p):=by
   have huw:bZ (bO p):=by rwa[show 1-bs p=bO p by linear_combination -hws] at h5
   have h:=di hp (eA hp h3 huw)
   rw[mP,show (2:K3 p)^p=2 by
    simpa only[iF2] using g 2] at h
   calc (2:K3 p)*bF p (bp (2*bO p))
       = 2*(bO p^p*bs p^p)*bF p (bp (2*bO p)):=by rw[hwpp,m1]
     _=bs p^p*(2*bO p^p*bF p (bp (2*bO p))):=by ring
     _=bs p^p*bF p (2*bO p):=by rw[←h]
  have v4:(2:K3 p)*bF p (bp (2*bs p))=(bO p)^p*bF p (2*bs p):=by
   have huwi:bZ (bs p):=by rwa[show 1-bO p=bs p by linear_combination -hws] at t
   have h:=di hp (eA hp h3 huwi)
   rw[mP,show (2:K3 p)^p=2 by
    simpa only[iF2] using g 2] at h
   calc (2:K3 p)*bF p (bp (2*bs p))
       = 2*(bO p^p*bs p^p)*bF p (bp (2*bs p)):=by rw[hwpp,m1]
     _=bO p^p*(2*bs p^p*bF p (bp (2*bs p))):=by ring
     _=bO p^p*bF p (2*bs p):=by rw[←h]
  have u6:(2:K3 p)^p=2:=by simpa only[iF2] using g 2
  have hN:(-1:K3 p)^p = -1:=nP (hp.odd_of_ne_two (by omega))
  rw[uF,uG,hJ,u6,hN,hR,v3,show 1-bO p=bs p by linear_combination -hws] at uD
  rw[hZ,u0,hJ,u6,hN,hR,v4,show 1-bs p=bO p by linear_combination -hws] at uE
  have v5:bF p (2*bO p)+bF p (2*bs p) =
   (bF p (bO p)+bF p (bs p))+(bF p (-bO p)+bF p (-bs p))+bF p 2:=by
   linear_combination -(uD+uE) -(bF p (2*bO p)+bF p (2*bs p)+bF p 2)*hwps
  rw[v5,y,o,h4,←dq,←dq];congr 1;rw[show (6:Zp p)=2*3 by norm_num,vM];field_simp;ring
 exact ⟨hR,h4,hC,h9,hS,hD,hB,hF,y,hG,hY,hA⟩
private def bk (N : ℕ) (z : Q) : Q :=
  ∑ k∈Icc 1 N,z^k/(k:Q)
private def c4 (p : ℕ) (z : Q) : Q :=
  ∑ k∈Icc 1 (p-1),z^k/(k:Q)
private def bL (N : ℕ) (z : Q) : Q :=
  ∑ k∈Icc 1 N,z^k/(k:Q)^2
private lemma ce {p N : ℕ} (hp : p.Prime) (hN : N < p) {z : Q} (hz : bq p z) :
    bq p (bk N z) :=
  bU hp _ _ fun k hk=> by
    rcases z1 hk with ⟨h1,_⟩
    exact be hp (bc hp hz k) (J h1 (by omega))
private lemma ct {p N : ℕ} (hp : p.Prime) (hN : N < p) {z : Q} (hz : bq p z) :
    bq p (bL N z) :=
  bU hp _ _ fun k hk=> by
    rcases z1 hk with ⟨h1,_⟩
    simpa[div_eq_mul_inv,inv_pow] using V hp (bc hp hz k)
      (bc hp (bb hp (J h1 (by omega))) 2)
private lemma db {p k : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hk1 : 1 ≤ k) (hkp : k < p) :
 RC p 2 ((choose p k:Q)/(p:Q)) ((-1:Q)^(k-1)/(k:Q)*(1-(p:Q)*H (k-1))) := by
 have h0:=(mC (p-1) (k-1)).symm;rw[show p-1+1=p by omega,show k-1+1=k by omega] at h0
 have hq:(choose p k:Q)*(k:Q) =(p:Q)*(choose (p-1) (k-1):Q):=by exact_mod_cast h0
 have b:(choose p k:Q)/(p:Q) =(choose (p-1) (k-1):Q)/(k:Q):=by
  have e:(p:Q)≠0:=z5 hp.ne_zero;have f:(k:Q)≠0:=z5 (by omega);field_simp;linarith [hq]
 rw[b,dI];have hc:=bv (by omega:2≤ 3) (bY hp hp3 (k:=k-1) (by omega))
 have c:RC p 2 (choose (p-1) (k-1):Q) ((-1:Q)^(k-1)*(1-(p:Q)*H (k-1))):=by
  refine bg hp hc (bi ?_)
  have d:(-1:Q)^(k-1)*(1-(p:Q)*H (k-1) +(p:Q)^2/2*(H (k-1)^2-H2 (k-1))) -
   (-1:Q)^(k-1)*(1-(p:Q)*H (k-1)) =
   (p:Q)^2*((-1:Q)^(k-1)*(2:Q)⁻¹ *(H (k-1)^2-H2 (k-1))):=by ring
  rw[d]
  exact Y hp 2 (V hp (V hp (bc hp (bl (bC hp)) (k-1))
   (by simpa using bb (n:=2) hp (J (by omega) (by omega))))
   (bn hp (bc hp (bH hp (by omega)) 2) (ca hp (by omega))))
 have hm:=bE hp c (bb hp (J hk1 hkp));convert hm using 1;ring
private lemma ef {p r : ℕ} (hp : p.Prime) (hr : r < p) :
 ba (bf p (H r))=∑ m∈Icc 1 r,ba ((m:Zp p)⁻¹) := by
 let _:Fact p.Prime:=⟨hp⟩
 rw[cj,b3 hp _ _ fun m hm=> by
  rcases z1 hm with ⟨h1,_⟩
  simpa[one_div] using bb hp (J h1 (by omega)),cg]
 refine sC rfl fun m hm => ?_
 rcases z1 hm with ⟨h1,_⟩
 rw[oD,b0 hp (G hp m) (bb hp (J h1 (by omega))),bm]
private lemma dB {p : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    {z w : Q} (hz : bq p z) (hw : bq p w)
    (hwz : bf p w = (bF p (1 + ba (bf p z))).re) :
 RC p 2 (c4 p (-z)) (-(((1+z)^p-1-z^p)/(p:Q))-(p:Q)*w) := by
 let _:Fact p.Prime:=⟨hp⟩
 have c:((1+z)^p-1-z^p)/(p:Q) =∑ k∈Icc 1 (p-1),((choose p k:Q)/(p:Q))*z^k:=by
  have h:=add_pow z (1:Q) p;rw[sR,rI,Finset.sum_eq_sum_Ico_succ_bot hp.pos,dY hp.pos] at h
  rw[pZ,oW,m1,cR,cO,m1,Nat.sub_self,pZ,m1,cE,cO,m1] at h;have h':(1+z)^p=(z+1)^p:=by rw[aK]
  have f:∑ x∈Icc 1 (p-1),z^x*1^(p-x)*(p.choose x:Q) =∑ k∈Icc 1 (p-1),z^k*(p.choose k:Q) :=
   sC rfl fun k _=> by rw[oW,m1]
  rw[h',h,f,show 1+∑ k∈Icc 1 (p-1),z^k*(p.choose k:Q)+z^p -
   1-z^p=∑ k∈Icc 1 (p-1),z^k*(p.choose k:Q) by ring,
   sum_div]
  exact sC rfl fun k _=> by ring
 have d:RC p 2 (((1+z)^p-1-z^p)/(p:Q)) (-c4 p (-z)+(p:Q) *∑ k∈Icc 1 (p-1),(-z)^k/(k:Q)*H (k-1)):=by
  rw[c,c4,mS,←sN,←sA];refine bD hp _ _ _ fun k hk => ?_
  rcases z1 hk with ⟨h1,hkp⟩
  have hm:=bE hp (db hp hp3 (k :=k) h1 (by omega)) (bc hp hz k)
  have b:(-1:Q)^(k-1)*z^k = -((-z)^k):=by
   rw[show (-z)^k=(-1:Q)^k*z^k by rw[←mP];ring]
   conv_rhs => rw[show (-1:Q)^k=(-1:Q)^(k-1)*(-1) by
    rw[←pS,show k-1+1=k by omega]]
   ring
  have g:(choose p k:Q)/(p:Q)*z^k =z^k*(choose p k:Q)/(p:Q):=by ring
  have i:(-1:Q)^(k-1)/(k:Q)*(1-(p:Q)*H (k-1))*z^k =
   -((-z)^k/(k:Q))+(p:Q)*((-z)^k/(k:Q)*H (k-1)):=by
   calc (-1:Q)^(k-1)/(k:Q)*(1-(p:Q)*H (k-1))*z^k
       = ((-1:Q)^(k-1)*z^k)/(k:Q)*(1-(p:Q)*H (k-1)):=by ring
     _=_:=by rw[b];ring
  simpa only[g,i] using hm
 set T:Q:=∑ k∈Icc 1 (p-1),(-z)^k/(k:Q)*H (k-1)
 have j:bq p T:=bU hp _ _ fun k hk=> by
  rcases z1 hk with ⟨h1,_⟩
  exact V hp (be hp (bc hp (bl hz) k) (J h1 (by omega))) (bH hp (by omega))
 have l:RC p 1 T (-w):=by
  rw[bG hp j (bl hw),b6,hwz]
  have hq:ba (bf p T)=cp p (ba (bf p (-z))) 1:=by
   simp only[T,cp,oW,oM]
   rw[b3 hp _ _ fun k hk=> by
    rcases z1 hk with ⟨h1,_⟩
    exact V hp (be hp (bc hp (bl hz) k) (J h1 (by omega))) (bH hp (by omega)),cg]
   refine sC rfl fun k hk => ?_
   rcases z1 hk with ⟨h1,_⟩
   rw[bz hp (be hp (bc hp (bl hz) k) (J h1 (by omega))) (bH hp (by omega)),
    bP hp (bc hp (bl hz) k) (J h1 (by omega)),
    bQ hp (bl hz) k,bw,bw,cc,
    ef hp (by omega)]
  have h1:=dk hp hp3 (ba (bf p (-z)))
  rw[b6,show (1:K3 p)-ba (-bf p z)=ba (1+bf p z) from K3.ext (by change 1 - -bf p z=1+bf p z;ring)
   (by change (0:Zp p)-0=0;ring)] at h1
  have e:=cG K3.re (hq.trans (by simpa[b6] using h1));dsimp only[ba,nr] at e
  rwa[show ({re:=1+bf p z,im:=0}:K3 p)=1+ba (bf p z) from K3.ext rfl (a0 0).symm] at e
 have h2:=bg hp d (br hp (bo p 2 (-c4 p (-z))) (bt hp l))
 have h3:=br hp h2 (bo p 2 (c4 p (-z) -((1+z)^p-1-z^p)/(p:Q)))
 convert h3 using 1<;> ring
private lemma fc {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
 (∑ k∈Icc 1 ((p-1)/2),(choose p (2*k):Q)*(-3:Q)^k = (2:Q)^(p-1)-1) ∧ (∑ k∈Icc 1 ((p-1)/2),
 (choose p (2*k):Q)*(-(1/3:Q))^k = (2:Q)^(p-1)*(-3:Q)^((p-1)/2) *
 (jacobiSym (p:ℤ) 3:Q)/(3:Q)^(p-1)-1) := by
 set N:=(p-1)/2;have l:Odd p:=hp.odd_of_ne_two (by omega)
 have h2N:2*N=p-1:=(by rcases l with ⟨m,hm⟩;omega);let d:Q→KR:=fun c=>⟨c,0⟩
 have hC:∀ a b,d (a+b)=d a+d b:=fun _ _ => KR.ext rfl (a0 0).symm
 have j:∀ a b,d (a*b)=d a*d b:=fun a b =>
  KR.ext (by dsimp only[d,KR.mr];ring) (by dsimp only[d,KR.mi];ring)
 have e:∀ a n,(d a)^n=d (a^n):=fun a n=> by
  induction n with
  | zero=> rw[pZ,pZ];rfl
  | succ n ih=> rw[pS,pS,ih,←j]
 have z:∀ n:ℕ,(n:KR)=d (n:Q):=fun _=> rfl
 have h6:∀(s:Finset ℕ) (f:ℕ→KR),(∑ i∈s,f i).re=∑ i∈s,(f i).re:=fun s f=> by classical
  induction s using Finset.induction_on with
  | empty=> rfl
  | insert a s has ih=> rw[sI has,sI has,←ih];rfl
 let al:KR:=⟨0,1⟩
 have v:al^2=d (-3):=by
  rw[sq];apply KR.ext<;> (dsimp only[d,al,KR.mr,KR.mi,KR.er,KR.oi,KR.nr,KR.ni];norm_num)
 have h0:∀ k,(al^(2*k)).re=(-3:Q)^k:=fun k=> by
  rw[pM,v,e]
 have h3:∀ k,(al^(2*k+1)).re=0:=fun k=> by
  rw[pS,pM,v,e];dsimp only[d,al,KR.mr,KR.mi];ring
 have h5:∀ c:Q,c≠0 →((d c+al)^p).re =c^p*(1+∑ k∈Icc 1 N,
  (choose p (2*k):Q)*(-(3/c^2))^k):=fun c hc=> by
  rw[aK,add_pow,h6]
  have h7:∀ m∈range (p+1),(al^m*d c^(p-m)*(choose p m:KR)).re =
   if m % 2=0 then (choose p m:Q)*c^(p-m)*(-3:Q)^(m/2) else 0:=by
   intro m _;rw[e,z,mA,←j]
   have w:∀ u:KR,∀ q:Q,(u*d q).re=u.re*q:=fun u q=> by
    dsimp only[d,KR.mr];ring
   rw[w];by_cases he:m % 2=0
   · rw[if_pos he]
     have hD:∀ r,m=2*r→(al^(2*r)).re*(c^(p-2*r) *(choose p (2*r):Q)) =
      (choose p (2*r):Q)*c^(p-2*r)*(-3:Q)^r:=fun r _=> by
      rw[h0];ring
     have h9:m=2*(m/2):=(by omega);simpa only[←h9] using hD (m/2) h9
   · rw[if_neg he,show m=2*(m/2)+1 by omega,h3];ring
  rw[sC rfl h7,←sF]
  have hA:∑ m∈(range (p+1)).filter (fun m=> m % 2=0),(choose p m:Q)*c^(p-m)*(-3:Q)^(m/2) =
   ∑ k∈range (N+1),(choose p (2*k):Q)*c^(p-2*k)*(-3:Q)^k:=by
   symm;refine sJ (fun k _=> 2*k) ?_ ?_ ?_ ?_
   · intro k hk;simp only[mR,mF] at hk ⊢;omega
   · intro _ _ _ _ h;omega
   · intro m hm;simp only[mR,mF] at hm;exact ⟨m/2,z4 (by omega),by omega⟩
   · intro k _;rw[Nat.mul_div_cancel_left k (by omega)]
  rw[hA,rI,Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos N),c6]
  simp only[Nat.mul_zero,cR,cO,oM,Nat.sub_zero,pZ,m1,mL,mS];congr 1;refine sC rfl fun k hk => ?_
  have hE:2*k≤ p:=(by have:=(z1 hk).2;omega);have hF:c^p=c^(p-2*k)*(c^2)^k:=by rw[←pM,←pA,sK hE]
  rw[hF,show (-(3/c^2))^k=(-3:Q)^k/(c^2)^k by
   rw[←div_pow];congr 1;ring]
  have hc2:(c^2)^k≠0:=pN k (pN 2 hc);field_simp
 let w6:KR:=⟨1/2,1/2⟩;let g:KR:=⟨1/2,-(1/2)⟩
 have x:w6^3=d (-1):=by
  rw[pS,pS,p1];exact KR.ext (by
   dsimp only[d,al,KR.mr,KR.mi,KR.er,KR.oi,KR.nr,KR.ni]
   norm_num)
   (by
    dsimp only[d,al,KR.mr,KR.mi,KR.er,KR.oi,KR.nr,KR.ni]
    norm_num)
 have o:g^3=d (-1):=by
  rw[pS,pS,p1];exact KR.ext (by
   dsimp only[d,al,KR.mr,KR.mi,KR.er,KR.oi,KR.nr,KR.ni]
   norm_num)
   (by
    dsimp only[d,al,KR.mr,KR.mi,KR.er,KR.oi,KR.nr,KR.ni]
    norm_num)
 have y:w6^6=1:=by rw[show (6:ℕ)=3*2 by omega,pM,x,e];norm_num;rfl
 have t:g^6=1:=by rw[show (6:ℕ)=3*2 by omega,pM,o,e];norm_num;rfl
 have hG:((d 1+al)^p).re=(2:Q)^(p-1):=by
  have hfac:d 1+al=d 2*w6:=by
   apply KR.ext<;>(
    dsimp only[d,al,w6,KR.ar,KR.ai,
    KR.mr,KR.mi];norm_num)
  rw[hfac,mP,e]
  have h4:(w6^p).re=1/2:=by
   rcases bS hp hp3 with ⟨h1,_⟩ | ⟨h2,_⟩
   · have hp6:p=6*(p/6)+1:=(by rcases l with ⟨m,hm⟩;omega);rw[hp6,pA,pM,y,oW,oM,p1]
   · have hp6:p=6*(p/6)+5:=by rcases l with ⟨m,hm⟩;omega
     rw[hp6,pA,pM,y,oW,oM,show (5:ℕ)=3+2 by omega,pA,x,pS,p1]
     dsimp only[al,d,w6,g,KR.mr,KR.mi,KR.er,KR.oi,KR.nr,KR.ni];norm_num
  have : (d ((2:Q)^p)*w6^p).re=(2:Q)^p*(w6^p).re:=by dsimp only[d,KR.mr];ring
  rw[this,h4];(conv_lhs => rw[show p=(p-1)+1 by omega,pS]);ring
 have hH:((d 3+al)^p).re =3*(2:Q)^(p-1)*(-3:Q)^N*(jacobiSym (p:ℤ) 3:Q):=by
  have hfac:d 3+al=d 2*(al*g):=by
   apply KR.ext<;> (dsimp only[d,al,w6,g,KR.ar,KR.ai,KR.mr,KR.mi,KR.nr,KR.ni];norm_num)
  have hB:al^p=d ((-3:Q)^N)*al:=by
   conv_lhs => rw[show p=2*N+1 by omega]
   rw[pS,pM,v,e]
  rw[hfac,mP,mP,e,hB]
  have hJ:(al*g^p).re=(3/2:Q)*(jacobiSym (p:ℤ) 3:Q):=by
   rcases bS hp hp3 with ⟨h1,hj⟩ | ⟨h2,hj⟩
   · have hp6:p=6*(p/6)+1:=(by rcases l with ⟨m,hm⟩;omega);rw[hj,hp6,pA,pM,t,oW,oM,p1]
     dsimp only[al,d,w6,g,KR.mr,KR.mi,KR.er,KR.oi,KR.nr,KR.ni];norm_num
   · have hp6:p=6*(p/6)+5:=by rcases l with ⟨m,hm⟩;omega
     rw[hj,hp6,pA,pM,t,oW,oM,show (5:ℕ)=3+2 by omega,pA,o,pS,p1]
     dsimp only[al,d,w6,g,KR.mr,KR.mi,KR.er,KR.oi,KR.nr,KR.ni];norm_num
  have h8:(d ((2:Q)^p)*(d ((-3:Q)^N)*al*g^p)).re =(2:Q)^p*(-3:Q)^N*(al*g^p).re:=by
   rw[mA (d ((-3:Q)^N)),←mA,←j];dsimp only[d,KR.mr];ring
  rw[h8,hJ]
  have hL:(2:Q)^p=2*(2:Q)^(p-1):=by (conv_lhs => rw[show p=(p-1)+1 by omega,pS]);ring
  rw[hL];ring
 refine ⟨?_,?_⟩
 · have h:=(h5 1 one_ne_zero).symm.trans hG;norm_num at h;linarith [h]
 · have h:=(h5 3 (by norm_num)).symm.trans hH;rw[show (-(3/(3:Q)^2)) = -(1/3:Q) by norm_num] at h
   have hP:(3:Q)^p≠0:=pN p (by norm_num);have hM:(3:Q)^(p-1)≠0:=pN (p-1) (by norm_num)
   have hN:(3:Q)^p=3*(3:Q)^(p-1):=by (conv_lhs => rw[show p=(p-1)+1 by omega,pS]);ring
   rw[hN] at h;field_simp at h ⊢;linarith [h]
private lemma e4 {p : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    {z : Q} (hz : bq p z) (x : K3 p) (hx2 : x ^ 2 = ba (bf p z)) :
 ba (bf p (∑ k∈Icc 1 ((p-1)/2),z^k/(k:Q)*H (2*k-1))) = -(bF p (1-x)+bF p (1+x)) := by
 let _:Fact p.Prime:=⟨hp⟩;set N:=(p-1)/2;have d:Odd p:=hp.odd_of_ne_two (by omega)
 have j:2*N=p-1:=(by rcases d with ⟨m,hm⟩;omega);have i:(2:Zp p)≠0 :=bh (eR hp3)
 have e:cp p x 1+cp p (-x) 1 =∑ r∈Icc 1 (p-1),(x^r+(-x)^r)*ba ((r:Zp p)⁻¹) *
  ∑ m∈Icc 1 (r-1),ba ((m:Zp p)⁻¹):=by
  simp only[cp,oW,oM,←sA];exact sC rfl fun r _=> by ring
 let Sev:=(Icc 1 (p-1)).filter fun r=> r % 2=0
 have b:∑ r∈Icc 1 (p-1),(x^r+(-x)^r)*ba ((r:Zp p)⁻¹) *(∑ m∈Icc 1 (r-1),ba ((m:Zp p)⁻¹)) =
  ∑ r∈Sev,(x^r+(-x)^r)*ba ((r:Zp p)⁻¹) *(∑ m∈Icc 1 (r-1),ba ((m:Zp p)⁻¹)):=by
  symm;refine sS (filter_subset _ _) fun r hr hne => ?_
  have l:r % 2=1:=by
   simp only[Sev,mF] at hne;have : ¬(r % 2=0):=fun he=> hne ⟨hr,he⟩;omega
  have ho:Odd r:=⟨r/2,by omega⟩;rw[neg_pow,ho.neg_one_pow];simp
 have f:∑ r∈Sev,(x^r+(-x)^r)*ba ((r:Zp p)⁻¹) *(∑ m∈Icc 1 (r-1),ba ((m:Zp p)⁻¹)) =
  ∑ k∈Icc 1 N,ba (bf p (z^k/(k:Q)*H (2*k-1))):=by
  symm;refine sJ (fun k _=> 2*k) ?_ ?_ ?_ ?_
  · intro k hk;rcases z1 hk with ⟨_,_⟩
    exact mem_filter.mpr ⟨z2 ⟨by omega,by omega⟩,by omega⟩
  · intro _ _ _ _ h;omega
  · intro r hr;rcases mem_filter.mp hr with ⟨hri,_⟩
    have:=z1 hri;exact ⟨r/2,z2 ⟨by omega,by omega⟩,by omega⟩
  · intro k hk;rcases z1 hk with ⟨h1,_⟩
    have g:x^(2*k)+(-x)^(2*k)=ba 2*ba (bf p z)^k:=by rw[neg_pow,eP ⟨k,by omega⟩,oM,pM,hx2,←tM];rfl
    have c:ba (2:Zp p)*ba (((2*k:ℕ):Zp p)⁻¹) =ba ((k:Zp p)⁻¹):=by
     rw[←bw,cM,vM,←mA,show (2:Zp p)*((2:ℕ):Zp p)⁻¹=1 by
      push_cast;exact mul_inv_cancel₀ i,oM]
    rw[g,mR2 (ba 2),c,←ef hp (by omega),bz hp (be hp (bc hp hz k) (J h1 (by omega)))
     (bH hp (by omega)),
     bP hp (bc hp hz k) (J h1 (by omega)),
     bQ hp hz k,bw,bw,cc];ring
 rw[b3 hp _ _ fun k hk=> by
  rcases z1 hk with ⟨h1,_⟩
  exact V hp (be hp (bc hp hz k) (J h1 (by omega))) (bH hp (by omega)),cg,←f,←b,←e,
  dk hp hp3 x,dk hp hp3 (-x),sub_neg_eq_add,nA]
private lemma cJ {p : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    {z : Q} (hz : bq p z) (x : K3 p) (hx2 : x ^ 2 = ba (bf p z)) :
 bF p x+bF p (-x)=ba ((2:Zp p)⁻¹*bf p (bL ((p-1)/2) z)) := by
 let _:Fact p.Prime:=⟨hp⟩;set N:=(p-1)/2
 have c:2*N=p-1:=by rcases hp.odd_of_ne_two (by omega) with ⟨m,hm⟩;omega
 have d:(2:Zp p)≠0 :=bh (eR hp3);unfold bF;rw[←sA];let Sev:=(Icc 1 (p-1)).filter fun r=> r % 2=0
 have hf:∑ r∈Icc 1 (p-1),(x^r*ba (((r:Zp p)^2)⁻¹)+(-x)^r*ba (((r:Zp p)^2)⁻¹)) =
  ∑ r∈Sev,(x^r+(-x)^r)*ba (((r:Zp p)^2)⁻¹):=by
  rw[sC rfl fun r _=>(aM _ _ _).symm];symm;refine sS (filter_subset _ _) fun r hr hne => ?_
  have : ¬(r % 2=0):=fun he=> hne (mem_filter.mpr ⟨hr,he⟩);rw[neg_pow,nP ⟨r/2,by omega⟩];simp
 rw[hf,bL,b3 hp _ _ fun k hk=> by
  rcases z1 hk with ⟨h1,_⟩
  simpa[div_eq_mul_inv,inv_pow] using V hp (bc hp hz k) (bc hp (bb hp (J h1 (by omega))) 2),
  mS,cg]
 symm;refine sJ (fun k _=> 2*k) ?_ ?_ ?_ ?_
 · intro k hk;have:=z1 hk;exact mem_filter.mpr ⟨z2 ⟨by omega,by omega⟩,by omega⟩
 · intro _ _ _ _ h;omega
 · intro r hr;rcases mem_filter.mp hr with ⟨hri,_⟩
   have:=z1 hri;exact ⟨r/2,z2 ⟨by omega,by omega⟩,by omega⟩
 · intro k hk;rcases z1 hk with ⟨h1,_⟩
   have b:bq p ((k:Q)⁻¹):=bb hp (J h1 (by omega))
   rw[neg_pow,eP ⟨k,by omega⟩,oM,pM,hx2,←tM,dI,←iP,bz hp (bc hp hz k) (bc hp b 2),
    bQ hp hz k,bQ hp b 2,b0 hp (G hp k) b,
    bm,←cc,bw,bw]
   rw[←cs];simp only[←bw];congr 1
   push_cast;field_simp
private lemma cQ {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) : let j3:=(jacobiSym (p:ℤ) 3:Zp p);
 bZ (bx p)∧bZ (-bx p) ∧ bp (bx p)=ba (-(3:Zp p)⁻¹)*bx p ∧ bp (-bx p) = -bp (bx p) ∧
 (bx p)^p=ba j3*bx p ∧ (-bx p)^p = -(ba j3*bx p) ∧ (bp (bx p))^p=ba (-(3:Zp p)⁻¹*j3)*bx p ∧
 (-bp (bx p))^p = -(ba (-(3:Zp p)⁻¹*j3)*bx p) ∧ j3^2=1 := by
 let _:Fact p.Prime:=⟨hp⟩;intro j3;have b:Odd p:=hp.odd_of_ne_two (by omega)
 have o:2*((p-1)/2)=p-1:=(by rcases b with ⟨m,hm⟩;omega);have k:(3:Zp p)≠0 :=bh (ey hp3)
 have hu:bZ (bx p):=by simp[bZ,bW,bx,k]
 have l:bZ (-bx p):=by change (-0:Zp p)^2+3*(-1)^2≠0;simpa using k
 have f:bp (bx p)=ba (-(3:Zp p)⁻¹)*bx p :=K3.ext (by simp[bp,bW,bx,ba,mr])
  (by simp[bp,bW,bx,ba,mi])
 have g:bp (-bx p) = -bp (bx p) :=bM hp l (by rw[nM,cl hp hu])
 have c:(bx p)^p=ba j3*bx p:=by
  have n:p=2*((p-1)/2)+1:=by omega
  calc (bx p)^p=(bx p)^(2*((p-1)/2)+1):=by rw[←n]
    _=((bx p)^2)^((p-1)/2)*bx p:=by rw[pS,pM]
    _=ba j3*bx p:=by rw[dt,←cc,cH hp hp3]
 have i:(-bx p)^p = -(ba j3*bx p):=by rw[neg_pow,b.neg_one_pow,nO,c]
 have j:j3^2=1:=by
  rcases bS hp hp3 with ⟨_,h⟩ | ⟨_,h⟩<;> simp[j3,h]
 have d:(bp (bx p))^p=ba (-(3:Zp p)⁻¹*j3)*bx p:=by rw[f,mP,dJ hp hp3,c,←mA,←bw]
 have e:(-bp (bx p))^p = -(ba (-(3:Zp p)⁻¹*j3)*bx p):=by rw[neg_pow,b.neg_one_pow,nO,d]
 exact ⟨hu,l,f,g,c,i,d,e,j⟩
private lemma e3 {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
 let N:=(p-1)/2;RC p 2 (((2:Q)^(p-1)*(-3:Q)^N*(jacobiSym (p:ℤ) 3:Q) / (3:Q)^(p-1)-1)/(p:Q))
 (fQ p 2-(1/2:Q)*fQ p 3 - (1/2:Q)*(p:Q)*fQ p 2*fQ p 3 + (3/8:Q)*(p:Q)*fQ p 3^2) := by
 let _:Fact p.Prime:=⟨hp⟩;intro N;set j3:Zp p:=(jacobiSym (p:ℤ) 3:Zp p)
 set d:Q:=(jacobiSym (p:ℤ) 3:Q)
 have h6:2*N=p-1:=by rcases hp.odd_of_ne_two (by omega) with ⟨m,hm'⟩;omega
 have h7:(p:Q)≠0:=z5 hp.ne_zero;have g:¬(p∣2):=eR hp3;have q:¬(p∣3):=ey hp3;have h8:(2:Zp p)≠0:=bh g
 have h9:(3:Zp p)≠0:=bh q;have i:bq p ((2:Q)⁻¹):=by simpa using bb hp g
 have h2:bq p (fQ p 2):=bK hp g;have b:bq p (fQ p 3):=bK hp q
 have j:(jacobiSym (p:ℤ) 3:Zp p)^2=1:=by
  rcases bS hp hp3 with ⟨_,h⟩ | ⟨_,h⟩<;> simp[h]
 have k:d^2=1:=cr hp hp3
 have e:RC p 3 ((-3:Q)^N) (d*(1+(1/2:Q)*(p:Q)*fQ p 3 -(1/8:Q)*(p:Q)^2*fQ p 3^2)):=by
  have hA:((-3:Q)^N)^2=1+(p:Q)*fQ p 3:=by
   rw[←pM,mK N 2,h6,show (-3:Q)=(-1)*3 by norm_num,mP,(eP ⟨N,by omega⟩),oM];simpa using bA 3 hp
  set x:Q:=(-3:Q)^N;set y:Q:=d*(1+(1/2:Q)*(p:Q)*fQ p 3 -(1/8:Q)*(p:Q)^2*fQ p 3^2)
  have s:bq p x:=bc hp (bl (bB hp 3)) N
  have f:bq p ((1/2:Q)*fQ p 3 -(1/8:Q)*(p:Q)*fQ p 3^2) :=
   bn hp (V hp (by simpa[one_div] using i) b) (V hp (V hp
    (by simpa[one_div,(by norm_num:(2:Q)^3=8)] using bc hp i 3)
    (G hp p)) (bc hp b 2))
  have l:y=d*(1+(p:Q)*((1/2:Q)*fQ p 3 -(1/8:Q)*(p:Q)*fQ p 3^2)):=by dsimp only[y];ring
  have t:bq p y:=l ▸ V hp (bj hp (jacobiSym (p:ℤ) 3)) (bu hp (bC hp) (V hp (G hp p) f))
  have h3:RC p 3 (x^2) (y^2):=by
   apply bi
   rw[hA,show 1+(p:Q)*fQ p 3-y^2 =(p:Q)^3*((2:Q)⁻¹^3*fQ p 3^3 -(2:Q)⁻¹^6*(p:Q)*fQ p 3^4) by
    dsimp only[y];rw[mP,k,oM];ring]
   exact Y hp 3 (bn hp (V hp (bc hp i 3) (bc hp b 3)) (V hp (V hp (bc hp i 6) (G hp p))
    (bc hp b 4)))
  have c:¬(RC p 1 (x+y) 0):=fun h0=> by
   have hz:=(b2 hp (bu hp s t)).mpr h0
   have hB:bf p x=j3:=by
    rw[bQ hp (bl (bB hp 3)) N,show bf p (-3:Q) = -3 by simpa using bT p (-3)];exact cH hp hp3
   have hC:bf p y=j3:=by
    rw[l,bz hp (bj hp (jacobiSym (p:ℤ) 3)) (bu hp (bC hp) (V hp (G hp p) f)),
     bT,b8 hp (bC hp) (V hp (G hp p) f),
     dV,bz hp (G hp p) f,bm,
     CharP.cast_eq_zero (Zp p) p]
    ring
   rw[b8 hp s t,hB,hC,←tM] at hz;rcases z9 hz with h20 | hj0
   · exact h8 h20
   · exact one_ne_zero (by
      change j3^2=1 at j;rw[←j,hj0,zW (by omega)]:(1:Zp p)=0)
  have o:bq p (x+y)⁻¹:=by
   right;rw[sZ2,padicValRat.inv];rcases bu hp s t with h0 | hge
   · exfalso;exact c (Or.inl h0)
   · have hlt:¬((1:ℤ)≤ padicValRat p (x+y)):=fun h1 => c (Or.inr (by simpa using h1))
     rw[sZ2] at hge;push_cast;omega
  have hm:=bE hp (bJ hp h3 (bo p 3 0)) o;have hD:x+y≠0:=fun h0=> c (by rw[h0];exact bo p 1 0)
  have hE:(x^2-y^2)*(x+y)⁻¹=x-y:=by rw[show x^2-y^2=(x-y)*(x+y) by ring,mul_inv_cancel_right₀ hD]
  exact bi (by
   rw[←hE,sub_mul];rcases hm with h0 | hge
   · left;linarith
   · right;simpa only[sZ2] using hge)
 have u:=bE hp e (bj hp (jacobiSym (p:ℤ) 3));dsimp only[d] at u ⊢
 rw[show (jacobiSym (p:ℤ) 3:Q)*(1+1/2*(p:Q)*fQ p 3 -1/8*(p:Q)^2*fQ p 3^2)*(jacobiSym (p:ℤ) 3:Q) =
  d^2*(1+(p:Q)/2*fQ p 3 -(p:Q)^2/8*fQ p 3^2) by ring,k,oM] at u
 have hF:=bA 2 hp;have hG:=bA 3 hp;have h4:=bd hp (bc hp (G hp 2) (p-1)) u
 have hH:bq p (((3:Q)^(p-1))⁻¹):=by
  have h5:=bc hp (G hp 3) (p-1)
  have hJ:bf p ((3:Q)^(p-1))≠0:=by
   rw[bQ hp (bB hp 3),show bf p (3:Q)=3 by simpa using bm p 3];exact pN _ h9
  exact dU hp h5 hJ
 have r:(3:Q)^(p-1)≠0:=pN _ (by norm_num)
 have n:RC p 3 ((2:Q)^(p-1)*(1+(p:Q)/2*fQ p 3 -(p:Q)^2/8*fQ p 3^2)-(3:Q)^(p-1))
  ((3:Q)^(p-1)*((p:Q)*(fQ p 2-(1/2:Q)*fQ p 3 -(1/2:Q)*(p:Q)*fQ p 2*fQ p 3 +
   (3/8:Q)*(p:Q)*fQ p 3^2))):=by
  apply bi
  rw[show (2:Q)^(p-1)=1+(p:Q)*fQ p 2 from hF,show (3:Q)^(p-1)=1+(p:Q)*fQ p 3 from hG]
  have hL:bq p ((8:Q)⁻¹):=by simpa[show ((2:Q)⁻¹)^3=(8:Q)⁻¹ by norm_num] using bc hp i 3
  have hM:(1+(p:Q)*fQ p 2) *(1+(p:Q)/2*fQ p 3-(p:Q)^2/8*fQ p 3^2) -(1+(p:Q)*fQ p 3) -
   (1+(p:Q)*fQ p 3)*((p:Q) *(fQ p 2-(1/2:Q)*fQ p 3 -(1/2:Q)*(p:Q)*fQ p 2*fQ p 3 +
    (3/8:Q)*(p:Q)*fQ p 3^2)) =
   (p:Q)^3*((8:Q)⁻¹*fQ p 3^2 *(3*fQ p 2-3*fQ p 3)):=by ring
  rw[hM];exact Y hp 3 (V hp (V hp hL (bc hp b 2)) (bn hp (V hp (G hp 3) h2) (V hp (G hp 3) b)))
 have v:=bg hp (bJ hp (by simpa[mul_assoc] using h4) (bo p 3 ((3:Q)^(p-1)))) n;have w:=bE hp v hH
 have z:RC p 3 ((p:Q)*(((2:Q)^(p-1)*(-3:Q)^N*d /(3:Q)^(p-1)-1)/(p:Q)))
  ((p:Q)*(fQ p 2-(1/2:Q)*fQ p 3 -(1/2:Q)*(p:Q)*fQ p 2*fQ p 3 +(3/8:Q)*(p:Q)*fQ p 3^2)):=by
  convert w using 1
  · dsimp only[d];field_simp [h7,r]
  · field_simp [r]
 exact c2 hp z
private lemma cd {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
 let N:=(p-1)/2;let M:=p/3;let q2:=bf p (fQ p 2);let q3:=bf p (fQ p 3);let hm:=bf p (H2 M);
 let l23:=(bF p 3).re;let j3:=(jacobiSym (p:ℤ) 3:Zp p);
 let Bv:= -3*(4:Zp p)⁻¹*l23+5*(12:Zp p)⁻¹*hm - 2*q2^2+3*(2:Zp p)⁻¹*q2*q3-9*(8:Zp p)⁻¹*q3^2;
 RC p 2 (bk N (-3)) (-2*fQ p 2+(p:Q)*fQ p 2^2 - (5/6:Q)*(p:Q)*H2 M) ∧
 RC p 2 (bk N (-3)-bk N (-(1/3:Q))) (-fQ p 3+(1/2:Q)*(p:Q)*fQ p 3^2 - (5/9:Q)*(p:Q)*H2 M) ∧
 bf p (bL N (-(1/3:Q)))=l23+q3^2+5*(9:Zp p)⁻¹*hm ∧
 bf p (bL N (-3)) = -l23-3*(2:Zp p)⁻¹*q3^2+5*(3:Zp p)⁻¹*hm ∧ bF p (2*bs p)-bF p (2*bO p) =
 ba (j3*((2:Zp p)⁻¹*l23+3*(4:Zp p)⁻¹*q3^2 + q2^2-q2*q3))*bx p ∧
 (bs p)^p*bF p (2*bO p)+(bO p)^p*bF p (2*bs p)=ba Bv := by
 let _:Fact p.Prime:=⟨hp⟩;intro N M q2 q3 hm l23 j3 Bv;have u9:Odd p:=hp.odd_of_ne_two (by omega)
 have h2N:2*N=p-1:=(by rcases u9 with ⟨m,v3⟩;omega);have hp0:(p:Q)≠0:=z5 hp.ne_zero
 have o:¬(p∣2):=eR hp3;have t:¬(p∣3):=ey hp3
 have hL:¬(p∣6):=fun hd=>(hp.dvd_mul.mp (show p∣2*3 from hd)).elim o t
 have uS:¬(p∣9):=fun hd=>(hp.dvd_mul.mp (show p∣3*3 from hd)).elim t t;have uD:(2:Zp p)≠0:=bh o
 have u3:(3:Zp p)≠0:=bh t;have hH:bq p ((2:Q)⁻¹):=by simpa using bb hp o
 have uT:bq p ((3:Q)⁻¹):=by simpa using bb hp t
 have hC:bq p (-(1/3:Q)):=(by simpa[one_div] using bl uT);have d:bq p (fQ p 2):=bK hp o
 have c:bq p (fQ p 3):=bK hp t;have hD:bq p (H2 M):=ca hp (by omega)
 rcases eD hp hp3 with ⟨hws,_,_,_,_,_,_,_,h2w6,h2w6i,hwps,_,_⟩
 rcases cQ hp hp3 with
  ⟨hu_al,hu_mal,hali_eq,hmali_eq,halp,hmalp,halip,hmalip,hj3sq⟩
 rcases cK hp hp3 with
  ⟨_,_,_,_,_,_,_,_,_,_,hl1_al,hl1_mal,_⟩
 rcases cf hp hp3 with
  ⟨_,_,_,_,hl2_m3,hl2_4,_,_,_,_,_,hA⟩
 rcases fc hp hp3 with ⟨hev1,hev3⟩
 have h5:∀(z r:Q) (hz:bq p z) (hr:bq p r) (x:K3 p),x^2=ba (bf p z) →
  bf p r=(bF p (1-x)+bF p (1+x)).re →
  RC p 2 (bk N z) (-2*((∑ k∈Icc 1 N,(choose p (2*k):Q)*z^k)/(p:Q)) -(p:Q)*r):=by
  intro z r hz hr x hx2 hrz;set U:=∑ k∈Icc 1 N,z^k/(k:Q)*H (2*k-1)
  have vH:bq p U:=bU hp _ _ fun k hk=> by
   rcases z1 hk with ⟨h1,_⟩
   exact V hp (be hp (bc hp hz k) (J h1 (by omega))) (bH hp (by omega))
  have vJ:RC p 2 ((∑ k∈Icc 1 N,(choose p (2*k):Q)*z^k)/(p:Q))
   (-(1/2:Q)*bk N z+(1/2:Q)*(p:Q)*U):=by
   rw[sum_div,bk,mS,mS,←sA];refine bD hp _ _ _ fun k hk => ?_
   rcases z1 hk with ⟨h1,_⟩
   rw[show (choose p (2*k):Q)*z^k/(p:Q) =((choose p (2*k):Q)/(p:Q))*z^k by ring]
   have hm:=bE hp (db hp hp3 (k:=2*k) (by omega) (by omega)) (bc hp hz k)
   rw[nP ⟨k-1,by omega⟩] at hm;convert hm using 1;push_cast;ring
  have vL:RC p 1 U (-r):=by
   rw[bG hp vH (bl hr),b6,hrz];have hre:=cG K3.re (e4 hp hp3 hz x hx2);dsimp only[ba] at hre
   rw[hre,nr,←hrz]
  have vN:=bg hp vJ (br hp (bo p 2 (-(1/2:Q)*bk N z)) (by
   have hpm:=bd hp (by simpa[one_div] using hH) (bt hp vL)
   convert hpm using 1;ring))
  have vP:=bd hp (bl (bB hp 2)) vN;have uE:=br hp vP (bo p 2 (-(p:Q)*r))
  exact bV (by convert uE using 1<;> ring)
 set Ar:Q:=(5/6:Q)*H2 M-fQ p 2^2
 have hE:bq p Ar:=bn hp (V hp (be (n:=6) hp (G hp 5) hL) hD) (bc hp d 2)
 have uU:bf p Ar=5*(6:Zp p)⁻¹*hm-q2^2:=by
  have vR:(5/6:Q)=((5:ℕ):Q)/((6:ℕ):Q):=(by norm_num);dsimp only[Ar];rw[vR]
  rw[ck hp (V hp (be (n:=6) hp (G hp 5) hL) hD) (bc hp d 2),bz hp (be (n:=6) hp (G hp 5) hL) hD,
   bP hp (G hp 5) hL,bm,
   bQ hp d 2];push_cast;rfl
 have hS:RC p 2 (bk N (-3)) (-2*fQ p 2+(p:Q)*fQ p 2^2 -(5/6:Q)*(p:Q)*H2 M):=by
  have hc:=h5 (-3) Ar (bl (bB hp 3)) hE (bx p)
   (by rw[dt,show bf p (-3:Q) = -3 by simpa using bT p (-3)])
   (by rw[←h2w6i,←h2w6,aK (bF p (2*bs p)),hA,ex,uU])
  rw[hev1,show ((2:Q)^(p-1)-1)/(p:Q)=fQ p 2 from rfl] at hc;convert hc using 1;simp only[Ar];ring
 set l:=bf p (bL N (-3));set e:=bf p (bL N (-(1/3:Q)))
 have hF:bF p (bx p)+bF p (-bx p)=ba ((2:Zp p)⁻¹*l) :=cJ hp hp3 (bl (bB hp 3)) (bx p)
  (by rw[dt,show bf p (-3:Q) = -3 by simpa using bT p (-3)])
 have hT:(bp (bx p))^2=ba (bf p (-(1/3:Q))):=by
  rw[hali_eq,mP,dt,←cc,←bw,show (-(1/3:Q)) = -(((3:ℕ):Q)⁻¹) by norm_num,b6,
   b0 hp (by simpa using G hp 3) (by simpa using uT),
   bm]
  congr 1;push_cast;field_simp
 have h6:bF p (bp (bx p))+bF p (-bp (bx p)) =ba ((2:Zp p)⁻¹*e) :=cJ hp hp3 hC (bp (bx p)) hT
 have j:bF p (2*bs p)-bF p (2*bO p) =ba (j3*(-(2:Zp p)⁻¹*l+(5*(6:Zp p)⁻¹*hm-q2^2) +
  2*q2^2-q2*q3))*bx p:=by
  have uV:=eJ hp hp3 hu_al;have uY:=eJ hp hp3 hu_mal;rw[hl1_al,halp,←h2w6i] at uV
  rw[hl1_mal,hmalp,show (1:K3 p) - -bx p=1+bx p by ring,←h2w6] at uY
  have hsub:(⟨-q2,j3*(q2-(2:Zp p)⁻¹*q3)⟩:K3 p)^2 -(⟨-q2,-j3*(q2-(2:Zp p)⁻¹*q3)⟩:K3 p)^2 =
   ba (-4*j3*q2*(q2-(2:Zp p)⁻¹*q3))*bx p:=by
   apply K3.ext
   · rw[sq,sq];dsimp[mr,sr,ar,nr,ba,bx];ring
   · rw[sq,sq];dsimp[mi,si,ai,ni,ba,bx];ring
  have hrhs:(-2*(ba j3*bx p)*bF p (bx p) -2*(1-ba j3*bx p)*bF p (2*bs p)) -
   (-2 * -(ba j3*bx p)*bF p (-bx p) -2*(1 - -(ba j3*bx p))*bF p (2*bO p)) =
   -2*ba j3*bx p*(bF p (bx p)+bF p (-bx p)) +
   2*ba j3*bx p*(bF p (2*bO p)+bF p (2*bs p)) -
   2*(bF p (2*bs p)-bF p (2*bO p)):=by ring
  have u4:=hsub.symm.trans ((congrArg₂ Sub.sub uV uY).trans hrhs);rw[hF,hA] at u4
  have vS:(2:K3 p)*(bF p (2*bs p)-bF p (2*bO p)) =(2:K3 p)*(ba (j3*(-(2:Zp p)⁻¹*l +
   (5*(6:Zp p)⁻¹*hm-q2^2)+2*q2^2-q2*q3))*bx p):=by
   have : ∀ a b:Zp p,ba a*bx p*ba b=ba (a*b)*bx p:=fun a b=> by
    rw[mR2,bw]
   rw[show (2:K3 p)=ba 2 from K3.ext rfl rfl] at u4 ⊢
   have h0:ba 2*(bF p (2*bs p)-bF p (2*bO p)) = -ba 2*ba j3*bx p*ba ((2:Zp p)⁻¹*l) +
    ba 2*ba j3*bx p*ba (5*(6:Zp p)⁻¹*hm-q2^2) -
    ba (-4*j3*q2*(q2-(2:Zp p)⁻¹*q3))*bx p:=by
    rw[cs] at u4 ⊢;linear_combination u4
   simp only[cs] at h0 ⊢;rw[h0];apply K3.ext<;>(
    dsimp[ar,ai,sr,si,nr,ni,mr,mi,er,oi,zr,zi,ba,bx];simp
     only[K3.tr,K3.ti];field_simp;ring)
  have:=cG (ba ((2:Zp p)⁻¹) * ·) vS
  have vT:ba ((2:Zp p)⁻¹)*(2:K3 p)=1:=by rw[←cs,←bw,inv_mul_cancel₀ uD];rfl
  simpa[←mul_assoc,vT] using this
 have u:bF p (1-bp (bx p))+bF p (1+bp (bx p)) =ba ((2:Zp p)⁻¹*(e+l)-(5*(6:Zp p)⁻¹*hm-q2^2) -
  2*q2^2+q2*q3):=by
  have uZ:=cC hp hp3 (dT hp hu_al);have v0:=cC hp hp3 (by simpa only[hmali_eq] using dT hp hu_mal)
  rw[eK hp hu_al,halip,←h2w6i] at uZ
  rw[←hmali_eq,eK hp hu_mal,hmali_eq,hmalip,show (1:K3 p) - -bp (bx p)=1 +bp (bx p) by ring,
   show (1:K3 p) - -bx p=1+bx p by ring,←h2w6] at v0
  have v1:bF p (1-bp (bx p))+bF p (1+bp (bx p)) =(bF p (bp (bx p))+bF p (-bp (bx p))) -
   ba (-(3:Zp p)⁻¹*j3)*bx p*(bF p (2*bs p)-bF p (2*bO p)):=by
   linear_combination -(uZ+v0)
  have u5:∀ a b:Zp p,ba a*bx p*(ba b*bx p) =ba a*ba b*ba (-3):=fun a b=> by rw[←dt];ring
  rw[v1,h6,j,u5,←bw,←bw,←eL];congr 1
  have hjs:j3*j3=1:=by simpa[sq] using hj3sq
  calc (2:Zp p)⁻¹*e - -(3:Zp p)⁻¹*j3*(j3*(-(2:Zp p)⁻¹*l +
          (5*(6:Zp p)⁻¹*hm-q2^2)+2*q2^2-q2*q3)) * -3
      = (2:Zp p)⁻¹*e-(3:Zp p)⁻¹*3*(j3*j3) *(-(2:Zp p)⁻¹*l+(5*(6:Zp p)⁻¹*hm-q2^2) +
            2*q2^2-q2*q3):=by ring
    _=_:=by rw[inv_mul_cancel₀ u3,hjs];ring
 set Cr:Q:=(1/2:Q)*(bL N (-(1/3:Q))+bL N (-3))-Ar -2*fQ p 2^2+fQ p 2*fQ p 3
 have g:=ct hp (by omega:N< p) (bl (bB hp 3));have f:=ct hp (by omega:N< p) hC
 have hU:bq p Cr:=bu hp (bn hp (bn hp (V hp (by simpa[one_div] using hH) (bu hp f g)) hE)
  (V hp (bB hp 2) (bc hp d 2))) (V hp d c)
 have v2:bf p Cr=(bF p (1-bp (bx p))+bF p (1+bp (bx p))).re:=by
  rw[u,ex];simp only[Cr]
  rw[b8 hp _ (V hp d c),ck hp _ (V hp (bB hp 2) (bc hp d 2)),ck hp _ hE,
   bz hp (by simpa[one_div] using hH) (bu hp f g),
   oD,b0 hp (by simpa using G hp 2) hH,
   show bf p (2:Q)=2 by simpa using bm p 2,
   b8 hp f g,uU,
   bz hp (bB hp 2) (bc hp d 2),
   show bf p (2:Q)=2 by simpa using bm p 2,
   bQ hp d 2,bz hp d c]
  · exact V hp (by rw[oD];exact hH) (bu hp f g)
  · exact bn hp (V hp (by rw[oD];exact hH) (bu hp f g)) hE
  · exact bn hp (bn hp (V hp (by rw[oD];exact hH) (bu hp f g)) hE) (V hp (bB hp 2) (bc hp d 2))
 have vG:=e3 hp hp3
 have hV:RC p 2 (bk N (-(1/3:Q))) (-2*fQ p 2+fQ p 3 +(p:Q)*(fQ p 2*fQ p 3-(3/4:Q)*fQ p 3^2-Cr)):=by
  have hc:=bg hp (h5 (-(1/3:Q)) Cr hC hU (bp (bx p)) hT v2) (bJ hp (bd hp (bl (bB hp 2))
   (by rwa[hev3])) (bo p 2 ((p:Q)*Cr)))
  convert hc using 1;ring
 have h8:RC p 2 (c4 p (-3)) (bk N (-3)+(3+3*(p:Q)*fQ p 3)*bk N (-(1/3:Q)) +
  3*(p:Q)*bL N (-(1/3:Q))):=by
  have vU:c4 p (-3)=bk N (-3) +∑ k∈Icc 1 N,(-3:Q)^(p-k)/((p-k:ℕ):Q):=by
   unfold c4 bk;have hI:Icc 1 (p-1)=Icc 1 N∪Icc (N+1) (p-1):=by ext r;simp only[mU,mI];omega
   rw[hI,sU (z7 fun r a b=> by
    simp only[mI] at a b;omega)]
   congr 1;symm
   refine sJ (fun k _=> p-k) ?_ ?_ ?_ ?_
   · intro k hk;have:=z1 hk;exact z2 ⟨by omega,by omega⟩
   · intro k1 h1 k2 h2 h;have:=z1 h1;have:=z1 h2;omega
   · intro r hr;have:=z1 hr;exact ⟨p-r,z2 ⟨by omega,by omega⟩,by omega⟩
   · intro _ _;rfl
  rw[vU]
  have vV:(-3:Q)^p = -(3+3*(p:Q)*fQ p 3):=by
   have : (-3:Q)^p = -3*(3:Q)^(p-1):=by
    rw[show (-3:Q)=(-1)*3 by ring,mP,u9.neg_one_pow]
    (conv_lhs => rw[show p=(p-1)+1 by omega,pS]);ring
   rw[this,show (3:Q)^(p-1)=1+(p:Q)*fQ p 3 from bA 3 hp];ring
  have vY:RC p 2 (∑ k∈Icc 1 N,(-3:Q)^(p-k)/((p-k:ℕ):Q)) ((3+3*(p:Q)*fQ p 3)*bk N (-(1/3:Q)) +
   3*(p:Q)*bL N (-(1/3:Q))):=by
   rw[bk,bL,mS,mS,←sA];refine bD hp _ _ _ fun k hk => ?_
   rcases z1 hk with ⟨h1,hkN⟩
   have vZ:(-3:Q)^(p-k)=(-3:Q)^p*(-(1/3:Q))^k:=by
    have w0:(-3:Q)^p=(-3:Q)^(p-k)*(-3:Q)^k:=by rw[←pA,sK (by omega)]
    rw[w0,mA,←mP,show (-3:Q) * -(1/3:Q)=1 by norm_num,oW,m1]
   rw[vZ,vV,dI,←oD ((p-k:ℕ):Q)]
   have hm:=bd hp (V hp (bl (bu hp (G hp 3) (V hp (V hp (G hp 3) (G hp p)) c)))
    (bc hp hC k)) (c3 hp h1 (by omega))
   have v3:RC p 2 (-(3+3*(p:Q)*fQ p 3)*(-(1/3:Q))^k *(1/((p-k:ℕ):Q)))
    (-(3+3*(p:Q)*fQ p 3)*(-(1/3:Q))^k *(-(1/(k:Q))-(p:Q)/(k:Q)^2)):=by
    simpa[Nat.cast_sub (by omega:k≤ p)] using hm
   refine bg hp v3 (bi ?_)
   have hrr : -(3+3*(p:Q)*fQ p 3)*(-(1/3:Q))^k *(-(1/(k:Q))-(p:Q)/(k:Q)^2) -
    ((3+3*(p:Q)*fQ p 3)*((-(1/3:Q))^k/(k:Q)) +3*(p:Q)*((-(1/3:Q))^k/(k:Q)^2)) =
    (p:Q)^2*(3*fQ p 3*(-(1/3:Q))^k *((k:Q)⁻¹)^2):=by ring
   rw[hrr]
   exact Y hp 2 (V hp (V hp (V hp (G hp 3) c) (bc hp hC k)) (bc hp (bb hp (J h1 (by omega))) 2))
  convert br hp (bo p 2 (bk N (-3))) vY using 1;ring
 set v:Q:=∑ k∈Icc 1 (p-1),(3:Q)^k/(k:Q)^2;have i:bq p v:=ct hp (by omega) (G hp 3)
 have hM:bf p v=l23:=by
  have hq:ba (bf p v)=bF p 3:=by
   simp only[v,bF]
   rw[b3 hp _ _ fun k hk=> by
    rcases z1 hk with ⟨h1,_⟩
    simpa[div_eq_mul_inv,inv_pow] using V hp (bc hp (G hp 3) k)
     (bc hp (bb hp (J h1 (by omega))) 2),cg]
   refine sC rfl fun k hk => ?_
   rcases z1 hk with ⟨h1,_⟩
   have uF:=bb hp (J h1 (by omega))
   rw[dI,←iP,bz hp (bc hp (bB hp 3) k) (bc hp uF 2),bQ hp (bB hp 3) k,
    show bf p (3:Q)=3 by simpa using bm p 3,
    bQ hp uF 2,b0 hp (G hp k) uF,bm,
    bw,cc,cW,iP]
  simpa[l23,ba] using cG K3.re hq
 set hG:Q:= -3*v-8*fQ p 2^2 +6*fQ p 2*fQ p 3-(9/2:Q)*fQ p 3^2
 have u6:bq p hG:=bn hp (bu hp (bn hp (V hp (bl (bB hp 3)) i) (V hp (G hp 8) (bc hp d 2)))
  (V hp (V hp (G hp 6) d) c))
  (V hp (be (n:=2) hp (G hp 9) o) (bc hp c 2))
 have u7:RC p 2 (c4 p (-3)) (-(8*fQ p 2-3*fQ p 3+4*(p:Q)*fQ p 2^2) -(p:Q)*hG):=by
  have hg:=dB hp hp3 (z:=3) (w:=hG) (G hp 3) u6 (by
   rw[show (1:K3 p)+ba (bf p (3:Q))=4 by
    rw[show bf p (3:Q)=3 by simpa using bm p 3,←e0]
    exact K3.ext (by dsimp[ba,ar,er];norm_num)
     (by dsimp[ba,ai,oi];norm_num),hl2_4,ex]
   simp only[hG];have v4:bq p (8:Q):=by simpa using G hp 8
   have uG:bq p (6:Q):=by simpa using G hp 6
   have uA:bq p (9/2:Q):=(by simpa using be (n:=2) hp (G hp 9) o);have ha1:=V hp (bl (bB hp 3)) i
   have ha2:=V hp v4 (bc hp d 2);have ha3:=V hp (V hp uG d) c;have ha4:=V hp uA (bc hp c 2)
   rw[ck hp (bu hp (bn hp ha1 ha2) ha3) ha4,b8 hp (bn hp ha1 ha2) ha3,ck hp ha1 ha2,
    bz hp (bl (bB hp 3)) i,
    show bf p (-3:Q) = -3 by simpa using bT p (-3),hM,
    bz hp v4 (bc hp d 2),
    show bf p (8:Q)=8 by simpa using bm p 8,
    bQ hp d 2,
    bz hp (V hp uG d) c,
    bz hp uG d,
    show bf p (6:Q)=6 by simpa using bm p 6,
    bz hp uA (bc hp c 2),
    show (9/2:Q)=((9:ℕ):Q)/((2:ℕ):Q) by norm_num,
    bP hp (G hp 9) o,bm,
    bQ hp c 2]
   push_cast;ring)
  have w1:((1+(3:Q))^p-1-(3:Q)^p)/(p:Q) =8*fQ p 2-3*fQ p 3+4*(p:Q)*fQ p 2^2:=by
   have h4:(1+(3:Q))^p=4*((2:Q)^(p-1))^2:=by
    rw[show (1:Q)+3=2^2 by norm_num,←pM,show 2*p=2+(p-1)*2 by omega,pA,pM];ring
   have h3:(3:Q)^p=3*(3:Q)^(p-1):=by (conv_lhs => rw[show p=(p-1)+1 by omega,pS]);ring
   rw[h4,h3,show (2:Q)^(p-1)=1+(p:Q)*fQ p 2 from bA 2 hp,show (3:Q)^(p-1)=1+(p:Q)*fQ p 3 from
    bA 3 hp]
   field_simp;ring
  rwa[w1] at hg
 have v5:(3:Zp p)*(2:Zp p)⁻¹*e-3*(2:Zp p)⁻¹*l =3*l23+15*(4:Zp p)⁻¹*q3^2-5*(3:Zp p)⁻¹*hm:=by
  have h4nd:¬(p∣4):=J (p:=p) (k:=4) (by omega) (by
   have : p≠4 :=by rintro rfl;have:=hp.eq_one_or_self_of_dvd 2 ⟨2,rfl⟩;omega
   omega)
  have hJ:bq p (3:Q):=by simpa using G hp 3
  have v6:bq p (3/4:Q):=by simpa using be (n:=4) hp (G hp 3) h4nd
  have uH:=bg hp (bd hp (bu hp hJ (V hp (V hp hJ (G hp p)) c)) hV) (bi (by
   have hrr:(3+3*(p:Q)*fQ p 3) *(-2*fQ p 2+fQ p 3+(p:Q) *(fQ p 2*fQ p 3-(3/4:Q)*fQ p 3^2-Cr)) -
    (3*(-2*fQ p 2+fQ p 3)+(p:Q) *(-3*fQ p 2*fQ p 3+(3/4:Q)*fQ p 3^2 -3*Cr)) =
    (p:Q)^2*(3*fQ p 3 *(fQ p 2*fQ p 3-(3/4:Q)*fQ p 3^2-Cr)):=by
    ring
   rw[hrr]
   exact Y hp 2 (V hp (V hp hJ c) (bn hp (bn hp (V hp d c) (V hp v6 (bc hp c 2))) hU))))
  have hrhs:=bg hp h8 (br hp (br hp hS uH) (bo p 2 (3*(p:Q)*bL N (-(1/3:Q)))))
  have uJ:=bJ hp hrhs u7
  have hpm:RC p 2 ((p:Q)*((3/2:Q)*bL N (-(1/3:Q)) -(3/2:Q)*bL N (-3) -
   (3*v+(15/4:Q)*fQ p 3^2-(5/3:Q)*H2 M))) ((p:Q)*0):=by
   have u8:=bV uJ;dsimp only[Cr,Ar,hG] at u8;rw[s0] at u8;norm_num at u8 ⊢
   exact bi (by convert u8 using 1;ring)
  have h1:=c2 hp hpm;have h7:bq p (3/2:Q):=by simpa using be (n:=2) hp (G hp 3) o
  have h9:bq p (15/4:Q):=by simpa using be (n:=4) hp (G hp 15) h4nd
  have hY:bq p (5/3:Q):=by simpa using be (n:=3) hp (G hp 5) t
  have w2:bq p ((3/2:Q)*bL N (-(1/3:Q))-(3/2:Q)*bL N (-3)) :=bn hp (V hp h7 f) (V hp h7 g)
  have w3:bq p (3*v+(15/4:Q)*fQ p 3^2-(5/3:Q)*H2 M) :=bn hp (bu hp (V hp hJ i)
   (V hp h9 (bc hp c 2))) (V hp hY hD)
  have hz:=(bG hp w2 w3).mp (bi h1)
  have v7:bf p (3/2:Q)=3*(2:Zp p)⁻¹:=by
   have h:=bP (n:=2) hp (G hp 3) o;rw[bm] at h;simpa using h
  have uL:bf p (15/4:Q)=15*(4:Zp p)⁻¹:=by
   have h:=bP (n:=4) hp (G hp 15) h4nd;rw[bm] at h;simpa using h
  have v8:bf p (5/3:Q)=5*(3:Zp p)⁻¹:=by
   have h:=bP (n:=3) hp (G hp 5) t;rw[bm] at h;simpa using h
  have w4:bf p (3:Q)=3:=by simpa using bm p 3
  rwa[ck hp (V hp h7 f) (V hp h7 g),bz hp h7 f,bz hp h7 g,v7,ck hp (bu hp (V hp hJ i)
   (V hp h9 (bc hp c 2))) (V hp hY hD),
   b8 hp (V hp hJ i) (V hp h9 (bc hp c 2)),
   bz hp hJ i,w4,hM,
   bz hp h9 (bc hp c 2),uL,bQ hp c 2,
   bz hp hY hD,v8] at hz
 have hN:bF p (bx p)-bF p (-bx p) =ba ((2:Zp p)⁻¹*j3*e)*bx p:=by
  have v9:=di hp hu_al;have vA:=di hp hu_mal;rw[halp] at v9;rw[hmalp,hmali_eq] at vA
  rw[v9,vA,show ba j3*bx p*bF p (bp (bx p)) - -(ba j3*bx p)*bF p (-bp (bx p)) =
   ba j3*bx p*(bF p (bp (bx p))+bF p (-bp (bx p))) by ring,
   h6,mR2,←bw]
  congr 2;ring
 have uB:l-3*e = -4*l23-9*(2:Zp p)⁻¹*q3^2:=by
  have vB:=fs hp hp3 (bx p)
  rw[dt,show ba (-3:Zp p) = -3 by
   rw[←cW];exact K3.ext rfl (by simp[ba,ni]),hl2_m3,halp,
   show 2*(1+ba j3*bx p)*bF p (bx p) +2*(1-ba j3*bx p)*bF p (-bx p) =
    2*(bF p (bx p)+bF p (-bx p)) +2*ba j3*bx p*(bF p (bx p)-bF p (-bx p)) by ring,
   hF,hN,
   show 2*ba j3*bx p*(ba ((2:Zp p)⁻¹*j3*e)*bx p) =ba 2*ba j3*ba ((2:Zp p)⁻¹*j3*e)*(bx p)^2 by
    rw[show (2:K3 p)=ba 2 from K3.ext rfl rfl];ring,
   dt,show (2:K3 p)*ba ((2:Zp p)⁻¹*l)=ba l by
    rw[←cs,←bw];congr 1;field_simp] at vB
  have hre:=cG K3.re vB;simp only[←bw,←dq,ex] at hre;have hjs:j3*j3=1:=by simpa[sq] using hj3sq
  have uC : -4*l23-9*(2:Zp p)⁻¹*q3^2 =l-3*(2*(2:Zp p)⁻¹)*(j3*j3)*e:=by linear_combination hre
  rw[mul_inv_cancel₀ uD,hjs] at uC;linear_combination -uC
 have q:e=l23+q3^2+5*(9:Zp p)⁻¹*hm:=by
  apply mul_left_cancel₀ (mN uD u3)
  have uM:(2:Zp p)*(3*e) = -2*(3*l23+15*(4:Zp p)⁻¹*q3^2-5*(3:Zp p)⁻¹*hm) -
   3*(-4*l23-9*(2:Zp p)⁻¹*q3^2):=by
   have : -2*((3:Zp p)*(2:Zp p)⁻¹*e-3*(2:Zp p)⁻¹*l) -3*(l-3*e)=2*(3*e):=by field_simp;ring
   linear_combination -this-2*v5-3*uB
  rw[mA,uM,show (4:Zp p)=2*2 by norm_num,show (9:Zp p)=3*3 by norm_num];field_simp;ring
 have s:l = -l23-3*(2:Zp p)⁻¹*q3^2+5*(3:Zp p)⁻¹*hm:=by
  have : l=3*e+(-4*l23-9*(2:Zp p)⁻¹*q3^2):=(by linear_combination uB);rw[this,q]
  have h9z:(9:Zp p)≠0:=(by rw[show (9:Zp p)=3*3 by norm_num];exact mN u3 u3);field_simp;ring
 have hP:RC p 2 (bk N (-3)-bk N (-(1/3:Q))) (-fQ p 3+(1/2:Q)*(p:Q)*fQ p 3^2 -
  (5/9:Q)*(p:Q)*H2 M):=by
  have uN:RC p 1 Cr (-(1/4:Q)*fQ p 3^2+(5/18:Q)*H2 M -fQ p 2^2+fQ p 2*fQ p 3):=by
   have h4nd:¬(p∣4):=J (p:=p) (k:=4) (by omega) (by omega)
   have hZ:¬(p∣18):=fun hd=>(hp.dvd_mul.mp (show p∣2*9 from hd)).elim o uS
   have u0:bq p (-(1/4:Q)):=by
    rw[show -(1/4:Q)=((-1:ℤ):Q)/((4:ℕ):Q) by norm_num];exact be hp (bj hp (-1)) h4nd
   have u1:bq p (5/18:Q):=by
    rw[show (5/18:Q)=((5:ℕ):Q)/((18:ℕ):Q) by norm_num];exact be hp (G hp 5) hZ
   have ha1:=V hp u0 (bc hp c 2);have ha2:=V hp u1 hD;have ha3:=bc hp d 2;have ha4:=V hp d c
   have vC:bf p (-(1/4:Q)) = -(4:Zp p)⁻¹:=by
    rw[show -(1/4:Q)=((-1:ℤ):Q)/((4:ℕ):Q) by norm_num,bP hp (bj hp (-1)) h4nd,bT];simp
   have uP:bf p (5/18:Q)=5*(18:Zp p)⁻¹:=by
    rw[show (5/18:Q)=((5:ℕ):Q)/((18:ℕ):Q) by norm_num,bP hp (G hp 5) hZ,bm];norm_num
   rw[bG hp hU (bu hp (bn hp (bu hp ha1 ha2) ha3) ha4),v2,u,ex,q,s,
    b8 hp (bn hp (bu hp ha1 ha2) ha3) ha4,
    ck hp (bu hp ha1 ha2) ha3,b8 hp ha1 ha2,
    bz hp u0 (bc hp c 2),vC,bQ hp c 2,
    bz hp u1 hD,uP,bQ hp d 2,bz hp d c,
    show (4:Zp p)=2*2 by norm_num,show (6:Zp p)=2*3 by norm_num,
    show (9:Zp p)=3*3 by norm_num,show (18:Zp p)=2*(3*3) by norm_num]
   field_simp;ring
  have vD:=bt hp uN
  have hsub:=bJ hp hS (bg hp hV (by
   have h0:=bJ hp (bo p 2 (-2*fQ p 2+fQ p 3 +(p:Q)*(fQ p 2*fQ p 3-(3/4:Q)*fQ p 3^2))) vD
   convert h0 using 1;ring))
  convert hsub using 1;ring
 have y:bF p (2*bs p)-bF p (2*bO p) =ba (j3*((2:Zp p)⁻¹*l23+3*(4:Zp p)⁻¹*q3^2 +
  q2^2-q2*q3))*bx p:=by
  rw[j,s];congr 2
  rw[show (4:Zp p)=2*2 by norm_num,show (6:Zp p)=2*3 by norm_num];field_simp;ring
 have hB:(bs p)^p*bF p (2*bO p)+(bO p)^p*bF p (2*bs p) =ba Bv:=by
  have u2:(bO p)^p=ba ((2:Zp p)⁻¹) +ba ((2:Zp p)⁻¹*j3)*bx p:=by
   rw[cy hp hp3]
   exact K3.ext (by dsimp[bO,ba,bx,ar,mr];ring) (by dsimp[bO,ba,bx,ai,mi];ring)
  have hR:(bs p)^p=ba ((2:Zp p)⁻¹) -ba ((2:Zp p)⁻¹*j3)*bx p:=by
   rw[cy hp hp3]
   exact K3.ext (by dsimp[bs,ba,bx,sr,mr];ring) (by dsimp[bs,ba,bx,si,mi];ring)
  have uR:∀ a b:Zp p,ba a*bx p*(ba b*bx p) =ba (a*b*(-3)):=fun a b=> by
   rw[show ba a*bx p*(ba b*bx p)=ba a*ba b*(bx p)^2 by ring,dt,←bw,←bw]
  have vE:(ba ((2:Zp p)⁻¹)-ba ((2:Zp p)⁻¹*j3)*bx p) *bF p (2*bO p) +
   (ba ((2:Zp p)⁻¹)+ba ((2:Zp p)⁻¹*j3)*bx p) *bF p (2*bs p) =
   ba ((2:Zp p)⁻¹)*(bF p (2*bO p)+bF p (2*bs p)) +
   ba ((2:Zp p)⁻¹*j3)*bx p*(bF p (2*bs p)-bF p (2*bO p)):=by ring
  rw[hR,u2,vE,hA,y,uR,←bw,←dq];congr 1
  have w5:(4:Zp p)⁻¹=(2:Zp p)⁻¹^2:=by rw[iP,show (2:Zp p)^2=4 by norm_num]
  have w6:(6:Zp p)⁻¹=(2:Zp p)⁻¹*(3:Zp p)⁻¹:=by rw[←vM,show (2:Zp p)*3=6 by norm_num]
  have w7:(8:Zp p)⁻¹=(2:Zp p)⁻¹^3:=by rw[iP,show (2:Zp p)^3=8 by norm_num]
  have vF:(12:Zp p)⁻¹=(2:Zp p)⁻¹^2*(3:Zp p)⁻¹:=by rw[iP,←vM,show (2:Zp p)^2*3=12 by norm_num]
  dsimp only[Bv,q2,q3,hm,j3];rw[w5,w6,w7,vF];field_simp
  linear_combination (-9*(2*l23+3*q3^2+4*q2^2-4*q2*q3))*hj3sq
 exact ⟨hS,hP,q,s,y,hB⟩
private lemma ep {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
 ∃ l23q:Q,bq p l23q∧bf p l23q=(bF p 3).re ∧ RC p 2 (c4 p (-2))
 (2*fQ p 2-3*fQ p 3-(p:Q)*l23q) := by
 let b:Q:=∑ k∈Icc 1 (p-1),(3:Q)^k/(k:Q)^2
 have d:∀ k∈Icc 1 (p-1),bq p ((3:Q)^k/(k:Q)^2):=fun k hk=> by
  have e:=z1 hk
  simpa[sq,div_mul_eq_div_div] using be hp (be hp (bc hp (G hp 3) k)
   (J e.1 (by omega))) (J e.1 (by omega))
 have hl:bq p b:=bU hp _ _ d
 have f:bf p b=(bF p 3).re:=by
  have hq:ba (bf p b)=bF p 3:=by
   rw[b3 hp _ _ d,cg];unfold bF;refine sC rfl fun k hk => ?_
   have c:=J (p:=p) (k:=k) (z1 hk).1 (by have:=z1 hk;omega)
   have g:bq p ((3:Q)^k):=by simpa using bc hp (G hp 3) k
   rw[show (3:Q)^k/(k:Q)^2=(3:Q)^k/(k:Q)/(k:Q) by ring,bP hp (be hp g c) c,bP hp g c,
    bQ hp (bB hp 3) k,
    show bf p (3:Q)=3 by simpa using bm p 3,bw,bw,cc,
    cW,mA,←bw,show (k:Zp p)⁻¹*(k:Zp p)⁻¹ =((k:Zp p)^2)⁻¹ by let _:Fact p.Prime:=⟨hp⟩;rw[←iP,sq]]
  simpa[ba] using cG K3.re hq
 refine ⟨b,hl,f,?_⟩
 have l:(1+(2:Zp p))=3:=by norm_num
 have hg:=dB hp hp3 (z:=(2:Q)) (w:=b) (bB hp 2) hl
  (by rw[f,show bf p (2:Q)=2 by simpa using bm p 2,show (1:K3 p)+ba 2=3 by
   rw[←cW]
   exact K3.ext (by dsimp[ba,ar,er];norm_num) (by dsimp[ba,ai,oi];norm_num)])
 convert hg using 1
 unfold fQ fermatQuot
 have h:(2:Q)^p=2*(2:Q)^(p-1):=by rw[←mK ((2:Q)^(p-1)),←pS,show p-1+1=p by omega]
 have i:(3:Q)^p=3*(3:Q)^(p-1):=by rw[←mK ((3:Q)^(p-1)),←pS,show p-1+1=p by omega]
 have j:(1+(2:Q))=3:=(by norm_num);push_cast;rw[j,h,i];ring
private lemma d7 {p : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (x : K3 p) (F : ℕ → K3 p) :
 ∑ r∈Icc 1 (p-1),(x^r+(-x)^r)*ba ((r:Zp p)⁻¹)*F r = ∑ m∈Icc 1 ((p-1)/2),
 (x^2)^m*ba ((m:Zp p)⁻¹)*F (2*m) := by
 let _:Fact p.Prime:=⟨hp⟩;have d:(2:Zp p)≠0 :=bh (eR hp3)
 have f:2*((p-1)/2)=p-1:=by rcases hp.odd_of_ne_two (by omega) with ⟨k,hk⟩;omega
 have c:∑ r∈Icc 1 (p-1),(x^r+(-x)^r)*ba ((r:Zp p)⁻¹)*F r =∑ r∈(Icc 1 (p-1)).filter Even,
  (x^r+(-x)^r)*ba ((r:Zp p)⁻¹)*F r :=
  (sS (filter_subset _ _) fun r hr hnr=> by
   have ho:Odd r:=Nat.not_even_iff_odd.mp fun he=> hnr (mem_filter.mpr ⟨hr,he⟩)
   rw[neg_pow,ho.neg_one_pow];ring).symm
 rw[c]
 refine (sJ (fun m _=> 2*m) (fun m hm=> mem_filter.mpr ⟨z2 ⟨by have:=(z1 hm).1;omega,
  by have:=(z1 hm).2;omega⟩,⟨m,by omega⟩⟩)
  (fun a _ b _ h=> by omega)
  (fun r hr=> by
   rcases mem_filter.mp hr with ⟨hr1,⟨m,rfl⟩⟩
   exact ⟨m,z2 ⟨by have:=(z1 hr1).1;omega,by have:=(z1 hr1).2;omega⟩,by omega⟩)
  (fun m _=> by
   have he:Even (2*m):=⟨m,by omega⟩
   rw[neg_pow,he.neg_one_pow,oM,←tM,pM,cM,cF2,vM,bw,show (2:K3 p)=ba 2 from rfl]
   have e:ba (2:Zp p)*ba ((2:Zp p)⁻¹)=1:=by rw[←bw,mul_inv_cancel₀ d];rfl
   linear_combination ((x^2)^m*ba ((m:Zp p)⁻¹)*F (2*m))*e.symm)).symm
private lemma es {p : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    {a b : Q} (ha : bq p a) (hb : bq p b) (x y : K3 p)
    (hx2 : x ^ 2 = ba (bf p a)) (hy2 : y ^ 2 = ba (bf p b)) :
 ba (bf p (∑ m∈Icc 1 ((p-1)/2),a^m/(m:Q) * ∑ j∈Icc 1 m,b^j/((2*j-1:ℕ):Q))) =
 ba ((2:Zp p)⁻¹)*y * ((cp p x y-cp p x (-y))+(cp p (-x) y-cp p (-x) (-y))) := by
 let _:Fact p.Prime:=⟨hp⟩;set N:=(p-1)/2;have t:2*N=p-1:=d0 hp hp3;have g:(2:Zp p)≠0 :=bh (eR hp3)
 have d:(cp p x y-cp p x (-y))+(cp p (-x) y-cp p (-x) (-y)) =
  ∑ r∈Icc 1 (p-1),(x^r+(-x)^r)*ba ((r:Zp p)⁻¹) *∑ u∈Icc 1 (r-1),(y^u-(-y)^u)*ba ((u:Zp p)⁻¹):=by
  simp only[cp,←sB,←sA]
  refine sC rfl fun r _=> by
   simp only[←mB,←sB,←sub_mul];ring
 rw[d,d7 hp hp3 x,mS]
 have e:∀ m∈Icc 1 N,∀ j∈Icc 1 m,bq p (b^j/((2*j-1:ℕ):Q)):=fun m hm j hj =>
  be hp (bc hp hb j) (J (by have:=(z1 hj).1;omega) (by have:=(z1 hm).2;have:=(z1 hj).2;omega))
 have i:∀ m∈Icc 1 N,bq p (a^m/(m:Q) *∑ j∈Icc 1 m,b^j/((2*j-1:ℕ):Q)):=fun m hm =>
  V hp (be hp (bc hp ha m) (J (z1 hm).1 (by have:=(z1 hm).2;omega))) (bU hp _ _ (e m hm))
 rw[b3 hp _ _ i,cg];refine sC rfl fun m hm => ?_
 have l:=z1 hm;have c:=J (p:=p) (k:=m) l.1 (by omega)
 rw[bz hp (be hp (bc hp ha m) c) (bU hp _ _ (e m hm)),bP hp (bc hp ha m) c,bQ hp ha m,
  b3 hp _ _ (e m hm),bw,bw,cc,←hx2,cg]
 have n:ba ((2:Zp p)⁻¹)*y *∑ u∈Icc 1 (2*m-1),(y^u-(-y)^u)*ba ((u:Zp p)⁻¹) =
  ∑ j∈Icc 1 m,ba (bf p (b^j/((2*j-1:ℕ):Q))):=by
  have o:∑ u∈Icc 1 (2*m-1),(y^u-(-y)^u)*ba ((u:Zp p)⁻¹) =∑ u∈(Icc 1 (2*m-1)).filter Odd,
   (y^u-(-y)^u)*ba ((u:Zp p)⁻¹) :=
   (sS (filter_subset _ _) fun u hu hnu=> by
    have he:Even u:=Nat.not_odd_iff_even.mp fun ho=> hnu (mem_filter.mpr ⟨hu,ho⟩)
    rw[neg_pow,he.neg_one_pow];ring).symm
  rw[o,mS];symm
  refine sJ (fun j _=> 2*j-1) (fun j hj=> mem_filter.mpr ⟨z2 ⟨by have:=(z1 hj).1;omega,
   by have:=(z1 hj).2;omega⟩,
   ⟨j-1,by have:=(z1 hj).1;omega⟩⟩)
   (fun j1 hj1 j2 hj2 h=> by
    have:=(z1 hj1).1;have:=(z1 hj2).1;omega)
   (fun u hu=> by
    rcases mem_filter.mp hu with ⟨hu1,⟨k,rfl⟩⟩
    exact ⟨k+1,z2 ⟨by omega,by have:=(z1 hu1).2;omega⟩,by omega⟩)
   (fun j hj=> by
    have v:=z1 hj;have ho:Odd (2*j-1):=⟨j-1,by omega⟩
    have f:=J (p:=p) (k:=2*j-1) (by omega) (by omega)
    rw[bP hp (bc hp hb j) f,bQ hp hb j,bw,cc,←hy2,neg_pow,ho.neg_one_pow,
     show y^(2*j-1) - -(1:K3 p)*y^(2*j-1)=ba 2*y^(2*j-1) by
      simpa[show (2:K3 p)=ba 2 from rfl] using (tM (y^(2*j-1))).symm]
    have q:y*y^(2*j-1)=(y^2)^j:=by rw[←pM,←pow_succ',show 2*j-1+1=2*j by omega]
    have s:ba ((2:Zp p)⁻¹)*ba (2:Zp p)=1:=by rw[←bw,inv_mul_cancel₀ g];rfl
    calc (y^2)^j*ba (((2*j-1:ℕ):Zp p)⁻¹)
        = (ba ((2:Zp p)⁻¹)*ba 2)*(y*y^(2*j-1)) *ba (((2*j-1:ℕ):Zp p)⁻¹):=by rw[s,oM,q]
      _=_:=by ring)
 rw[←n];ring
private lemma dN {p : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    {a b : Q} (ha : bq p a) (hb : bq p b) (x y : K3 p)
    (hx2 : x ^ 2 = ba (bf p a)) (hy2 : y ^ 2 = ba (bf p b)) :
 ba (bf p (∑ m∈Icc 1 ((p-1)/2),a^m/(m:Q)*bk m b)) =
 (cp p x y+cp p x (-y))+(cp p (-x) y+cp p (-x) (-y)) + 2*(bF p (x*y)+bF p (-(x*y))) := by
 let _:Fact p.Prime:=⟨hp⟩;set N:=(p-1)/2;have t:2*N=p-1:=d0 hp hp3;have g:(2:Zp p)≠0 :=bh (eR hp3)
 have e:(cp p x y+cp p x (-y))+(cp p (-x) y+cp p (-x) (-y)) =
  ∑ r∈Icc 1 (p-1),(x^r+(-x)^r)*ba ((r:Zp p)⁻¹) *∑ u∈Icc 1 (r-1),(y^u+(-y)^u)*ba ((u:Zp p)⁻¹):=by
  simp only[cp,←sA]
  refine sC rfl fun r _=> by
   simp only[←mL,←sA,←aM]
 have f:2*(bF p (x*y)+bF p (-(x*y))) =ba (bf p (bL N (a*b))):=by
  rw[cJ hp hp3 (V hp ha hb) (x*y) (by rw[mP,hx2,hy2,←bw,bz hp ha hb]),
   show (2:K3 p)=ba 2 from rfl,←bw,←mA,
   mul_inv_cancel₀ g,oM]
 have c:∑ m∈Icc 1 N,a^m/(m:Q)*bk m b =(∑ m∈Icc 1 N,a^m/(m:Q)*bk (m-1) b)+bL N (a*b):=by
  unfold bL;rw[←sA];refine sC rfl fun m hm => ?_
  have v:=(z1 hm).1;unfold bk
  conv_lhs => rw[show m=m-1+1 by omega,sT (by omega)]
  rw[show m-1+1=m by omega,mP];ring
 have i:∀ m∈Icc 1 N,bq p (a^m/(m:Q)*bk (m-1) b):=fun m hm =>
  V hp (be hp (bc hp ha m) (J (z1 hm).1 (by have:=(z1 hm).2;omega)))
   (ce hp (by have:=(z1 hm).2;omega) hb)
 rw[c,b8 hp (bU hp _ _ i) (ct hp (by omega) (V hp ha hb)),dq,f,e,d7 hp hp3 x];congr 1
 rw[b3 hp _ _ i,cg];refine sC rfl fun m hm => ?_
 have n:=z1 hm;have d:=J (p:=p) (k:=m) n.1 (by omega)
 have o:∀ j∈Icc 1 (m-1),bq p (b^j/(j:Q)):=fun j hj =>
  be hp (bc hp hb j) (J (z1 hj).1 (by have:=(z1 hj).2;omega))
 rw[bz hp (be hp (bc hp ha m) d) (ce hp (by omega) hb),bP hp (bc hp ha m) d,bQ hp ha m,bw,bw,
  cc,←hx2]
 congr 1
 unfold bk;rw[b3 hp _ _ o,cg]
 have q:∑ u∈Icc 1 (2*m-1),(y^u+(-y)^u)*ba ((u:Zp p)⁻¹) =∑ u∈(Icc 1 (2*m-1)).filter Even,
  (y^u+(-y)^u)*ba ((u:Zp p)⁻¹) :=
  (sS (filter_subset _ _) fun u hu hnu=> by
   have ho:Odd u:=Nat.not_even_iff_odd.mp fun he=> hnu (mem_filter.mpr ⟨hu,he⟩)
   rw[neg_pow,ho.neg_one_pow];ring).symm
 rw[q]
 refine sJ (fun j _=> 2*j) (fun j hj=> mem_filter.mpr ⟨z2 ⟨by have:=(z1 hj).1;omega,
  by have:=(z1 hj).2;omega⟩,⟨j,by omega⟩⟩)
  (fun _ _ _ _ h=> by omega)
  (fun u hu=> by
   rcases mem_filter.mp hu with ⟨hu1,⟨j,rfl⟩⟩
   exact ⟨j,z2 ⟨by have:=(z1 hu1).1;omega,by have:=(z1 hu1).2;omega⟩,by omega⟩)
  (fun j hj=> by
   have l:=J (p:=p) (z1 hj).1 (by have:=(z1 hj).2;omega)
   have he:Even (2*j):=⟨j,by omega⟩
   rw[bP hp (bc hp hb j) l,bQ hp hb j,bw,cc,←hy2,neg_pow,he.neg_one_pow,oM,←tM,pM,
    cM,cF2,vM,bw,show (2:K3 p)=ba 2 from rfl]
   have s:ba (2:Zp p)*ba ((2:Zp p)⁻¹)=1:=by rw[←bw,mul_inv_cancel₀ g];rfl
   calc (y^2)^j*ba ((j:Zp p)⁻¹)
       = (ba 2*ba ((2:Zp p)⁻¹))*((y^2)^j*ba ((j:Zp p)⁻¹)):=by
         rw[s,oM]
     _=_:=by ring)
private lemma cz {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (x y : K3 p)
    (hy : bZ y) (hy1 : bZ (1 - y)) :
 cp p x y = -y^p*(bF p (1-bp y)+bF p (1-x))+cw p y*cw p x - (1-y)^p*bF p (y*(1-x)*bp (y-1)) := by
 have b:=cC hp hp3 hy;have he:=cX hp hp3 x y hy1;linear_combination he-b
private lemma dQ {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
 let N:=(p-1)/2;let q2:=bf p (fQ p 2);let q3:=bf p (fQ p 3);let hm:=bf p (H2 (p/3));
 let l23:=(bF p 3).re;
 let Bv:= -3*(4:Zp p)⁻¹*l23+5*(12:Zp p)⁻¹*hm - 2*q2^2+3*(2:Zp p)⁻¹*q2*q3-9*(8:Zp p)⁻¹*q3^2;
 bF p (1-bp (bx p))+bF p (1+bp (bx p)) = ba (5*(18:Zp p)⁻¹*hm-q2^2+q2*q3-(4:Zp p)⁻¹*q3^2) ∧
 bF p (ba ((2:Zp p)⁻¹)*bs p)+bF p (ba ((2:Zp p)⁻¹)*bO p) = ba ((2:Zp p)⁻¹*Bv) ∧
 bF p (1-ba ((2:Zp p)⁻¹)*bs p)+bF p (1-ba ((2:Zp p)⁻¹)*bO p) =
 ba ((2:Zp p)⁻¹*(Bv-(4:Zp p)⁻¹*bf p (bL N (-3)) + 3*(4:Zp p)⁻¹*bf p (bL N (-(1/3:Q))))) ∧
 bF p (bp (1+bs p))+bF p (bp (1+bO p)) = ba ((9:Zp p)⁻¹*hm-(4:Zp p)⁻¹*q3^2) := by
 let _:Fact p.Prime:=⟨hp⟩;intro N q2 q3 hm l23 Bv;have d:(2:Zp p)≠0 :=bh (eR hp3)
 have o:(3:Zp p)≠0 :=bh (ey hp3);have v:¬(p∣3):=ey hp3
 have w:bq p (-(1/3:Q)):=by simpa[one_div] using bl (bb hp v)
 rcases cQ hp hp3 with
  ⟨hal_u,hmal_u,hali_eq,hmali_eq,_,_,halip,hmalip,hj3sq⟩
 rcases cd hp hp3 with ⟨_,_,hl3ih,hl3h,hdiff_2w6,hB⟩
 rcases cf hp hp3 with ⟨_,_,_,_,_,_,_,_,_,h1pw6,h1pw6i,_⟩
 set j3:=(jacobiSym (p:ℤ) 3:Zp p);have s:j3*j3=1:=by simpa[sq] using hj3sq
 have k:bZ (bp (bx p)):=dT hp hal_u
 have h:bZ (-bp (bx p)):=by
  rw[hali_eq];change bW _≠0;dsimp[bW,ba,bx,mr,mi,nr,ni]
  intro h0;have : (3:Zp p)*(3⁻¹^2)=0:=by linear_combination h0
  exact mN o (pN 2 (iN o)) this
 have m:bp (bp (bx p))=bx p:=bM hp k (cm hp hal_u)
 have j:bp (-bp (bx p)) = -bx p :=bM hp h (by rw[nM];exact cm hp hal_u)
 have q:(bp (bx p))^2=ba (bf p (-(1/3:Q))):=by
  have h7:bq p ((3:Q)⁻¹):=by simpa using bb hp v
  rw[oD,b6,b0 hp (by simpa using G hp 3) h7,show bf p (3:Q)=3 by simpa using bm p 3,
   hali_eq,mP,sq,sq]
  apply K3.ext<;>(
   dsimp[ar,ai,sr,si,nr,ni,mr,mi,er,oi,zr,zi,ba,
    bx];field_simp;ring)
 have h1:bF p (1-bp (bx p))+bF p (1+bp (bx p)) =
  ba (5*(18:Zp p)⁻¹*hm-q2^2+q2*q3-(4:Zp p)⁻¹*q3^2):=by
  have ht1:=cC hp hp3 k;have ht2:=cC hp hp3 h
  rw[m,show 1-bx p=2*bs p by
   apply K3.ext<;>(
    dsimp[ar,ai,sr,si,nr,ni,mr,mi,er,oi,zr,zi,bs,bx];simp
     only[K3.tr,K3.ti];field_simp;ring)] at ht1
  rw[j,hmalip,show 1 - -bp (bx p)=1+bp (bx p) by ring,show 1 - -bx p=2*bO p by
   apply K3.ext<;>(
    rw[show (2:K3 p)=ba 2 from cs.symm];dsimp[ba,ar,ai,sr,si,nr,ni,mr,
     mi,er,oi,zr,zi,bO,bx];field_simp;ring)] at ht2
  have hsum:bF p (1-bp (bx p))+bF p (1+bp (bx p)) =(bF p (bp (bx p))+bF p (-bp (bx p))) -
   (bp (bx p))^p*(bF p (2*bs p)-bF p (2*bO p)):=by
   rw[halip] at ht1 ⊢;linear_combination -ht1-ht2
  have t:∀ a b:Zp p,ba a*bx p*(ba b*bx p) =ba a*ba b*ba (-3):=fun a b=> by rw[←dt];ring
  rw[hsum,cJ hp hp3 w (bp (bx p)) q,hl3ih,halip,hdiff_2w6,t,←bw,←bw,←eL];congr 1
  dsimp only[hm,l23,q2,q3]
  rw[show (4:Zp p)=2*2 by norm_num,show (9:Zp p)=3*3 by norm_num,
   show (18:Zp p)=2*(3*3) by norm_num]
  field_simp;rw[show j3^2=1 by rw[sq];exact s];ring
 have g:bZ (2*bO p):=by
  rw[←cs];change bW _≠0;dsimp[bW,ba,bO,mr,mi];field_simp;intro h0
  exact mN (mN d d) (mN d d) (by linear_combination h0)
 have f:bZ (2*bs p):=by
  rw[←cs];change bW _≠0;dsimp[bW,ba,bs,mr,mi];field_simp;intro h0
  exact mN (mN d d) (mN d d) (by linear_combination h0)
 have l:bp (2*bO p)=ba ((2:Zp p)⁻¹)*bs p :=bM hp g (by
  apply K3.ext<;>(
   rw[show (2:K3 p)=ba 2 from cs.symm];dsimp[ar,ai,sr,si,nr,ni,mr,mi,
    er,oi,zr,zi,ba,bO,bs];field_simp;ring))
 have i:bp (2*bs p)=ba ((2:Zp p)⁻¹)*bO p :=bM hp f (by
  apply K3.ext<;>(
   rw[show (2:K3 p)=ba 2 from cs.symm];dsimp[ar,ai,sr,si,nr,ni,mr,mi,
    er,oi,zr,zi,ba,bO,bs];field_simp;ring))
 have u:(2:K3 p)^p=ba 2:=by rw[show (2:K3 p)=ba 2 from rfl,←cc,ZMod.pow_card]
 have e:(bO p)^p*(bs p)^p=1:=by
  rw[←mP,show bO p*bs p=1 by
   apply K3.ext<;>(
    dsimp[ar,ai,sr,si,nr,ni,mr,mi,er,oi,zr,zi,bO,
     bs];field_simp;ring),oW]
 have h2:bF p (ba ((2:Zp p)⁻¹)*bs p)+bF p (ba ((2:Zp p)⁻¹)*bO p) =ba ((2:Zp p)⁻¹*Bv):=by
  have ha:=di hp g;have hb:=di hp f;rw[l,mP,u] at ha;rw[i,mP,u] at hb
  have hsum:ba 2*(bF p (ba ((2:Zp p)⁻¹)*bs p) +bF p (ba ((2:Zp p)⁻¹)*bO p)) =
   (bs p)^p*bF p (2*bO p)+(bO p)^p*bF p (2*bs p):=by
   calc ba 2*(bF p (ba ((2:Zp p)⁻¹)*bs p) +
         bF p (ba ((2:Zp p)⁻¹)*bO p))
       = (bs p)^p*(ba 2*(bO p)^p*bF p (ba ((2:Zp p)⁻¹)*bs p)) +
         (bO p)^p*(ba 2*(bs p)^p*bF p (ba ((2:Zp p)⁻¹)*bO p)):=by
           have h1':(bs p)^p*(bO p)^p=1:=by rw[mK];exact e
           linear_combination (-ba 2*bF p (ba ((2:Zp p)⁻¹)*bs p))*h1' +
             (-ba 2*bF p (ba ((2:Zp p)⁻¹)*bO p))*e
     _=_:=by rw[←ha,←hb]
  rw[hB] at hsum
  calc bF p (ba ((2:Zp p)⁻¹)*bs p)+bF p (ba ((2:Zp p)⁻¹)*bO p)
      = ba ((2:Zp p)⁻¹)*(ba 2*(bF p (ba ((2:Zp p)⁻¹)*bs p) +bF p (ba ((2:Zp p)⁻¹)*bO p))):=by
            rw[←mA,←bw,inv_mul_cancel₀ d];exact (oM _).symm
    _=ba ((2:Zp p)⁻¹*Bv):=by rw[hsum,←bw]
 have h3:bF p (1-ba ((2:Zp p)⁻¹)*bs p) +bF p (1-ba ((2:Zp p)⁻¹)*bO p) =
  ba ((2:Zp p)⁻¹*(Bv-(4:Zp p)⁻¹*bf p (bL N (-3)) +3*(4:Zp p)⁻¹*bf p (bL N (-(1/3:Q))))):=by
  have ht1:=cC hp hp3 g;have ht2:=cC hp hp3 f
  rw[l,mP,u,show 1-2*bO p = -bx p by
   apply K3.ext<;>(
    rw[show (2:K3 p)=ba 2 from cs.symm];dsimp[ba,ar,ai,sr,si,nr,ni,mr,
     mi,er,oi,zr,zi,bO,bx];field_simp;ring)] at ht1
  rw[i,mP,u,show 1-2*bs p=bx p by
   apply K3.ext<;>(
    rw[show (2:K3 p)=ba 2 from cs.symm];dsimp[ba,ar,ai,sr,si,nr,ni,mr,
     mi,er,oi,zr,zi,bs,bx];field_simp;ring)] at ht2
  have hmul:ba 2*(bF p (1-ba ((2:Zp p)⁻¹)*bs p) +bF p (1-ba ((2:Zp p)⁻¹)*bO p)) =
   ((bs p)^p*bF p (2*bO p)+(bO p)^p*bF p (2*bs p)) -
    ((bs p)^p*bF p (-bx p)+(bO p)^p*bF p (bx p)):=by
   have h1':(bs p)^p*(bO p)^p=1:=by rw[mK];exact e
   linear_combination -(bs p)^p*ht1-(bO p)^p*ht2 -(ba 2*bF p (1-ba ((2:Zp p)⁻¹)*bs p))*h1' -
    (ba 2*bF p (1-ba ((2:Zp p)⁻¹)*bO p))*e
  have r:(bs p)^p*bF p (-bx p)+(bO p)^p*bF p (bx p) =ba ((2:Zp p)⁻¹)*(bF p (bx p)+bF p (-bx p)) +
   ba ((2:Zp p)⁻¹*j3)*bx p*(bF p (bx p)-bF p (-bx p)):=by
   have ha:(bO p)^p=ba ((2:Zp p)⁻¹)+ba ((2:Zp p)⁻¹*j3)*bx p:=by
    rw[cy hp hp3];apply K3.ext<;>(
     dsimp[ar,ai,sr,si,nr,ni,mr,mi,er,oi,zr,zi,bO,ba,
      bx];ring)
   have hb:(bs p)^p=ba ((2:Zp p)⁻¹)-ba ((2:Zp p)⁻¹*j3)*bx p:=by
    rw[cy hp hp3];apply K3.ext<;>(
     dsimp[ar,ai,sr,si,nr,ni,mr,mi,er,oi,zr,zi,bs,ba,
      bx];ring)
   rw[ha,hb];ring
  have n:bF p (bx p)-bF p (-bx p) =ba j3*bx p*(bF p (bp (bx p))+bF p (-bp (bx p))):=by
   have ha:=di hp hal_u;have hb:=di hp hmal_u;rcases cQ hp hp3 with ⟨_,_,_,hmi,hap,hmap,_,_,_⟩
   rw[hap] at ha;rw[hmap,hmi] at hb;linear_combination ha-hb
  have x:(bx p)^2=ba (bf p (-3:Q)):=by rw[dt,show (-3:Q)=((-3:ℤ):Q) by norm_num,bT];push_cast;rfl
  rw[hB,r,n,cJ hp hp3 (bl (bB hp 3)) (bx p) x,cJ hp hp3 w (bp (bx p)) q,
   show ∀ a b c:Zp p,ba a*bx p*(ba b*bx p*ba c) =
    ba a*ba b*ba (-3)*ba c from fun a b c=> by rw[←dt];ring,
   ←bw,←bw,←bw,←bw,←dq,←eL] at hmul
  calc bF p (1-ba ((2:Zp p)⁻¹)*bs p)+bF p (1-ba ((2:Zp p)⁻¹)*bO p)
      = ba ((2:Zp p)⁻¹)*(ba 2*(bF p (1-ba ((2:Zp p)⁻¹)*bs p) +bF p (1-ba ((2:Zp p)⁻¹)*bO p))):=by
            rw[←mA,←bw,inv_mul_cancel₀ d,fv,oM]
    _=_:=by
        rw[hmul,←bw];congr 1
        dsimp only[Bv,N]
        rw[show (4:Zp p)=2*2 by norm_num,show (8:Zp p)=2*(2*2) by norm_num,
          show (9:Zp p)=3*3 by norm_num,
          show (12:Zp p)=2*(2*3) by norm_num]
        field_simp;rw[show j3^2=1 by rw[sq];exact s]
        ring
 have h4:bF p (bp (1+bs p))+bF p (bp (1+bO p)) =ba ((9:Zp p)⁻¹*hm-(4:Zp p)⁻¹*q3^2):=by
  have h8:bZ (1+bO p):=(by
   change bW _≠0;dsimp[bW,bO,ar,ai,er,oi];
   field_simp;intro h0
   exact mN o (mN d d) (by linear_combination h0))
  have h9:bZ (1+bs p):=(by
   change bW _≠0;dsimp[bW,bs,ar,ai,er,oi];
   field_simp;intro h0
   exact mN o (mN d d) (by linear_combination h0))
  have ha:=di hp h8;have hb:=di hp h9
  have y:(1+bO p)^p=⟨3*(2:Zp p)⁻¹,(2:Zp p)⁻¹*j3⟩:=by
   rw[cy hp hp3];apply K3.ext<;>(
    dsimp[ar,ai,sr,si,nr,ni,mr,mi,er,oi,zr,zi,
     bO];field_simp;ring)
  have z:(1+bs p)^p=⟨3*(2:Zp p)⁻¹,-((2:Zp p)⁻¹*j3)⟩:=by
   rw[cy hp hp3];apply K3.ext<;>(
    dsimp[ar,ai,sr,si,nr,ni,mr,mi,er,oi,zr,zi,
     bs];field_simp;ring)
  have h5:(1+bO p)^p*(1+bs p)^p=ba 3:=by
   rw[y,z];apply K3.ext<;> dsimp[ba,mr,mi,ar,ai,sr,si,nr,ni,er,oi]
   · field_simp;rw[show j3^2=1 by rw[sq];exact s];ring
   · ring
  have hmul:ba 3*(bF p (bp (1+bs p))+bF p (bp (1+bO p))) =
   (1+bO p)^p*bF p (1+bs p)+(1+bs p)^p*bF p (1+bO p):=by
   have h6:(1+bs p)^p*(1+bO p)^p=ba 3:=by rw[mK];exact h5
   linear_combination -(1+bO p)^p*hb-(1+bs p)^p*ha -bF p (bp (1+bs p))*h5-bF p (bp (1+bO p))*h6
  rw[y,z,h1pw6,h1pw6i] at hmul
  calc bF p (bp (1+bs p))+bF p (bp (1+bO p))
      = ba ((3:Zp p)⁻¹) *(ba 3*(bF p (bp (1+bs p))+bF p (bp (1+bO p)))):=by
            rw[←mA,←bw,inv_mul_cancel₀ o];exact (oM _).symm
    _=_:=by
        rw[hmul];apply K3.ext<;> dsimp[ba,mr,mi,ar,ai,
          sr,si,nr,ni,er,oi]
        · rw[show (4:Zp p)=2*2 by norm_num,show (6:Zp p)=2*3 by norm_num,
            show (9:Zp p)=3*3 by norm_num,
            show (16:Zp p)=2*2*2*2 by norm_num,
            show (18:Zp p)=2*(3*3) by norm_num]
          field_simp;rw[show j3^2=1 by rw[sq];exact s];ring
        · ring
 exact ⟨h1,h2,h3,h4⟩
private lemma eW {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
 let N:=(p-1)/2;let j3:=(jacobiSym (p:ℤ) 3:Q);
 RC p 1 ((∑ m∈Icc 1 N,(-3:Q)^m/(m:Q) * ∑ j∈Icc 1 m,(-3:Q)^j/((2*j-1:ℕ):Q)) -
 (∑ m∈Icc 1 N,(-3:Q)^m/(m:Q) * ∑ j∈Icc 1 m,(-(1/3:Q))^j/((2*j-1:ℕ):Q)))
 ((2/3:Q)*j3*H2 (p/3)) := by
 let _:Fact p.Prime:=⟨hp⟩;intro N j3q;have h2N:2*N=p-1:=d0 hp hp3;have c:(2:Zp p)≠0 :=bh (eR hp3)
 have h:¬(p∣3):=ey hp3;have o:(3:Zp p)≠0:=bh h;have q:bq p (-3:Q):=bj hp (-3)
 have r:bq p (-(1/3:Q)):=by simpa[one_div] using bl (bb hp h)
 have h3:∀ b:Q,bq p b→bq p (∑ m∈Icc 1 N,(-3:Q)^m/(m:Q) *∑ j∈Icc 1 m,b^j/((2*j-1:ℕ):Q)):=fun b hb =>
  bU hp _ _ fun m hm=> V hp (be hp (bc hp q m) (J (z1 hm).1 (by have:=(z1 hm).2;omega)))
   (bU hp _ _ fun j hj=> be hp (bc hp hb j) (J (by have:=(z1 hj).1;omega)
    (by have:=(z1 hm).2;have:=(z1 hj).2;omega)))
 set q2:=bf p (fQ p 2);set q3:=bf p (fQ p 3);set hm:=bf p (H2 (p/3))
 set j3:=(jacobiSym (p:ℤ) 3:Zp p)
 rcases cQ hp hp3 with
  ⟨hal_u,hmal_u,hali_eq,hmali_eq,halp,hmalp,halip,hmalip,hj3sq⟩
 have hjs:j3*j3=1:=by simpa[sq] using hj3sq
 rcases cK hp hp3 with
  ⟨_,_,_,_,_,_,_,_,_,_,hl1_al,hl1_mal,_⟩
 rcases cf hp hp3 with
  ⟨hl2_m1,_,_,_,_,_,hl2_mw6,hl2_mw6i,_,hl2_1pw6,hl2_1pw6i,hA⟩
 rcases dQ hp hp3 with ⟨hs_1mali,_,_,_⟩
 have s:(bx p)^2=ba (bf p (-3:Q)):=by rw[dt,show (-3:Q)=((-3:ℤ):Q) by norm_num,bT];push_cast;rfl
 have h8:(bp (bx p))^2=ba (bf p (-(1/3:Q))):=by
  have hM:bq p ((3:Q)⁻¹):=by simpa using bb hp h
  rw[oD,b6,b0 hp (by simpa using G hp 3) hM,show bf p (3:Q)=3 by simpa using bm p 3,
   hali_eq,mP,sq,sq]
  apply K3.ext<;>(
   dsimp[ar,ai,sr,si,nr,ni,mr,mi,er,oi,zr,zi,ba,
    bx];field_simp;ring)
 have f:1-bx p=2*bs p:=by
  apply K3.ext<;>(
   rw[show (2:K3 p)=ba 2 from cs.symm];dsimp[ba,ar,ai,sr,si,nr,ni,mr,
    mi,er,oi,zr,zi,bs,bx];field_simp;ring)
 have g:1+bx p=2*bO p:=by
  apply K3.ext<;>(
   rw[show (2:K3 p)=ba 2 from cs.symm];dsimp[ba,ar,ai,sr,si,nr,ni,mr,
    mi,er,oi,zr,zi,bO,bx];field_simp;ring)
 have t:bZ (1-bx p):=(by
  change bW _≠0
  dsimp[bW,bx,sr,si,ar,
  ai,nr,ni,er,oi]
  intro h0;exact mN c c (by linear_combination h0))
 have u:bZ (1 - -bx p):=(by
  change bW _≠0
  dsimp[bW,bx,sr,si,ar,
  ai,nr,ni,er,oi]
  intro h0;exact mN c c (by linear_combination h0))
 have hN:bf p (∑ m∈Icc 1 N,(-3:Q)^m/(m:Q) *∑ j∈Icc 1 m,(-3:Q)^j/((2*j-1:ℕ):Q))=j3*hm:=by
  have ho:=es hp hp3 q q (bx p) (bx p) s s
  have h4:(cp p (bx p) (bx p)-cp p (bx p) (-bx p)) +(cp p (-bx p) (bx p)-cp p (-bx p) (-bx p)) =
   (cp p (bx p) (bx p)-cp p (-bx p) (-bx p)) +
    (cp p (-bx p) (bx p)-cp p (bx p) (-bx p)):=by ring
  have h9:cp p (bx p) (bx p)-cp p (-bx p) (-bx p) =
   ba ((2:Zp p)⁻¹)*(cw p (bx p)^2-cw p (-bx p)^2):=by
   have hP:=eC hp (bx p) (bx p);have hD:=eC hp (-bx p) (-bx p);rw[nM] at hD
   have hR:ba 2*(cp p (bx p) (bx p)-cp p (-bx p) (-bx p)) =cw p (bx p)^2-cw p (-bx p)^2:=by
    rw[show ba (2:Zp p)=2 from rfl];linear_combination hP-hD
   calc cp p (bx p) (bx p)-cp p (-bx p) (-bx p)
       = ba ((2:Zp p)⁻¹) *(ba 2*(cp p (bx p) (bx p)-cp p (-bx p) (-bx p))):=by
             rw[←mA,←bw,inv_mul_cancel₀ c];exact (oM _).symm
     _=_:=by rw[hR]
  have hS:bx p*(1 - -bx p)*bp (bx p-1)=1+bO p:=by
   have hu:bZ (bx p-1):=(by
  change bW _≠0;dsimp[bW,bx,sr,si,ar,ai,nr,ni,er,oi]
  intro h0;exact mN c c (by linear_combination h0))
   have hi:bp (bx p-1)=⟨-(4:Zp p)⁻¹,-(4:Zp p)⁻¹⟩ :=bM hp hu (by
    apply K3.ext<;>(
    dsimp[ar,ai,sr,si,nr,ni,mr,mi,er,oi,zr,zi,bx];rw[show
     (4:Zp p)=2*2 by norm_num];field_simp;ring))
   rw[hi];apply K3.ext<;>(
    dsimp[ar,ai,sr,si,nr,ni,mr,mi,er,oi,zr,zi,bx,
     bO];rw[show (4:Zp p)=2*2 by norm_num];field_simp;ring)
  have hT : -bx p*(1-bx p)*bp (-bx p-1)=1+bs p:=by
   have hu:bZ (-bx p-1):=(by
  change bW _≠0;dsimp[bW,bx,sr,si,ar,ai,nr,ni,er,oi]
  intro h0;exact mN c c (by linear_combination h0))
   have hi:bp (-bx p-1)=⟨-(4:Zp p)⁻¹,(4:Zp p)⁻¹⟩ :=bM hp hu (by
    apply K3.ext<;>(
    dsimp[ar,ai,sr,si,nr,ni,mr,mi,er,oi,zr,zi,bx];rw[show
     (4:Zp p)=2*2 by norm_num];field_simp;ring))
   rw[hi];apply K3.ext<;>(
    dsimp[ar,ai,sr,si,nr,ni,mr,mi,er,oi,zr,zi,bx,
     bs];rw[show (4:Zp p)=2*2 by norm_num];field_simp;ring)
  have hE:cp p (-bx p) (bx p)-cp p (bx p) (-bx p) =
   -(bx p)^p*((bF p (1-bp (bx p))+bF p (1+bp (bx p))) +(bF p (2*bO p)+bF p (2*bs p))) -
    (1-bx p)^p*bF p (1+bO p)+(1+bx p)^p*bF p (1+bs p):=by
   have h5:(-bx p)^p = -(bx p)^p:=by rw[hmalp,halp]
   rw[cz hp hp3 (-bx p) (bx p) hal_u t,cz hp hp3 (bx p) (-bx p) hmal_u u,
    hS,hT,hmali_eq,h5,show 1 - -bx p=1+bx p by ring,
    show 1 - -bp (bx p)=1+bp (bx p) by ring,
    show bF p (1-bx p)=bF p (2*bs p) by rw[f],
    show bF p (1+bx p)=bF p (2*bO p) by rw[g]]
   ring
  have h6:(1-bx p)^p=⟨1,-j3⟩:=by
   rw[cy hp hp3];apply K3.ext<;>(
    dsimp[ar,ai,sr,si,nr,ni,mr,mi,er,oi,zr,zi,bx];ring)
  have h7:(1+bx p)^p=⟨1,j3⟩:=by
   rw[cy hp hp3];apply K3.ext<;>(
    dsimp[ar,ai,sr,si,nr,ni,mr,mi,er,oi,zr,zi,bx];ring)
  rw[h4,h9,hE,hs_1mali,hA,halp,h6,h7,hl2_1pw6,hl2_1pw6i,hl1_al,hl1_mal] at ho;have hre:=cG K3.re ho
  simp_rw[sq] at hre
  dsimp[ba,bx,ar,ai,sr,si,nr,ni,mr,mi,er,oi,zr,zi] at hre
  rw[hre];dsimp only[q2,q3,hm,j3]
  rw[show (4:Zp p)=2*2 by norm_num,show (6:Zp p)=2*3 by norm_num,
   show (16:Zp p)=2*2*2*2 by norm_num,
   show (18:Zp p)=2*(3*3) by norm_num]
  field_simp;ring
 have hU:bf p (∑ m∈Icc 1 N,(-3:Q)^m/(m:Q) *∑ j∈Icc 1 m,(-(1/3:Q))^j/((2*j-1:ℕ):Q)) =
  (3:Zp p)⁻¹*j3*hm:=by
  have ho:=es hp hp3 q r (bx p) (bp (bx p)) s h8
  have e:bZ (bp (bx p)):=(by
   rw[hali_eq];change bW _≠0;dsimp[bW,ba,bx,mr,mi,ar,ai,
    sr,si,nr,ni,er,oi];
   field_simp;intro h0
   exact o (by linear_combination h0))
  have d:bZ (-bp (bx p)):=(by
   rw[hali_eq];change bW _≠0;dsimp[bW,ba,bx,mr,mi,ar,ai,
    sr,si,nr,ni,er,oi];
   field_simp;intro h0
   exact o (by linear_combination h0))
  have n:bp (bp (bx p))=bx p:=bM hp e (cm hp hal_u)
  have l:bp (-bp (bx p)) = -bx p :=bM hp d (by rw[nM];exact cm hp hal_u)
  have v:bZ (1-bp (bx p)):=(by
   rw[hali_eq];change bW _≠0;dsimp[bW,ba,bx,mr,mi,ar,ai,
    sr,si,nr,ni,er,oi];
   field_simp;intro h0
   exact mN o (mN c c) (by linear_combination h0))
  have w:bZ (1 - -bp (bx p)):=(by
   rw[hali_eq];change bW _≠0;dsimp[bW,ba,bx,mr,mi,ar,ai,
    sr,si,nr,ni,er,oi];
   field_simp;intro h0
   exact mN o (mN c c) (by linear_combination h0))
  have x:bp (bp (bx p)-1)=⟨-3*(4:Zp p)⁻¹,(4:Zp p)⁻¹⟩ :=bM hp (by
   rw[hali_eq];change bW _≠0;dsimp[bW,ba,bx,mr,mi,ar,ai,
    sr,si,nr,ni,er,oi]
   field_simp;intro h0;exact mN o (mN c c) (by linear_combination h0)) (by
   rw[hali_eq];apply K3.ext<;>(
    dsimp[ar,ai,sr,si,nr,ni,mr,mi,er,oi,zr,zi,ba,
     bx];rw[show (4:Zp p)=2*2 by norm_num];field_simp;ring))
  have y:bp (-bp (bx p)-1)=⟨-3*(4:Zp p)⁻¹,-(4:Zp p)⁻¹⟩ :=bM hp (by
   rw[hali_eq];change bW _≠0;dsimp[bW,ba,bx,mr,mi,ar,ai,
    sr,si,nr,ni,er,oi]
   field_simp;intro h0;exact mN o (mN c c) (by linear_combination h0)) (by
   rw[hali_eq];apply K3.ext<;>(
    dsimp[ar,ai,sr,si,nr,ni,mr,mi,er,oi,zr,zi,ba,
     bx];rw[show (4:Zp p)=2*2 by norm_num];field_simp;ring))
  have hV:bp (bx p)*(1-bx p)*bp (bp (bx p)-1)=1:=by
   rw[x,hali_eq];apply K3.ext<;>(
    dsimp[ar,ai,sr,si,nr,ni,mr,mi,er,oi,zr,zi,ba,
     bx];rw[show (4:Zp p)=2*2 by norm_num];field_simp;ring)
  have hY:bp (bx p)*(1 - -bx p)*bp (bp (bx p)-1) = -bs p:=by
   rw[x,hali_eq];apply K3.ext<;>(
    dsimp[ar,ai,sr,si,nr,ni,mr,mi,er,oi,zr,zi,ba,bx,
     bs];rw[show (4:Zp p)=2*2 by norm_num];field_simp;ring)
  have hZ : -bp (bx p)*(1-bx p)*bp (-bp (bx p)-1) = -bO p:=by
   rw[y,hali_eq];apply K3.ext<;>(
    dsimp[ar,ai,sr,si,nr,ni,mr,mi,er,oi,zr,zi,ba,bx,
     bO];rw[show (4:Zp p)=2*2 by norm_num];field_simp;ring)
  have u0 : -bp (bx p)*(1 - -bx p)*bp (-bp (bx p)-1)=1:=by
   rw[y,hali_eq];apply K3.ext<;>(
    dsimp[ar,ai,sr,si,nr,ni,mr,mi,er,oi,zr,zi,ba,
     bx];rw[show (4:Zp p)=2*2 by norm_num];field_simp;ring)
  have hB:cw p (bp (bx p))-cw p (-bp (bx p)) = -(bp (bx p))^p*(cw p (bx p)+cw p (-bx p)):=by
   have ha:=ec hp e;rw[n] at ha;have hb:=ec hp d;rw[l,hmalip] at hb
   rw[halip] at ha ⊢;linear_combination ha-hb
  have hF:(1-bp (bx p))^p=⟨1,(3:Zp p)⁻¹*j3⟩:=by
   rw[hali_eq,cy hp hp3];apply K3.ext<;>(
    dsimp[ar,ai,sr,si,nr,ni,mr,mi,er,oi,zr,zi,ba,bx];ring)
  have hG:(1 - -bp (bx p))^p=⟨1,-((3:Zp p)⁻¹*j3)⟩:=by
   rw[hali_eq,cy hp hp3];apply K3.ext<;>(
    dsimp[ar,ai,sr,si,nr,ni,mr,mi,er,oi,zr,zi,ba,bx];ring)
  have hC:bF p 1=0:=by
   have hz:=(b2 hp (ca hp (by omega))).mpr (cn hp hp3);unfold H2 at hz;unfold bF
   rw[b3 hp _ _ fun k hk=> by
    rcases z1 hk with ⟨h1,_⟩
    simpa[one_div,inv_pow] using bc hp (bb hp (J h1 (by omega))) 2] at hz
   simp only[oW,oM,←cg]
   have z:(∑ i∈Icc 1 (p-1),((i:Zp p)^2)⁻¹)=0:=by
    rw[←hz];refine sC rfl fun k hk => ?_
    rcases z1 hk with ⟨h1,_⟩
    have hH:=bb hp (J h1 (by omega));have hJ:=b0 hp (G hp k) hH;rw[bm] at hJ
    simpa[one_div,inv_pow,hJ] using (bQ hp hH 2).symm
   rw[z];rfl
  rw[cz hp hp3 (bx p) (bp (bx p)) e v,cz hp hp3 (bx p) (-bp (bx p)) d w,
   cz hp hp3 (-bx p) (bp (bx p)) e v,
   cz hp hp3 (-bx p) (-bp (bx p)) d w,
   hV,hY,hZ,u0,n,l,hC,
   hmalip,show 1 - -bx p=1+bx p by ring,f,g] at ho
  simp only[←halip] at ho
  rw[show (-(bp (bx p))^p*(bF p (2*bs p)+bF p (2*bs p)) +
   cw p (bp (bx p))*cw p (bx p)-(1-bp (bx p))^p*0 -
   (-(-(bp (bx p))^p)*(bF p (2*bO p)+bF p (2*bs p)) +cw p (-bp (bx p))*cw p (bx p) -
    (1 - -bp (bx p))^p*bF p (-bO p))) +
   (-(bp (bx p))^p*(bF p (2*bs p)+bF p (2*bO p)) +cw p (bp (bx p))*cw p (-bx p) -
    (1-bp (bx p))^p*bF p (-bs p) -
   (-(-(bp (bx p))^p)*(bF p (2*bO p)+bF p (2*bO p)) +
    cw p (-bp (bx p))*cw p (-bx p)-(1 - -bp (bx p))^p*0)) =
   -4*(bp (bx p))^p*(bF p (2*bO p)+bF p (2*bs p)) +(cw p (bp (bx p))-cw p (-bp (bx p))) *
    (cw p (bx p)+cw p (-bx p)) -
    (1-bp (bx p))^p*bF p (-bs p) +
    (1 - -bp (bx p))^p*bF p (-bO p) by ring,
   hB,hA,halip,hF,hG,hl2_mw6,hl2_mw6i,hl1_al,hl1_mal,
   show (4:K3 p)=ba 4 from e0.symm] at ho
  rw[hali_eq] at ho;have hre:=cG K3.re ho
  dsimp[ba,bx,ar,ai,sr,si,nr,ni,mr,mi,er,oi,zr,zi] at hre
  rw[hre];dsimp only[q2,q3,hm,j3];rw[show (6:Zp p)=2*3 by norm_num];field_simp;ring
 have h2:bq p (2/3:Q):=by
  rw[show (2/3:Q)=((2:ℕ):Q)/((3:ℕ):Q) by norm_num];exact be hp (G hp 2) h
 have hr:bq p ((2/3:Q)*j3q*H2 (p/3)) :=V hp (V hp h2 (bj hp _)) (ca hp (by omega))
 have hL:bf p (2/3:Q)=2*(3:Zp p)⁻¹:=by
  rw[show (2/3:Q)=((2:ℕ):Q)/((3:ℕ):Q) by norm_num,bP hp (G hp 2) h,bm];norm_num
 rw[bG hp (bn hp (h3 _ q) (h3 _ r)) hr,ck hp (h3 _ q) (h3 _ r),hN,hU,
  bz hp (V hp h2 (bj hp _)) (ca hp (by omega)),
  bz hp h2 (bj hp _),hL,bT]
 field_simp;ring
private lemma ft {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
 bf p (∑ m∈Icc 1 ((p-1)/2),(-(1/3:Q))^m/(m:Q)*H m) =
 (bF p 3).re+(3:Zp p)⁻¹*bf p (H2 (p/3)) + 2*bf p (fQ p 2)^2 -
 2*bf p (fQ p 2)*bf p (fQ p 3) + 3*(2:Zp p)⁻¹*bf p (fQ p 3)^2 := by
 let N:=(p-1)/2;let q2:=bf p (fQ p 2);let q3:=bf p (fQ p 3);let hm:=bf p (H2 (p/3))
 let l:=(bF p 3).re;let u1:=bf p (∑ m∈Icc 1 N,(-(1/3:Q))^m/(m:Q)*H m);let _:Fact p.Prime:=⟨hp⟩
 have n:Odd p:=hp.odd_of_ne_two (by omega);have b:(2:Zp p)≠0 :=bh (eR hp3);have d:¬(p∣3):=ey hp3
 have o:(3:Zp p)≠0:=bh d;have h:bq p (-(1/3:Q)):=by simpa[one_div] using bl (bb hp d)
 rcases cQ hp hp3 with ⟨_,_,hali_eq,_,_,_,_,_,_⟩
 rcases cK hp hp3 with
  ⟨hl1_m1,_,hl1_3,hl1_m3,hl1_3i,hl1_m3i,_,_,_,_,hl1_al,hl1_mal,hl1_alis⟩
 rcases cf hp hp3 with
  ⟨hl2_m1,hl2_2,hl2_3,hl2_m2,hl2_m3,hl2_4,hl2_mw6,hl2_mw6i,_,hl2_1pw6,hl2_1pw6i,hA⟩
 rcases cd hp hp3 with ⟨_,_,hl3ih,hl3h,_,_⟩
 rcases dQ hp hp3 with ⟨hs_1mali,hs_hw6,hs_1mhw6,hs_i1pw6⟩
 have e:(bp (bx p))^2=ba (bf p (-(1/3:Q))):=by
  have r:bq p ((3:Q)⁻¹):=by simpa using bb hp d
  rw[oD,b6,b0 hp (by simpa using G hp 3) r,show bf p (3:Q)=3 by simpa using bm p 3,
   hali_eq,mP,sq,sq]
  apply K3.ext<;>(
   dsimp[ar,ai,sr,si,nr,ni,mr,mi,er,oi,zr,zi,ba,
    bx];field_simp;ring)
 have f:2*(bF p (bp (bx p))+bF p (-bp (bx p))) =ba (l+q3^2+5*(9:Zp p)⁻¹*hm):=by
  rw[cJ hp hp3 h (bp (bx p)) e,hl3ih,show (2:K3 p)=ba 2 from rfl,←bw,←mA,mul_inv_cancel₀ b,oM]
 have g:∀ c:Zp p,(ba c)^p=ba c:=fun c=> by
  rw[←cc,ZMod.pow_card]
 have s:u1=l+(3:Zp p)⁻¹*hm+2*q2^2-2*q2*q3 +3*(2:Zp p)⁻¹*q3^2:=by
  have t:(∑ m∈Icc 1 N,(-(1/3:Q))^m/(m:Q)*H m) =∑ m∈Icc 1 N,(-(1/3:Q))^m/(m:Q)*bk m 1 :=
   sC rfl fun m _=> by simp[bk,cj]
  have he:=dN hp hp3 h (bC hp) (bp (bx p)) 1 e (by rw[oW,dV p];rfl)
  have i:bZ (1-(-1:K3 p)):=(by
   change bW _≠0;dsimp[bW,sr,si,ar,ai,nr,ni,
    er,oi];intro h0;exact mN b b (by linear_combination h0))
  have j:bp ((-1:K3 p)-1)=ba (-(2:Zp p)⁻¹) :=bM hp (by
   change bW _≠0;dsimp[bW,sr,si,ar,ai,nr,ni,
    er,oi];intro h0;exact mN b b (by linear_combination h0))
   (K3.ext (by
    dsimp[ar,ai,sr,si,nr,ni,mr,mi,er,oi,zr,zi,ba]
    field_simp;ring)
    (by
     dsimp[ar,ai,sr,si,nr,ni,mr,mi,er,oi,zr,zi,ba]
     field_simp;ring))
  have u:(-1:K3 p)*(1-bp (bx p))*bp ((-1:K3 p)-1)=bp (1+bs p) :=(bM (z:=1+bs p) hp (by
   change bW _≠0;dsimp[bW,bs,ar,ai,er,oi];field_simp;intro h0
   exact mN o (mN b b) (by linear_combination h0))
   (by
    rw[j,hali_eq];apply K3.ext<;> (
     dsimp[ba,bx,bs,ar,ai,sr,si,nr,
     ni,mr,mi,er,oi,zr,zi]
     field_simp;ring))).symm
  have v:(-1:K3 p)*(1 - -bp (bx p))*bp ((-1:K3 p)-1)=bp (1+bO p) :=(bM (z:=1+bO p) hp (by
   change bW _≠0;dsimp[bW,bO,ar,ai,er,oi];field_simp;intro h0
   exact mN o (mN b b) (by linear_combination h0))
   (by
    rw[j,hali_eq];apply K3.ext<;> (
     dsimp[ba,bx,bO,ar,ai,sr,si,nr,
     ni,mr,mi,er,oi,zr,zi]
     field_simp;ring))).symm
  have w:(1-(-1:K3 p))^p=ba 2:=by
   simpa[show (1-(-1:K3 p))=ba 2 from K3.ext (by
    dsimp[ar,ai,sr,si,nr,ni,mr,mi,er,oi,zr,zi,ba]
    norm_num)
    (by
     dsimp[ar,ai,sr,si,nr,ni,mr,mi,er,oi,zr,zi,ba]
     norm_num)]
    using g 2
  have q:(-1:K3 p)^p = -1:=n.neg_one_pow
  rw[dk hp hp3,dk hp hp3,cX hp hp3 (bp (bx p)) (-1) i,cX hp hp3 (-bp (bx p)) (-1) i,u,v,w,q,m1,
   show (1-(-1:K3 p))=2 by norm_num,hl2_2,hl2_m1,
   show (-bF p (1-bp (bx p))+(ba (-(q2^2))-0 +
    cw p (-1)*cw p (bp (bx p))-ba 2*bF p (bp (1+bs p)) -
    -1*bF p (1-bp (bx p)))) +
    (-bF p (1 - -bp (bx p))+(ba (-(q2^2))-0 +
     cw p (-1)*cw p (-bp (bx p))-ba 2*bF p (bp (1+bO p)) -
     -1*bF p (1 - -bp (bx p)))) +
    2*(bF p (bp (bx p))+bF p (-bp (bx p))) =
    2*ba (-(q2^2))+cw p (-1)*(cw p (bp (bx p))+cw p (-bp (bx p))) -
     ba 2*(bF p (bp (1+bs p))+bF p (bp (1+bO p))) +
     2*(bF p (bp (bx p))+bF p (-bp (bx p))) by ring,
   hl1_m1,hl1_alis,hs_i1pw6,f] at he
  have k:=cG K3.re he;dsimp only[u1];rw[t];simp only[ba,ar,sr,mr,K3.tr,K3.ti] at k
  change bf p _=_ at k;rw[k];dsimp only[q2,q3,hm]
  rw[show (4:Zp p)=2*2 by norm_num,show (9:Zp p)=3*3 by norm_num];field_simp;ring
 exact s
private lemma fw {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
 bf p (∑ m∈Icc 1 ((p-1)/2),(-3:Q)^m/(m:Q)*bk m (1/9:Q)) =
 -3*(2:Zp p)⁻¹*(bF p 3).re+(18:Zp p)⁻¹*bf p (H2 (p/3)) + 2*bf p (fQ p 2)^2 +
 bf p (fQ p 2)*bf p (fQ p 3) - 11*(4:Zp p)⁻¹*bf p (fQ p 3)^2 := by
 let N:=(p-1)/2;let q2:=bf p (fQ p 2);let q3:=bf p (fQ p 3);let hm:=bf p (H2 (p/3))
 let n:=(bF p 3).re;let u3:=bf p (∑ m∈Icc 1 N,(-3:Q)^m/(m:Q)*bk m (1/9:Q));let _:Fact p.Prime:=⟨hp⟩
 have d:(2:Zp p)≠0 :=bh (eR hp3);have e:¬(p∣3):=ey hp3;have o:(3:Zp p)≠0:=bh e
 have t:¬(p∣9):=fun hd=>(hp.dvd_mul.mp (show p∣3*3 from hd)).elim e e
 have h2:bq p (-3:Q):=bj hp (-3);have u:bq p (-(1/3:Q)):=by simpa[one_div] using bl (bb hp e)
 have v:bq p (1/9:Q):=by simpa[one_div] using bb hp t
 rcases cQ hp hp3 with ⟨_,_,hali_eq,_,_,_,_,_,_⟩
 rcases cK hp hp3 with
  ⟨hl1_m1,_,hl1_3,hl1_m3,hl1_3i,hl1_m3i,_,_,_,_,hl1_al,hl1_mal,hl1_alis⟩
 rcases cf hp hp3 with
  ⟨hl2_m1,hl2_2,hl2_3,hl2_m2,hl2_m3,hl2_4,hl2_mw6,hl2_mw6i,_,hl2_1pw6,hl2_1pw6i,hA⟩
 rcases cd hp hp3 with ⟨_,_,hl3ih,hl3h,_,_⟩
 rcases dQ hp hp3 with ⟨hs_1mali,hs_hw6,hs_1mhw6,hs_i1pw6⟩
 have w:(bx p)^2=ba (bf p (-3:Q)):=by rw[dt,show (-3:Q)=((-3:ℤ):Q) by norm_num,bT];push_cast;rfl
 have q:(bp (bx p))^2=ba (bf p (-(1/3:Q))):=by
  have h3:bq p ((3:Q)⁻¹):=by simpa using bb hp e
  rw[oD,b6,b0 hp (by simpa using G hp 3) h3,show bf p (3:Q)=3 by simpa using bm p 3,
   hali_eq,mP,sq,sq]
  apply K3.ext<;>(
   dsimp[ar,ai,sr,si,nr,ni,mr,mi,er,oi,zr,zi,ba,
    bx];field_simp;ring)
 have f:2*(bF p (bp (bx p))+bF p (-bp (bx p))) =ba (n+q3^2+5*(9:Zp p)⁻¹*hm):=by
  rw[cJ hp hp3 u (bp (bx p)) q,hl3ih,show (2:K3 p)=ba 2 from rfl,←bw,←mA,mul_inv_cancel₀ d,oM]
 have b:∀ c:Zp p,(ba c)^p=ba c:=fun c=> by
  rw[←cc,ZMod.pow_card]
 have h4:u3 = -3*(2:Zp p)⁻¹*n+(18:Zp p)⁻¹*hm+2*q2^2+q2*q3 -11*(4:Zp p)⁻¹*q3^2:=by
  set y:K3 p:=ba ((3:Zp p)⁻¹)
  have h5:y^2=ba (bf p (1/9:Q)):=by
   rw[←cc,oD,b0 hp (by simpa using G hp 9) (by simpa[one_div] using v),
    show bf p (9:Q)=9 by simpa using bm p 9,sq,←vM,show (3:Zp p)*3=9 by norm_num]
  have he:=dN hp hp3 h2 v (bx p) y w h5;have r:bZ y:=cv hp (iN o)
  have g:bZ (-y):=by
   rw[show -y=ba (-(3:Zp p)⁻¹) from K3.ext rfl (by simp[y,ba,ni])];exact cv hp (z8 (iN o))
  have k:bZ (1-y):=by
   change bW _≠0;dsimp[y,bW,ba,sr,si,er,oi]
   field_simp;intro h0;exact mN d d (by linear_combination h0)
  have h:bZ (1 - -y):=by
   change bW _≠0;dsimp[y,bW,ba,sr,si,nr,ni,er,oi];field_simp;intro h0
   exact mN (mN d d) (mN d d) (by linear_combination h0)
  have h6:bp y=3:=bM hp r (by
   rw[←cW,←bw,inv_mul_cancel₀ o,fv])
  have x:bp (-y) = -3:=bM hp g (by
   rw[←cW,show -y=ba (-(3:Zp p)⁻¹) from K3.ext rfl (by simp[y,ba,ni]),
    show -ba (3:Zp p)=ba (-3) from K3.ext rfl (by simp[ba,ni]),
    ←bw]
   congr 1;field_simp)
  have l:bp (y-1)=ba (-3*(2:Zp p)⁻¹) :=bM hp (by
   change bW _≠0;dsimp[y,bW,ba,sr,si,er,oi]
   field_simp;intro h0;exact mN d d (by linear_combination h0))
   (K3.ext (by
    dsimp[ar,ai,sr,si,nr,ni,mr,mi,er,oi,zr,zi,y,ba]
    field_simp;ring)
    (by
     dsimp[ar,ai,sr,si,nr,ni,mr,mi,er,oi,zr,zi,y,ba]
     field_simp;ring))
  have i:bp (-y-1)=ba (-3*(4:Zp p)⁻¹) :=bM hp (by
   change bW _≠0;dsimp[y,bW,ba,sr,si,nr,ni,er,oi];field_simp;intro h0
   exact mN (mN d d) (mN d d) (by linear_combination h0))
   (by
    apply K3.ext<;> (
     dsimp[y,ba,mr,mi,sr,si,nr,ni,er,oi]
     rw[show (4:Zp p)=2*2 by norm_num];field_simp;ring))
  have h7:y*(1-bx p)*bp (y-1) = -bs p:=by
   rw[l];apply K3.ext<;>(
    dsimp[ar,ai,sr,si,nr,ni,mr,mi,er,oi,zr,zi,y,ba,bx,
     bs];field_simp;ring)
  have h8:y*(1 - -bx p)*bp (y-1) = -bO p:=by
   rw[l];apply K3.ext<;>(
    dsimp[ar,ai,sr,si,nr,ni,mr,mi,er,oi,zr,zi,y,ba,bx,
     bO];field_simp;ring)
  have h9 : -y*(1-bx p)*bp (-y-1)=ba ((2:Zp p)⁻¹)*bs p:=by
   rw[i];apply K3.ext<;>(
    dsimp[ar,ai,sr,si,nr,ni,mr,mi,er,oi,zr,zi,y,ba,bx,
     bs];rw[show (4:Zp p)=2*2 by norm_num];field_simp;ring)
  have hB : -y*(1 - -bx p)*bp (-y-1)=ba ((2:Zp p)⁻¹)*bO p:=by
   rw[i];apply K3.ext<;>(
    dsimp[ar,ai,sr,si,nr,ni,mr,mi,er,oi,zr,zi,y,ba,bx,
     bO];rw[show (4:Zp p)=2*2 by norm_num];field_simp;ring)
  have hC:bx p*y = -bp (bx p):=by
   rw[hali_eq];apply K3.ext<;> (dsimp[y,bx,ba,nr,ni,mr,mi];ring)
  have hD:y^p=y:=b _;have z:(-y)^p = -y:=by simpa[y,←dn] using b (-(3:Zp p)⁻¹)
  have h1:(1-y)^p=ba (2*(3:Zp p)⁻¹):=by
   rw[show 1-y=ba (2*(3:Zp p)⁻¹) from K3.ext (by dsimp[y,ba,sr,er];field_simp;ring)
    (by dsimp[y,ba,si,oi];ring)]
   exact b _
  have s:(1 - -y)^p=ba (4*(3:Zp p)⁻¹):=by
   rw[show 1 - -y=ba (4*(3:Zp p)⁻¹) from K3.ext
    (by dsimp[y,ba,sr,nr,er];field_simp;ring)
    (by dsimp[y,ba,si,ni,oi];ring)]
   exact b _
  rw[cz hp hp3 (bx p) y r k,cz hp hp3 (bx p) (-y) g h,
   cz hp hp3 (-bx p) y r k,cz hp hp3 (-bx p) (-y) g h,
   h7,h8,h9,hB,h6,x,hD,z,h1,s,hC,neg_neg,
   show (1-(3:K3 p)) = -2 by norm_num,show (1-(-3:K3 p))=4 by norm_num,
   show (-y*(bF p (-2)+bF p (1-bx p))+cw p y*cw p (bx p) -ba (2*(3:Zp p)⁻¹)*bF p (-bs p) +
    (y*(bF p 4+bF p (1-bx p))+cw p (-y)*cw p (bx p) -
     ba (4*(3:Zp p)⁻¹)*bF p (ba ((2:Zp p)⁻¹)*bs p))) +
    (-y*(bF p (-2)+bF p (1 - -bx p))+cw p y*cw p (-bx p) -ba (2*(3:Zp p)⁻¹)*bF p (-bO p) +
    (y*(bF p 4+bF p (1 - -bx p))+cw p (-y)*cw p (-bx p) -
     ba (4*(3:Zp p)⁻¹)*bF p (ba ((2:Zp p)⁻¹)*bO p))) +
    2*(bF p (-bp (bx p))+bF p (- -bp (bx p))) =
    2*y*(bF p 4-bF p (-2))+(cw p y+cw p (-y)) *(cw p (bx p)+cw p (-bx p)) -
     ba (2*(3:Zp p)⁻¹)*(bF p (-bs p)+bF p (-bO p)) -
     ba (4*(3:Zp p)⁻¹)*(bF p (ba ((2:Zp p)⁻¹)*bs p) +bF p (ba ((2:Zp p)⁻¹)*bO p)) +
     2*(bF p (bp (bx p))+bF p (-bp (bx p))) by
      rw[neg_neg];ring,
   hl2_4,hl2_m2,hl1_3i,show -y=ba (-(3:Zp p)⁻¹) from
    K3.ext rfl (by simp[y,ba,ni]),hl1_m3i,hl1_al,hl1_mal,
   hl2_mw6,hl2_mw6i,hs_hw6,f] at he
  have j:=cG K3.re he;rw[show (2:K3 p)=ba 2 from cs.symm] at j
  dsimp[y,ba,ar,sr,nr,mr,ai,si,ni,mi] at j
  dsimp only[u3];change bf p _=_ at j;rw[j];dsimp only[q2,q3,hm,n]
  rw[show (4:Zp p)=2*2 by norm_num,show (6:Zp p)=2*3 by norm_num,
   show (8:Zp p)=2*2*2 by norm_num,show (9:Zp p)=3*3 by norm_num,
   show (12:Zp p)=2*2*3 by norm_num,show (18:Zp p)=2*(3*3) by norm_num]
  field_simp;ring
 exact h4
private lemma fx {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
 bf p (∑ m∈Icc 1 ((p-1)/2),(-(1/3:Q))^m/(m:Q)*bk m 9) =
 3*(2:Zp p)⁻¹*(bF p 3).re+3*(2:Zp p)⁻¹*bf p (H2 (p/3)) + 2*bf p (fQ p 2)^2 -
 3*bf p (fQ p 2)*bf p (fQ p 3) + 9*(4:Zp p)⁻¹*bf p (fQ p 3)^2 := by
 let N:=(p-1)/2;let q2:=bf p (fQ p 2);let q3:=bf p (fQ p 3);let hm:=bf p (H2 (p/3))
 let l:=(bF p 3).re;let u4:=bf p (∑ m∈Icc 1 N,(-(1/3:Q))^m/(m:Q)*bk m 9);let _:Fact p.Prime:=⟨hp⟩
 have e:(2:Zp p)≠0 :=bh (eR hp3);have f:¬(p∣3):=ey hp3;have h3z:(3:Zp p)≠0:=bh f
 have w:bq p (-3:Q):=bj hp (-3);have o:bq p (-(1/3:Q)):=by simpa[one_div] using bl (bb hp f)
 rcases cQ hp hp3 with ⟨_,_,hali_eq,_,_,_,_,_,_⟩
 rcases cK hp hp3 with
  ⟨hl1_m1,_,hl1_3,hl1_m3,hl1_3i,hl1_m3i,_,_,_,_,hl1_al,hl1_mal,hl1_alis⟩
 rcases cf hp hp3 with
  ⟨hl2_m1,hl2_2,hl2_3,hl2_m2,hl2_m3,hl2_4,hl2_mw6,hl2_mw6i,_,hl2_1pw6,hl2_1pw6i,hA⟩
 rcases cd hp hp3 with ⟨_,_,hl3ih,hl3h,_,_⟩
 rcases dQ hp hp3 with ⟨hs_1mali,hs_hw6,hs_1mhw6,hs_i1pw6⟩
 have q:(bx p)^2=ba (bf p (-3:Q)):=by rw[dt,show (-3:Q)=((-3:ℤ):Q) by norm_num,bT];push_cast;rfl
 have n:(bp (bx p))^2=ba (bf p (-(1/3:Q))):=by
  have x:bq p ((3:Q)⁻¹):=by simpa using bb hp f
  rw[oD,b6,b0 hp (by simpa using G hp 3) x,show bf p (3:Q)=3 by simpa using bm p 3,
   hali_eq,mP,sq,sq]
  apply K3.ext<;>(
   dsimp[ar,ai,sr,si,nr,ni,mr,mi,er,oi,zr,zi,ba,
    bx];field_simp;ring)
 have h:2*(bF p (bx p)+bF p (-bx p)) =ba (-l-3*(2:Zp p)⁻¹*q3^2+5*(3:Zp p)⁻¹*hm):=by
  rw[cJ hp hp3 w (bx p) q,hl3h,show (2:K3 p)=ba 2 from rfl,←bw,←mA,mul_inv_cancel₀ e,oM]
 have d:∀ c:Zp p,(ba c)^p=ba c:=fun c=> by
  rw[←cc,ZMod.pow_card]
 have y:u4=3*(2:Zp p)⁻¹*l+3*(2:Zp p)⁻¹*hm+2*q2^2 -3*q2*q3+9*(4:Zp p)⁻¹*q3^2:=by
  have z:(3:K3 p)^2=ba (bf p (9:Q)):=by
   rw[show (9:Q)=((9:ℕ):Q) by norm_num,bm,
    show (3:K3 p)=ba 3 from K3.ext (by change (3:Zp p)=3;rfl) (by change (0:Zp p)=0;rfl),←cc]
   congr 1;norm_num
  have he:=dN hp hp3 o (G hp 9) (bp (bx p)) 3 n z;have b:(3:K3 p)=ba 3:=cW.symm
  have j:bZ (1-(3:K3 p)):=by
   rw[b,show (1:K3 p)-ba 3=ba (-2) from K3.ext
    (by change (1:Zp p)-3 = -2;norm_num) (by change (0:Zp p)-0=0;ring)]
   exact cv hp (z8 e)
  have g:bZ (1-(-3:K3 p)):=by
   rw[b,show (1:K3 p) - -ba 3=ba (2*2) from K3.ext
    (by change (1:Zp p) - -3=2*2;norm_num) (by change (0:Zp p) - -0=0;ring)]
   exact cv hp (mN e e)
  have r:bp ((3:K3 p)-1)=ba ((2:Zp p)⁻¹):=by
   have h0:(3:K3 p)-1=ba 2:=by
    rw[b];exact K3.ext (by change (3:Zp p)-1=2;norm_num) (by change (0:Zp p)-0=0;ring)
   rw[h0];exact bM hp (cv hp e) (by rw[←bw,mul_inv_cancel₀ e];rfl)
  have k:bp ((-3:K3 p)-1)=ba (-(4:Zp p)⁻¹):=by
   have s:(4:Zp p)≠0:=by rw[show (4:Zp p)=2*2 by norm_num];exact mN e e
   have t:(-3:K3 p)-1=ba (-4):=by
    rw[b];exact K3.ext (by change -(3:Zp p)-1 = -4;norm_num) (by change -(0:Zp p)-0=0;ring)
   rw[t];exact bM hp (cv hp (z8 s)) (by rw[←bw,nM,mul_inv_cancel₀ s];rfl)
  have h1:(3:K3 p)*(1-bp (bx p))*bp ((3:K3 p)-1)=1+bO p:=by
   rw[r,hali_eq,b];apply K3.ext<;>(
    dsimp[ar,ai,sr,si,nr,ni,mr,mi,er,oi,zr,zi,ba,bx,
     bO];field_simp;ring)
  have h2:(3:K3 p)*(1 - -bp (bx p))*bp ((3:K3 p)-1)=1+bs p:=by
   rw[r,hali_eq,b];apply K3.ext<;>(
    dsimp[ar,ai,sr,si,nr,ni,mr,mi,er,oi,zr,zi,ba,bx,
     bs];field_simp;ring)
  have h3:(-3:K3 p)*(1-bp (bx p))*bp ((-3:K3 p)-1) =1-ba ((2:Zp p)⁻¹)*bs p:=by
   rw[k,hali_eq,b];apply K3.ext<;> (
    dsimp[ba,bx,bs,ar,ai,sr,si,
    nr,ni,mr,mi,er,oi]
    rw[show (4:Zp p)=2*2 by norm_num];field_simp;ring)
  have h4:(-3:K3 p)*(1 - -bp (bx p))*bp ((-3:K3 p)-1) =1-ba ((2:Zp p)⁻¹)*bO p:=by
   rw[k,hali_eq,b];apply K3.ext<;> (
    dsimp[ba,bx,bO,ar,ai,sr,si,
    nr,ni,mr,mi,er,oi]
    rw[show (4:Zp p)=2*2 by norm_num];field_simp;ring)
  have h5:bp (bx p)*3 = -bx p:=by
   rw[hali_eq,b];apply K3.ext<;> (dsimp[ba,bx,nr,ni,mr,mi];field_simp;ring)
  have h6:(3:K3 p)^p=ba 3:=(by rw[b];exact d 3);have u:(-3:K3 p)^p = -ba 3:=by rw[b,←dn,d (-3),dn]
  have v:(1-(3:K3 p))^p=ba (-2):=by
   rw[b,show (1:K3 p)-ba 3=ba (-2) from K3.ext
    (by change (1:Zp p)-3 = -2;norm_num) (by change (0:Zp p)-0=0;ring)]
   exact d (-2)
  have h7:(1-(-3:K3 p))^p=ba 4:=by
   rw[b,show (1:K3 p) - -ba 3=ba 4 from K3.ext
    (by change (1:Zp p) - -3=4;norm_num) (by change (0:Zp p) - -0=0;ring)]
   exact d 4
  rw[cX hp hp3 (bp (bx p)) 3 j,cX hp hp3 (bp (bx p)) (-3) g,
   cX hp hp3 (-bp (bx p)) 3 j,cX hp hp3 (-bp (bx p)) (-3) g,
   h1,h2,h3,h4,h6,u,v,h7,h5,neg_neg,
   show (1-(3:K3 p)) = -2 by norm_num,show (1-(-3:K3 p))=4 by norm_num,
   show (bF p (-2)-bF p 3+cw p 3*cw p (bp (bx p)) -
    ba (-2)*bF p (1+bO p)-ba 3*bF p (1-bp (bx p)) +
    (bF p 4-bF p (-3)+cw p (-3)*cw p (bp (bx p)) -ba 4*bF p (1-ba ((2:Zp p)⁻¹)*bs p) -
     -ba 3*bF p (1-bp (bx p)))) +
    (bF p (-2)-bF p 3+cw p 3*cw p (-bp (bx p)) -
     ba (-2)*bF p (1+bs p)-ba 3*bF p (1 - -bp (bx p)) +
    (bF p 4-bF p (-3)+cw p (-3)*cw p (-bp (bx p)) -ba 4*bF p (1-ba ((2:Zp p)⁻¹)*bO p) -
     -ba 3*bF p (1 - -bp (bx p)))) +
    2*(bF p (-bx p)+bF p (bx p)) =
    2*(bF p (-2)-bF p 3+bF p 4-bF p (-3)) +
     (cw p 3+cw p (-3))*(cw p (bp (bx p))+cw p (-bp (bx p))) -
     ba (-2)*(bF p (1+bO p)+bF p (1+bs p)) -
     ba 4*(bF p (1-ba ((2:Zp p)⁻¹)*bs p) +bF p (1-ba ((2:Zp p)⁻¹)*bO p)) +
     2*(bF p (bx p)+bF p (-bx p)) by ring,
   hl2_m2,hl2_3,hl2_4,hl2_m3,hl1_3,hl1_m3,hl1_alis,hl2_1pw6,hl2_1pw6i,
   hs_1mhw6,hl3h,hl3ih,h] at he
  have i:=cG K3.re he;rw[show (2:K3 p)=ba 2 from cs.symm] at i
  dsimp[ba,ar,sr,nr,mr] at i
  dsimp only[u4];change bf p _=_ at i;rw[i];dsimp only[q2,q3,hm,l]
  rw[show (4:Zp p)=2*2 by norm_num,show (6:Zp p)=2*3 by norm_num,
   show (8:Zp p)=2*2*2 by norm_num,show (9:Zp p)=3*3 by norm_num,
   show (12:Zp p)=2*2*3 by norm_num,
   show (16:Zp p)=2*2*2*2 by norm_num]
  field_simp;ring
 exact y
private lemma fo {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    let N := (p - 1) / 2
    let q2 := bf p (fQ p 2)
    let q3 := bf p (fQ p 3)
    let hm := bf p (H2 (p / 3))
    let l23 := (bF p 3).re
    let u1 := bf p (∑ m ∈ Icc 1 N, (-(1 / 3 : Q)) ^ m / (m : Q) * H m)
    let u3 := bf p (∑ m ∈ Icc 1 N, (-3 : Q) ^ m / (m : Q) * bk m (1 / 9 : Q))
    let u4 := bf p (∑ m ∈ Icc 1 N, (-(1 / 3 : Q)) ^ m / (m : Q) * bk m 9)
    u1 = l23 + (3 : Zp p)⁻¹ * hm + 2 * q2 ^ 2 - 2 * q2 * q3 + 3 * (2 : Zp p)⁻¹ * q3 ^ 2 ∧
    u3 = -3 * (2 : Zp p)⁻¹ * l23 + (18 : Zp p)⁻¹ * hm + 2 * q2 ^ 2 + q2 * q3 -
      11 * (4 : Zp p)⁻¹ * q3 ^ 2 ∧
    u4 = 3 * (2 : Zp p)⁻¹ * l23 + 3 * (2 : Zp p)⁻¹ * hm + 2 * q2 ^ 2 - 3 * q2 * q3 +
      9 * (4 : Zp p)⁻¹ * q3 ^ 2 :=
  ⟨ft hp hp3,fw hp hp3,fx hp hp3⟩
private lemma dP {p k : ℕ} (hp : p.Prime) (hk : k ≤ (p - 1) / 2) :
    ¬(p ∣ choose (2 * k) k) := fun hd =>
  (hp.dvd_factorial.mp (by
    rcases hd with ⟨c, hc⟩
    refine ⟨c * factorial k * factorial k, ?_⟩
    have h := cF (by omega : k ≤ 2 * k)
    rw [show 2 * k - k = k by omega, hc] at h; linarith [show p * c * k.factorial * k.factorial =
      p * (c * k.factorial * k.factorial) by ring])).not_gt
    (by have := hp.two_le; omega)
private lemma eG {p r : ℕ} (hp : p.Prime) {x y : Q}
    (h : RC p (r + 1) ((p : Q) * x) ((p : Q) * y)) : RC p r x y :=
  c2 hp h
private lemma b4 {p r : ℕ} (hp : p.Prime) {x1 y1 x2 y2 : Q}
    (hx1 : bq p x1) (_ : bq p y1) (_ : bq p x2) (hy2 : bq p y2)
    (h1 : RC p r x1 y1) (h2 : RC p r x2 y2) :
    RC p r (x1 * x2) (y1 * y2) := dg hp hx1 hy2 h1 h2
private lemma ds (n : ℕ) (f : ℕ → Q) : (∑ k∈range (n+2),(-4:Q)^k*(choose (n+1) k:Q)*f k) -
 (-3:Q)*(∑ k∈range (n+1),(-4:Q)^k*(choose n k:Q)*f k) = -4*∑ k∈range (n+1),
 (-4:Q)^k*(choose n k:Q)*(f (k+1)-f k) := by
 have h1:∑ k∈range (n+2),(-4:Q)^k*(choose (n+1) k:Q)*f k =f 0+∑ k∈range (n+1),
  (-4:Q)^(k+1)*((choose n k:Q)+(choose n (k+1):Q))*f (k+1):=by
  rw[sP];simp[Nat.choose_succ_succ,add_comm]
 have h2:∑ k∈range (n+1),(-4:Q)^(k+1)*(choose n (k+1):Q)*f (k+1) =
  (∑ k∈range (n+1),(-4:Q)^k*(choose n k:Q)*f k)-f 0:=by
  have hs:∑ k∈range (n+2),(-4:Q)^k*(choose n k:Q)*f k =(∑ k∈range (n+1),
   (-4:Q)^(k+1)*(choose n (k+1):Q)*f (k+1))+f 0:=by
   simpa using sP (fun k=>(-4:Q)^k*(choose n k:Q) *f k) (n+1)
  rw[sR,cD,cZ,m0,zM,a0] at hs;linarith
 have b:∑ k∈range (n+1),(-4:Q)^(k+1)*((choose n k:Q)+(choose n (k+1):Q))*f (k+1) =
  (∑ k∈range (n+1),(-4:Q)^(k+1)*(choose n k:Q)*f (k+1)) +∑ k∈range (n+1),
   (-4:Q)^(k+1)*(choose n (k+1):Q)*f (k+1):=by
  rw[←sA];refine sC rfl fun k _=> by ring
 rw[h1,b,h2,mS,mS]
 have h3:(∑ k∈range (n+1),(-4:Q)^(k+1)*(choose n k:Q)*f (k+1)) +
  (∑ k∈range (n+1),(-4:Q)^k*(choose n k:Q)*f k) -
  ∑ k∈range (n+1),(-3:Q)*((-4:Q)^k*(choose n k:Q)*f k) =
  ∑ k∈range (n+1),(-4:Q)*((-4:Q)^k*(choose n k:Q)*(f (k+1)-f k)):=by
  rw[←sA,←sB];refine sC rfl fun k _=> by rw[pS];ring
 linarith
private lemma eh (n : ℕ) (z : Q) :
 -4*∑ k∈range (n+1),(-4:Q)^k*(choose n k:Q) * (z^(k+1)/((k:Q)+1)) =
 ((1-4*z)^(n+1)-1)/((n:Q)+1) := by
 have e:(n:Q)+1≠0:=by positivity
 have c:∑ k∈range (n+1),((n:Q)+1)*((-4:Q)*((-4:Q)^k*(choose n k:Q) *(z^(k+1)/((k:Q)+1)))) =
  ∑ k∈range (n+1),(choose (n+1) (k+1):Q)*(-4*z)^(k+1):=by
  refine sC rfl fun k _ => ?_
  have f:(k:Q)+1≠0:=by positivity
  have hc:((n:Q)+1)*(choose n k:Q) =((k:Q)+1)*(choose (n+1) (k+1):Q):=by
   have h0:=mC n k;rw[mK _ (k+1)] at h0;exact_mod_cast h0
  field_simp;rw[show (-(4*z))^(k+1)=(-4:Q)^(k+1)*z^(k+1) by
   rw[←mP];congr 1;ring,
   pS (-4:Q) k]
  linear_combination (-((-4:Q)^k*4*z^(k+1)))*hc
 have d:(1-4*z)^(n+1) =1+∑ k∈range (n+1),(choose (n+1) (k+1):Q)*(-4*z)^(k+1):=by
  rw[show (1:Q)-4*z = -4*z+1 by ring,add_pow,sP (fun k=>(-4*z)^k*1^(n+1-k) *
   (choose (n+1) k:Q)) (n+1)]
  simp[add_comm,mul_comm]
 rw[eq_div_iff e,mK _ ((n:Q)+1),←mA,show ((n:Q)+1)*(-4:Q) = -4*((n:Q)+1) by ring,mS]
 have b:∑ x∈range (n+1),-4*((n:Q)+1) *((-4:Q)^x*(choose n x:Q)*(z^(x+1)/((x:Q)+1))) =
  ∑ k∈range (n+1),((n:Q)+1)*(-4*((-4:Q)^k*(choose n k:Q) *(z^(k+1)/((k:Q)+1)))) :=
  sC rfl fun k _=> by ring
 rw[b,c,d];ring
private lemma ek (n : ℕ) :
 (∑ k∈range (n+1),(-4:Q)^k*(choose n k:Q)*H k = (-3:Q)^n*(H n-bk n (-(1/3:Q)))) ∧
 (∑ k∈range (n+1),(-4:Q)^k*(choose n k:Q)*bk k (-2) =
 (-3:Q)^n*(bk n (-3)-bk n (-(1/3:Q)))) ∧
 (∑ k∈range (n+1),(-4:Q)^k*(choose n k:Q)*bL k (-2) = (-3:Q)^n*∑ m∈Icc 1 n,
 (-(1/3:Q))^m/(m:Q)*(bk m 9-H m)) ∧
 (∑ k∈range (n+1),(-4:Q)^k*(choose n k:Q)*(H k*bk k (-2)) = (-3:Q)^n*∑ m∈Icc 1 n,
 ((-3:Q)^m/(m:Q)*(H m-bk m (1/9:Q)) - (-(1/3:Q))^m/(m:Q)*(bk m 9-H m) +
 1/(m:Q)*(bk m (-3)-bk m (-(1/3:Q))))) := by
 have b:∀ k (z:Q),bk (k+1) z-bk k z=z^(k+1)/((k:Q)+1) :=
  fun k z=> by unfold bk;rw[sT (by omega)];push_cast;ring
 have c:∀ k (z:Q),bL (k+1) z-bL k z =z^(k+1)/((k:Q)+1)^2:=fun k z=> by
  unfold bL;rw[sT (by omega)];push_cast;ring
 have r:∀ m,∑ k∈range (m+1),(-4:Q)^k*(choose m k:Q)*H k =(-3:Q)^m*(H m-bk m (-(1/3:Q))):=fun m=> by
  induction m with
  | zero=> simp[bk]
  | succ m ih =>
   have hd:=ds m H
   have hr : -4*∑ k∈range (m+1),(-4:Q)^k*(choose m k:Q) *
    (H (k+1)-H k)=((-3:Q)^(m+1)-1)/((m:Q)+1):=by
    have hb:=eh m 1;norm_num at hb;simpa[ci] using hb
   have hs:=b m (-(1/3:Q));have i:(-3:Q)^(m+1)*(-(1/3:Q))^(m+1)=1:=by rw[←mP];norm_num
   rw[ih,hr] at hd
   have hgoal:(∑ k∈range (m+2),(-4:Q)^k*(choose (m+1) k:Q)*H k) =
    (-3:Q)*((-3:Q)^m*(H m-bk m (-(1/3:Q)))) +((-3:Q)^(m+1)-1)/((m:Q)+1):=by linarith
   rw[hgoal,ci m,show bk (m+1) (-(1/3:Q))=bk m (-(1/3:Q)) +
    (-(1/3:Q))^(m+1)/((m:Q)+1) by linarith,pS (-3:Q) m]
   have hm1:(m:Q)+1≠0:=by positivity
   field_simp;rw[show (-3:Q)^(m+1) = -3*(-3:Q)^m by rw[pS];ring] at i
   linarith [i]
 have l:∀ m,∑ k∈range (m+1),(-4:Q)^k*(choose m k:Q)*bk k (-2) =
  (-3:Q)^m*(bk m (-3)-bk m (-(1/3:Q))):=fun m=> by
  induction m with
  | zero=> simp[bk]
  | succ m ih =>
   have hd:=ds m (fun k=> bk k (-2))
   have hr : -4*∑ k∈range (m+1),(-4:Q)^k*(choose m k:Q) *
    (bk (k+1) (-2)-bk k (-2))=((9:Q)^(m+1)-1)/((m:Q)+1):=by
    have hb:=eh m (-2);rw[show (1:Q)-4 * -2=9 by norm_num] at hb;simpa[b] using hb
   rw[ih,hr] at hd
   have hgoal:∑ k∈range (m+2),(-4:Q)^k*(choose (m+1) k:Q)*bk k (-2) =
    (-3:Q)*((-3:Q)^m*(bk m (-3)-bk m (-(1/3:Q)))) +((9:Q)^(m+1)-1)/((m:Q)+1):=by linarith
   rw[hgoal,show bk (m+1) (-3)=bk m (-3)+(-3:Q)^(m+1)/((m:Q)+1) by
    linarith [b m (-3)],
    show bk (m+1) (-(1/3:Q))=bk m (-(1/3:Q)) +
     (-(1/3:Q))^(m+1)/((m:Q)+1) by linarith [b m (-(1/3:Q))]]
   have hp1:(-3:Q)^(m+1)*(-3:Q)^(m+1)=(9:Q)^(m+1):=by rw[←mP];norm_num
   have hp2:(-3:Q)^(m+1)*(-(1/3:Q))^(m+1)=1:=(by rw[←mP];norm_num);have hm1:(m:Q)+1≠0:=by positivity
   field_simp;rw[show (-3:Q)^(m+1) = -3*(-3:Q)^m by rw[pS];ring] at hp1 hp2 ⊢
   linarith [hp1,hp2]
 have s:∀ m,∑ k∈range (m+1),(-4:Q)^k*(choose m k:Q)*bL k (-2) =(-3:Q)^m*∑ j∈Icc 1 m,
  (-(1/3:Q))^j/(j:Q)*(bk j 9-H j):=fun m=> by
  induction m with
  | zero=> simp[bL]
  | succ m ih =>
   have hd:=ds m (fun k=> bL k (-2))
   have hr : -4*∑ k∈range (m+1),(-4:Q)^k*(choose m k:Q) *(bL (k+1) (-2)-bL k (-2)) =
    (bk (m+1) 9-H (m+1))/((m:Q)+1):=by
    have hm1:(m:Q)+1≠0:=by positivity
    have o:((m:Q)+1)*(-4*∑ k∈range (m+1),(-4:Q)^k*(choose m k:Q)*(bL (k+1) (-2)-bL k (-2))) =
     ∑ d∈Icc 1 (m+1),(8:Q)^d*(choose (m+1) d:Q)/(d:Q):=by
     rw[←mA,mS]
     refine sJ (fun k _=> k+1) (fun k hk=> z2 ⟨by omega,by have:=z3 hk;omega⟩)
      (fun _ _ _ _ h=> by omega)
      (fun d hd=>⟨d-1,z4 (by have:=z1 hd;omega),by have:=z1 hd;omega⟩)
      (fun k _=> by
       rw[c k (-2)];have hk1:(k:Q)+1≠0:=by positivity
       have hc:((m:Q)+1)*(choose m k:Q) =((k:Q)+1)*(choose (m+1) (k+1):Q):=by
        have h0:=mC m k;rw[mK _ (k+1)] at h0;exact_mod_cast h0
       have h8:(8:Q)^(k+1)=(-4:Q)^(k+1)*(-2:Q)^(k+1):=by rw[←mP];norm_num
       push_cast;rw[h8,pS (-4:Q) k];field_simp
       linear_combination -hc)
    rw[da (m+1) 8,show (1:Q)+8=9 by norm_num] at o
    have hs9:∑ j∈Icc 1 (m+1),((9:Q)^j-1)/(j:Q) =bk (m+1) 9-H (m+1):=by
     unfold bk;rw[cj,←sB];exact sC rfl fun j _=> by ring
    rw[hs9] at o;rw[eq_div_iff hm1];linarith
   rw[ih,hr] at hd;rw[sT (by omega)];have hp2:(-3:Q)^(m+1)*(-(1/3:Q))^(m+1)=1:=by rw[←mP];norm_num
   have hm1:(m:Q)+1≠0:=by positivity
   push_cast;rw[mL,show (-3:Q)^(m+1)*((-(1/3:Q))^(m+1) /((m:Q)+1)*(bk (m+1) 9-H (m+1))) =
    (bk (m+1) 9-H (m+1))/((m:Q)+1) by
     field_simp;linear_combination (bk (m+1) 9-H (m+1))*hp2,
    pS (-3:Q) m]
   linarith
 have t:∀ m,∑ k∈range (m+1),(-4:Q)^k*(choose m k:Q)*(H k*bk k (-2)) =(-3:Q)^m*∑ j∈Icc 1 m,
  ((-3:Q)^j/(j:Q)*(H j-bk j (1/9:Q)) -(-(1/3:Q))^j/(j:Q)*(bk j 9-H j) +
   1/(j:Q)*(bk j (-3)-bk j (-(1/3:Q)))):=fun m=> by
  have p:∀ m,∑ k∈range (m+1),(8:Q)^k*(choose m k:Q)*H k =(9:Q)^m*(H m-bk m (1/9:Q)):=fun m=> by
   induction m with
   | zero=> simp[bk]
   | succ m ih =>
    have g:(∑ k∈range (m+2),(8:Q)^k*(choose (m+1) k:Q)*H k) -
     9*(∑ k∈range (m+1),(8:Q)^k*(choose m k:Q)*H k) =
     8*∑ k∈range (m+1),(8:Q)^k*(choose m k:Q)/((k:Q)+1):=by
     have ha:=sP (fun k=>(8:Q)^k*(choose (m+1) k:Q)*H k) (m+1)
     have hb:=sP (fun k=>(8:Q)^k*(choose m k:Q)*H k) (m+1);rw[sR,cD] at hb
     simp only[cZ,zM,a0,dX,m0] at hb;simp only[dX,m0,a0,cS,cA,ci] at ha
     rw[ha,show (∑ k∈range (m+1),(8:Q)^(k+1) *((choose m k:Q)+(choose m (k+1):Q)) *
      (H k+1/((k:Q)+1))) =
      (∑ k∈range (m+1),(8:Q)^(k+1)*(choose m k:Q)*H k) +(∑ k∈range (m+1),
       (8:Q)^(k+1)*(choose m (k+1):Q)*H k) +
       (∑ k∈range (m+1),(8:Q)^(k+1)*(choose m k:Q)/((k:Q)+1)) +
       (∑ k∈range (m+1),(8:Q)^(k+1)*(choose m (k+1):Q)/((k:Q)+1)) by
      simp only[←sA]
      exact sC rfl fun k _=> by ring]
     have hc:(∑ k∈range (m+1),(8:Q)^(k+1)*(choose m (k+1):Q)*(H k+1/((k:Q)+1))) =
      ∑ k∈range (m+1),(8:Q)^k*(choose m k:Q)*H k:=by
      simp_rw[←ci];have h0:=sP (fun k=>(8:Q)^k*(choose m k:Q)*H k) (m+1);rw[sR,cD] at h0
      simp only[dX,m0,a0,cZ,zM] at h0;exact h0.symm
     have hd':(∑ k∈range (m+1),(8:Q)^(k+1)*(choose m (k+1):Q)*H k) +(∑ k∈range (m+1),
      (8:Q)^(k+1)*(choose m (k+1):Q)/((k:Q)+1)) =
      ∑ k∈range (m+1),(8:Q)^k*(choose m k:Q)*H k:=by
      rw[←hc,←sA];exact sC rfl fun k _=> by ring
     have he:(∑ k∈range (m+1),(8:Q)^(k+1)*(choose m k:Q)*H k) =
      8*∑ k∈range (m+1),(8:Q)^k*(choose m k:Q)*H k:=by
      rw[mS];exact sC rfl fun k _=> by rw[pS];ring
     have hf:(∑ k∈range (m+1),(8:Q)^(k+1)*(choose m k:Q)/((k:Q)+1)) =8*∑ k∈range (m+1),
      (8:Q)^k*(choose m k:Q)/((k:Q)+1):=by
      rw[mS];exact sC rfl fun k _=> by rw[pS];ring
     linarith
    have u:8*∑ k∈range (m+1),(8:Q)^k*(choose m k:Q)/((k:Q)+1) =((9:Q)^(m+1)-1)/((m:Q)+1):=by
     have hm1:(m:Q)+1≠0:=by positivity
     rw[eq_div_iff hm1,show (9:Q)^(m+1)-1=(8+1:Q)^(m+1)-1 by norm_num,
      add_pow,sP (fun k=>(8:Q)^k*1^(m+1-k) *(choose (m+1) k:Q)) (m+1)]
     simp only[pZ,oW,m1,cR,cO,add_sub_cancel_right];rw[mK _ ((m:Q)+1),←mA,mS]
     refine sC rfl fun k _ => ?_
     have hk1:(k:Q)+1≠0:=by positivity
     have hc:((m:Q)+1)*(choose m k:Q) =((k:Q)+1)*(choose (m+1) (k+1):Q):=by
      have h0:=mC m k;rw[mK _ (k+1)] at h0;exact_mod_cast h0
     rw[pS (8:Q) k];field_simp;rw[hc]
    rw[ih,u] at g;have hm1:(m:Q)+1≠0:=by positivity
    have v:(9:Q)^(m+1)*(1/9:Q)^(m+1)=1:=(by rw[←mP];norm_num);have hs9:=b m (1/9:Q)
    have q:∑ k∈range (m+2),(8:Q)^k*(choose (m+1) k:Q)*H k =9*((9:Q)^m*(H m-bk m (1/9:Q))) +
     ((9:Q)^(m+1)-1)/((m:Q)+1):=by linarith
    rw[q,ci m,show bk (m+1) (1/9:Q)=bk m (1/9:Q) +(1/9:Q)^(m+1)/((m:Q)+1) by linarith]
    field_simp;rw[show 9*(9:Q)^m=(9:Q)^(m+1) by rw[pS];ring]
    linarith [v]
  induction m with
  | zero=> simp[bk]
  | succ m ih =>
   have hd:=ds m (fun k=> H k*bk k (-2));have hm1:(m:Q)+1≠0:=by positivity
   have f : -4*∑ k∈range (m+1),(-4:Q)^k*(choose m k:Q) *(H (k+1)*bk (k+1) (-2)-H k*bk k (-2)) =
    (1/((m:Q)+1)) *((∑ k∈range (m+2),(8:Q)^k*(choose (m+1) k:Q)*H k) +(∑ k∈range (m+2),
     (-4:Q)^k*(choose (m+1) k:Q)*bk k (-2)) -
     (bk (m+1) 9-H (m+1))):=by
    have w:∑ k∈range (m+2),(8:Q)^k*(choose (m+1) k:Q)*H k =∑ k∈range (m+1),
     ((m:Q)+1)*(-4*((-4:Q)^k*(choose m k:Q) *(H (k+1)*((-2:Q)^(k+1)/((k:Q)+1))))):=by
     rw[sP];simp only[dX,m0,a0];refine sC rfl fun k _ => ?_
     have hk1:(k:Q)+1≠0:=by positivity
     have hc:((m:Q)+1)*(choose m k:Q) =((k:Q)+1)*(choose (m+1) (k+1):Q):=by
      have h0:=mC m k;rw[mK _ (k+1)] at h0;exact_mod_cast h0
     rw[show (8:Q)^(k+1)=(-4:Q)*(-4:Q)^k*(-2:Q)^(k+1) by
      rw[show (8:Q)=(-4)*(-2) by norm_num,mP,pS];ring]
     field_simp;linear_combination H (k+1)*hc
    have x:∑ k∈range (m+2),(-4:Q)^k*(choose (m+1) k:Q)*bk k (-2) =∑ k∈range (m+1),
     ((m:Q)+1)*(-4*((-4:Q)^k*(choose m k:Q) *(bk (k+1) (-2)/((k:Q)+1)))):=by
     rw[sP];have y:bk 0 (-2)=0:=by simp[bk]
     rw[y,m0,a0];refine sC rfl fun k _ => ?_
     have hk1:(k:Q)+1≠0:=by positivity
     have hc:((m:Q)+1)*(choose m k:Q) =((k:Q)+1)*(choose (m+1) (k+1):Q):=by
      have h0:=mC m k;rw[mK _ (k+1)] at h0;exact_mod_cast h0
     rw[pS (-4:Q) k];field_simp;linear_combination bk (k+1) (-2)*hc
    have h1:bk (m+1) 9-H (m+1) =∑ k∈range (m+1),((m:Q)+1)*(-4*((-4:Q)^k*(choose m k:Q) *
     ((-2:Q)^(k+1)/((k:Q)+1)^2))):=by
     have hs9:bk (m+1) 9-H (m+1) =∑ d∈Icc 1 (m+1),(8:Q)^d*(choose (m+1) d:Q)/(d:Q):=by
      rw[da (m+1) 8,show (1:Q)+8=9 by norm_num];unfold bk;rw[cj,←sB];exact sC rfl fun j _=> by ring
     rw[hs9];symm
     refine sJ (fun k _=> k+1) (fun k hk=> z2 ⟨by omega,by have:=z3 hk;omega⟩)
      (fun _ _ _ _ h=> by omega)
      (fun d hd=>⟨d-1,z4 (by have:=z1 hd;omega),by have:=z1 hd;omega⟩)
      (fun k _=> by
       have hk1:(k:Q)+1≠0:=by positivity
       have hc:((m:Q)+1)*(choose m k:Q) =((k:Q)+1)*(choose (m+1) (k+1):Q):=by
        have h0:=mC m k;rw[mK _ (k+1)] at h0;exact_mod_cast h0
       push_cast
       rw[show (8:Q)^(k+1)=(-4:Q)*(-4:Q)^k*(-2:Q)^(k+1) by
        rw[show (8:Q)=(-4)*(-2) by norm_num,mP,pS];ring]
       field_simp;rw[hc])
    rw[w,x,h1,oD,eq_comm,inv_mul_eq_iff_eq_mul₀ hm1,←sA,←sB,mS,mS]
    refine sC rfl fun k _=> by
     have hk1:(k:Q)+1≠0:=by positivity
     rw[ci k,show bk (k+1) (-2)=bk k (-2) +(-2:Q)^(k+1)/((k:Q)+1) by linarith [b k (-2)]]
     field_simp;ring
   rw[p (m+1),l (m+1)] at f;rw[ih,f] at hd;rw[sT (by omega),mL]
   have hp1:(-3:Q)^(m+1)*(-3:Q)^(m+1)=(9:Q)^(m+1):=by rw[←mP];norm_num
   have hp2:(-3:Q)^(m+1)*(-(1/3:Q))^(m+1)=1:=by rw[←mP];norm_num
   have e:(-3:Q)^(m+1) *((-3:Q)^(m+1)/((m+1:ℕ):Q)*(H (m+1)-bk (m+1) (1/9:Q)) -
    (-(1/3:Q))^(m+1)/((m+1:ℕ):Q)*(bk (m+1) 9-H (m+1)) +
    1/((m+1:ℕ):Q)*(bk (m+1) (-3)-bk (m+1) (-(1/3:Q)))) =
    1/((m:Q)+1) *((9:Q)^(m+1)*(H (m+1)-bk (m+1) (1/9:Q)) +
     (-3:Q)^(m+1)*(bk (m+1) (-3)-bk (m+1) (-(1/3:Q))) -
     (bk (m+1) 9-H (m+1))):=by
    push_cast;field_simp;linear_combination (H (m+1)-bk (m+1) (1/9:Q))*hp1 -(bk (m+1) 9-H (m+1))*hp2
   rw[show ((m+1:ℕ):Q)=(m:Q)+1 by push_cast;ring] at e ⊢
   have hd':∑ k∈range (m+2),(-4:Q)^k*(choose (m+1) k:Q) *(H k*bk k (-2)) =
    (-3:Q)^(m+1)*∑ j∈Icc 1 m,((-3:Q)^j/(j:Q)*(H j-bk j (1/9:Q)) -
     (-(1/3:Q))^j/(j:Q)*(bk j 9-H j) +
     1/(j:Q)*(bk j (-3)-bk j (-(1/3:Q)))) +
    (1/((m:Q)+1)) *((9:Q)^(m+1)*(H (m+1)-bk (m+1) (1/9:Q)) +
     (-3:Q)^(m+1)*(bk (m+1) (-3)-bk (m+1) (-(1/3:Q))) -
     (bk (m+1) 9-H (m+1))):=by
    have h2:(-3:Q)^(m+1)*∑ j∈Icc 1 m,((-3:Q)^j/(j:Q)*(H j-bk j (1/9:Q)) -
     (-(1/3:Q))^j/(j:Q)*(bk j 9-H j) +
     1/(j:Q)*(bk j (-3)-bk j (-(1/3:Q)))) =
     -3*((-3:Q)^m*∑ j∈Icc 1 m,((-3:Q)^j/(j:Q)*(H j-bk j (1/9:Q)) -
      (-(1/3:Q))^j/(j:Q)*(bk j 9-H j) +
      1/(j:Q)*(bk j (-3)-bk j (-(1/3:Q))))):=by
     rw[pS (-3:Q) m];ring
    linarith [hd,h2]
   rw[e];exact hd'
 exact ⟨r n,l n,s n,t n⟩
private lemma d6 (m : ℕ) : ∑ j∈range (m+1), (choose (2*j) j*choose (2*(m-j)) (m-j):Q)/(2*(j:Q)+1) =
 (16:Q)^m/((2*(m:Q)+1)*(choose (2*m) m:Q)) := by
 induction m with
 | zero=> simp
 | succ m ih =>
  let b:ℕ→Q:=fun j=> if j≤ m+1 then
   2*(j:Q)*(choose (2*j) j*choose (2*(m+1-j)) (m+1-j):Q) else 0
  have d:∀ j∈range (m+2),2*(2*(m:Q)+3)*((m:Q)+1) *((choose (2*j) j*choose (2*(m+1-j)) (m+1-j):Q) /
   (2*(j:Q)+1)) -
   16*((m:Q)+1)^2*(if j≤ m then
    (choose (2*j) j*choose (2*(m-j)) (m-j):Q) /(2*(j:Q)+1) else 0)=b j-b (j+1):=fun j hj=> by
   have e:j≤ m+1:=(by have:=z3 hj;omega);by_cases hjm:j≤ m
   · simp only[b,e,hjm,show j+1≤ m+1 by omega,↓reduceIte,
      show m+1-j=(m-j)+1 by omega,show m+1-(j+1)=m-j by omega]
     have t:=b1 j;have u:=b1 (m-j);have h1:(j:Q)+1≠0:=by positivity
     have h2:((m-j:ℕ):Q)+1≠0:=(by positivity);have h3:2*(j:Q)+1≠0:=by positivity
     have f:(choose (2*(j+1)) (j+1):Q) =2*(2*(j:Q)+1)*(choose (2*j) j:Q)/((j:Q)+1):=by
      rw[eq_div_iff h1];linarith
     have g:(choose (2*(m-j+1)) (m-j+1):Q) =2*(2*((m-j:ℕ):Q)+1) *
      (choose (2*(m-j)) (m-j):Q)/(((m-j:ℕ):Q)+1):=by
      rw[eq_div_iff h2];linarith
     push_cast;rw[f,g,cB hjm]
     have v:(m:Q)-(j:Q)+1≠0:=(by have : (j:Q)≤(m:Q):=Nat.cast_le.mpr hjm;linarith);field_simp;ring
   · have h:j=m+1:=(by omega);subst h
     simp only[b,le_refl,show ¬(m+1≤ m) by omega,show ¬(m+1+1≤ m+1) by omega,
      ↓reduceIte,Nat.sub_self,cR,cO,m1,
      m0,sZ2,cA]
     have h3:2*((m:Q)+1)+1≠0:=(by positivity);rw[show 2*(m:Q)+3=2*((m:Q)+1)+1 by ring];field_simp
  have i:∑ j∈range (m+2),(b j-b (j+1))=b 0-b (m+2):=by
   have : ∀ K,∑ j∈range K,(b j-b (j+1))=b 0-b K:=fun K=> by
    induction K with
    | zero=> simp
    | succ K ihK=> rw[sR,ihK];ring
   exact this (m+2)
  have c:=sC rfl d;rw[i,sB,←mS,←mS] at c
  simp only[b,Nat.zero_le,show ¬(m+2≤ m+1) by omega,↓reduceIte,cZ,m0,zM,sZ2] at c
  have k:∑ j∈range (m+2),(if j≤ m then
   (choose (2*j) j*choose (2*(m-j)) (m-j):Q) /(2*(j:Q)+1) else 0) =
   ∑ j∈range (m+1),(choose (2*j) j*choose (2*(m-j)) (m-j):Q) /(2*(j:Q)+1):=by
   rw[sR,if_neg (by omega:¬(m+1≤ m)),a0];exact sC rfl fun j hj => if_pos (by have:=z3 hj;omega)
  rw[k,ih] at c;have l:=b1 m;have w:(m:Q)+1≠0:=by positivity
  have o:2*(m:Q)+1≠0:=(by positivity);have p:2*(m:Q)+3≠0:=by positivity
  have q:(choose (2*m) m:Q)≠0 :=z5 (cP (by omega)).ne'
  have r:(choose (2*(m+1)) (m+1):Q)≠0 :=z5 (cP (by omega)).ne'
  have n:2*(2*(m:Q)+3)*((m:Q)+1)≠0:=(by positivity);apply mul_left_cancel₀ n
  have hl:2*(2*(m:Q)+3)*((m:Q)+1)*∑ j∈range (m+2),(choose (2*j) j*choose (2*(m+1-j)) (m+1-j):Q) /
   (2*(j:Q)+1) =
   16*((m:Q)+1)^2*((16:Q)^m/((2*(m:Q)+1) *(choose (2*m) m:Q))):=by linarith
  push_cast at hl ⊢;rw[pS (16:Q) m,show 2*((m:Q)+1)+1=2*(m:Q)+3 by ring]
  have s:2*(2*(m:Q)+1)*(choose (2*m) m:Q) =((m:Q)+1)*(choose (2*(m+1)) (m+1):Q):=l.symm
  calc 2*(2*(m:Q)+3)*((m:Q)+1)*∑ j∈range (m+2),
          (choose (2*j) j:Q)*(choose (2*(m+1-j)) (m+1-j):Q) /(2*(j:Q)+1)
      = 16*((m:Q)+1)^2*((16:Q)^m /((2*(m:Q)+1)*(choose (2*m) m:Q))):=hl
    _=2*(2*(m:Q)+3)*((m:Q)+1) *
          ((16:Q)^m*16/((2*(m:Q)+3) *(choose (2*(m+1)) (m+1):Q))):=by
        field_simp;linarith [l]
private lemma de {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
 (∀ u< p,RC p 2 ((p:Q)*H (p+u)) (1+(p:Q)*H u)) ∧
 (∀ v< p,RC p 2 ((p:Q)*H (2*p+v)) ((3/2:Q)+(p:Q)*H v)) ∧ (∀ w,1≤ w→w< p →
 RC p 2 ((p:Q)*H (2*p-w)) (1+(p:Q)*H (p-w))) := by
 have j:(p:Q)≠0:=z5 hp.ne_zero
 have b:∀(c:ℕ) (m:ℕ),1≤ c→m< p →RC p 2 ((p:Q)*(H (c*p+m)-H (c*p))) ((p:Q)*H m):=fun c m _ hm=> by
  have e:H (c*p+m)-H (c*p) =∑ i∈Icc 1 m,1/((c*p+i:ℕ):Q):=by
   induction m with
   | zero=> simp
   | succ k ih =>
    rw[sT (by omega),←ih (by omega),show c*p+(k+1)=(c*p+k)+1 by omega,ci];push_cast;ring
  rw[e,cj,mS,mS];refine bD hp _ _ _ fun i hi => ?_
  have l:=z1 hi;have d:¬(p∣i):=J l.1 (by omega)
  have g:¬(p∣c*p+i):=fun hd => d (by simpa using (Nat.dvd_add_right (dvd_mul_left p c)).mp hd)
  apply bi
  have r:(i:Q)≠0:=z5 (by omega);have q:((c*p+i:ℕ):Q)≠0:=by positivity
  rw[show (p:Q)*(1/((c*p+i:ℕ):Q))-(p:Q)*(1/(i:Q)) =(p:Q)^2*(-(c:Q)/((i:Q)*((c*p+i:ℕ):Q))) by
   field_simp;push_cast;ring]
  exact Y hp 2 (by
   rw[dI,vM]
   exact V hp (bl (G hp c)) (V hp (bb hp d) (bb hp g)))
 have h:RC p 2 ((p:Q)*H p) 1:=by
  have n:H p=H (p-1)+1/(p:Q):=by
   conv_lhs => rw[show p=(p-1)+1 by omega,ci]
   rw[cB hp.pos];push_cast;ring
  rw[n,mL,mul_one_div,div_self j]
  simpa using br hp (bv (by omega:2≤ 3) (bt hp (cq hp hp3))) (bo p 2 1)
 have h1:∀ u< p,RC p 2 ((p:Q)*H (p+u)) (1+(p:Q)*H u):=fun u hu=> by
  rw[show (p:Q)*H (p+u)=(p:Q)*H p+(p:Q)*(H (1*p+u)-H (1*p)) by
   simp[mul_sub]]
  exact br hp h (b 1 u (by omega) hu)
 have f:RC p 2 ((p:Q)*H (2*p)) (3/2:Q):=by
  have ha:=h1 (p-1) (by omega)
  have hb:RC p 2 ((p:Q)*H (p-1)) 0 :=bv (by omega:2≤ 3) (by simpa using bt hp (cq hp hp3))
  have hc:RC p 2 ((p:Q)*H (2*p-1)) 1:=by
   rw[show p+(p-1)=2*p-1 by omega] at ha;refine bg hp ha ?_
   simpa using br hp (bo p 2 1) hb
  have o:(p:Q)*H (2*p)=(p:Q)*H (2*p-1)+(1/2:Q):=by
   conv_lhs => rw[show 2*p=(2*p-1)+1 by omega,ci]
   rw[show ((2*p-1:ℕ):Q)+1=2*(p:Q) by
    rw[cB (by omega:1≤ 2*p)];push_cast;ring]
   field_simp
  rw[o];have ha:=br hp hc (bo p 2 (1/2:Q));rwa[show (1:Q)+1/2=3/2 by norm_num] at ha
 refine ⟨h1,fun v hv => ?_,fun w hw1 hwp => ?_⟩
 · rw[show (p:Q)*H (2*p+v) =(p:Q)*H (2*p)+(p:Q)*(H (2*p+v)-H (2*p)) by ring]
   exact br hp f (b 2 v (by omega) hv)
 · simpa[show p+(p-w)=2*p-w by omega] using h1 (p-w) (by omega)
private lemma e5 {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
 RC p 1 (∑ d∈range (p-1),(-2:Q)^d/((d:Q)+1)*Gd d) (-((jacobiSym (p:ℤ) 3:Q)*H2 (p/3))) := by
 set N:=(p-1)/2;have hP:2*N=p-1:=d0 hp hp3;have l:¬(p∣2):=eR hp3
 have o:¬(p∣4):=J (p:=p) (k:=4) (by omega) (by
  have h4:p≠4:=by rintro rfl;have:=hp.eq_one_or_self_of_dvd 2 ⟨2,rfl⟩;omega
  omega)
 have uG:¬(p∣16):=fun hd=>(hp.dvd_mul.mp (show p∣4*4 from hd)).elim o o
 have e:bq p ((-4:Q)⁻¹):=by simpa[show (-4:Q)⁻¹ = -(4:Q)⁻¹ by norm_num] using bl (bb hp o)
 have c:∀ r≤ N,RC p 1 (choose N r:Q) ((-4:Q)⁻¹^r*(choose (2*r) r:Q)) :=fun r hr=> by
  have hc:=bv (by omega:1≤ 2) (cV hp hp3 hr)
  have uH:RC p 1 ((-4:Q)^r*(choose N r:Q)) (choose (2*r) r:Q):=by
   refine bg hp hc (bi ?_)
   rw[show (choose (2*r) r:Q)*(1-(p:Q)*(H (2*r)-(1/2:Q)*H r)) -(choose (2*r) r:Q) =
    (p:Q)^1*(-(choose (2*r) r:Q)*(H (2*r)-(2:Q)⁻¹*H r)) by ring]
   exact Y hp 1 (V hp (bl (G hp _)) (bn hp (bH hp (by omega))
    (V hp (by simpa using bb hp l) (bH hp (by omega)))))
  convert bd hp (bc hp e r) uH using 1
  rw[←mA,←mP];norm_num
 have hD:∀ k∈Icc 1 (p-1),RC p 1 ((-4:Q)^k*∑ a∈Icc 1 (min N k),(choose N a*choose N (k-a):Q)/(a:Q))
  (-2*(choose (2*k) k:Q)*(H k-H (2*k))):=fun k hk=> by
  rcases z1 hk with ⟨hk1,hkp⟩
  by_cases hkN:k≤ N
  · rw[Nat.min_eq_right hkN,mS,show -2*(choose (2*k) k:Q)*(H k-H (2*k)) =
     2*(choose (2*k) k:Q)*(H (2*k)-H k) by ring,
     ←cU k]
    refine bD hp _ _ _ fun a ha => ?_
    rcases z1 ha with ⟨ha1,u6⟩
    have hm:=bE hp (bd hp (bc hp (bl (bB hp 4)) k) (b4 hp (G hp _) (V hp (bc hp e a) (G hp _))
     (G hp _)
     (V hp (bc hp e (k-a)) (G hp _))
     (c a (by omega)) (c (k-a) (by omega))))
     (bb hp (J ha1 (by omega)))
    convert hm using 1
    · ring
    · have hp4:(-4:Q)^k*(-4:Q)⁻¹^a*(-4:Q)⁻¹^(k-a)=1:=by
       rw[mA,←pA,show a+(k-a)=k by omega,←mP];norm_num
      calc (choose (2*a) a:Q)/(a:Q)*(choose (2*(k-a)) (k-a):Q)
          = ((-4:Q)^k*(-4:Q)⁻¹^a*(-4:Q)⁻¹^(k-a)) *((choose (2*a) a:Q)*(choose (2*(k-a)) (k-a):Q) *
                (a:Q)⁻¹):=by rw[hp4,oM,dI];ring
        _=_:=by ring
  · set v:=p-k;have hR:1≤ v:=by omega
    have uJ:v≤ N:=(by omega);have uL:k=p-v:=by omega
    have s:¬(p∣v*choose (2*v) v):=fun hd =>
     (hp.dvd_mul.mp hd).elim (J hR (by omega)) (dP hp (by omega))
    have hS:RC p 1 (-2*(choose (2*k) k:Q)*(H k-H (2*k))) (-4/((v:Q)*(choose (2*v) v:Q))):=by
     rw[uL];have hT:=d3 hp hp3 hR uJ;rcases c5 hp (k:=p-v) (by omega) (by omega) with ⟨q,hq⟩
     have uM:RC p 1 (q:Q) (-2/((v:Q)*(choose (2*v) v:Q))):=by
      have hp0:(p:Q)≠0:=z5 hp.ne_zero
      rw[hq,cM,show -2*(p:Q)/((v:Q)*(choose (2*v) v:Q)) =
       (p:Q)*(-2/((v:Q)*(choose (2*v) v:Q))) by ring] at hT
      exact eG hp hT
     have hU:RC p 1 ((p:Q)*(H (p-v)-H (2*(p-v)))) (-1):=by
      have hs:=bv (by omega:1≤ 2) ((de hp hp3).2.2 (2*v) (by omega) (by omega))
      rw[show 2*(p-v)=2*p-2*v by omega,mB];have hsub:=bJ hp (bo p 1 ((p:Q)*H (p-v))) hs
      refine bg hp hsub (bi ?_)
      rw[show (p:Q)*H (p-v)-(1+(p:Q)*H (p-2*v)) - -1 =(p:Q)^1*(H (p-v)-H (p-2*v)) by ring]
      exact Y hp 1 (bn hp (bH hp (by omega)) (bH hp (by omega)))
     rw[hq,cM,show -2*((p:Q)*(q:Q))*(H (p-v)-H (2*(p-v))) =
      -2*((q:Q)*((p:Q)*(H (p-v)-H (2*(p-v))))) by ring]
     have hm:=bd hp (bl (bB hp 2)) (b4 hp (G hp q) (by
      have hdv:=be hp (bl (bB hp 2)) s
      simpa[Nat.cast_mul] using hdv)
      (bX hp hU (bl (bC hp)))
      (bl (bC hp)) uM hU)
     convert hm using 1;ring
    refine bV (bg hp hS (bV ?_))
    rw[Nat.min_eq_left (by omega:N≤ k)]
    have hV:∑ a∈Icc 1 N,(choose N a*choose N (k-a):Q)/(a:Q) =∑ j∈range v,
     (choose N j*choose N (v-1-j):Q)/((N-j:ℕ):Q):=by
     have hsub:∑ a∈Icc 1 N,(choose N a*choose N (k-a):Q)/(a:Q) =∑ a∈Icc (N+1-v) N,
      (choose N a*choose N (k-a):Q)/(a:Q) :=
      (sS (Icc_subset_Icc_left (by omega:1≤ N+1-v)) fun a ha hna=> by
       have uN:N< k-a:=by simp only[mI] at ha hna;omega
       simp[Nat.choose_eq_zero_of_lt uN]).symm
     rw[hsub]
     refine sJ (fun a _=> N-a) (fun a ha=> z4 (by have:=z1 ha;omega)) (fun a1 ha1 a2 ha2 h=> by
      have:=z1 ha1;have:=z1 ha2;omega)
      (fun j hj=>⟨N-j,z2 ⟨by have:=z3 hj;omega,by omega⟩,by have:=z3 hj;omega⟩)
      (fun a ha=> by
       have uP:=z1 ha
       rw[show N-(N-a)=a by omega,←cY uP.2,show k-a=N-(v-1-(N-a)) by omega,
        cY (by omega:v-1-(N-a)≤ N)])
    have f:RC p 1 (∑ j∈range v,(choose N j*choose N (v-1-j):Q)/((N-j:ℕ):Q))
     (-2*(-4:Q)⁻¹^(v-1)*∑ j∈range v,(choose (2*j) j*choose (2*(v-1-j)) (v-1-j):Q) /
      (2*(j:Q)+1)):=by
     rw[mS];refine bD hp _ _ _ fun j hj => ?_
     have hjv:j< v:=z3 hj
     have hinv:RC p 1 (1/((N-j:ℕ):Q)) (-2/((2*j+1:ℕ):Q)):=by
      have hnd1:=J (p:=p) (k:=N-j) (by omega) (by omega)
      have hnd2:=J (p:=p) (k:=2*j+1) (by omega) (by omega);apply bi
      have h01:((N-j:ℕ):Q)≠0:=z5 (by omega);have h02:((2*j+1:ℕ):Q)≠0:=by positivity
      rw[show 1/((N-j:ℕ):Q) - -2/((2*j+1:ℕ):Q) =(p:Q)^1*(1/(((N-j:ℕ):Q)*((2*j+1:ℕ):Q))) by
       field_simp;rw[cB (by omega:j≤ N)]
       have : 2*(N:Q)=(p:Q)-1:=by
        have hq:(2:Q)*(N:Q)=((p-1:ℕ):Q):=(by exact_mod_cast hP);rwa[cB hp.pos,cO] at hq
       push_cast;linarith]
      exact Y hp 1 (by
       have hY:=V hp (bb hp hnd1) (bb hp hnd2)
       rw[←vM] at hY;simpa[one_div] using hY)
     have hpr:=b4 hp (V hp (G hp _) (G hp _)) (V hp (V hp (bc hp e j) (G hp _))
      (V hp (bc hp e (v-1-j)) (G hp _)))
      (by simpa[one_div] using bb hp (J (by omega) (by omega)))
      (be hp (bl (bB hp 2)) (J (by omega) (by omega)))
      (b4 hp (G hp _) (V hp (bc hp e j) (G hp _)) (G hp _) (V hp (bc hp e (v-1-j)) (G hp _))
       (c j (by omega)) (c (v-1-j) (by omega))) hinv
     convert hpr using 1
     · ring
     · have hp4:(-4:Q)⁻¹^j*(-4:Q)⁻¹^(v-1-j)=(-4:Q)⁻¹^(v-1):=by
        rw[←pA,show j+(v-1-j)=v-1 by omega]
       push_cast
       calc -2*(-4:Q)⁻¹^(v-1)*((choose (2*j) j *
             choose (2*(v-1-j)) (v-1-j):Q)/(2*(j:Q)+1))
           = ((-4:Q)⁻¹^j*(-4:Q)⁻¹^(v-1-j)) *(-2*((choose (2*j) j*choose (2*(v-1-j)) (v-1-j):Q) /
                 (2*(j:Q)+1))):=by rw[hp4];ring
         _=_:=by ring
    have hE:RC p 1 ((-4:Q)^k) ((-4:Q)*(-4:Q)⁻¹^v):=by
     have hf:RC p 1 ((4:Q)^(p-1)) 1:=by
      have uR:(2:Q)^(p-1)=1+(p:Q)*fQ p 2:=by
       unfold fQ fermatQuot;have hp0:(p:Q)≠0:=z5 hp.ne_zero;field_simp;ring
      apply bi
      rw[show (4:Q)^(p-1)=((2:Q)^(p-1))^2 by
       rw[←pM,mK,pM];norm_num,uR,
       show (1+(p:Q)*fQ p 2)^2-1 =(p:Q)^1*(2*fQ p 2+(p:Q)*fQ p 2^2) by ring]
      have hZ:=bK hp l;exact Y hp 1 (bu hp (V hp (G hp 2) hZ) (V hp (G hp p) (bc hp hZ 2)))
     have he:Even (p-1):=⟨N,by omega⟩
     have u0:(-4:Q)^(p-1)=(4:Q)^(p-1):=by rw[show (-4:Q)=(-1)*4 by norm_num,mP,he.neg_one_pow,oM]
     have uS:(-4:Q)^k=(-4:Q)*(-4:Q)⁻¹^v*(4:Q)^(p-1):=by
      rw[←u0,show (-4:Q)*(-4:Q)⁻¹^v*(-4:Q)^(p-1) =
       (-4:Q)*((-4:Q)⁻¹^v*((-4:Q)^v*(-4:Q)^(p-1-v))) by
        rw[←pA,show v+(p-1-v)=p-1 by omega];ring,
       ←mA ((-4:Q)⁻¹^v),iP,
       inv_mul_cancel₀ (pN v (by norm_num)),oM,←pow_succ',
       show p-1-v+1=k by omega]
     rw[uS];convert bd hp (V hp (bl (bB hp 4)) (bc hp e v)) hf using 1;ring
    have u1:=d6 (v-1);rw[show v-1+1=v by omega] at u1;rw[u1] at f
    have hA:(16:Q)^(v-1)/((2*((v-1:ℕ):Q)+1) *(choose (2*(v-1)) (v-1):Q)) =
     2*(16:Q)^(v-1)/((v:Q)*(choose (2*v) v:Q)):=by
     have u2:=b1 (v-1);rw[show v-1+1=v by omega] at u2;have hv0:(v:Q)≠0:=by positivity
     have v4:2*((v-1:ℕ):Q)+1≠0:=by positivity
     have hc0:(choose (2*(v-1)) (v-1):Q)≠0 :=z5 (cP (by omega)).ne'
     have hc1:(choose (2*v) v:Q)≠0 :=z5 (cP (by omega)).ne'
     have uT:((v-1:ℕ):Q)+1=(v:Q):=by exact_mod_cast (show v-1+1 =v by omega)
     rw[uT] at u2;field_simp;linarith
    rw[hA] at f
    have u3:bq p (-2*(-4:Q)⁻¹^(v-1) *(2*(16:Q)^(v-1)/((v:Q)*(choose (2*v) v:Q)))) :=
     V hp (V hp (bl (bB hp 2)) (bc hp e (v-1))) (by
      have hdv:=be hp (V hp (G hp 2) (bc hp (G hp 16) (v-1))) s
      simpa[Nat.cast_mul] using hdv)
    have hm:=b4 hp (bc hp (bl (bB hp 4)) k) (V hp (bl (bB hp 4)) (bc hp e v)) (bX hp f u3) u3 hE f
    rw[hV];convert hm using 1
    have u4:(-4:Q)*(-4:Q)⁻¹^v*(-4:Q)⁻¹^(v-1)*(16:Q)^(v-1)=1:=by
     have uU:∀ r:ℕ,r=v-1 →(-4:Q)*(-4:Q)⁻¹^(r+1)*(-4:Q)⁻¹^r*(16:Q)^r=1:=fun r _=> by
      rw[pS,show (-4:Q)*((-4:Q)⁻¹^r*(-4:Q)⁻¹)*(-4:Q)⁻¹^r *(16:Q)^r=((-4:Q)*(-4:Q)⁻¹) *
       ((-4:Q)⁻¹*(-4:Q)⁻¹*16)^r by rw[mP,mP];ring]
      norm_num
     simpa[show v-1+1=v by omega] using uU (v-1) rfl
    symm
    calc (-4:Q)*(-4:Q)⁻¹^v*(-2*(-4:Q)⁻¹^(v-1) *
          (2*(16:Q)^(v-1)/((v:Q)*(choose (2*v) v:Q))))
        = ((-4:Q)*(-4:Q)⁻¹^v*(-4:Q)⁻¹^(v-1)*(16:Q)^(v-1)) *
            (-4/((v:Q)*(choose (2*v) v:Q))):=by ring
      _=_:=by rw[u4,oM]
 have u:∀ k:ℕ,1≤ k →∑ a∈Icc 1 (min N k),(choose N a*choose N (k-a):Q)/(a:Q) =
  ∑ m∈Icc 1 N,((choose (N+m) k:Q)-(choose N k:Q))/(m:Q) :=
  fun k hk1=> by
   let P:Polynomial Q:=X^N *∑ m∈Icc 1 N,((1+X)^m-1)*C (1/(m:Q))
   have uV:P=X^N*∑ a∈Icc 1 N,X^a*C ((choose N a:Q)/(a:Q)):=by
    have hF:∀ n:ℕ,∑ m∈Icc 1 n,((1+X:Polynomial Q)^m-1)*C (1/(m:Q)) =∑ a∈Icc 1 n,
     X^a*C ((choose n a:Q)/(a:Q)):=fun n=> by
     induction n with
     | zero=> simp
     | succ n ih =>
      rw[sT (by omega),ih,sT (by omega)]
      have u5:((1+X:Polynomial Q)^(n+1)-1) *C (1/((n+1:ℕ):Q)) =∑ a∈Icc 1 (n+1),X^a *
       C ((choose n (a-1):Q)/(a:Q)):=by
       rw[aK (1:Polynomial Q),add_pow,sP];simp only[pZ,oW,m1,cR,cO,add_sub_cancel_right,sM]
       refine sJ (fun j _=> j+1) (fun j hj=> z2 ⟨by omega,by have:=z3 hj;omega⟩)
        (fun _ _ _ _ h=> by omega)
        (fun a ha=>⟨a-1,z4 (by have:=z1 ha;omega),by have:=z1 ha;omega⟩)
        (fun j _=> by
         simp only[aT,mA,←Polynomial.C_eq_natCast,←Polynomial.C_mul];congr 2
         have hn1:(n:Q)+1≠0:=(by positivity);have uY:(j:Q)+1≠0:=by positivity
         have hc:((n:Q)+1)*(choose n j:Q) =((j:Q)+1)*(choose (n+1) (j+1):Q):=by
          have h0:=mC n j;rw[mK _ (j+1)] at h0;exact_mod_cast h0
         push_cast;field_simp;linarith)
      rw[u5,sT (by omega),←aA,←sA];simp only[cE,aT]
      congr 1;refine sC rfl fun a ha=> by
       rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp (z1 ha).1) with ⟨t,rfl⟩
       simp only[Nat.succ_sub_one,cS,cA,add_div,Polynomial.C_add,mL];ring
    simp only[P,hF N]
   have hQ:(1+X:Polynomial Q)^N*P =(1+X:Polynomial Q)^N*P:=rfl
   have hL:=cG (fun R:Polynomial Q=> R.coeff (N+k)) (show (1+X:Polynomial Q)^N *(X^N*∑ a∈Icc 1 N,
    X^a*C ((choose N a:Q)/(a:Q))) =
    (1+X:Polynomial Q)^N*P by rw[←uV])
   have hc1:∀ r:ℕ,((1+X:Polynomial Q)^r).coeff k =(choose r k:Q):=fun r=> by
    rw[Polynomial.coeff_one_add_X_pow]
   rw[show (1+X:Polynomial Q)^N*(X^N *∑ a∈Icc 1 N,X^a *C ((choose N a:Q)/(a:Q))) =
    X^N*∑ a∈Icc 1 N,((1+X)^N*X^a) *C ((choose N a:Q)/(a:Q)) by
     simp only[mS];refine sC rfl fun a _=> by ring,
    show (1+X:Polynomial Q)^N*P =X^N*∑ m∈Icc 1 N,((1+X)^(N+m)-(1+X)^N) *C (1/(m:Q)) by
     simp only[P,mS,pA];refine sC rfl fun m _=> by ring,
    show N+k=k+N by omega,
    Polynomial.coeff_X_pow_mul,Polynomial.coeff_X_pow_mul,
    Polynomial.finsetSum_coeff,Polynomial.finsetSum_coeff] at hL
   simp only[Polynomial.coeff_mul_C,Polynomial.coeff_sub,hc1,mul_one_div] at hL;rw[←hL];symm
   have hsub:∑ a∈Icc 1 N,(((1+X:Polynomial Q)^N*X^a).coeff k *((choose N a:Q)/(a:Q))) =
    ∑ a∈Icc 1 (min N k),(((1+X:Polynomial Q)^N*X^a).coeff k *((choose N a:Q)/(a:Q))) :=
    (sS (Icc_subset_Icc_right (Nat.min_le_left N k)) fun a ha hna=> by
     have hka:k< a:=by simp only[mI,le_min_iff] at ha hna;omega
     rw[mK ((1+X:Polynomial Q)^N),Polynomial.coeff_X_pow_mul',if_neg (by omega),zM]).symm
   rw[hsub];refine sC rfl fun a ha=> by
    have u6:a≤ k:=le_trans (z1 ha).2 (Nat.min_le_right N k)
    rw[mK ((1+X:Polynomial Q)^N),
     Polynomial.coeff_X_pow_mul',if_pos u6,Polynomial.coeff_one_add_X_pow];ring
 have hG:∑ d∈range (p-1),(-2:Q)^d/((d:Q)+1)*Gd d = -(1/2:Q)*(c4 p (-2)*Gd (p-1) -3*∑ k∈Icc 1 (p-1),
  (choose (2*k) k:Q)*(H k-H (2*k))*bk k (-2)):=by
  have h1:∑ d∈range (p-1),(-2:Q)^d/((d:Q)+1)*Gd d =
   -(1/2:Q)*∑ r∈Icc 1 (p-1),(-2:Q)^r/(r:Q)*Gd (r-1):=by
   rw[mS]
   refine sJ (fun d _=> d+1) (fun d hd=> z2 ⟨by omega,by have:=z3 hd;omega⟩)
    (fun _ _ _ _ h=> by omega)
    (fun r hr=>⟨r-1,z4 (by have:=z1 hr;omega),by have:=z1 hr;omega⟩)
    (fun d _=> by push_cast;ring)
  rw[h1];congr 1
  have h2:∀ M:ℕ,∑ r∈Icc 1 M,(-2:Q)^r/(r:Q)*Gd (r-1) =bk M (-2)*Gd M-3*∑ k∈Icc 1 M,
   (choose (2*k) k:Q)*(H k-H (2*k))*bk k (-2):=fun M=> by
   induction M with
   | zero=> simp[bk,Gd]
   | succ M ih =>
    rw[sT (by omega),ih,sT (by omega)]
    have hs:bk (M+1) (-2)=bk M (-2)+(-2:Q)^(M+1)/((M+1:ℕ):Q):=by unfold bk;rw[sT (by omega)]
    have hg:Gd (M+1)=Gd M +3*((choose (2*(M+1)) (M+1):Q)*(H (M+1)-H (2*(M+1)))):=by
     unfold Gd;rw[sT (by omega),mL]
    simp only[aT];rw[hs,hg];ring
  simpa[c4,bk] using h2 (p-1)
 have uZ:RC p 1 (-(1/2:Q)*(c4 p (-2)*Gd (p-1))) 0:=by
  have h0:=bd hp (show bq p (-(1/2:Q)) by
   rw[show -(1/2:Q)=((-1:ℤ):Q)/((2:ℕ):Q) by norm_num]
   exact be hp (bj hp (-1)) l)
   (bd hp (ce (N:=p-1) hp (by omega) (bl (bB hp 2))) (dD hp hp3))
  convert h0 using 1<;>[rfl;ring]
 have hH:RC p 1 (∑ d∈range (p-1),(-2:Q)^d/((d:Q)+1)*Gd d) (-(3/4:Q)*∑ m∈Icc 1 N,(1/(m:Q)) *
  ((-3:Q)^(N+m)*(bk (N+m) (-3)-bk (N+m) (-(1/3:Q))) -
   (-3:Q)^N*(bk N (-3)-bk N (-(1/3:Q))))):=by
  have w:RC p 1 (∑ k∈Icc 1 (p-1),(-2*(choose (2*k) k:Q)*(H k-H (2*k)))*bk k (-2))
   (∑ k∈Icc 1 (p-1),((-4:Q)^k*∑ m∈Icc 1 N,
    ((choose (N+m) k:Q)-(choose N k:Q))/(m:Q))*bk k (-2)) :=
   bD hp _ _ _ fun k hk=> by
    rw[←u k (z1 hk).1];exact bE hp (bV (hD k hk)) (ce hp (by have :=z1 hk;omega) (bl (bB hp 2)))
  have hB:∑ k∈Icc 1 (p-1),((-4:Q)^k*∑ m∈Icc 1 N,
   ((choose (N+m) k:Q)-(choose N k:Q))/(m:Q))*bk k (-2) =
   ∑ m∈Icc 1 N,(1/(m:Q)) *((-3:Q)^(N+m)*(bk (N+m) (-3)-bk (N+m) (-(1/3:Q))) -
    (-3:Q)^N*(bk N (-3)-bk N (-(1/3:Q)))):=by
   have hJ:∑ k∈Icc 1 (p-1),((-4:Q)^k*∑ m∈Icc 1 N,
    ((choose (N+m) k:Q)-(choose N k:Q))/(m:Q))*bk k (-2) =
    ∑ m∈Icc 1 N,(1/(m:Q)) *((∑ k∈Icc 1 (p-1),(-4:Q)^k*(choose (N+m) k:Q) *bk k (-2)) -
     ∑ k∈Icc 1 (p-1),(-4:Q)^k*(choose N k:Q)*bk k (-2)):=by
    trans ∑ k∈Icc 1 (p-1),∑ m∈Icc 1 N,(1/(m:Q))*((-4:Q)^k*(choose (N+m) k:Q)*bk k (-2) -
     (-4:Q)^k*(choose N k:Q)*bk k (-2))
    · refine sC rfl fun k _=> by
       rw[mS,sM];exact sC rfl fun m _=> by ring
    · rw[sV];refine sC rfl fun m _=> by
       rw[←mS,sB]
   have y:∀ r≤ p-1,∑ k∈Icc 1 (p-1),(-4:Q)^k*(choose r k:Q)*bk k (-2) =
    (-3:Q)^r*(bk r (-3)-bk r (-(1/3:Q))):=fun r hr=> by
    rw[←(ek r).2.1]
    have v0:∑ k∈range (r+1),(-4:Q)^k*(choose r k:Q)*bk k (-2) =
     ∑ k∈Icc 1 r,(-4:Q)^k*(choose r k:Q)*bk k (-2):=by
     rw[sP];have u7:bk 0 (-2)=0:=by simp[bk]
     rw[u7,m0,a0]
     exact sJ (fun k _=> k+1) (fun k hk=> z2 ⟨by omega,by have:=z3 hk;omega⟩)
      (fun _ _ _ _ h=> by omega)
      (fun k hk=>⟨k-1,z4 (by have:=z1 hk;omega),by have:=z1 hk;omega⟩) (fun _ _=> rfl)
    rw[v0];symm
    exact sS (Icc_subset_Icc_right hr) fun k hk hnk=> by
     rw[c0 (by simp only[mI] at hk hnk;omega)];simp
   rw[hJ];refine sC rfl fun m hm=> by
    have v1:=(z1 hm).2;rw[y (N+m) (by omega),y N (by omega)]
  rw[hB] at w
  have hm:=bd hp (show bq p (-(3/4:Q)) by
   rw[show -(3/4:Q)=((-3:ℤ):Q)/((4:ℕ):Q) by norm_num]
   exact be hp (bj hp (-3)) o) w
  have h3 : -(1/2:Q)*(c4 p (-2)*Gd (p-1) -3*∑ k∈Icc 1 (p-1),
   (choose (2*k) k:Q)*(H k-H (2*k))*bk k (-2)) =
   -(1/2:Q)*(c4 p (-2)*Gd (p-1)) + -(3/4:Q)*∑ k∈Icc 1 (p-1),
    (-2*(choose (2*k) k:Q)*(H k-H (2*k)))*bk k (-2):=by
   have : ∑ k∈Icc 1 (p-1),(-2*(choose (2*k) k:Q)*(H k-H (2*k)))*bk k (-2) = -2*∑ k∈Icc 1 (p-1),
    (choose (2*k) k:Q)*(H k-H (2*k))*bk k (-2):=by
    rw[mS];exact sC rfl fun _ _=> by ring
   rw[this];ring
  rw[hG,h3];convert br hp uZ hm using 1;ring
 refine bg hp hH ?_
 set j3:=(jacobiSym (p:ℤ) 3:Q);have h5:¬(p∣3):=ey hp3
 have h6:bq p (-(1/3:Q)):=by simpa[one_div] using bl (bb hp h5)
 have g:∀ m∈Icc 1 N,∀ z:Q,bk (N+m) z=bk N z+z^N*∑ j∈Icc 1 m,z^j/((N+j:ℕ):Q):=fun m _ z=> by
  unfold bk;have hu:Icc 1 (N+m)=Icc 1 N∪Icc (N+1) (N+m):=by ext x;simp only[mI,mU];omega
  rw[hu,sU (z7 fun _ a b=> by
   simp only[mI] at a b;omega),mS]
  congr 1
  refine sJ (fun x _=> x-N) (fun x hx=> z2 ⟨by have:=(z1 hx).1;omega,by have:=(z1 hx).2;omega⟩)
   (fun x1 u8 x2 hx2 h=> by
    have:=(z1 u8).1;have:=(z1 hx2).1;omega)
   (fun j hj=>⟨N+j,z2 ⟨by have:=(z1 hj).1;omega,by have:=(z1 hj).2;omega⟩,by omega⟩)
   (fun x hx=> by
    have u8:=(z1 hx).1
    rw[show N+(x-N)=x by omega,←mul_div_assoc,←pA,show N+(x-N)=x by omega])
 have hM:RC p 1 ((-3:Q)^N) j3:=by
  refine bg hp (bv (by omega:1≤ 2) (b9 hp hp3)) (bi ?_)
  rw[show j3*(1+(p:Q)/2*fQ p 3)-j3 =(p:Q)^1*(j3*(2:Q)⁻¹*fQ p 3) by ring]
  exact Y hp 1 (V hp (V hp (bj hp _) (by simpa using bb hp l)) (bK hp h5))
 have u9:RC p 1 ((-(1/3:Q))^N) j3:=by
  have hj32:j3^2=1:=by dsimp only[j3];rw[b5 hp hp3,←pM,mK,(eT _).neg_one_pow]
  have hpr:(-3:Q)^N*(-(1/3:Q))^N=1:=(by rw[←mP];norm_num);have hm:=bE hp hM (bc hp h6 N)
  rw[hpr] at hm;have uA:=bd hp (bj hp (jacobiSym (p:ℤ) 3)) hm;rw[←mA,←sq,hj32,oM,m1] at uA
  exact bV uA
 have i:RC p 1 (∑ m∈Icc 1 N,(1/(m:Q)) *(((-3:Q)^(N+m)-(-3:Q)^N)*(bk N (-3)-bk N (-(1/3:Q))))) 0:=by
  have uB:∑ m∈Icc 1 N,(1/(m:Q)) *(((-3:Q)^(N+m)-(-3:Q)^N)*(bk N (-3)-bk N (-(1/3:Q)))) =
   (-3:Q)^N*(bk N (-3)-bk N (-(1/3:Q))) *(bk N (-3)-H N):=by
   set Df:Q:=bk N (-3)-bk N (-(1/3:Q))
   rw[show bk N (-3)-H N =∑ m∈Icc 1 N,((-3:Q)^m/(m:Q)-1/(m:Q)) by
    unfold bk;rw[cj,←sB],mS]
   exact sC rfl fun m _=> by rw[pA];ring
  have v2:RC p 1 (bk N (-3)-H N) 0:=by
   have ha:=bv (by omega:1≤ 2) (cd hp hp3).1;have hb:=bv (by omega:1≤ 2) (dG hp hp3)
   refine bg hp (bJ hp ha hb) (bi ?_)
   have uC:¬(p∣6):=fun hd=>(hp.dvd_mul.mp (show p∣2*3 from hd)).elim l h5
   rw[show (-2*fQ p 2+(p:Q)*fQ p 2^2 -(5/6:Q)*(p:Q)*H2 (p/3)) -(-2*fQ p 2+(p:Q)*fQ p 2^2)-0 =
    (p:Q)^1*(-(5/6:Q)*H2 (p/3)) by ring]
   exact Y hp 1 (V hp (by
    rw[show -(5/6:Q)=((-5:ℤ):Q)/((6:ℕ):Q) by norm_num]
    exact be hp (bj hp (-5)) uC) (ca hp (by omega)))
  rw[uB]
  simpa using bd hp (V hp (bc hp (bl (bB hp 3)) N) (bn hp (ce hp (by omega) (bl (bB hp 3)))
   (ce hp (by omega) h6))) v2
 have h7:∀(z:Q) (hz:bq p z) (hzN:RC p 1 (z^N) j3),RC p 1 (∑ m∈Icc 1 N,(1/(m:Q)) *
  ((-3:Q)^(N+m)*(z^N*∑ j∈Icc 1 m,z^j/((N+j:ℕ):Q))))
  (2*∑ m∈Icc 1 N,(-3:Q)^m/(m:Q) *∑ j∈Icc 1 m,z^j/((2*j-1:ℕ):Q)):=fun z hz hzN=> by
  have hj32:j3^2=1:=by dsimp only[j3];rw[b5 hp hp3,←pM,mK,(eT _).neg_one_pow]
  have hC:RC p 1 ((-3:Q)^N*z^N) 1:=by
   rw[←hj32,sq];exact b4 hp (bc hp (bl (bB hp 3)) N) (bj hp _) (bc hp hz N) (bj hp _) hM hzN
  rw[mS];refine bD hp _ _ _ fun m hm => ?_
  rcases z1 hm with ⟨hm1,v1⟩
  have hN:RC p 1 (∑ j∈Icc 1 m,z^j/((N+j:ℕ):Q)) (2*∑ j∈Icc 1 m,z^j/((2*j-1:ℕ):Q)):=by
   rw[mS];refine bD hp _ _ _ fun j hj => ?_
   rcases z1 hj with ⟨uY,hjm⟩
   have hnd1:=J (p:=p) (k:=N+j) (by omega) (by omega)
   have hnd2:=J (p:=p) (k:=2*j-1) (by omega) (by omega)
   have hinv:RC p 1 (1/((N+j:ℕ):Q)) (2/((2*j-1:ℕ):Q)):=by
    apply bi
    have h01:((N+j:ℕ):Q)≠0:=(by positivity);have h02:((2*j-1:ℕ):Q)≠0:=z5 (by omega)
    rw[show 1/((N+j:ℕ):Q)-2/((2*j-1:ℕ):Q) =(p:Q)^1*(-1/(((N+j:ℕ):Q)*((2*j-1:ℕ):Q))) by
     field_simp;rw[cB (by omega:1≤ 2*j)]
     have : 2*(N:Q)=(p:Q)-1:=by
      have hq:(2:Q)*(N:Q)=((p-1:ℕ):Q):=(by exact_mod_cast hP);rwa[cB hp.pos,cO] at hq
     push_cast;linarith]
    exact Y hp 1 (by
     rw[show (-1:Q)/(((N+j:ℕ):Q)*((2*j-1:ℕ):Q)) = -(((N+j:ℕ):Q)⁻¹*((2*j-1:ℕ):Q)⁻¹) by ring]
     exact bl (V hp (bb hp hnd1) (bb hp hnd2)))
   simpa[div_eq_mul_inv,mul_left_comm,mul_comm,mul_assoc] using bd hp (bc hp hz j) hinv
  have uD:bq p (∑ j∈Icc 1 m,z^j/((N+j:ℕ):Q)) :=bU hp _ _ fun j hj=> be hp (bc hp hz j)
   (J (by omega) (by have:=(z1 hj).2;omega))
  have uE:bq p (2*∑ j∈Icc 1 m,z^j/((2*j-1:ℕ):Q)) :=V hp (bB hp 2) (bU hp _ _ fun j hj =>
   be hp (bc hp hz j) (J (by have:=(z1 hj).1;omega) (by have:=(z1 hj).2;omega)))
  have v3:=bd hp (be hp (bc hp (bl (bB hp 3)) m) (J hm1 (by omega)))
   (b4 hp (V hp (bc hp (bl (bB hp 3)) N) (bc hp hz N)) (bC hp) uD uE hC hN)
  convert v3 using 1<;>[rw[pA];skip]<;> ring
 have h8:∑ m∈Icc 1 N,(1/(m:Q)) *((-3:Q)^(N+m)*(bk (N+m) (-3)-bk (N+m) (-(1/3:Q))) -
  (-3:Q)^N*(bk N (-3)-bk N (-(1/3:Q)))) =
  (∑ m∈Icc 1 N,(1/(m:Q)) *(((-3:Q)^(N+m)-(-3:Q)^N)*(bk N (-3)-bk N (-(1/3:Q))))) +
   ((∑ m∈Icc 1 N,(1/(m:Q))*((-3:Q)^(N+m) *((-3:Q)^N*∑ j∈Icc 1 m,(-3:Q)^j/((N+j:ℕ):Q)))) -
    (∑ m∈Icc 1 N,(1/(m:Q))*((-3:Q)^(N+m) *((-(1/3:Q))^N*∑ j∈Icc 1 m,
     (-(1/3:Q))^j/((N+j:ℕ):Q))))):=by
  rw[←sB,←sA]
  refine sC rfl fun m hm=> by
   rw[g m hm (-3),g m hm (-(1/3:Q))];ring
 rw[h8];have h9:=br hp i (bJ hp (h7 (-3) (bl (bB hp 3)) hM) (h7 (-(1/3 : Q)) h6 u9))
 rw[zA,←mB] at h9;have uF:=bg hp h9 (bd hp (G hp 2) (eW hp hp3))
 have hm:=bd hp (be hp (bl (bB hp 3)) o) uF
 convert hm using 1<;>(push_cast;ring)
private lemma dZ (p j d : ℕ) (hjd : j ≤ d) : ∑ k∈range p,choose (k+j) d=choose (p+j) (d+1) := by
 induction p with
 | zero=> simp[Nat.choose_eq_zero_of_lt (show j< d+1 by omega)]
 | succ n ih => rw[sR,ih,show n+1+j=(n+j)+1 by omega,cS,aK]
private lemma eE {p m : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hm : m ≤ p - 2) :
 RC p 1 (∑ k∈range p,(choose k m:Q)*H2 k) ((-1:Q)^(m+1)*H m/((m:Q)+1)) := by
 have i:(p:Q)≠0:=z5 hp.ne_zero
 have e:∑ k∈range p,(choose k m:Q)*H2 k =(choose p (m+1):Q)*H2 p -
  (1/((m:Q)+1))*∑ k∈range p,(choose k m:Q)/((k:Q)+1):=by
  have h1:∀ n:ℕ,∑ k∈range n,((choose (k+1) (m+1):Q)*H2 (k+1)-(choose k (m+1):Q)*H2 k) =
   (choose n (m+1):Q)*H2 n:=fun n=> by
   induction n with
   | zero=> simp[H2]
   | succ n ih=> rw[sR,ih];ring
  have h2:∑ k∈range p,((choose (k+1) (m+1):Q)*H2 (k+1)-(choose k (m+1):Q)*H2 k) =
   (∑ k∈range p,(choose k m:Q)*H2 k) +(1/((m:Q)+1))*∑ k∈range p,(choose k m:Q)/((k:Q)+1):=by
   rw[mS,←sA];refine sC rfl fun k _ => ?_
   rw[cS k m,dR k,cA]
   have hc:((m:Q)+1)*(choose (k+1) (m+1):Q) =((k:Q)+1)*(choose k m:Q):=by
    have h0:=(mC k m).symm;rw[mK] at h0;exact_mod_cast h0
   have hm1:(m:Q)+1≠0:=(by positivity);have hk1:(k:Q)+1≠0:=by positivity
   rw[cS,cA] at hc
   change ((choose k m:Q)+(choose k (m+1):Q)) *(H2 k+1/((k:Q)+1)^2)-(choose k (m+1):Q)*H2 k=_
   change ((m:Q)+1)*((choose k m:Q)+(choose k (m+1):Q))=_ at hc;field_simp;linarith [hc]
  linarith [h1 p]
 have d:∀ r:ℕ,r≤ p-2 →RC p 1 ((∑ k∈range p,(choose k r:Q)/((k:Q)+1)) -
  (-1:Q)^r/(p:Q)) 0:=fun r hr=> by
  induction r with
  | zero =>
   have hH:∑ k∈range p,(choose k 0:Q)/((k:Q)+1) =H (p-1)+1/(p:Q):=by
    have j:H p=H (p-1)+1/(p:Q):=by
     conv_lhs => rw[show p=(p-1)+1 by omega,ci]
     rw[cB hp.pos];push_cast;ring
    rw[←j];simp[H,one_div]
   rw[hH,pZ,add_sub_cancel_right];exact bv (by omega:1≤ 2) (cq hp hp3)
  | succ r ihr =>
   have f:(∑ k∈range p,(choose k (r+1):Q)/((k:Q)+1)) +(∑ k∈range p,(choose k r:Q)/((k:Q)+1)) =
    (choose p (r+1):Q)/((r:Q)+1):=by
    have hs:∀ k:ℕ,(choose k (r+1):Q)/((k:Q)+1) +(choose k r:Q)/((k:Q)+1) =
     (choose k r:Q)/((r:Q)+1):=fun k=> by
     rw[←add_div,←cA,aK (k.choose (r+1)),←cS]
     have hc:((r:Q)+1)*(choose (k+1) (r+1):Q) =((k:Q)+1)*(choose k r:Q):=by
      have h0:=(mC k r).symm;rw[mK] at h0;exact_mod_cast h0
     have s:(r:Q)+1≠0:=(by positivity);have hk1:(k:Q)+1≠0:=by positivity
     field_simp;linarith
    rw[←sA,sC rfl fun k _=> hs k,←sum_div]
    have hh:∑ k∈range p,(choose k r:Q)=(choose p (r+1):Q):=by
     exact_mod_cast (by simpa using dZ p 0 r (Nat.zero_le r))
    rw[hh]
   have l:RC p 1 ((choose p (r+1):Q)/((r:Q)+1)) 0:=by
    have hd:p∣choose p (r+1) :=hp.dvd_choose_self (by omega) (by omega);rcases hd with ⟨q,hq⟩
    rw[hq,cM,show (p:Q)*(q:Q)/((r:Q)+1) =(p:Q)^1*((q:Q)/((r+1:ℕ):Q)) by push_cast;ring]
    exact Y hp 1 (be hp (G hp q) (J (by omega) (by omega)))
   have hc:=bJ hp l (ihr (by omega));convert hc using 1
   · rw[pS,show (-1:Q)^r * -1/(p:Q) = -((-1:Q)^r/(p:Q)) by ring];linarith [f]
   · ring
 have h1:(choose p (m+1):Q) =(p:Q)/((m:Q)+1)*(choose (p-1) m:Q):=by
  have h0:=(mC (p-1) m).symm;rw[show p-1+1=p by omega,mK] at h0
  have hq:((m:Q)+1)*(choose p (m+1):Q) =(p:Q)*(choose (p-1) m:Q):=by exact_mod_cast h0
  have hm1:(m:Q)+1≠0:=(by positivity);field_simp;linarith
 have g:H2 p=H2 (p-1)+1/(p:Q)^2:=by
  conv_lhs => rw[show p=(p-1)+1 by omega,dR]
  rw[show ((p-1:ℕ):Q)+1=(p:Q) by rw[cB hp.pos];ring]
 have h:RC p 2 (choose (p-1) m:Q) ((-1:Q)^m*(1-(p:Q)*H m)):=by
  refine bg hp (bv (by omega:2≤ 3) (bY hp hp3 (k:=m) (by omega))) (bi ?_)
  rw[show (-1:Q)^m*(1-(p:Q)*H m+(p:Q)^2/2*(H m^2-H2 m)) -(-1:Q)^m*(1-(p:Q)*H m) =
   (p:Q)^2*((-1:Q)^m*(2:Q)⁻¹*(H m^2-H2 m)) by ring]
  exact Y hp 2 (V hp (V hp (bc hp (bl (bC hp)) m)
   (by simpa using bb (n:=2) hp (J (by omega) (by omega))))
   (bn hp (bc hp (bH hp (by omega)) 2) (ca hp (by omega))))
 have c:RC p 1 (((choose (p-1) m:Q)-(-1:Q)^m)/(p:Q)) ((-1:Q)^(m+1)*H m):=by
  apply eG hp
  rw[mul_div_cancel₀ _ i,pS];convert bJ hp h (bo p 2 ((-1:Q)^m)) using 1;ring
 have b:bq p (1/((m:Q)+1)):=by
  simpa[one_div,Nat.cast_add,Nat.cast_one] using bb (n:=m+1) hp (J (by omega) (by omega))
 have o:RC p 1 ((p:Q)/((m:Q)+1)*(choose (p-1) m:Q)*H2 (p-1)) 0:=by
  rw[show (p:Q)/((m:Q)+1)*(choose (p-1) m:Q)*H2 (p-1) =
   (1/((m:Q)+1))*(choose (p-1) m:Q)*((p:Q)*H2 (p-1)) by ring]
  simpa using bd hp (V hp b (G hp _)) (bv (by omega:1≤ 2) (bt hp (cn hp hp3)))
 rw[e,h1,g,show (p:Q)/((m:Q)+1)*(choose (p-1) m:Q) *(H2 (p-1)+1/(p:Q)^2) -
  1/((m:Q)+1)*∑ k∈range p,(choose k m:Q)/((k:Q)+1) =
  (p:Q)/((m:Q)+1)*(choose (p-1) m:Q)*H2 (p-1) +
   (1/((m:Q)+1))*(((choose (p-1) m:Q)-(-1:Q)^m)/(p:Q)) -
   (1/((m:Q)+1))*((∑ k∈range p,(choose k m:Q)/((k:Q)+1)) -(-1:Q)^m/(p:Q)) by field_simp;ring]
 convert bJ hp (br hp o (bd hp b c)) (bd hp b (d m hm)) using 1;ring
/-- Second conjecture of Sun for `A245329`: for every prime `p > 3`,
`∑_{k=0}^{p-1} (-1)^k a(k) H_k^{(2)} ≡ B_{p-2}(1/3) (mod p)`. -/
theorem alternating_harmonic_sq_sum_mod_prime :
    ∀ p : ℕ, p.Prime → 3 < p →
      RatCong p 1 (∑ k ∈ Finset.range p, ((-1) ^ k * a k : ℚ) * H2 k) (B (p - 2)) := by
 intro p hp hp3;set N:=(p-1)/2;set M:=p/3;set D:=3*N;set j3:=(jacobiSym (p:ℤ) 3:Q)
 have h2N:2*N=p-1:=d0 hp hp3
 have hM:(p-1)/3=M:=by
  have : p % 3≠0 :=fun h0=> by
   rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h | h<;> omega
  omega
 have e:∀ m:ℕ,m≤ p-1 →RC p 1 (∑ k∈range p,(choose k m:Q)*H2 k)
  (if m=p-1 then 0 else (-1:Q)^(m+1)*H m/((m:Q)+1)):=fun m hm=> by
  by_cases he:m=p-1
  · subst he;rw[if_pos rfl]
    have hL:∑ k∈range p,(choose k (p-1):Q)*H2 k=H2 (p-1):=by
     conv_lhs => rw[show p=(p-1)+1 by omega,sR]
     rw[sZ fun k hk=> by
      simp[Nat.choose_eq_zero_of_lt (mem_range.mp hk)],
      zA,show p-1+1-1=p-1 by omega,
      cE,cO,oM]
    rw[hL];exact cn hp hp3
  · rw[if_neg he];exact eE hp hp3 (by omega)
 have h2:∑ k∈range p,((-1)^k*a k:Q)*H2 k =∑ d∈range (D+1),(-2:Q)^d*∑ j∈range (d/3+1),(if j≤ N then
  (choose (2*j) j*choose (3*j) j*choose d (3*j):Q) *(-3:Q)^(d-3*j) *
   ∑ k∈range p,(choose (k+j) d:Q)*H2 k else 0):=by
  trans ∑ k∈range p,∑ d∈range (D+1),(-2:Q)^d *∑ j∈range (d/3+1),(if j≤ N then
   (choose (2*j) j*choose (3*j) j*choose d (3*j):Q) *
    (-3:Q)^(d-3*j)*((choose (k+j) d:Q)*H2 k) else 0)
  · refine sC rfl fun k hk => ?_
    have hkp:=z3 hk;have v:=cG (Int.cast (R:=Q)) (c7 k D (by omega));push_cast at v;rw[v,sM]
    refine sC rfl fun d _ => ?_
    rw[mA,sM];congr 1
    refine sC rfl fun j hj => ?_
    by_cases hjN:j≤ N
    · rw[if_pos hjN,mA]
    · rw[if_neg hjN];have : 3*j≤ d :=by have:=z3 hj;omega
      simp[Nat.choose_eq_zero_of_lt (show k+j< d by omega)]
  · rw[sV];refine sC rfl fun d _=> by
     rw[←mS];congr 1;rw[sV]
     refine sC rfl fun j _=> by
      by_cases hjN:j≤ N
      · simp only[if_pos hjN,←mS]
      · simp[if_neg hjN]
 have z:RC p 1 (∑ d∈Icc p D,(-2:Q)^d *∑ j∈range (d/3+1),(if j≤ N then
  (choose (2*j) j*choose (3*j) j*choose d (3*j):Q) *(-3:Q)^(d-3*j) *
   ∑ k∈range p,(choose (k+j) d:Q)*H2 k else 0)) 0:=by
  simpa using bD hp _ _ (fun _=>(0:Q)) fun d hd=> by
   have hdp:=(z1 hd).1
   have h0:RC p 1 (∑ j∈range (d/3+1),if j≤ N then (choose (2*j) j*choose (3*j) j *
    choose d (3*j):Q)*(-3:Q)^(d-3*j) *
    ∑ k∈range p,(choose (k+j) d:Q)*H2 k else 0) 0:=by
    refine bg hp (bD hp (r:=1) (range (d/3+1))
     (fun j=> if j≤ N then (choose (2*j) j*choose (3*j) j *choose d (3*j):Q)*(-3:Q)^(d-3*j) *
      ∑ k∈range p,(choose (k+j) d:Q)*H2 k else 0)
     (fun _=>(0:Q)) fun j hj=> by
     by_cases hjN:j≤ N
     · rw[if_pos hjN];have h3j:3*j≤ d:=by have:=z3 hj;omega
       by_cases hdj:d< p+j
       · rcases dw hp hp3 hdp hdj h3j hjN with ⟨q,hq⟩
         have hN:(choose (2*j) j*choose (3*j) j *
          choose d (3*j):Q)=(p:Q)*(q:Q):=by exact_mod_cast hq
         rw[hN,show (p:Q)*(q:Q)*(-3:Q)^(d-3*j) *∑ k∈range p,(choose (k+j) d:Q)*H2 k =
          (p:Q)^1*((q:Q)*(-3:Q)^(d-3*j) *∑ k∈range p,(choose (k+j) d:Q)*H2 k) by ring]
         exact Y hp 1 (V hp (V hp (G hp q) (bc hp (bl (bB hp 3)) (d-3*j)))
          (bU hp _ _ fun k hk=> V hp (G hp _) (ca hp (z3 hk))))
       · have hz:∑ k∈range p,(choose (k+j) d:Q)*H2 k=0 :=sZ fun k hk=> by
          have:=z3 hk;simp[Nat.choose_eq_zero_of_lt (show k+j< d by omega)]
         rw[hz,m0];exact bo p 1 0
     · rw[if_neg hjN];exact bo p 1 0)
     (by rw[sum_const_zero];exact bo p 1 0)
   have h1:=bd hp (bc hp (bl (G hp 2)) d) h0;push_cast at h1 ⊢;rwa[m0] at h1
 have h3:RC p 1 (∑ d∈range (p-1),(-2:Q)^d *∑ j∈range (d/3+1),(if j≤ N then
  (choose (2*j) j*choose (3*j) j*choose d (3*j):Q) *(-3:Q)^(d-3*j) *
   ∑ k∈range p,(choose (k+j) d:Q)*H2 k else 0))
  (-(j3*H2 M)):=by
  refine bg hp (bD hp (r:=1) (range (p-1)) _
   (fun d=>(-2:Q)^d/((d:Q)+1)*Gd d) fun d hd => ?_) (e5 hp hp3)
  have hdp:d< p-1:=z3 hd
  have f:RC p 1 (∑ j∈range (d/3+1),(if j≤ N then
   (choose (2*j) j*choose (3*j) j*choose d (3*j):Q) *(-3:Q)^(d-3*j) *
    ∑ k∈range p,(choose (k+j) d:Q)*H2 k else 0))
   (∑ j∈range (d/3+1),(1/((d:Q)+1))*(bN d j*(H j-H (d-j)))):=by
   refine bD hp _ _ _ fun j hj => ?_
   have h3j:3*j≤ d:=(by have:=z3 hj;omega);rw[if_pos (show j≤ N by omega)]
   have hsh:∑ k∈range p,(choose (k+j) d:Q)*H2 k =∑ s∈range (j+1),(choose j s:Q) *
    ∑ k∈range p,(choose k (d-s):Q)*H2 k:=by
    trans ∑ k∈range p,∑ s∈range (j+1),(choose j s:Q)*((choose k (d-s):Q)*H2 k)
    · refine sC rfl fun k _=> by
       rw[dh k j d (by omega),Nat.cast_sum,sM];exact sC rfl fun s _=> by push_cast;ring
    · rw[sV];exact sC rfl fun s _=> by rw[←mS]
   have hP:RC p 1 (∑ s∈range (j+1),(choose j s:Q) *∑ k∈range p,(choose k (d-s):Q)*H2 k)
    ((-1:Q)^(d+1)*((-1:Q)^j*(H (d-j)-H j) /(((d:Q)+1)*(choose d j:Q)))):=by
    rw[←eg j d (by omega),mS];refine bD hp _ _ _ fun s hs => ?_
    have hsj:s≤ j:=(by have:=z3 hs;omega);have hc:=bd hp (G hp (choose j s)) (e (d-s) (by omega))
    rw[if_neg (by omega:d-s≠p-1)] at hc;convert hc using 1
    have hsn:(-1:Q)^(d-s+1)=(-1:Q)^(d+1)*(-1:Q)^s:=by
     have : (-1:Q)^(d+1)=(-1:Q)^(d-s+1)*(-1:Q)^s:=by rw[←pA,show d-s+1+s=d+1 by omega]
     rw[this,mA,←pA,←tM,(eT s).neg_one_pow,m1]
    rw[hsn,cB (by omega:s≤ d)];ring
   have hR:(choose (3*j) j*choose d (3*j):Q) =(choose (d-j) (2*j)*choose d j:Q):=by
    have h1:choose d (3*j)*choose (3*j) j =choose d j*choose (d-j) (2*j):=by
     exact Nat.mul_left_cancel (cP (by omega:j≤ 2*j)) (by
      have hcr:=cu h3j;linarith)
    exact_mod_cast (by linarith:choose (3*j) j*choose d (3*j) =choose (d-j) (2*j)*choose d j)
   have hm:=bd hp (V hp (G hp (choose (2*j) j*choose (3*j) j*choose d (3*j)))
    (bc hp (bl (bB hp 3)) (d-3*j))) hP
   simp only[cM] at hm;rw[hsh];convert hm using 1
   have hcd:(choose d j:Q)≠0 :=z5 (cP (by omega)).ne';have hd1:(d:Q)+1≠0:=by positivity
   have hsn:(-3:Q)^(d-3*j)*(-1:Q)^(d+1)*(-1:Q)^j = -(3:Q)^(d-3*j):=by
    rw[show (-3:Q)=(-1)*3 by norm_num,mP,mR2 _ ((3:Q)^_),mR2 _ ((3:Q)^_),←pA,←pA,
     show d-3*j+(d+1)+j=2*(d-j)+1 by omega,
     (oT _).neg_one_pow,nO]
   unfold bN
   have : (choose (2*j) j:Q)*((choose (3*j) j:Q) *(choose d (3*j):Q))*((-3:Q)^(d-3*j) *
    (-1:Q)^(d+1)*(-1:Q)^j) =
    -((choose (2*j) j:Q)*((choose (d-j) (2*j):Q) *
     (choose d j:Q))*(3:Q)^(d-3*j)):=by rw[hR,hsn];ring
   field_simp;linear_combination -((H (d-j)-H j))*this
  rw[←mS,dl d] at f;convert bd hp (bc hp (bl (bB hp 2)) d) f using 1;ring
 have h4:RC p 1 ((-2:Q)^(p-1)*∑ j∈range ((p-1)/3+1),(if j≤ N then
  (choose (2*j) j*choose (3*j) j*choose (p-1) (3*j):Q) *(-3:Q)^(p-1-3*j) *
   ∑ k∈range p,(choose (k+j) (p-1):Q)*H2 k else 0))
  (3*j3*H2 M):=by
  have hS:RC p 1 ((6:Q)^(p-1)) 1:=by
   have hT:(2:Q)^(p-1)=1+(p:Q)*fQ p 2:=by
    unfold fQ fermatQuot;have hp0:(p:Q)≠0:=z5 hp.ne_zero;field_simp;ring
   have hU:(3:Q)^(p-1)=1+(p:Q)*fQ p 3:=by
    unfold fQ fermatQuot;have hp0:(p:Q)≠0:=z5 hp.ne_zero;field_simp;ring
   apply bi
   rw[show (6:Q)=2*3 by norm_num,mP,hT,hU,show (1+(p:Q)*fQ p 2)*(1+(p:Q)*fQ p 3)-1 =
    (p:Q)^1*(fQ p 2+fQ p 3 +(p:Q)*fQ p 2*fQ p 3) by ring]
   have h5:=bK hp (eR hp3);have h6:=bK hp (ey hp3)
   exact Y hp 1 (bu hp (bu hp h5 h6) (V hp (V hp (G hp p) h5) h6))
  have o:RC p 1 ((-2:Q)^(p-1)*∑ j∈range (M+1),(if j≤ N then
   (choose (2*j) j*choose (3*j) j*choose (p-1) (3*j):Q) *(-3:Q)^(p-1-3*j) *
    ∑ k∈range p,(choose (k+j) (p-1):Q)*H2 k else 0))
   (∑ j∈range (M+1),(-j3)*(bI M j*H2 j)):=by
   rw[mS];refine bD hp _ _ _ fun j hj => ?_
   have hV:j≤ M:=(by have:=z3 hj;omega);rw[if_pos (show j≤ N by omega)]
   have hsh:RC p 1 (∑ k∈range p,(choose (k+j) (p-1):Q)*H2 k) (-H2 j):=by
    have hY:∑ k∈range p,(choose (k+j) (p-1):Q)*H2 k =∑ s∈range (j+1),(choose j s:Q) *
     ∑ k∈range p,(choose k (p-1-s):Q)*H2 k:=by
     trans ∑ k∈range p,∑ s∈range (j+1),(choose j s:Q)*((choose k (p-1-s):Q)*H2 k)
     · refine sC rfl fun k _=> by
        rw[dh k j (p-1) (by omega),Nat.cast_sum,sM];exact sC rfl fun s _=> by push_cast;ring
     · rw[sV];exact sC rfl fun s _=> by rw[←mS]
    rw[hY,sP,←fB j,←sN]
    have hZ:RC p 1 ((choose j 0:Q) *∑ k∈range p,(choose k (p-1):Q)*H2 k) 0:=by
     simpa using e (p-1) le_rfl
    have h7:RC p 1 (∑ t∈range j,(choose j (t+1):Q) *∑ k∈range p,(choose k (p-1-(t+1)):Q)*H2 k)
     (∑ s∈Icc 1 j,-((-1:Q)^(s-1)*(choose j s:Q)*H s/(s:Q))):=by
     have h8:∑ s∈Icc 1 j,-((-1:Q)^(s-1)*(choose j s:Q)*H s/(s:Q)) =∑ t∈range j,
      -((-1:Q)^t*(choose j (t+1):Q)*H (t+1)/((t+1:ℕ):Q)) :=
      (sJ (fun t _=> t+1) (fun t ht=> z2 ⟨by omega,by have:=z3 ht;omega⟩)
       (fun _ _ _ _ h=> by omega)
       (fun s hs=>⟨s-1,z4 (by have:=z1 hs;omega),by have:=z1 hs;omega⟩)
       (fun _ _=> by simp)).symm
     rw[h8];refine bD hp _ _ _ fun t ht => ?_
     have htj:t< j:=z3 ht;have h9:=e (p-1-(t+1)) (by omega);rw[if_neg (by omega)] at h9
     have hA:RC p 1 (1/(((p-1-(t+1):ℕ):Q)+1)) (-(1/((t+1:ℕ):Q))):=by
      have hB:=J (p:=p) (k:=p-(t+1)) (by omega) (by omega)
      have hC:=J (p:=p) (k:=t+1) (by omega) (by omega)
      rw[show ((p-1-(t+1):ℕ):Q)+1=((p-(t+1):ℕ):Q) by
       exact_mod_cast (show p-1-(t+1)+1=p-(t+1) by omega)]
      apply bi
      have h01:((p-(t+1):ℕ):Q)≠0:=z5 (by omega);have h02:((t+1:ℕ):Q)≠0:=by positivity
      rw[show 1/((p-(t+1):ℕ):Q) - -(1/((t+1:ℕ):Q)) =
       (p:Q)^1*(1/(((p-(t+1):ℕ):Q)*((t+1:ℕ):Q))) by
        field_simp;rw[cB (by omega:t+1≤ p)];ring]
      exact Y hp 1 (by
       rw[oD,vM]
       exact V hp (bb hp hB) (bb hp hC))
     have u0:=dr hp hp3 (k:=t+1) (by omega)
     have hsn:(-1:Q)^(p-1-(t+1)+1)=(-1:Q)^t:=by
      have : (-1:Q)^(p-1-(t+1)+1)*(-1:Q)^t=(-1:Q)^2:=by
       rw[←pA,show p-1-(t+1)+1+t=2*N by omega,(eT N).neg_one_pow];norm_num
      have h1:(-1:Q)^t*(-1:Q)^t=1:=by rw[←pA,←tM,(eT t).neg_one_pow]
      linear_combination ((-1:Q)^t)*this-((-1:Q)^(p-1-(t+1)+1))*h1
     have u1:RC p 1 ((-1:Q)^(p-1-(t+1)+1)*H (p-1-(t+1)) /(((p-1-(t+1):ℕ):Q)+1))
      (-((-1:Q)^t*H (t+1)/((t+1:ℕ):Q))):=by
      rw[hsn,div_eq_mul_one_div]
      have hm:=b4 hp (V hp (bc hp (bl (bC hp)) t) (bH hp (by omega)))
       (V hp (bc hp (bl (bC hp)) t) (bH hp (by omega)))
       (by
        rw[show ((p-1-(t+1):ℕ):Q)+1=((p-(t+1):ℕ):Q) by
         exact_mod_cast (show p-1-(t+1)+1=p-(t+1) by omega),oD]
        exact bb hp (J (k:=p-(t+1)) (by omega) (by omega)))
       (bl (by
        rw[oD]
        exact bb hp (J (k:=t+1) (by omega) (by omega))))
       (bd hp (bc hp (bl (bC hp)) t) u0) hA
      convert hm using 1;ring
     simpa[mul_neg,mul_div_assoc,mul_left_comm,mul_comm,mul_assoc] using
      bd hp (G hp (choose j (t+1))) (bg hp h9 u1)
    simpa using br hp h7 hZ
   have g:RC p 1 ((-2:Q)^(p-1) *((choose (2*j) j*choose (3*j) j*choose (p-1) (3*j):Q) *
    (-3:Q)^(p-1-3*j))) (j3*bI M j):=by
    have u2:=(div_eq_iff (pN j (by norm_num:(-27:Q)≠0))).mp (dE hp hp3 hV)
    have hD:(-2:Q)^(p-1) *((choose (2*j) j*choose (3*j) j*choose (p-1) (3*j):Q) *
     (-3:Q)^(p-1-3*j)) =
     (6:Q)^(p-1)*(j3*bI M j) *∏ i∈Icc 1 j,(1+(p:Q) *(-(1/(3*(i:Q)))-2/(3*(M:Q)+3*(i:Q)) +
      2*(p:Q)/((3*(i:Q))*(3*(M:Q)+3*(i:Q))))):=by
     have he:Even (p-1):=⟨N,by omega⟩
     have hE:(-2:Q)^(p-1)*(-3:Q)^(p-1-3*j)*(-27:Q)^j =(6:Q)^(p-1):=by
      have u3:(-3:Q)^(p-1-3*j)*(-27:Q)^j=(-3:Q)^(p-1):=by
       rw[show (-27:Q)=(-3:Q)^3 by norm_num,←pM,←pA,show p-1-3*j+3*j=p-1 by omega]
      rw[mA,u3,←mP,show (-2:Q)*(-3)=6 by norm_num]
     have hF:j3*(-1:Q)^(M+j)=(-1:Q)^j:=by
      dsimp only[j3,M];rw[b5 hp hp3,pA,←mA,←pA,←tM,(eT M).neg_one_pow,oM]
     have u4:(∏ i∈Icc 1 j,((1-(p:Q)/(3*(i:Q))) *(1-2*(p:Q)/(3*(M:Q)+3*(i:Q))))) =
      ∏ i∈Icc 1 j,(1+(p:Q) *(-(1/(3*(i:Q)))-2/(3*(M:Q)+3*(i:Q)) +
       2*(p:Q)/((3*(i:Q))*(3*(M:Q)+3*(i:Q))))) :=
      pG rfl fun i hi=> by
       have : 1≤ i :=(z1 hi).1;have hi0:(i:Q)≠0:=by positivity
       have hM0:(3*(M:Q)+3*(i:Q))≠0:=(by positivity);field_simp;ring
     unfold bI
     calc (-2:Q)^(p-1)*((choose (2*j) j*choose (3*j) j *
           choose (p-1) (3*j):Q)*(-3:Q)^(p-1-3*j))
         = ((-2:Q)^(p-1)*(-3:Q)^(p-1-3*j)*(-27:Q)^j) *((-1:Q)^j*(choose M j*choose (M+j) j:Q) *
               ∏ i∈Icc 1 j,((1-(p:Q)/(3*(i:Q))) *(1-2*(p:Q)/(3*(M:Q)+3*(i:Q))))):=by
           linear_combination ((-2:Q)^(p-1)*(-3:Q)^(p-1-3*j))*u2
       _=_:=by rw[hE,←hF,u4];ring
    have u:∀ i∈Icc 1 j,bq p (-(1/(3*(i:Q)))-2/(3*(M:Q)+3*(i:Q)) +
     2*(p:Q)/((3*(i:Q))*(3*(M:Q)+3*(i:Q)))):=fun i hi=> by
     rcases z1 hi with ⟨hi1,hij⟩
     have hd1:¬(p∣3*i):=fun hd=>(hp.dvd_mul.mp hd).elim (J (by omega) hp3) (J hi1 (by omega))
     have u5:¬(p∣3*(M+i)):=fun hd=>(hp.dvd_mul.mp hd).elim
      (J (by omega) hp3) (J (by omega) (by omega))
     have ha:bq p (1/(3*(i:Q))):=by simpa[one_div,Nat.cast_mul] using bb hp hd1
     have hb:bq p (1/(3*(M:Q)+3*(i:Q))):=by
      simpa[one_div,Nat.cast_mul,Nat.cast_add,mul_add] using bb hp u5
     have hG:bq p (2:Q):=by simpa using G hp 2
     refine bu hp (bn hp (bl ha) (by rw[dI];simpa only[oD] using V hp hG hb)) ?_
     rw[show 2*(p:Q)/((3*(i:Q))*(3*(M:Q)+3*(i:Q))) =
      2*(p:Q)*((1/(3*(i:Q)))*(1/(3*(M:Q)+3*(i:Q)))) by
       field_simp]
     exact V hp (V hp hG (G hp p)) (V hp ha hb)
    have w:RC p 1 (∏ i∈Icc 1 j,(1+(p:Q) *(-(1/(3*(i:Q)))-2/(3*(M:Q)+3*(i:Q)) +
     2*(p:Q)/((3*(i:Q))*(3*(M:Q)+3*(i:Q)))))) 1:=by
     set c:ℕ→Q:=fun i => -(1/(3*(i:Q)))-2/(3*(M:Q)+3*(i:Q)) +
      2*(p:Q)/((3*(i:Q))*(3*(M:Q)+3*(i:Q)))
     refine bg hp (bv (by omega:1≤ 3) (b7 hp (by omega) (Icc 1 j) c u)) (bi ?_)
     rw[show 1+(p:Q)*(∑ i∈Icc 1 j,c i)+(p:Q)^2/2 *((∑ i∈Icc 1 j,c i)^2-∑ i∈Icc 1 j,c i^2)-1 =
      (p:Q)^1*((∑ i∈Icc 1 j,c i)+(p:Q)*(2:Q)⁻¹ *
       ((∑ i∈Icc 1 j,c i)^2-∑ i∈Icc 1 j,c i^2)) by ring]
     exact Y hp 1 (bu hp (bU hp _ _ u) (V hp (V hp (G hp p)
      (by simpa using bb (n:=2) hp (J (by omega) (by omega))))
      (bn hp (bc hp (bU hp _ _ u) 2) (bU hp _ _ fun i hi=> bc hp (u i hi) 2))))
    have hlw:bq p (j3*bI M j):=by
     unfold bI;exact V hp (bj hp _) (V hp (bc hp (bl (bC hp)) (M+j)) (V hp (G hp _) (G hp _)))
    rw[hD]
    simpa using b4 hp (V hp (bc hp (bB hp 6) (p-1)) hlw) hlw (bX hp w (bC hp)) (bC hp)
     (by simpa using bE hp hS hlw) w
   have hlw:bq p (j3*bI M j):=by
    unfold bI;exact V hp (bj hp _) (V hp (bc hp (bl (bC hp)) (M+j)) (V hp (G hp _) (G hp _)))
   rw[←mA]
   have hm:=b4 hp (bX hp g (by simpa[j3] using hlw)) (by simpa[j3] using hlw)
    (bU hp _ _ fun k hk=> V hp (G hp _) (ca hp (z3 hk))) (bl (ca hp (by omega))) g hsh
   convert hm using 1;ring
  rw[hM];refine bg hp o ?_
  rw[←mS,e8 M,show -j3*(2*dO M)=(-2*j3)*dO M by ring]
  convert bd hp (V hp (bl (bB hp 2)) (bj hp _)) (e7 hp hp3) using 1
  ring
 have l:∑ d∈range (D+1),(-2:Q)^d*∑ j∈range (d/3+1),(if j≤ N then
  (choose (2*j) j*choose (3*j) j*choose d (3*j):Q) *(-3:Q)^(d-3*j) *
   ∑ k∈range p,(choose (k+j) d:Q)*H2 k else 0) =
  (∑ d∈range (p-1),(-2:Q)^d*∑ j∈range (d/3+1),(if j≤ N then
   (choose (2*j) j*choose (3*j) j*choose d (3*j):Q) *(-3:Q)^(d-3*j) *
    ∑ k∈range p,(choose (k+j) d:Q)*H2 k else 0)) +
   ((-2:Q)^(p-1)*∑ j∈range ((p-1)/3+1),(if j≤ N then
    (choose (2*j) j*choose (3*j) j*choose (p-1) (3*j):Q) *(-3:Q)^(p-1-3*j) *
     ∑ k∈range p,(choose (k+j) (p-1):Q)*H2 k else 0)) +
   ∑ d∈Icc p D,(-2:Q)^d*∑ j∈range (d/3+1),(if j≤ N then
    (choose (2*j) j*choose (3*j) j*choose d (3*j):Q) *(-3:Q)^(d-3*j) *
     ∑ k∈range p,(choose (k+j) d:Q)*H2 k else 0):=by
  have hu:range (D+1)=range p∪Icc p D:=by ext x;simp only[mR,mI,mU];omega
  rw[hu,sU (z7 fun _ a b=> by
   simp only[mR,mI] at a b;omega),
   show p=(p-1)+1 by omega,sR,
   show (p-1)+1=p by omega]
 rw[h2,l];have y:=br hp (br hp h3 h4) z;rw[show -(j3*H2 M)+3*j3*H2 M+0=2*j3*H2 M by ring] at y
 refine bg hp y ?_
 have hH:j3^2=1:=cr hp hp3;have hJ:=bd hp (V hp (G hp 2) (bj hp (jacobiSym p 3))) (ee hp hp3)
 convert hJ using 1
 · push_cast;ring
 · push_cast;linear_combination -(B (p-2))*hH
private lemma fd {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) : RC p 3 ((-2:Q)^(p-1)*∑ j∈range ((p-1)/3+1),
 (choose (2*j) j*choose (3*j) j*choose (p-1) (3*j):Q) * (-3:Q)^(p-1-3*j)*(choose (p+j) p:Q))
 ((jacobiSym (p:ℤ) 3:Q)+(p:Q)*(jacobiSym (p:ℤ) 3:Q)*fQ p 2 +
 (7/3:Q)*(p:Q)^2*(jacobiSym (p:ℤ) 3:Q)*H2 (p/3)) := by
 set M:=p/3;set j3:=(jacobiSym (p:ℤ) 3:Q);set q2:=fQ p 2;set q3:=fQ p 3;have o:¬(p∣2):=eR hp3
 have b:¬(p∣3):=ey hp3;have q:¬(p∣9):=fun hd=>(hp.dvd_mul.mp (show p∣3*3 from hd)).elim b b
 have u:bq p q2:=bK hp o;have d:bq p q3:=bK hp b;have hp0:(p:Q)≠0:=z5 hp.ne_zero
 have hM:(p-1)/3=M:=by
  have : p % 3≠0 :=fun h0=> by
   rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h | h<;> omega
  omega
 have y:(-2:Q)^(p-1)*∑ j∈range (M+1),(choose (2*j) j*choose (3*j) j*choose (p-1) (3*j):Q) *
  (-3:Q)^(p-1-3*j)*(choose (p+j) p:Q) =
  (6:Q)^(p-1)*j3*∑ j∈range (M+1),bI M j *((∏ i∈Icc 1 j,(1+(p:Q)*(-(1/(3*(i:Q)))))) *
   (∏ i∈Icc 1 j,(1+(p:Q)*(-(2/(3*(M:Q)+3*(i:Q)))))) *
   (∏ i∈Icc 1 j,(1+(p:Q)*(1/(i:Q))))):=by
  have z:∀ j:ℕ,(choose (p+j) p:Q) =∏ i∈Icc 1 j,(1+(p:Q)*(1/(i:Q))):=fun j=> by
   rw[Nat.choose_symm_add]
   induction j with
   | zero=> simp
   | succ k ih =>
    apply mul_left_cancel₀ (by positivity:((k+1:ℕ):Q)≠0)
    have hc:((k+1:ℕ):Q)*(choose (p+(k+1)) (k+1):Q) =((p+k+1:ℕ):Q)*(choose (p+k) k:Q):=by
     rw[show p+(k+1)=(p+k)+1 by omega];have h0:=(mC (p+k) k).symm;rw[mK] at h0;exact_mod_cast h0
    rw[hc,ih,pT (by omega)];push_cast;field_simp;ring
  rw[mS,mS];refine sC rfl fun j hj => ?_
  have hjM:j≤ M:=by have:=z3 hj;omega
  have v:=(div_eq_iff (pN j (by norm_num:(-27:Q)≠0))).mp (dE hp hp3 hjM)
  have h3:(-2:Q)^(p-1)*(-3:Q)^(p-1-3*j)*(-27:Q)^j =(6:Q)^(p-1):=by
   rw[mA,show (-27:Q)=(-3:Q)^3 by norm_num,←pM,←pA,show p-1-3*j+3*j=p-1 by omega,←mP];norm_num
  have h5:j3*(-1:Q)^(M+j)=(-1:Q)^j:=by
   dsimp only[j3,M];rw[b5 hp hp3,pA,←mA,←pA,←tM,(eT M).neg_one_pow,oM]
  rw[pD] at v
  have hA:(∏ i∈Icc 1 j,(1-(p:Q)/(3*(i:Q)))) =∏ i∈Icc 1 j,(1+(p:Q)*(-(1/(3*(i:Q))))) :=
   pG rfl fun _ _=> by ring
  have hB:(∏ i∈Icc 1 j,(1-2*(p:Q)/(3*(M:Q)+3*(i:Q)))) =
   ∏ i∈Icc 1 j,(1+(p:Q)*(-(2/(3*(M:Q)+3*(i:Q))))) :=
   pG rfl fun _ _=> by ring
  rw[hA,hB] at v;rw[z j];unfold bI
  calc (-2:Q)^(p-1)*((choose (2*j) j*choose (3*j) j *
        choose (p-1) (3*j):Q)*(-3:Q)^(p-1-3*j) *∏ i∈Icc 1 j,(1+(p:Q)*(1/(i:Q))))
      = ((-2:Q)^(p-1)*(-3:Q)^(p-1-3*j)*(-27:Q)^j) *((-1:Q)^j*(choose M j*choose (M+j) j:Q) *
            ((∏ i∈Icc 1 j,(1+(p:Q) * -(1/(3*(i:Q))))) *
              (∏ i∈Icc 1 j,(1+(p:Q) * -(2/(3*(M:Q)+3*(i:Q)))))) *
            ∏ i∈Icc 1 j,(1+(p:Q)*(1/(i:Q)))):=by
        linear_combination ((-2:Q)^(p-1)*(-3:Q)^(p-1-3*j) *∏ i∈Icc 1 j,(1+(p:Q)*(1/(i:Q))))*v
    _=_:=by rw[h3,←h5];ring
 have m:RC p 3 (∑ j∈range (M+1),bI M j *((∏ i∈Icc 1 j,(1+(p:Q)*(-(1/(3*(i:Q)))))) *
  (∏ i∈Icc 1 j,(1+(p:Q)*(-(2/(3*(M:Q)+3*(i:Q)))))) *
  (∏ i∈Icc 1 j,(1+(p:Q)*(1/(i:Q))))))
  (1+(p:Q)*((2/3:Q)*H M) +(p:Q)^2*((2/9:Q)*(H M^2+H2 M)-(14/9:Q)*dO M)):=by
  rcases d4 M with ⟨hL0,hL1,hL2⟩
  have hC:=e8 M
  have f:1+(p:Q)*((2/3:Q)*H M) +(p:Q)^2*((2/9:Q)*(H M^2+H2 M)-(14/9:Q)*dO M) =
   ∑ j∈range (M+1),bI M j *(1+(p:Q)*((2/3:Q)*(H j-H (M+j)+H M)) +
    (p:Q)^2/2*(((2/3:Q)*(H j-H (M+j)+H M))^2 -((10/9:Q)*H2 j+(4/9:Q)*(H2 (M+j)-H2 M)))):=by
   have hD:∑ j∈range (M+1),bI M j *(1+(p:Q)*((2/3:Q)*(H j-H (M+j)+H M)) +
    (p:Q)^2/2*(((2/3:Q)*(H j-H (M+j)+H M))^2 -((10/9:Q)*H2 j+(4/9:Q)*(H2 (M+j)-H2 M)))) =
    (1+(2/3:Q)*(p:Q)*H M+(2/9:Q)*(p:Q)^2*(H M^2+H2 M)) *(∑ j∈range (M+1),bI M j) +
    ((2/3:Q)*(p:Q)+(4/9:Q)*(p:Q)^2*H M) *(∑ j∈range (M+1),bI M j*(H j-H (M+j))) +
    ((2/9:Q)*(p:Q)^2) *(∑ j∈range (M+1),bI M j*((H j-H (M+j))^2+H2 j-H2 (M+j))) -
    ((7/9:Q)*(p:Q)^2) *(∑ j∈range (M+1),bI M j*H2 j):=by
    simp only[mS,←sA,←sB];exact sC rfl fun _ _=> by ring
   rw[hD,hL0,hL1,hL2,hC];ring
  rw[f];refine bD hp _ _ _ fun j hj => ?_
  have hjM:j≤ M:=by have:=z3 hj;omega
  have hE:bq p (bI M j):=by
   unfold bI;exact V hp (bc hp (bl (bC hp)) (M+j)) (V hp (G hp _) (G hp _))
  refine bd hp hE ?_
  let c:Fin 3 × ℕ→Q:=fun x =>
   if x.1=0 then -(1/(3*(x.2:Q)))
   else if x.1=1 then -(2/(3*(M:Q)+3*(x.2:Q)))
   else 1/(x.2:Q)
  let S:Finset (Fin 3 × ℕ):=univ ×ˢ Icc 1 j
  have hF:(∏ i∈Icc 1 j,(1+(p:Q)*(-(1/(3*(i:Q)))))) *
   (∏ i∈Icc 1 j,(1+(p:Q)*(-(2/(3*(M:Q)+3*(i:Q)))))) *
   (∏ i∈Icc 1 j,(1+(p:Q)*(1/(i:Q)))) =
   ∏ x∈S,(1+(p:Q)*c x):=by
   simp only[S,prod_product,Fin.prod_univ_three,c];simp[mul_assoc]
  have hG:∀ x∈S,bq p (c x):=fun x hx=> by
   rcases z1 (mem_product.mp hx).2 with ⟨hi1,hij⟩
   by_cases h0:x.1=0
   · simpa[c,h0,one_div,Nat.cast_mul] using bl (bb hp (fun hd =>
      (hp.dvd_mul.mp hd).elim b (J hi1 (by omega))))
   · by_cases h1:x.1=1
     · simp only[c,h1];rw[show (3*(M:Q)+3*(x.2:Q))=((3*(M+x.2):ℕ):Q) by push_cast;ring]
       exact bl (be hp (bB hp 2) (fun hd =>
        (hp.dvd_mul.mp hd).elim b (J (by omega) (by omega))))
     · simpa[c,h0,h1,one_div] using bb hp (J hi1 (by omega))
  have h7:∑ i∈Icc 1 j,1/((M:Q)+(i:Q))=H (M+j)-H M :=
   (show ∀ n:ℕ,∑ i∈Icc 1 n,1/((M:Q)+(i:Q))=H (M+n)-H M from fun n=> by
    induction n with
    | zero=> simp
    | succ k ih =>
     rw[sT (by omega),ih,show M+(k+1)=(M+k)+1 by omega,ci];push_cast;ring) j
  have h8:∑ i∈Icc 1 j,1/((M:Q)+(i:Q))^2=H2 (M+j)-H2 M :=
   (show ∀ n:ℕ,∑ i∈Icc 1 n,1/((M:Q)+(i:Q))^2=H2 (M+n)-H2 M from fun n=> by
    induction n with
    | zero=> simp[H2]
    | succ k ih =>
     rw[sT (by omega),ih,show M+(k+1)=(M+k)+1 by omega,dR];push_cast;ring) j
  have hH:∑ x∈S,c x=(2/3:Q)*(H j-H (M+j)+H M):=by
   simp only[S,sum_product,Fin.sum_univ_three,c,↓reduceIte,
    show (1:Fin 3)≠0 by omega,show (2:Fin 3)≠0 by omega,
    show (2:Fin 3)≠1 by omega]
   have ha:∑ i∈Icc 1 j,(-(1/(3*(i:Q))) + -(2/(3*(M:Q)+3*(i:Q)))+1/(i:Q)) =
    (2/3:Q)*(∑ i∈Icc 1 j,1/(i:Q)) -(2/3:Q)*∑ i∈Icc 1 j,1/((M:Q)+(i:Q)):=by
    rw[mS,mS,←sB]
    exact sC rfl fun i _=> by
     field_simp;ring
   rw[←sA,←sA,ha,←cj,h7];ring
  have hJ:∑ x∈S,c x^2=(10/9:Q)*H2 j+(4/9:Q)*(H2 (M+j)-H2 M):=by
   simp only[S,sum_product,Fin.sum_univ_three,c,↓reduceIte,
    show (1:Fin 3)≠0 by omega,show (2:Fin 3)≠0 by omega,
    show (2:Fin 3)≠1 by omega]
   rw[←h8,←sA,←sA];unfold H2;rw[mS,mS,←sA]
   refine sC rfl fun i _=> by
    have h1:(-(1/(3*(i:Q))))^2=(1/9:Q)*(1/(i:Q)^2):=by ring
    have h2:(-(2/(3*(M:Q)+3*(i:Q))))^2 =(4/9:Q)*(1/((M:Q)+(i:Q))^2):=by
     rw[show 3*(M:Q)+3*(i:Q)=3*((M:Q)+(i:Q)) by ring];field_simp;ring
    rw[h1,h2];ring
  rw[hF,←hH,←hJ];exact b7 hp (by omega) S c hG
 have g:RC p 3 (1+(p:Q)*((2/3:Q)*H M) +(p:Q)^2*((2/9:Q)*(H M^2+H2 M)-(14/9:Q)*dO M))
  (1-(p:Q)*q3+(p:Q)^2*q3^2+(7/3:Q)*(p:Q)^2*H2 M):=by
  have r:=en hp hp3
  have s:RC p 1 (H M) (-(3/2:Q)*q3):=by
   refine bg hp (bv (by omega:1≤ 2) r) (bi ?_)
   have h9:¬(p∣4):=J (p:=p) (k :=4) (by omega) (by
    have h4:p≠4:=by rintro rfl;have:=hp.eq_one_or_self_of_dvd 2 ⟨2,rfl⟩;omega
    omega)
   rw[show -(3/2:Q)*q3+(3/4:Q)*(p:Q)*q3^2 -(1/3:Q)*(p:Q)*H2 M - -(3/2:Q)*q3 =
    (p:Q)^1*((3/4:Q)*q3^2-(1/3:Q)*H2 M) by ring]
   exact Y hp 1 (bn hp (V hp (be hp (G hp 3) h9) (bc hp d 2))
    (V hp (be hp (bC hp) b) (ca hp (by omega))))
  have l:=bt hp (bd hp (be hp (G hp 2) b) r)
  have t:bq p (-(3/2:Q)):=by
   rw[show -(3/2:Q)=((-3:ℤ):Q)/((2:ℕ):Q) by norm_num];exact be hp (bj hp (-3)) o
  have w:=b4 hp (bH hp (by omega)) (V hp t d) (bH hp (by omega)) (V hp t d) s s
  have e:=bt hp (bt hp (bJ hp (bd hp (be hp (G hp 2) q) (br hp w (bo p 1 (H2 M))))
   (bd hp (be hp (G hp 14) q) (e7 hp hp3))))
  convert br hp (br hp (bo p 3 1) l) e using 1
  · push_cast;ring
  · push_cast;ring
 rw[hM,y];have hm:=bd hp (V hp (bc hp (G hp 6) (p-1)) (bj hp (jacobiSym (p:ℤ) 3))) (bg hp m g)
 refine bg hp hm (bi ?_)
 have h6:(6:Q)^(p-1)=(1+(p:Q)*q2)*(1+(p:Q)*q3):=by
  have hL:(2:Q)^(p-1)=1+(p:Q)*q2:=by simpa using bA 2 hp
  have hN:(3:Q)^(p-1)=1+(p:Q)*q3:=(by simpa using bA 3 hp);rw[show (6:Q)=2*3 by norm_num,mP,hL,hN]
 rw[show ((6:ℕ):Q)=(6:Q) by norm_num,h6]
 rw[show (1+(p:Q)*q2)*(1+(p:Q)*q3)*j3 *(1-(p:Q)*q3+(p:Q)^2*q3^2+(7/3:Q)*(p:Q)^2*H2 M) -
  (j3+(p:Q)*j3*q2+(7/3:Q)*(p:Q)^2*j3*H2 M) =
  (p:Q)^3*(j3*((1+(p:Q)*q2)*q3^3 +(7/3:Q)*(q2+q3+(p:Q)*q2*q3)*H2 M)) by ring]
 exact Y hp 3 (V hp (bj hp _) (bu hp (V hp (bu hp (bC hp) (V hp (G hp p) u)) (bc hp d 3))
  (V hp (V hp (be hp (G hp 7) b) (bu hp (bu hp u d)
   (V hp (V hp (G hp p) u) d))) (ca hp (by omega)))))
private lemma fh {p r : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hr1 : 1 ≤ r) (hrN : r ≤ (p - 1) / 2) : let d:=p-1+r;
 ∀ j∈range (d/3+1),r≤ j → RC p 3 ((choose (2*j) j*choose (3*j) j*choose d (3*j):Q) *
 (-3:Q)^(d-3*j)*(choose (p+j) (d+1):Q)) ((p:Q)/(r:Q)*(bN d j *
 (1-(p:Q)/(r:Q)+(p:Q)*(H j-H (d-j))))) := by
 intro d j hj hrj;set N:=(p-1)/2;have h2N:2*N=p-1:=d0 hp hp3;have hp0:(p:Q)≠0:=z5 hp.ne_zero
 have e:¬(p∣2):=eR hp3;have h8:¬(p∣3):=ey hp3;have g:¬(p∣r):=J hr1 (by omega)
 rcases de hp hp3 with ⟨hpH1,hpH2,_⟩
 have z:3*j≤ d:=(by have:=z3 hj;omega);have hjN:j≤ N:=by omega
 have h3:(choose (3*j) j*choose d (3*j):Q) =(choose (d-j) (2*j)*choose d j:Q):=by
  have h1:choose d (3*j)*choose (3*j) j =choose d j*choose (d-j) (2*j):=by
   exact Nat.mul_left_cancel (cP (by omega:j≤ 2*j)) (by
    have hcr:=cu z;linarith)
  exact_mod_cast (by linarith:choose (3*j) j*choose d (3*j) =choose (d-j) (2*j)*choose d j)
 have c:(choose d j*choose (p+j) (d+1):Q) =(p:Q)/(r:Q)*((choose (p+(r-1)) (r-1):Q) *
  (choose (p-1) (j-r):Q) *
  ∏ i∈Icc (r+1) j,(1+(p:Q)*(1/(i:Q)))):=by
  rw[show d+1=p+r by omega]
  have o:∀ k:ℕ,r≤ k→(choose d k*choose (p+k) (p+r):Q) =(p:Q)/(r:Q)*((choose (p+(r-1)) (r-1):Q) *
   (choose (p-1) (k-r):Q) *
   ∏ i∈Icc (r+1) k,(1+(p:Q)*(1/(i:Q)))):=fun k hkr=> by
   induction k,hkr using Nat.le_induction with
   | base =>
    simp only[cE,Nat.sub_self,cR,cO,m1];have h0:=(mC (p+(r-1)) (r-1)).symm
    rw[show r-1+1=r by omega,show p+(r-1)+1=p+r by omega] at h0
    have h1:=Nat.choose_succ_right_eq d (r-1)
    have h2:r*choose d r=p*choose (p+(r-1)) (r-1):=by
     have:=(mC (p+(r-1)-1) (r-1)).symm
     simpa[show r-1+1=r by omega,show p+(r-1)=d by omega,
      show d-(r-1)=p by omega,mul_comm] using
      (show choose d r*r=choose d (r-1)*p by
       have hc:=Nat.choose_succ_right_eq d (r-1)
       rw[show r-1+1=r by omega,show d-(r-1)=p by omega] at hc
       linarith)
    have hq:(r:Q)*(choose d r:Q) =(p:Q)*(choose (p+(r-1)) (r-1):Q):=by exact_mod_cast h2
    have hr0:(r:Q)≠0:=z5 (by omega)
    have hc0:(r:Q)*(d.choose r:Q)=(p:Q)*(d.choose (r-1):Q):=by
     have h0:=Nat.choose_succ_right_eq d (r-1)
     rw[show r-1+1=r by omega,show d-(r-1)=p by omega] at h0
     exact_mod_cast (show r*d.choose r=p*d.choose (r-1) by linarith)
    have h4:(r:Q)*(choose d r:Q) =(p:Q)*(choose (p+(r-1)) (r-1):Q):=hq
    have : (choose d r:Q)*1 =(p:Q)/(r:Q)*((choose (p+(r-1)) (r-1):Q)*1*1):=by
     field_simp;linarith [h4]
    simpa using this
   | succ k hkr ih =>
    by_cases hkp:k-r< p-1
    · have hc1:((k+1:ℕ):Q)*(choose d (k+1):Q) =((p-1-(k-r):ℕ):Q)*(choose d k:Q):=by
       have h0:=bR d k
       have hn:(k+1)*choose d (k+1)=(d-k)*choose d k:=by zify [show k≤ d by omega];linarith
       rw[show d-k=p-1-(k-r) by omega] at hn;exact_mod_cast hn
      have hc2:((k-r+1:ℕ):Q)*(choose (p+(k+1)) (p+r):Q) =
       ((p+k+1:ℕ):Q)*(choose (p+k) (p+r):Q):=by
       rw[←cY (by omega:p+r≤ p+(k+1)),←cY (by omega:p+r≤ p+k),
        show p+(k+1)-(p+r)=(k-r)+1 by omega,
        show p+k-(p+r)=k-r by omega,
        show p+(k+1)=(p+k)+1 by omega]
       have h0:=(mC (p+k) (k-r)).symm;rw[mK] at h0;exact_mod_cast h0
      have hc3:((k-r+1:ℕ):Q)*(choose (p-1) (k+1-r):Q) =
       ((p-1-(k-r):ℕ):Q)*(choose (p-1) (k-r):Q):=by
       rw[show k+1-r=(k-r)+1 by omega];have h0:=bR (p-1) (k-r)
       have hn:(k-r+1)*choose (p-1) (k-r+1) =(p-1-(k-r))*choose (p-1) (k-r):=by
        zify [show k-r≤ p-1 by omega];linarith
       exact_mod_cast hn
      apply mul_left_cancel₀ (mN (by positivity:((k+1:ℕ):Q)≠0) (by positivity:((k-r+1:ℕ):Q)≠0))
      have hl:((k+1:ℕ):Q)*((k-r+1:ℕ):Q) *((choose d (k+1):Q)*(choose (p+(k+1)) (p+r):Q)) =
       (((k+1:ℕ):Q)*(choose d (k+1):Q)) *(((k-r+1:ℕ):Q)*(choose (p+(k+1)) (p+r):Q)):=by ring
      rw[hl,hc1,hc2,show ((p-1-(k-r):ℕ):Q) *(choose d k:Q)*(((p+k+1:ℕ):Q) *
       (choose (p+k) (p+r):Q)) =
       ((p-1-(k-r):ℕ):Q)*((p+k+1:ℕ):Q) *((choose d k:Q)*(choose (p+k) (p+r):Q)) by ring,ih,
       pT (by omega)]
      have hk1:(k:Q)+1≠0:=by positivity
      have q:((p+k+1:ℕ):Q)=((k+1:ℕ):Q) *(1+(p:Q)*(1/((k+1:ℕ):Q))):=by
       have : ((k+1:ℕ):Q)≠0:=(by positivity);field_simp;push_cast;ring
      rw[q]
      linear_combination -((p:Q)/(r:Q)*(choose (p+(r-1)) (r-1):Q) *
       ((k+1:ℕ):Q)*(1+(p:Q)*(1/((k+1:ℕ):Q))) *
       ∏ i∈Icc (r+1) k,(1+(p:Q)*(1/(i:Q))))*hc3
    · have : d< k+1 :=by omega
      simp[Nat.choose_eq_zero_of_lt this,Nat.choose_eq_zero_of_lt (show p-1< k+1-r by omega)]
  exact o j hrj
 have n:RC p 2 ((choose (p+(r-1)) (r-1):Q) *(choose (p-1) (j-r):Q) *
  ∏ i∈Icc (r+1) j,(1+(p:Q)*(1/(i:Q))))
  ((-1:Q)^(j-r)*(1-(p:Q)/(r:Q)+(p:Q)*(H j-H (d-j)))):=by
  have hc1:RC p 2 (choose (p+(r-1)) (r-1):Q) (1+(p:Q)*H (r-1)):=by
   refine bg hp (bv (by omega:2≤ 3) (dc hp hp3 (k:=r-1) (by omega))) (bi ?_)
   rw[show 1+(p:Q)*H (r-1)+(p:Q)^2/2*(H (r-1)^2-H2 (r-1)) -(1+(p:Q)*H (r-1)) =
    (p:Q)^2*((2:Q)⁻¹*(H (r-1)^2-H2 (r-1))) by ring]
   exact Y hp 2 (V hp (by simpa using bb hp e)
    (bn hp (bc hp (bH hp (by omega)) 2) (ca hp (by omega))))
  have hc2:RC p 2 (choose (p-1) (j-r):Q) ((-1:Q)^(j-r)*(1-(p:Q)*H (j-r))):=by
   refine bg hp (bv (by omega:2≤ 3) (bY hp hp3 (k:=j-r) (by omega))) (bi ?_)
   rw[show (-1:Q)^(j-r)*(1-(p:Q)*H (j-r) +(p:Q)^2/2*(H (j-r)^2-H2 (j-r))) -
    (-1:Q)^(j-r)*(1-(p:Q)*H (j-r)) =
    (p:Q)^2*((-1:Q)^(j-r)*(2:Q)⁻¹*(H (j-r)^2-H2 (j-r))) by ring]
   exact Y hp 2 (V hp (V hp (bc hp (bl (bC hp)) (j-r)) (by simpa using bb hp e))
    (bn hp (bc hp (bH hp (by omega)) 2) (ca hp (by omega))))
  have t:∀ i∈Icc (r+1) j,bq p (1/(i:Q)):=fun i hi=> by
   simpa[one_div] using bb hp (J (by have:=(z1 hi).1;omega) (by have:=(z1 hi).2;omega))
  have h5:∑ i∈Icc (r+1) j,1/(i:Q)=H j-H r:=by
   have hu:Icc 1 j=Icc 1 r∪Icc (r+1) j:=by ext x;simp only[mI,mU];omega
   have:=sU (f:=fun i:ℕ=> 1/(i:Q)) (s₁ := Icc 1 r) (s₂ := Icc (r+1) j)
    (z7 fun _ a b=> by simp only[mI] at a b;omega)
   rw[←hu,←cj,←cj] at this;linarith
  have hc3:RC p 2 (∏ i∈Icc (r+1) j,(1+(p:Q)*(1/(i:Q)))) (1+(p:Q)*(H j-H r)):=by
   refine bg hp (bv (by omega:2≤ 3) (b7 hp (by omega) _ _ t)) (bi ?_)
   rw[h5,show 1+(p:Q)*(H j-H r)+(p:Q)^2/2*((H j-H r)^2 -
    ∑ i∈Icc (r+1) j,(1/(i:Q))^2)-(1+(p:Q)*(H j-H r)) =
    (p:Q)^2*((2:Q)⁻¹*((H j-H r)^2 -∑ i∈Icc (r+1) j,(1/(i:Q))^2)) by ring]
   exact Y hp 2 (V hp (by simpa using bb hp e)
    (bn hp (bc hp (bn hp (bH hp (by omega)) (bH hp (by omega))) 2)
     (bU hp _ _ fun i hi=> bc hp (t i hi) 2)))
  have h:=bu hp (bC hp) (V hp (G hp p) (bH (k:=r-1) hp (by omega)))
  have l:=V hp (bc hp (bl (bC hp)) (j-r)) (bn hp (bC hp)
   (V hp (G hp p) (bH (k:=j-r) hp (by omega))))
  have m:bq p (1+(p:Q)*(H j-H r)) :=bu hp (bC hp) (V hp (G hp p)
   (bn hp (bH hp (by omega)) (bH hp (by omega))))
  have u:=b4 hp (V hp (G hp _) (G hp _)) (V hp h l) (bX hp hc3 m) m
   (b4 hp (G hp _) h (G hp _) l hc1 hc2) hc3
  have hHr:H (r-1)-H r = -(1/(r:Q)):=by
   conv_rhs => rw[show -(1/(r:Q))=H (r-1)-(H (r-1)+1/(r:Q)) by ring]
   congr 1;conv_lhs => rw[show r=(r-1)+1 by omega,ci]
   rw[show ((r-1:ℕ):Q)+1=(r:Q) by exact_mod_cast (show r-1+1=r by omega)]
  have v:RC p 2 ((1+(p:Q)*H (r-1)) *((-1:Q)^(j-r)*(1-(p:Q)*H (j-r)))*(1+(p:Q)*(H j-H r)))
   ((-1:Q)^(j-r)*(1-(p:Q)/(r:Q)+(p:Q)*(H j-H (j-r)))):=by
   apply bi
   have w:H (r-1)=H r-1/(r:Q):=by linarith
   rw[w,show (1+(p:Q)*(H r-1/(r:Q))) *((-1:Q)^(j-r)*(1-(p:Q)*H (j-r)))*(1+(p:Q)*(H j-H r)) -
    (-1:Q)^(j-r)*(1-(p:Q)/(r:Q)+(p:Q)*(H j-H (j-r))) =
    (p:Q)^2*((-1:Q)^(j-r)*(-(H r-(r:Q)⁻¹)*H (j-r) +(H r-(r:Q)⁻¹)*(H j-H r)-H (j-r)*(H j-H r) -
     (p:Q)*(H r-(r:Q)⁻¹)*H (j-r)*(H j-H r))) by ring]
   have ha:=bn hp (bH hp (k:=r) (by omega)) (bb hp g);have hb:=bH hp (k:=j-r) (by omega)
   have hc:=bn hp (bH hp (k:=j) (by omega)) (bH hp (k:=r) (by omega))
   exact Y hp 2 (V hp (bc hp (bl (bC hp)) (j-r)) (bn hp (bn hp (bu hp (V hp (bl ha) hb)
    (V hp ha hc)) (V hp hb hc))
    (V hp (V hp (V hp (G hp p) ha) hb) hc)))
  refine bg hp (bg hp u v) ?_
  have h6:RC p 2 ((p:Q)*H (j-r)) ((p:Q)*H (d-j)) :=bt hp (bV (by
   simpa[show p-1-(j-r)=d-j by omega] using dr hp hp3 (k:=j-r) (by omega)))
  have hm:=bd hp (bc hp (bl (bC hp)) (j-r)) (bJ hp (bo p 2 (1-(p:Q)/(r:Q)+(p:Q)*H j)) h6)
  convert hm using 1<;> ring
 have h7:(-3:Q)^(d-3*j)*(-1:Q)^(j-r)=(3:Q)^(d-3*j):=by
  rw[show (-3:Q)=(-1)*3 by norm_num,mP,mR2,←pA,
   show d-3*j+(j-r)=2*(N-j) by omega,(eT _).neg_one_pow,oM]
 have y:(choose (2*j) j*choose (3*j) j*choose d (3*j):Q) *(-3:Q)^(d-3*j)*(choose (p+j) (d+1):Q) =
  (p:Q)*((1/(r:Q))*((choose (2*j) j*choose (d-j) (2*j):Q) *
   (-3:Q)^(d-3*j))*((choose (p+(r-1)) (r-1):Q) *(choose (p-1) (j-r):Q) *
    ∏ i∈Icc (r+1) j,(1+(p:Q)*(1/(i:Q))))):=by
  calc (choose (2*j) j:Q)*(choose (3*j) j:Q) *
        (choose d (3*j):Q)*(-3:Q)^(d-3*j) *
        (choose (p+j) (d+1):Q)
      = (choose (2*j) j:Q)*((choose (3*j) j:Q) *(choose d (3*j):Q))*(-3:Q)^(d-3*j) *
          (choose (p+j) (d+1):Q):=by ring
    _=(choose (2*j) j:Q)*(choose (d-j) (2*j):Q) *
          (-3:Q)^(d-3*j)*((choose d j:Q) *(choose (p+j) (d+1):Q)):=by rw[h3];ring
    _=_:=by rw[c];ring
 rw[y]
 have hm:=bt hp (bd hp (V hp (by simpa[one_div] using bb hp g) (V hp (V hp (G hp (choose (2*j) j))
  (G hp (choose (d-j) (2*j))))
  (bc hp (bl (bB hp 3)) (d-3*j))))
  n)
 rw[oD];convert hm using 1;unfold bN;rw[←h7];ring
private lemma eo {p r : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hr1 : 1 ≤ r) (hrN : r ≤ (p - 1) / 2) : let d:=p-1+r;let j3:=(jacobiSym (p:ℤ) 3:Q);
 RC p 3 ((-2:Q)^d*∑ j∈range (d/3+1), (choose (2*j) j*choose (3*j) j*choose d (3*j):Q) *
 (-3:Q)^(d-3*j)*(choose (p+j) (d+1):Q)) ((p:Q)*(-2:Q)^r/(r:Q) *
 ((j3-Ad (r-1))*(1+(p:Q)*fQ p 2-(p:Q)/(r:Q)) - (1/3:Q)*(p:Q)*Gd (r-1))) := by
 intro d j3;set N:=(p-1)/2;have h2N:2*N=p-1:=d0 hp hp3;have hp0:(p:Q)≠0:=z5 hp.ne_zero
 have s:¬(p∣2):=eR hp3;have f:¬(p∣3):=ey hp3;have c:¬(p∣r):=J hr1 (by omega)
 rcases de hp hp3 with ⟨hpH1,hpH2,_⟩
 have hC:=fh hp hp3 hr1 hrN
 have hD:∀ j∈range (d/3+1),j< r →RC p 2 (bN d j*(1-(p:Q)/(r:Q)+(p:Q)*(H j-H (d-j))))
  (if j≤(r-1)/3 then
   3*(p:Q)*bN (r-1) j*(H j-H (r-1-j)-1/(r:Q)) else 0) :=
  fun j _ hjr=> by
   have h5:RC p 2 (1-(p:Q)/(r:Q)+(p:Q)*(H j-H (d-j))) ((p:Q)*(H j-H (r-1-j)-1/(r:Q))):=by
    have hs:=hpH1 (r-1-j) (by omega);rw[show p+(r-1-j)=d-j by omega] at hs
    have h6:=bJ hp (bo p 2 (1-(p:Q)/(r:Q)+(p:Q)*H j)) hs
    convert h6 using 1<;> ring
   have n:bq p (bN d j):=by
    unfold bN;exact V hp (V hp (G hp _) (G hp _)) (bc hp (bB hp 3) (d-3*j))
   refine bg hp (bd hp n h5) ?_
   have e:bq p (H j-H (r-1-j)-1/(r:Q)) :=bn hp (bn hp (bH hp (by omega)) (bH hp (by omega)))
    (by simpa[one_div] using bb hp c)
   rw[show bN d j*((p:Q)*(H j-H (r-1-j)-1/(r:Q))) =
    (p:Q)*(bN d j*(H j-H (r-1-j)-1/(r:Q))) by ring]
   by_cases hj3:j≤(r-1)/3
   · rw[if_pos hj3,show 3*(p:Q)*bN (r-1) j *(H j-H (r-1-j)-1/(r:Q)) =
      (p:Q)*(3*bN (r-1) j*(H j-H (r-1-j)-1/(r:Q))) by ring]
     refine bt hp (bE hp ?_ e)
     have g:RC p 1 (choose (p+(r-1-j)) (2*j):Q) (choose (r-1-j) (2*j):Q):=by
      have hl:∀ m:ℕ,m≤ r-1-j →RC p 1 (choose (p+(r-1-j)) m:Q) (choose (r-1-j) m:Q):=by
       intro m hm;induction m with
       | zero=> simp[bo]
       | succ k ih =>
        have hE:=J (p:=p) (k:=k+1) (by omega) (by omega);apply cb hp hE
        have ha:=bR (p+(r-1-j)) k;have hb:=bR (r-1-j) k
        have hF:((k+1:ℕ):Q)*(choose (p+(r-1-j)) (k+1):Q) =((p:Q)+((r-1-j-k:ℕ):Q)) *
         (choose (p+(r-1-j)) k:Q):=by
         have hn:(k+1)*choose (p+(r-1-j)) (k+1) =(p+(r-1-j-k))*choose (p+(r-1-j)) k:=by
          have h0:=Nat.choose_succ_right_eq (p+(r-1-j)) k
          rw[show p+(r-1-j)-k=p+(r-1-j-k) by omega] at h0;linarith
         exact_mod_cast hn
        have hG:((k+1:ℕ):Q)*(choose (r-1-j) (k+1):Q) =((r-1-j-k:ℕ):Q)*(choose (r-1-j) k:Q):=by
         have hn:(k+1)*choose (r-1-j) (k+1) =(r-1-j-k)*choose (r-1-j) k:=by
          zify [show k≤ r-1-j by omega];linarith
         exact_mod_cast hn
        rw[hF,hG,aM];simpa using br hp (Y hp 1 (G hp _)) (bd hp (G hp _) (ih (by omega)))
      exact hl (2*j) (by omega)
     have hJ:RC p 1 ((3:Q)^(d-3*j)) (3*(3:Q)^(r-1-3*j)):=by
      have hL:(3:Q)^(p-1)=1+(p:Q)*fQ p 3:=by unfold fQ fermatQuot;field_simp;ring
      rw[show d-3*j=(p-1)+1+(r-1-3*j) by omega,pA,pS,hL];apply bi
      rw[show (1+(p:Q)*fQ p 3)*3*(3:Q)^(r-1-3*j) -3*(3:Q)^(r-1-3*j) =
       (p:Q)^1*(3*fQ p 3*(3:Q)^(r-1-3*j)) by ring]
      exact Y hp 1 (V hp (V hp (G hp 3) (bK hp f)) (by simpa using bc hp (G hp 3) _))
     unfold bN;rw[show d-j=p+(r-1-j) by omega];have v:bq p (3:Q):=by simpa using G hp 3
     have hm:=b4 hp (V hp (G hp (choose (p+(r-1-j)) (2*j))) (G hp (choose (2*j) j)))
      (V hp (G hp (choose (r-1-j) (2*j))) (G hp (choose (2*j) j)))
      (bc hp v (d-3*j)) (V hp v (bc hp v (r-1-3*j)))
      (bE hp g (G hp (choose (2*j) j))) hJ
     convert hm using 1;ring
   · rw[if_neg hj3]
     have w:p∣choose (d-j) (2*j):=by
      have h1:r-1-j< 2*j:=(by omega);have h2:2*j< p:=by omega
      have h7:p∣choose (p+(r-1-j)) (2*j)*(2*j).factorial:=by
       rw[mK,←Nat.descFactorial_eq_factorial_mul_choose]
       have : Nat.descFactorial (p+(r-1-j)) (2*j) =∏ i∈range (2*j),(p+(r-1-j)-i):=by
        generalize 2*j=t;induction t with
        | zero=> simp
        | succ k ih=> rw[Nat.descFactorial_succ,prod_range_succ,ih,mK]
       rw[this]
       exact dvd_trans (dvd_refl p) (by
        simpa[show p+(r-1-j)-(r-1-j)=p by omega] using
         Finset.dvd_prod_of_mem (fun i=> p+(r-1-j)-i) (z4 h1))
      have h8:¬(p∣(2*j).factorial):=mt hp.dvd_factorial.mp (by omega)
      rw[show d-j=p+(r-1-j) by omega];exact (hp.dvd_mul.mp h7).resolve_right h8
     rcases w with ⟨q,hq⟩
     unfold bN;rw[hq];push_cast
     rw[show (p:Q)*((((p:Q)*(q:Q))*(choose (2*j) j:Q) *(3:Q)^(d-3*j))*(H j-H (r-1-j)-1/(r:Q))) =
      (p:Q)^2*((q:Q)*(choose (2*j) j:Q)*(3:Q)^(d-3*j) *(H j-H (r-1-j)-1/(r:Q))) by ring]
     exact Y hp 2 (V hp (V hp (V hp (G hp q) (G hp _)) (by simpa using bc hp (G hp 3) _)) e)
 have y:RC p 2 (Ad d) (j3+2*Ad (r-1)-(4/3:Q)*(p:Q)*Gd (r-1)):=by
  have hsp:Ad d=Ad (p-1)+∑ u∈range r,(choose (2*(p+u)) (p +u):Q):=by
   unfold Ad;have hu:range (d+1)=range p∪Icc p d:=by ext x;simp only[mR,mI,mU];omega
   rw[hu,sU (z7 fun _ a b=> by
    simp only[mR,mI] at a b;omega),
    show p-1+1=p by omega]
   congr 1
   refine sJ (fun x _=> x-p) (fun x hx=> z4 (by have:=z1 hx;omega)) (fun x1 hx1 x2 hx2 h=> by
    have:=z1 hx1;have:=z1 hx2;omega)
    (fun u hu=>⟨p+u,z2 ⟨by omega,by have:=z3 hu;omega⟩,by omega⟩)
    (fun x hx=> by have:=z1 hx;rw[show p+(x-p)=x by omega])
  have hsum:RC p 2 (∑ u∈range r,(choose (2*(p+u)) (p+u):Q)) (∑ u∈range r,
   (2*(choose (2*u) u:Q)*(1+2*(p:Q)*(H (2*u)-H u)))) :=
   bD hp _ _ _ fun u hu => df hp hp3 (by have:=z3 hu;omega)
  have hrhs:∑ u∈range r,(2*(choose (2*u) u:Q)*(1+2*(p:Q)*(H (2*u)-H u))) =
   2*Ad (r-1)-(4/3:Q)*(p:Q)*Gd (r-1):=by
   unfold Ad Gd;rw[show r-1+1=r by omega]
   have h0:∑ u∈Icc 1 (r-1),(choose (2*u) u:Q)*(H u-H (2*u)) =
    ∑ u∈range r,(choose (2*u) u:Q)*(H u-H (2*u)):=by
    rw[show r=(r-1)+1 by omega,sP];simp only[dX,s0,m0,a0]
    exact (sJ (fun k _=> k+1) (fun k hk=> z2 ⟨by omega,by have:=z3 hk;omega⟩)
     (fun _ _ _ _ h=> by omega)
     (fun u hu=>⟨u-1,z4 (by have:=z1 hu;omega),by have:=z1 hu;omega⟩) (fun _ _=> rfl)).symm
   rw[h0,←mA,mS,mS,←sB];exact sC rfl fun u _=> by ring
  rw[hsp,show j3+2*Ad (r-1)-(4/3:Q)*(p:Q)*Gd (r-1) =
   j3+(2*Ad (r-1)-(4/3:Q)*(p:Q)*Gd (r-1)) by ring,←hrhs]
  exact br hp (dz hp hp3) hsum
 have o:RC p 2 ((p:Q)*Gd d) (-3*Ad (r-1)+4*(p:Q)*Gd (r-1)):=by
  have hsp:(p:Q)*Gd d=(p:Q)*Gd (p-1) +3*∑ u∈range r,(choose (2*(p+u)) (p+u):Q) *
   ((p:Q)*H (p+u)-(p:Q)*H (2*p+2*u)):=by
   unfold Gd;have hu:Icc 1 d=Icc 1 (p-1)∪Icc p d:=by ext x;simp only[mI,mU];omega
   rw[hu,sU (z7 fun _ a b=> by
    simp only[mI] at a b;omega),mL,mL];congr 1
   rw[←mA,mK (p:Q) 3,mA,mS];congr 1
   refine sJ (fun x _=> x-p) (fun x hx=> z4 (by have:=z1 hx;omega)) (fun x1 hx1 x2 hx2 h=> by
    have:=z1 hx1;have:=z1 hx2;omega)
    (fun u hu=>⟨p+u,z2 ⟨by omega,by have:=z3 hu;omega⟩,by omega⟩)
    (fun x hx=> by
     have:=(z1 hx).1
     rw[show p+(x-p)=x by omega,show 2*p+2*(x-p)=2*x by omega];ring)
  have hsum:RC p 2 (∑ u∈range r,(choose (2*(p+u)) (p+u):Q) *((p:Q)*H (p+u)-(p:Q)*H (2*p+2*u)))
   (∑ u∈range r,(-(choose (2*u) u:Q) +4*(p:Q)*(choose (2*u) u:Q)*(H u-H (2*u)))):=by
   refine bD hp _ _ _ fun u hu => ?_
   have hur:u< r:=z3 hu;have hM:=df hp hp3 (u:=u) (by omega)
   have hH:=bJ hp (hpH1 u (by omega)) (hpH2 (2*u) (by omega))
   have hN:=bn hp (bH hp (k:=u) (by omega)) (bH hp (k:=2*u) (by omega))
   have h9:=bn hp (bH hp (k:=2*u) (by omega)) (bH hp (k:=u) (by omega))
   have hP:=V hp (V hp (G hp 2) (G hp (choose (2*u) u))) (bu hp (bC hp) (V hp (V hp (G hp 2)
    (G hp p)) h9))
   have hA:=bn hp (bu hp (bC hp) (V hp (G hp p) (bH hp (k:=u) (by omega))))
    (bu hp (be hp (G hp 3) s) (V hp (G hp p) (bH hp (k:=2*u) (by omega))))
   have hm:=b4 hp (G hp (choose (2*(p+u)) (p+u))) hP (bX hp hH hA) hA hM hH;refine bg hp hm (bi ?_)
   simp only[cF2]
   rw[show 2*(choose (2*u) u:Q)*(1+2*(p:Q)*(H (2*u)-H u)) *(1+(p:Q)*H u-(3/2+(p:Q)*H (2*u))) -
    (-(choose (2*u) u:Q) +4*(p:Q)*(choose (2*u) u:Q)*(H u-H (2*u))) =
    (p:Q)^2*(-4*(choose (2*u) u:Q)*(H u-H (2*u))^2) by ring]
   exact Y hp 2 (V hp (V hp (bl (bB hp 4)) (G hp (choose (2*u) u))) (bc hp hN 2))
  have hrhs:3*∑ u∈range r,(-(choose (2*u) u:Q) +4*(p:Q)*(choose (2*u) u:Q)*(H u-H (2*u))) =
   -3*Ad (r-1)+4*(p:Q)*Gd (r-1):=by
   unfold Ad Gd;rw[show r-1+1=r by omega]
   have h0:∑ u∈Icc 1 (r-1),(choose (2*u) u:Q)*(H u-H (2*u)) =
    ∑ u∈range r,(choose (2*u) u:Q)*(H u-H (2*u)):=by
    rw[show r=(r-1)+1 by omega,sP];simp only[dX,s0,m0,a0]
    exact (sJ (fun k _=> k+1) (fun k hk=> z2 ⟨by omega,by have:=z3 hk;omega⟩)
     (fun _ _ _ _ h=> by omega)
     (fun u hu=>⟨u-1,z4 (by have:=z1 hu;omega),by have:=z1 hu;omega⟩) (fun _ _=> rfl)).symm
   rw[h0,←mA,mS,mS,mS,←sA];exact sC rfl fun _ _=> by ring
  rw[hsp,←hrhs];simpa using br hp (bt hp (dD hp hp3)) (bd hp (G hp 3) hsum)
 have l:RC p 3 (∑ j∈range (d/3+1),(choose (2*j) j*choose (3*j) j*choose d (3*j):Q) *
  (-3:Q)^(d-3*j)*(choose (p+j) (d+1):Q))
  ((p:Q)/(r:Q)*((j3-Ad (r-1))*(1-(p:Q)/(r:Q)) -(1/3:Q)*(p:Q)*Gd (r-1))):=by
  have h1:RC p 3 (∑ j∈range (d/3+1),(choose (2*j) j*choose (3*j) j*choose d (3*j):Q) *
   (-3:Q)^(d-3*j)*(choose (p+j) (d+1):Q))
   ((p:Q)/(r:Q)*∑ j∈range (d/3+1),(if r≤ j then bN d j *
    (1-(p:Q)/(r:Q)+(p:Q)*(H j-H (d-j))) else 0)):=by
   rw[mS];refine bD hp _ _ _ fun j hj => ?_
   by_cases hrj:r≤ j
   · rw[if_pos hrj];exact hC j hj hrj
   · rw[if_neg hrj,m0,c0 (show p+j< d+1 by omega)];simp[bo]
  refine bg hp h1 ?_
  rw[div_eq_mul_one_div (p:Q),mA,mA];refine bt hp (bd hp (by simpa[one_div] using bb hp c) ?_)
  have hsp:∑ j∈range (d/3+1),(if r≤ j then bN d j *(1-(p:Q)/(r:Q)+(p:Q)*(H j-H (d-j))) else 0) =
   (Ad d*(1-(p:Q)/(r:Q))+(p:Q)*Gd d) -∑ j∈range (d/3+1),(if j< r then bN d j *
    (1-(p:Q)/(r:Q)+(p:Q)*(H j-H (d-j))) else 0):=by
   rw[←dH d,←dl d,sM,mS,←sA,←sB]
   refine sC rfl fun j _=> by
    by_cases hrj:r≤ j
    · rw[if_pos hrj,if_neg (by omega)];ring
    · rw[if_neg hrj,if_pos (by omega)];ring
  have z:RC p 2 (∑ j∈range (d/3+1),(if j< r then bN d j *
   (1-(p:Q)/(r:Q)+(p:Q)*(H j-H (d-j))) else 0))
   (3*(p:Q)*Gd (r-1)-3*(p:Q)/(r:Q)*Ad (r-1)):=by
   have hs:=bD hp (r:=2) (range (d/3+1)) (fun j=> if j< r then bN d j *
    (1-(p:Q)/(r:Q)+(p:Q)*(H j-H (d-j))) else 0)
    (fun j=> if j≤(r-1)/3 then
     3*(p:Q)*bN (r-1) j*(H j-H (r-1-j)-1/(r:Q)) else 0)
    fun j hj=> by
     by_cases hjr:j< r
     · rw[if_pos hjr];exact hD j hj hjr
     · rw[if_neg hjr,if_neg (by omega)];exact bo p 2 0
   have hB:∑ j∈range (d/3+1),(if j≤(r-1)/3 then
    3*(p:Q)*bN (r-1) j*(H j-H (r-1-j)-1/(r:Q)) else 0) =
    3*(p:Q)*Gd (r-1)-3*(p:Q)/(r:Q)*Ad (r-1):=by
    rw[←sF,show (range (d/3+1)).filter (· ≤ (r-1)/3) =range ((r-1)/3+1) by
     ext x;simp only[mF,mR];omega,
     ←dl (r-1),←dH (r-1),mS,mS,
     ←sB]
    exact sC rfl fun _ _=> by ring
   rwa[hB] at hs
  simp_rw[←div_eq_mul_one_div];rw[hsp];have h3:=bn hp (bC hp) (V hp (G hp p) (bb hp c))
  have hc:=bJ hp (br hp (bE hp y h3) o) z;refine bg hp hc (bi ?_)
  simp_rw[←dI]
  rw[show ((j3+2*Ad (r-1)-(4/3:Q)*(p:Q)*Gd (r-1)) *
   (1-(p:Q)/(r:Q))+(-3*Ad (r-1)+4*(p:Q)*Gd (r-1)) -
   (3*(p:Q)*Gd (r-1)-3*(p:Q)/(r:Q)*Ad (r-1))) -
   ((j3-Ad (r-1))*(1-(p:Q)/(r:Q))-(1/3:Q)*(p:Q)*Gd (r-1)) =
   (p:Q)^2*((4/3:Q)*(r:Q)⁻¹*Gd (r-1)) by ring]
  have hGd_i:bq p (Gd (r-1)):=V hp (G hp 3) (bU hp _ _ fun k hk=> V hp (G hp _)
   (bn hp (bH hp (by have:=(z1 hk).2;omega)) (bH hp (by have:=(z1 hk).2;omega))))
  exact Y hp 2 (V hp (V hp (be hp (G hp 4) f) (bb hp c)) hGd_i)
 have hR:(-2:Q)^d=(1+(p:Q)*fQ p 2)*(-2:Q)^r:=by
  rw[show d=(p-1)+r by omega,pA,show (-2:Q)^(p-1)=(2:Q)^(p-1) by
   rw[show (-2:Q)=(-1)*2 by norm_num,mP,(show Even (p-1) from ⟨N,by omega⟩).neg_one_pow,oM]]
  congr 1;unfold fQ fermatQuot;field_simp;ring
 have hm:=bd hp (bc hp (bl (bB hp 2)) d) l;refine bg hp hm (bi ?_)
 rw[hR];have hS:=bK hp s;have h4:bq p (Ad (r-1)) :=bU hp _ _ fun k _=> G hp (choose (2*k) k)
 have hGd_i:bq p (Gd (r-1)):=V hp (G hp 3) (bU hp _ _ fun k hk=> V hp (G hp _)
  (bn hp (bH hp (by have:=(z1 hk).2;omega)) (bH hp (by have:=(z1 hk).2;omega))))
 rw[show (1+(p:Q)*fQ p 2)*(-2:Q)^r *((p:Q)/(r:Q)*((j3-Ad (r-1))*(1-(p:Q)/(r:Q)) -
  (1/3:Q)*(p:Q)*Gd (r-1))) -
  (p:Q)*(-2:Q)^r/(r:Q) *((j3-Ad (r-1))*(1+(p:Q)*fQ p 2-(p:Q)/(r:Q)) -(1/3:Q)*(p:Q)*Gd (r-1)) =
  (p:Q)^3*((-2:Q)^r*(r:Q)⁻¹*fQ p 2 *(-(j3-Ad (r-1))*(r:Q)⁻¹-(1/3:Q)*Gd (r-1))) by ring]
 exact Y hp 3 (V hp (V hp (V hp (bc hp (bl (bB hp 2)) r) (bb hp c)) hS)
  (bn hp (V hp (bl (bn hp (bj hp _) h4)) (bb hp c)) (V hp (be hp (bC hp) f) hGd_i)))
private lemma eQ {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
 let N:=(p-1)/2;let M:=p/3;let j3:=(jacobiSym (p:ℤ) 3:Q);let q2:=fQ p 2;
 RC p 3 (-(1/2:Q)*(p:Q)*j3*c4 p (-2)+(1/3:Q)*(p:Q)^2*j3*H2 M + (p:Q)*((3/2:Q)+(p:Q)*q2) *
 (∑ k∈range (N+1),(-4:Q)^k*(choose N k:Q)*bk k (-2)) - (p:Q)^2 *
 (∑ k∈range (N+1),(-4:Q)^k*(choose N k:Q)*bL k (-2)) + (3/4:Q)*(p:Q)^2 * (∑ k∈range (N+1),
 (-4:Q)^k*(choose N k:Q)*(H k*bk k (-2)))) (-(p:Q)*j3*q2-(3/2:Q)*(p:Q)^2*j3*H2 M) := by
 let _:Fact p.Prime:=⟨hp⟩;intro N M j3 q2;let q3:=fQ p 3;have h2N:2*N=p-1:=d0 hp hp3
 have b:¬(p∣2):=eR hp3;have h:¬(p∣3):=ey hp3
 have g:¬(p∣4):=J (p:=p) (k:=4) (by omega) (by
  by_contra h4;have : p=4:=by omega
  subst this;have:=hp.eq_one_or_self_of_dvd 2 ⟨2,rfl⟩;omega)
 have u7:¬(p∣6):=fun hd=>(hp.dvd_mul.mp (show p∣2*3 from hd)).elim b h
 have j:¬(p∣9):=fun hd=>(hp.dvd_mul.mp (show p∣3*3 from hd)).elim h h;have l:bq p q2:=bK hp b
 have f:bq p q3:=bK hp h;have i:bq p (-3:Q):=bj hp (-3)
 have e:bq p (-(1/3:Q)):=by simpa[one_div] using bl (bb hp h)
 rcases ep hp hp3 with ⟨l23q,hl23i,hl23z,hsF2⟩
 rcases cd hp hp3 with ⟨_,hdSN,hl3ih,hl3h,_,_⟩
 rcases fo hp hp3 with ⟨hu1z,hu3z,hu4z⟩
 rcases ek N with ⟨_,hPb,hPc,hPd⟩
 set U1:Q:=∑ m∈Icc 1 N,(-(1/3:Q))^m/(m:Q)*H m;set U3:Q:=∑ m∈Icc 1 N,(-3:Q)^m/(m:Q)*bk m (1/9:Q)
 set U4:Q:=∑ m∈Icc 1 N,(-(1/3:Q))^m/(m:Q)*bk m 9
 have u1:bq p (1/9:Q):=by simpa[one_div] using bb hp j
 have s:bq p U1:=bU hp _ _ fun m hm=> V hp (be hp (bc hp e m) (J (z1 hm).1
  (by have:=(z1 hm).2;omega)))
  (bH hp (by have:=(z1 hm).2;omega))
 have w:bq p U3:=bU hp _ _ fun m hm=> V hp (be hp (bc hp i m) (J (z1 hm).1
  (by have:=(z1 hm).2;omega)))
  (ce hp (by have:=(z1 hm).2;omega) u1)
 have t:bq p U4:=bU hp _ _ fun m hm=> V hp (be hp (bc hp e m) (J (z1 hm).1
  (by have:=(z1 hm).2;omega)))
  (ce hp (by have:=(z1 hm).2;omega) (G hp 9))
 have h5:RC p 1 ((-3:Q)^N) j3:=by
  refine bg hp (bv (by omega:1≤ 2) (b9 hp hp3)) (bi ?_)
  rw[show j3*(1+(p:Q)/2*q3)-j3=(p:Q)^1*((1/2:Q)*j3*q3) by ring]
  exact Y hp 1 (V hp (V hp (be hp (bC hp) b) (bj hp _)) f)
 have h9:RC p 2 ((-3:Q)^N*(bk N (-3)-bk N (-(1/3:Q)))) (j3*(-q3-(5/9:Q)*(p:Q)*H2 M)):=by
  have ha:=b9 hp hp3
  have u2:=V hp (bj hp (jacobiSym p 3)) (bu hp (bC hp) (V hp (V hp (G hp p) (be hp (bC hp) b)) f))
  have hA:¬(p∣18):=fun hd=>(hp.dvd_mul.mp (show p∣2*9 from hd)).elim b j
  have h2i:=bn hp (bu hp (bl f) (V hp (V hp (be hp (bC hp) b) (G hp p)) (bc hp f 2)))
   (V hp (V hp (be hp (G hp 5) j) (G hp p)) (ca hp (k:=M) (by omega)))
  have hm:=b4 hp (bc hp i N) (by convert u2 using 1;ring)
   (bn hp (ce hp (by omega) i) (ce hp (by omega) e))
   h2i ha hdSN
  refine bg hp hm (bi ?_)
  have heq:(jacobiSym (p:ℤ) 3:Q)*(1+(p:Q)/2*fQ p 3) *(-q3+1/((2:ℕ):Q)*(p:Q)*q3^2 -
   ((5:ℕ):Q)/((9:ℕ):Q)*(p:Q)*H2 M) -
   j3*(-q3-(5/9:Q)*(p:Q)*H2 M) =
   (p:Q)^2*(j3*q3*((1/4:Q)*q3^2-(5/18:Q)*H2 M)):=by
   dsimp only[j3,q3];push_cast;ring
  rw[heq]
  exact Y hp 2 (V hp (V hp (bj hp _) f) (bn hp (V hp (be hp (bC hp) g) (bc hp f 2))
   (V hp (be hp (G hp 5) hA) (ca hp (by omega)))))
 have hB:RC p 1 ((-3:Q)^N*∑ m∈Icc 1 N,(-(1/3:Q))^m/(m:Q)*(bk m 9-H m)) (j3*(U4-U1)):=by
  have heq:∑ m∈Icc 1 N,(-(1/3:Q))^m/(m:Q)*(bk m 9-H m) =U4-U1:=by
   dsimp only[U4,U1];rw[←sB];exact sC rfl fun _ _=> by ring
  rw[heq];exact bE hp h5 (bn hp t s)
 have hC:RC p 1 ((-3:Q)^N*∑ m∈Icc 1 N,((-3:Q)^m/(m:Q)*(H m-bk m (1/9:Q)) -
  (-(1/3:Q))^m/(m:Q)*(bk m 9-H m) +
  1/(m:Q)*(bk m (-3)-bk m (-(1/3:Q)))))
  (j3*((bL N (-3)-bL N (-(1/3:Q)))+2*U1-U3-U4+2*q2*q3)):=by
  have hG:∀ z:Q,∑ m∈Icc 1 N,1/(m:Q)*bk m z =H N*bk N z-(∑ m∈Icc 1 N,z^m/(m:Q)*H m)+bL N z :=
   fun z=> by
    have : ∀ n:ℕ,∑ m∈Icc 1 n,1/(m:Q)*bk m z =H n*bk n z-(∑ m∈Icc 1 n,z^m/(m:Q)*H m)+bL n z :=
     fun n=> by
      induction n with
      | zero=> simp[bk,bL]
      | succ n ih =>
       rw[sT (by omega),ih,sT (by omega),ci]
       have hs:bk (n+1) z=bk n z+z^(n+1)/((n+1:ℕ):Q):=by unfold bk;rw[sT (by omega)]
       have hl:bL (n+1) z=bL n z+z^(n+1)/((n+1:ℕ):Q)^2:=by unfold bL;rw[sT (by omega)]
       have : (n:Q)+1≠0:=(by positivity);rw[hs,hl];push_cast;field_simp;ring
    exact this N
  have u3:∑ m∈Icc 1 N,((-3:Q)^m/(m:Q)*(H m-bk m (1/9:Q)) -(-(1/3:Q))^m/(m:Q)*(bk m 9-H m) +
   1/(m:Q)*(bk m (-3)-bk m (-(1/3:Q)))) =
   (bL N (-3)-bL N (-(1/3:Q)))+2*U1-U3-U4 +H N*(bk N (-3)-bk N (-(1/3:Q))):=by
   have h1:=hG (-3);have h2:=hG (-(1/3:Q))
   have hsp:∑ m∈Icc 1 N,((-3:Q)^m/(m:Q)*(H m-bk m (1/9:Q)) -(-(1/3:Q))^m/(m:Q)*(bk m 9-H m) +
    1/(m:Q)*(bk m (-3)-bk m (-(1/3:Q)))) =
    (∑ m∈Icc 1 N,(-3:Q)^m/(m:Q)*H m)-U3-U4+U1 +(∑ m∈Icc 1 N,1/(m:Q)*bk m (-3)) -
     (∑ m∈Icc 1 N,1/(m:Q)*bk m (-(1/3:Q))):=by
    dsimp only[U1,U3,U4];simp only[←sB,←sA];exact sC rfl fun _ _=> by ring
   linarith
  have hH:RC p 1 (H N) (-2*q2):=by
   refine bg hp (bv (by omega:1≤ 2) (dG hp hp3)) (bi ?_)
   rw[show -2*q2+(p:Q)*q2^2 - -2*q2=(p:Q)^1*q2^2 by ring];exact Y hp 1 (bc hp l 2)
  have hD:RC p 1 (bk N (-3)-bk N (-(1/3:Q))) (-q3):=by
   refine bg hp (bv (by omega:1≤ 2) hdSN) (bi ?_)
   rw[show -q3+(1/2:Q)*(p:Q)*q3^2-(5/9:Q)*(p:Q)*H2 M - -q3 =
    (p:Q)^1*((1/2:Q)*q3^2-(5/9:Q)*H2 M) by ring]
   exact Y hp 1 (bn hp (V hp (be hp (bC hp) b) (bc hp f 2))
    (V hp (be hp (G hp 5) j) (ca hp (by omega))))
  have hE:=b4 hp (bH hp (by omega)) (V hp (bl (bB hp 2)) l)
   (bn hp (ce hp (by omega) i) (ce hp (by omega) e))
   (bl f) hH hD
  have o:=bn hp (bn hp (bu hp (bn hp (ct hp (N:=N) (by omega) i) (ct hp (N:=N) (by omega) e))
   (V hp (G hp 2) s)) w) t
  have h0:=br hp (bo p 1 ((bL N (-3)-bL N (-(1/3:Q)))+2*U1-U3-U4))
   (show RC p 1 (H N*(bk N (-3)-bk N (-(1/3:Q)))) (2*q2*q3) by
    convert hE using 1;ring)
  rw[u3]
  exact b4 hp (bc hp i N) (bj hp _) (bu hp o (V hp (bH hp (by omega))
   (bn hp (ce hp (by omega) i) (ce hp (by omega) e))))
   (bu hp o (V hp (V hp (G hp 2) l) f))
   h5 h0
 have h3:RC p 1 ((1/2:Q)*l23q+(1/2:Q)*(q2*q3) +(3/4:Q)*(bL N (-3)-bL N (-(1/3:Q))) +
  (5/2:Q)*U1-(3/4:Q)*U3-(7/4:Q)*U4) (-H2 M):=by
  have h2i:=be hp (bC hp) b;have h6:=be hp (G hp 3) g;have hJ:=be hp (G hp 5) b
  have hL:=be hp (G hp 7) g;have h7:=bn hp (ct hp (N:=N) (by omega) i) (ct hp (N:=N) (by omega) e)
  have hM:=V hp h2i hl23i;have hN:=V hp h2i (V hp l f);have hP:=V hp h6 h7;have hR:=V hp hJ s
  have hS:=V hp h6 w;have hT:=V hp hL t
  have u4:bq p ((1/2:Q)*l23q+(1/2:Q)*(q2*q3) +(3/4:Q)*(bL N (-3)-bL N (-(1/3:Q))) +
   (5/2:Q)*U1-(3/4:Q)*U3-(7/4:Q)*U4):=by
   simpa[Nat.cast_ofNat] using bn hp (bn hp (bu hp (bu hp (bu hp hM hN) hP) hR) hS) hT
  rw[bG hp u4 (bl (ca hp (by omega))),b6]
  have v:∀(c d:ℕ) (hd:¬(p∣d)) (x:Q) (hx:bq p x),
   bf p (((c:Q)/(d:Q))*x)=(c:Zp p)*(d:Zp p)⁻¹*bf p x :=
   fun c d hd x hx=> by
    rw[bz hp (be hp (G hp c) hd) hx,bP hp (G hp c) hd,bm]
  have q:bq p ((1/2:Q)*l23q):=(by simpa using hM);have r:bq p ((1/2:Q)*(q2*q3)):=by simpa using hN
  have u:bq p ((3/4:Q)*(bL N (-3)-bL N (-(1/3:Q)))):=by simpa[Nat.cast_ofNat] using hP
  have y:bq p ((5/2:Q)*U1):=by simpa[Nat.cast_ofNat] using hR
  have h8:bq p ((3/4:Q)*U3):=by simpa[Nat.cast_ofNat] using hS
  have hU:bq p ((7/4:Q)*U4):=by simpa[Nat.cast_ofNat] using hT
  rw[ck hp (bn hp (bu hp (bu hp (bu hp q r) u) y) h8) hU,ck hp (bu hp (bu hp (bu hp q r) u) y) h8,
   b8 hp (bu hp (bu hp q r) u) y,
   b8 hp (bu hp q r) u,b8 hp q r,
   show (1/2:Q)=((1:ℕ):Q)/((2:ℕ):Q) by norm_num,
   show (3/4:Q)=((3:ℕ):Q)/((4:ℕ):Q) by norm_num,
   show (5/2:Q)=((5:ℕ):Q)/((2:ℕ):Q) by norm_num,
   show (7/4:Q)=((7:ℕ):Q)/((4:ℕ):Q) by norm_num,
   v 1 2 b l23q hl23i,v 1 2 b (q2*q3) (V hp l f),
   v 3 4 g _ h7,v 5 2 b U1 s,v 3 4 g U3 w,v 7 4 g U4 t,
   bz hp l f,
   ck hp (ct hp (by omega) i) (ct hp (by omega) e),
   hl23z,hl3h,hl3ih,hu1z,hu3z,hu4z]
  have h2z:(2:Zp p)≠0:=bh b;have h3z:(3:Zp p)≠0:=bh h;push_cast
  rw[show (4:Zp p)=2*2 by norm_num,show (9:Zp p)=3*3 by norm_num,
   show (18:Zp p)=2*(3*3) by norm_num]
  field_simp;ring
 rw[hPb,hPc,hPd]
 have u5:=bt hp (bd hp (V hp (be hp (bl (bC hp)) b) (bj hp (jacobiSym (p:ℤ) 3))) hsF2)
 have hV:RC p 3 ((p:Q)*((3/2:Q)+(p:Q)*q2) *((-3:Q)^N*(bk N (-3)-bk N (-(1/3:Q)))))
  ((p:Q)*j3*(-(3/2:Q)*q3-(p:Q)*q2*q3 -(5/6:Q)*(p:Q)*H2 M)):=by
  have h1:=bt hp (bd hp (bu hp (be hp (G hp 3) b) (V hp (G hp p) l)) h9)
  refine bg hp (by convert h1 using 1;push_cast;ring) (bi ?_)
  push_cast
  rw[show (p:Q)*(((3/2:Q)+(p:Q)*q2) *(j3*(-q3-(5/9:Q)*(p:Q)*H2 M))) -
   (p:Q)*j3*(-(3/2:Q)*q3-(p:Q)*q2*q3 -(5/6:Q)*(p:Q)*H2 M) =
   (p:Q)^3*(-(5/9:Q)*j3*q2*H2 M) by ring]
  have hY:bq p (-(5/9:Q)):=by
   rw[show -(5/9:Q)=((-5:ℤ):Q)/((9:ℕ):Q) by norm_num];exact be hp (bj hp (-5)) j
  exact Y hp 3 (V hp (V hp (V hp hY (bj hp (jacobiSym p 3))) l) (ca hp (k:=M) (by omega)))
 have hZ:=bt hp (bt hp hB);have u0:=bt hp (bt hp (bd hp (be hp (G hp 3) g) hC))
 have hF:=br hp (bJ hp (br hp (br hp u5 (bo p 3 ((1/3:Q)*(p:Q)^2*j3*H2 M))) hV) hZ) u0
 refine bg hp (by convert hF using 1;push_cast;ring) ?_
 have u6:=bt hp (bt hp (bd hp (bj hp (jacobiSym p 3)) h3))
 convert br hp (bo p 3 (-(p:Q)*j3*q2-(1/2:Q)*(p:Q)^2*j3*H2 M)) u6 using 1
 · push_cast;ring
 · ring
private lemma fa {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
 let N:=(p-1)/2;let M:=p/3;let j3:Q:=(jacobiSym (p:ℤ) 3:Q);let q2:Q:=fQ p 2;
 let term:ℕ→Q:=fun d=>(-2:Q)^d*∑ j∈range (d/3+1),
 (choose (2*j) j*choose (3*j) j*choose d (3*j):Q) * (-3:Q)^(d-3*j)*(choose (p+j) (d+1):Q);
 RC p 3 ((p:Q)*(∑ d∈range (p-1), (-2:Q)^d/((d:Q)+1)*Ad d) + ∑ r∈Icc 1 N,term (p-1+r))
 (-(1/2:Q)*(p:Q)*j3*c4 p (-2)+(1/3:Q)*(p:Q)^2*j3*H2 M + (p:Q)*((3/2:Q)+(p:Q)*q2) *
 (∑ k∈range (N+1),(-4:Q)^k*(choose N k:Q)*bk k (-2)) - (p:Q)^2 *
 (∑ k∈range (N+1),(-4:Q)^k*(choose N k:Q)*bL k (-2)) + (3/4:Q)*(p:Q)^2 * (∑ k∈range (N+1),
 (-4:Q)^k*(choose N k:Q)*(H k*bk k (-2)))) := by
 intro N M j3 q2 term;have h2N:2*N=p-1:=d0 hp hp3;have c:¬(p∣2):=eR hp3;have e:¬(p∣3):=ey hp3
 have hF:¬(p∣4):=J (p:=p) (k:=4) (by omega) (by
  omega)
 let _:Fact p.Prime:=⟨hp⟩;have hG:¬(p∣9):=fun hd=>(hp.dvd_mul.mp (show p∣3*3 from hd)).elim e e
 set q3:=fQ p 3;have t:bq p q2:=bK hp c;have o:bq p q3:=bK hp e;have hV:bq p (-3:Q):=bj hp (-3)
 have hH:bq p (-(1/3:Q)):=by simpa[one_div] using bl (bb hp e)
 have y:∀ d∈Icc N (p-2),RC p 2 (Ad d) (j3-(1/3:Q)*(p:Q)*Gd d):=fun d hd=> by
  rcases z1 hd with ⟨hdN,hdp⟩
  have hJ:Ad d=Ad (p-1) -∑ k∈Icc (d+1) (p-1),(choose (2*k) k:Q):=by
   unfold Ad;have hu:range p=range (d+1)∪Icc (d+1) (p-1):=by ext x;simp only[mR,mI,mU];omega
   rw[show p-1+1=p by omega,hu,sU (z7 fun _ a b =>
    by simp only[mR,mI] at a b;omega)];ring
  have hL:(1/3:Q)*(p:Q)*Gd d=(1/3:Q)*(p:Q)*Gd (p-1) -∑ k∈Icc (d+1) (p-1),
   (choose (2*k) k:Q)*((p:Q)*(H k-H (2*k))):=by
   unfold Gd;have hu:Icc 1 (p-1)=Icc 1 d∪Icc (d+1) (p-1):=by ext x;simp only[mI,mU];omega
   rw[hu,sU (z7 fun _ a b=> by
    simp only[mI] at a b;omega),mL,mL,mS]
   have : (1/3:Q)*(p:Q)*(3*∑ x∈Icc (d+1) (p-1),(choose (2*x) x:Q)*(H x-H (2*x))) =
    ∑ k∈Icc (d+1) (p-1),(choose (2*k) k:Q)*((p:Q)*(H k-H (2*k))):=by
    rw[←mA,show (1/3:Q)*(p:Q)*3=(p:Q) by ring,mS];exact sC rfl fun _ _=> by ring
   linarith
  have h6:RC p 2 (∑ k∈Icc (d+1) (p-1),(choose (2*k) k:Q)) (-∑ k∈Icc (d+1) (p-1),
   (choose (2*k) k:Q)*((p:Q)*(H k-H (2*k)))):=by
   rw[←sN];refine bD hp _ _ _ fun k hk => ?_
   rcases z1 hk with ⟨hk1,hkp⟩
   rcases c5 hp (k:=k) (by omega) (by omega) with ⟨q,hq⟩
   have hY:RC p 1 ((p:Q)*(H k-H (2*k))) (-1):=by
    have hs:=bv (by omega:1≤ 2) ((de hp hp3).2.2 (2*(p-k)) (by omega) (by omega))
    rw[show 2*p-2*(p-k)=2*k by omega,show p-2*(p-k)=2*k-p by omega] at hs;rw[mB]
    refine bg hp (bJ hp (bo p 1 _) hs) (bi ?_)
    rw[show (p:Q)*H k-(1+(p:Q)*H (2*k-p)) - -1 =(p:Q)^1*(H k-H (2*k-p)) by ring]
    exact Y hp 1 (bn hp (bH hp (by omega)) (bH hp (by omega)))
   rw[hq,cM,show -((p:Q)*(q:Q)*((p:Q)*(H k-H (2*k)))) =
    (p:Q)*((q:Q) * -((p:Q)*(H k-H (2*k)))) by ring]
   have h0:=bt hp (bd hp (G hp q) (bV (by simpa using dv hY)));convert h0 using 1;ring
  have hM:RC p 2 ((1/3:Q)*(p:Q)*Gd (p-1)) 0:=by
   rw[mA];simpa using bd hp (be hp (bC hp) e) (bt hp (dD hp hp3))
  rw[hJ];have hc:=bJ hp (bJ hp (dz hp hp3) h6) (bV hM);convert hc using 1
  · ring
  · change (jacobiSym (p:ℤ) 3:Q)-(1/3:Q)*(p:Q)*Gd d=_;rw[hL];ring
 have f:∑ d∈range (p-1),(-2:Q)^d/((d:Q)+1)*Ad d = -(1/2:Q)*(∑ r∈Icc 1 N,(-2:Q)^r/(r:Q)*Ad (r-1)) +
  ∑ d∈Icc N (p-2),(-2:Q)^d/((d:Q)+1)*Ad d:=by
  have hu:range (p-1)=range N∪Icc N (p-2):=by ext x;simp only[mR,mI,mU];omega
  rw[hu,sU (z7 fun _ a b=> by
   simp only[mR,mI] at a b;omega)];congr 1
  rw[mS]
  exact sJ (fun d _=> d+1) (fun d hd=> z2 ⟨by omega,
    by have:=z3 hd;omega⟩) (fun _ _ _ _ h=> by omega)
   (fun r hr=>⟨r-1,z4 (by have:=z1 hr;omega),by have:=z1 hr;omega⟩)
   (fun d _=> by push_cast;ring)
 have h7:RC p 3 ((p:Q)*∑ d∈Icc N (p-2),(-2:Q)^d/((d:Q)+1)*Ad d)
  (-(1/2:Q)*(p:Q)*j3*(c4 p (-2)-bk N (-2)) +(1/3:Q)*(p:Q)^2*j3*H2 M -(1/6:Q)*(p:Q)^2 *
   ∑ r∈Icc 1 N,(-2:Q)^r/(r:Q)*Gd (r-1)):=by
  have h1:RC p 2 (∑ d∈Icc N (p-2),(-2:Q)^d/((d:Q)+1)*Ad d)
   (j3*(∑ d∈Icc N (p-2),(-2:Q)^d/((d:Q)+1)) -(1/3:Q)*(p:Q) *
    ∑ d∈Icc N (p-2),(-2:Q)^d/((d:Q)+1)*Gd d):=by
   rw[mS,mS,←sB];refine bD hp _ _ _ fun d hd => ?_
   have hZ:¬(p∣d+1):=J (by omega) (by have:=(z1 hd).2;omega)
   have u0:bq p ((-2:Q)^d/((d:Q)+1)):=by
    simpa[Nat.cast_add,Nat.cast_one] using be (n:=d+1) hp (bc hp (bl (bB hp 2)) d) hZ
   convert bd hp u0 (y d hd) using 1
   ring
  have u1:∑ d∈Icc N (p-2),(-2:Q)^d/((d:Q)+1) = -(1/2:Q)*(c4 p (-2)-bk N (-2)):=by
   unfold c4 bk;have hu:Icc 1 (p-1)=Icc 1 N∪Icc (N+1) (p-1):=by ext x;simp only[mI,mU];omega
   rw[hu,sU (z7 fun _ a b=> by
    simp only[mI] at a b;omega),add_sub_cancel_left,mS]
   exact sJ (fun d _=> d+1) (fun d hd=> z2 ⟨by have:=(z1 hd).1;omega,by have:=(z1 hd).2;omega⟩)
    (fun _ _ _ _ h=> by omega)
    (fun r hr=>⟨r-1,z2 ⟨by have:=(z1 hr).1;omega,by have:=(z1 hr).2;omega⟩,
     by have:=(z1 hr).1;omega⟩)
    (fun d _=> by simp only[pS,cA,cO];ring)
  have u2:∑ d∈Icc N (p-2),(-2:Q)^d/((d:Q)+1)*Gd d =(∑ d∈range (p-1),(-2:Q)^d/((d:Q)+1)*Gd d) +
   (1/2:Q)*∑ r∈Icc 1 N,(-2:Q)^r/(r:Q)*Gd (r-1):=by
   have hu:range (p-1)=range N∪Icc N (p-2):=by ext x;simp only[mR,mI,mU];omega
   have hN:∑ d∈range N,(-2:Q)^d/((d:Q)+1)*Gd d = -(1/2:Q)*∑ r∈Icc 1 N,(-2:Q)^r/(r:Q)*Gd (r-1):=by
    rw[mS]
    exact sJ (fun d _=> d+1) (fun d hd=> z2 ⟨by omega,by have:=z3 hd;omega⟩)
     (fun _ _ _ _ h=> by omega)
     (fun r hr=>⟨r-1,z4 (by have:=z1 hr;omega),by have:=z1 hr;omega⟩)
     (fun d _=> by
      simp only[aT,pS,cA,cO];ring)
   rw[hu,sU (z7 fun _ a b=> by
    simp only[mR,mI] at a b;omega),hN];ring
  rw[u1,u2] at h1;have u3:=bt hp (bt hp (bd hp (be hp (bl (bC hp)) e) (e5 hp hp3)))
  refine bg hp (bt hp h1) ?_
  have u4:=br hp (bo p 3 (-(1/2:Q)*(p:Q)*j3*(c4 p (-2)-bk N (-2)) -
   (1/6:Q)*(p:Q)^2*∑ r∈Icc 1 N,(-2:Q)^r/(r:Q)*Gd (r-1)))
   u3
  convert u4 using 1<;>(push_cast;ring)
 have h8:RC p 3 (∑ r∈Icc 1 N,term (p-1+r)) (∑ r∈Icc 1 N,(p:Q)*(-2:Q)^r/(r:Q) *
  ((j3-Ad (r-1))*(1+(p:Q)*q2-(p:Q)/(r:Q)) -(1/3:Q)*(p:Q)*Gd (r-1))) :=
  bD hp _ _ _ fun r hr => eo hp hp3 (z1 hr).1 (z1 hr).2
 have l:∀(w:ℕ→Q) (W:ℕ→Q),W 0=0 →(∀ r≥ 1,W r-W (r-1)=w r) →∑ r∈Icc 1 N,w r*Ad (r-1) =
  ∑ k∈range (N+1),(choose (2*k) k:Q)*(W N-W k) :=
  fun w W hW0 hWr=> by
   have hind:∀ n:ℕ,∑ r∈Icc 1 n,w r*Ad (r-1) =
    ∑ k∈range (n+1),(choose (2*k) k:Q)*(W n-W k):=fun n=> by
    induction n with
    | zero=> simp[hW0]
    | succ n ih =>
     rw[sT (by omega),ih,sR _ (n+1),s0,m0,a0,aT,←hWr (n+1) (by omega)];unfold Ad;rw[aT,mK,sM,←sA]
     exact sC rfl fun _ _=> by ring
   exact hind N
 have u5:∑ r∈Icc 1 N,(-2:Q)^r/(r:Q)*Ad (r-1) =
  ∑ k∈range (N+1),(choose (2*k) k:Q)*(bk N (-2)-bk k (-2)) :=
  l _ (fun n=> bk n (-2)) (by simp[bk]) fun r hr=> by
   unfold bk;conv_lhs => rw[show r=(r-1)+1 by omega,sT (by omega)]
   rw[show r-1+1=r by omega];ring
 have u6:∑ r∈Icc 1 N,(-2:Q)^r/(r:Q)^2*Ad (r-1) =
  ∑ k∈range (N+1),(choose (2*k) k:Q)*(bL N (-2)-bL k (-2)) :=
  l _ (fun n=> bL n (-2)) (by simp[bL]) fun r hr=> by
   unfold bL;conv_lhs => rw[show r=(r-1)+1 by omega,sT (by omega)]
   rw[show r-1+1=r by omega];ring
 have u7:∑ r∈Icc 1 N,(-2:Q)^r/(r:Q)*Gd (r-1) =3*∑ k∈range (N+1),
  (choose (2*k) k:Q)*(H k-H (2*k))*(bk N (-2)-bk k (-2)):=by
  have hind:∀ n:ℕ,∑ r∈Icc 1 n,(-2:Q)^r/(r:Q)*Gd (r-1) =3*∑ k∈range (n+1),
   (choose (2*k) k:Q)*(H k-H (2*k))*(bk n (-2)-bk k (-2)) :=
   fun n=> by
    induction n with
    | zero=> simp[bk]
    | succ n ih =>
     rw[sT (by omega),ih,sR _ (n+1),s0,m0,a0,aT]
     have hs:bk (n+1) (-2)-bk n (-2) =(-2:Q)^(n+1)/((n+1:ℕ):Q):=by
      unfold bk;rw[sT (by omega)];ring
     have hg:Gd n=3*∑ k∈range (n+1),(choose (2*k) k:Q)*(H k-H (2*k)):=by
      unfold Gd;congr 1;rw[sP];simp only[dX,s0,m0,a0]
      exact (sJ (fun k _=> k+1) (fun k hk=> z2 ⟨by omega,by have:=z3 hk;omega⟩)
       (fun _ _ _ _ h=> by omega)
       (fun k hk=>⟨k-1,z4 (by have:=z1 hk;omega),by have:=z1 hk;omega⟩) (fun _ _=> rfl)).symm
     rw[←hs,hg,mL2 _ (3:Q),←mL];congr 1
     rw[mK,sM,←sA];exact sC rfl fun _ _=> by ring
  exact hind N
 have z:=br hp (br hp (bo p 3 ((p:Q)*(-(1/2:Q) *∑ r∈Icc 1 N,(-2:Q)^r/(r:Q)*Ad (r-1)))) h7) h8
 rw[f,mL];refine bg hp z ?_
 have hP:(p:Q)*(-(1/2:Q) *∑ r∈Icc 1 N,(-2:Q)^r/(r:Q)*Ad (r-1)) +
  (-(1/2:Q)*(p:Q)*j3*(c4 p (-2)-bk N (-2)) +(1/3:Q)*(p:Q)^2*j3*H2 M -(1/6:Q)*(p:Q)^2 *
   ∑ r∈Icc 1 N,(-2:Q)^r/(r:Q)*Gd (r-1)) +
  (∑ r∈Icc 1 N,(p:Q)*(-2:Q)^r/(r:Q) *((j3-Ad (r-1))*(1+(p:Q)*q2-(p:Q)/(r:Q)) -
   (1/3:Q)*(p:Q)*Gd (r-1))) =
  -(1/2:Q)*(p:Q)*j3*c4 p (-2)+(1/3:Q)*(p:Q)^2*j3*H2 M +(p:Q)*j3*((3/2:Q)+(p:Q)*q2)*bk N (-2) -
   (p:Q)^2*j3*bL N (-2) +
   ∑ k∈range (N+1),(-(p:Q)*((choose (2*k) k:Q) *
    (((3/2:Q)+(p:Q)*q2+(3/2:Q)*(p:Q)*(H k-H (2*k))) *(bk N (-2)-bk k (-2)))) +
    (p:Q)^2*((choose (2*k) k:Q)*(bL N (-2)-bL k (-2)))):=by
  have j:(∑ r∈Icc 1 N,(p:Q)*(-2:Q)^r/(r:Q) *((j3-Ad (r-1))*(1+(p:Q)*q2-(p:Q)/(r:Q)) -
   (1/3:Q)*(p:Q)*Gd (r-1))) =
   (p:Q)*j3*(1+(p:Q)*q2)*bk N (-2) -(p:Q)^2*j3*bL N (-2) -(p:Q)*(1+(p:Q)*q2) *
    (∑ r∈Icc 1 N,(-2:Q)^r/(r:Q)*Ad (r-1)) +
    (p:Q)^2*(∑ r∈Icc 1 N,(-2:Q)^r/(r:Q)^2*Ad (r-1)) -
    (1/3:Q)*(p:Q)^2 *(∑ r∈Icc 1 N,(-2:Q)^r/(r:Q)*Gd (r-1)):=by
   unfold bk bL;simp only[mS,←sB,←sA];exact sC rfl fun _ _=> by ring
  rw[j,u5,u6,u7]
  have hR : -(p:Q)*((3/2:Q)+(p:Q)*q2) *(∑ k∈range (N+1),(choose (2*k) k:Q) *
   (bk N (-2)-bk k (-2))) -
   (3/2:Q)*(p:Q)^2 *(∑ k∈range (N+1),(choose (2*k) k:Q)*(H k-H (2*k)) *(bk N (-2)-bk k (-2))) +
   (p:Q)^2*(∑ k∈range (N+1),(choose (2*k) k:Q)*(bL N (-2)-bL k (-2))) =
   ∑ k∈range (N+1),(-(p:Q)*((choose (2*k) k:Q) *
    (((3/2:Q)+(p:Q)*q2+(3/2:Q)*(p:Q)*(H k-H (2*k))) *(bk N (-2)-bk k (-2)))) +
    (p:Q)^2*((choose (2*k) k:Q) *(bL N (-2)-bL k (-2)))):=by
   simp only[sE,mS];rw[←sN,←sA,←sA];exact sC rfl fun _ _=> by ring
  linarith
 have h2:RC p 3 (∑ k∈range (N+1),(-(p:Q)*((choose (2*k) k:Q) *
  (((3/2:Q)+(p:Q)*q2+(3/2:Q)*(p:Q)*(H k-H (2*k))) *(bk N (-2)-bk k (-2)))) +
  (p:Q)^2*((choose (2*k) k:Q)*(bL N (-2)-bL k (-2)))))
  (∑ k∈range (N+1),(-(p:Q)*((-4:Q)^k*(choose N k:Q) *(((3/2:Q)+(p:Q)*q2+(3/4:Q)*(p:Q)*H k) *
   (bk N (-2)-bk k (-2)))) +
   (p:Q)^2*((-4:Q)^k*(choose N k:Q) *(bL N (-2)-bL k (-2))))):=by
  refine bD hp _ _ _ fun k hk => ?_
  have u8:k≤ N:=by have:=z3 hk;omega
  have h4:RC p 2 (choose (2*k) k:Q) ((-4:Q)^k*(choose N k:Q) *(1+(p:Q)*(H (2*k)-(1/2:Q)*H k))):=by
   set u:=H (2*k)-(1/2:Q)*H k
   have hu:bq p u:=bn hp (bH hp (by omega)) (V hp (be hp (bC hp) c) (bH hp (by omega)))
   have hc:=bE hp (bV (cV hp hp3 u8)) (bu hp (bC hp) (V hp (G hp p) hu))
   refine bV (bg hp (bV hc) (bi ?_))
   rw[show (choose (2*k) k:Q)*(1-(p:Q)*u)*(1+(p:Q)*u) -(choose (2*k) k:Q) =
    (p:Q)^2*(-(choose (2*k) k:Q)*u^2) by ring]
   exact Y hp 2 (V hp (bl (G hp _)) (bc hp hu 2))
  have hS:RC p 1 (choose (2*k) k:Q) ((-4:Q)^k*(choose N k:Q)):=by
   refine bg hp (bv (by omega:1≤ 2) h4) (bi ?_)
   rw[show (-4:Q)^k*(choose N k:Q) *(1+(p:Q)*(H (2*k)-(1/2:Q)*H k)) -(-4:Q)^k*(choose N k:Q) =
    (p:Q)^1*((-4:Q)^k*(choose N k:Q) *(H (2*k)-(1/2:Q)*H k)) by ring]
   exact Y hp 1 (V hp (V hp (bc hp (bl (bB hp 4)) k) (G hp _)) (bn hp (bH hp (by omega))
    (V hp (be hp (bC hp) c) (bH hp (by omega)))))
  have m:bq p (-2:Q):=by simpa using bj hp (-2)
  have h5:bq p (3/2:Q):=by simpa using be hp (G hp 3) c
  have hT:bq p (bk N (-2)-bk k (-2)) :=bn hp (ce hp (by omega) m) (ce hp (by omega) m)
  have u9:bq p (bL N (-2)-bL k (-2)) :=bn hp (ct hp (by omega) m) (ct hp (by omega) m)
  have uA:bq p ((3/2:Q)+(p:Q)*q2 +(3/2:Q)*(p:Q)*(H k-H (2*k))) :=
   bu hp (bu hp h5 (V hp (G hp p) t)) (V hp (V hp h5 (G hp p))
    (bn hp (bH hp (by omega)) (bH hp (by omega))))
  have ht1:RC p 3 (-(p:Q)*((choose (2*k) k:Q) *(((3/2:Q)+(p:Q)*q2+(3/2:Q)*(p:Q)*(H k-H (2*k))) *
   (bk N (-2)-bk k (-2)))))
   (-(p:Q)*((-4:Q)^k*(choose N k:Q) *(((3/2:Q)+(p:Q)*q2+(3/4:Q)*(p:Q)*H k) *
    (bk N (-2)-bk k (-2))))):=by
   refine bg hp (by simpa only[nK] using dv (bt hp (bE hp h4 (V hp uA hT)))) (bi ?_)
   set u:=H (2*k)-(1/2:Q)*H k;set v:=q2+(3/2:Q)*(H k-H (2*k))
   have hu:bq p u:=bn hp (bH hp (by omega)) (V hp (be hp (bC hp) c) (bH hp (by omega)))
   have hv:bq p v:=bu hp t (V hp (be hp (G hp 3) c)
    (bn hp (bH hp (by omega)) (bH hp (by omega))))
   rw[show -((p:Q)*((-4:Q)^k*(choose N k:Q) *(1+(p:Q)*u) *
    (((3/2:Q)+(p:Q)*q2+(3/2:Q)*(p:Q)*(H k-H (2*k))) *(bk N (-2)-bk k (-2))))) -
    -(p:Q)*((-4:Q)^k*(choose N k:Q) *(((3/2:Q)+(p:Q)*q2+(3/4:Q)*(p:Q)*H k) *
     (bk N (-2)-bk k (-2)))) =
    (p:Q)^3*(-((-4:Q)^k*(choose N k:Q)*u*v *(bk N (-2)-bk k (-2)))) by dsimp only[u,v];ring]
   exact Y hp 3 (bl (V hp (V hp (V hp (V hp (bc hp (bl (bB hp 4)) k) (G hp _)) hu) hv) hT))
  have ht2:=bt hp (bt hp (bE hp hS u9));exact br hp ht1 (by simpa[sq,mul_assoc] using ht2)
 have h9:∑ k∈range (N+1),(-4:Q)^k*(choose N k:Q) =(-3:Q)^N:=by
  rw[show (-3:Q) = -4+1 by norm_num,add_pow];exact sC rfl fun _ _=> by simp
 have g:RC p 3 ((p:Q)*((3/2:Q)+(p:Q)*q2)*(j3-(-3:Q)^N)*bk N (-2) -(3/4:Q)*(p:Q)^2*bk N (-2) *
  (∑ k∈range (N+1),(-4:Q)^k*(choose N k:Q)*H k)) 0:=by
  have hA:RC p 2 (j3-(-3:Q)^N) (-(1/2:Q)*(p:Q)*j3*q3):=by
   have hc:=bJ hp (bo p 2 j3) (b9 hp hp3);convert hc using 1;ring
  have hB:RC p 1 (∑ k∈range (N+1),(-4:Q)^k*(choose N k:Q)*H k) (-(j3*q3)):=by
   rw[(ek N).1]
   have hU:RC p 1 ((-3:Q)^N) j3:=by
    refine bg hp (bv (by omega:1≤ 2) (b9 hp hp3)) (bi ?_)
    rw[show j3*(1+(p:Q)/2*q3)-j3=(p:Q)^1*((1/2:Q)*j3*q3) by ring]
    exact Y hp 1 (V hp (V hp (be hp (bC hp) c) (bj hp _)) o)
   rcases cd hp hp3 with ⟨hSN3,hdSN,_,_,_,_⟩
   have uB:RC p 1 (H N-bk N (-(1/3:Q))) (-q3):=by
    have hc:=br hp (bJ hp (bv (by omega:1≤ 2) (dG hp hp3)) (bv (by omega:1≤ 2) hSN3))
     (bv (by omega:1≤ 2) hdSN)
    refine bg hp (by convert hc using 1;ring) (bi ?_)
    have hC:¬(p∣18):=fun hd=>(hp.dvd_mul.mp (show p∣2 *9 from hd)).elim c hG
    rw[show ((-2*q2+(p:Q)*q2^2)-(-2*q2+(p:Q)*q2^2 -(5/6:Q)*(p:Q)*H2 M) +
     (-q3+(1/2:Q)*(p:Q)*q3^2-(5/9:Q)*(p:Q)*H2 M)) - -q3 =
     (p:Q)^1*((1/2:Q)*q3^2+(5/18:Q)*H2 M) by ring]
    exact Y hp 1 (bu hp (V hp (be hp (bC hp) c) (bc hp o 2))
     (V hp (be hp (G hp 5) hC) (ca hp (by omega))))
   have hm:=b4 hp (bc hp hV N) (bj hp _) (bn hp (bH hp (by omega)) (ce hp (by omega) hH))
    (bl o) hU uB
   convert hm using 1;ring
  have s:=ce hp (N:=N) (by omega) (bl (bB hp 2))
  have ht1:=bt hp (bE hp (bd hp (bu hp (be hp (G hp 3) c) (V hp (G hp p) t)) hA) s)
  have ht2:=bt hp (bt hp (bd hp (V hp (be hp (G hp 3) hF) s) hB))
  refine bg hp (by convert bJ hp ht1 ht2 using 1;push_cast;ring) (bi ?_)
  push_cast
  rw[show (p:Q)*((3/2+(p:Q)*q2)*(-(1/2)*(p:Q)*j3*q3) *bk N (-2)) -
   (p:Q)*((p:Q)*(3/4*bk N (-2) * -(j3*q3)))-0 =
   (p:Q)^3*(-(1/2:Q)*j3*q2*q3*bk N (-2)) by ring]
  exact Y hp 3 (V hp (V hp (V hp (V hp (bl (by simpa using bb hp c)) (bj hp (jacobiSym (p:ℤ) 3)))
   t) o) s)
 have i:RC p 3 (-(p:Q)^2*(j3-(-3:Q)^N)*bL N (-2)) 0:=by
  have hD:RC p 1 (j3-(-3:Q)^N) 0:=by
   refine bg hp (bJ hp (bo p 1 j3) (bv (by omega:1≤ 2) (b9 hp hp3))) (bi ?_)
   rw[show j3-j3*(1+(p:Q)/2*q3)-0 =(p:Q)^1*(-(1/2:Q)*j3*q3) by ring]
   exact Y hp 1 (V hp (V hp (bl (by simpa using bb hp c)) (bj hp (jacobiSym (p:ℤ) 3))) o)
  have hc:=dv (bt hp (bt hp (bE hp hD (ct (N:=N) hp (by omega) (bl (bB hp 2))))))
  convert hc using 1<;> ring
 rw[hP]
 have hE:=br hp (bo p 3 (-(1/2:Q)*(p:Q)*j3*c4 p (-2)+(1/3:Q)*(p:Q)^2*j3*H2 M +
  (p:Q)*j3*((3/2:Q)+(p:Q)*q2)*bk N (-2) -
  (p:Q)^2*j3*bL N (-2))) h2
 have h3 : -(1/2:Q)*(p:Q)*j3*c4 p (-2) +(1/3:Q)*(p:Q)^2*j3*H2 M +
  (p:Q)*j3*((3/2:Q)+(p:Q)*q2)*bk N (-2) -
  (p:Q)^2*j3*bL N (-2) +
  (∑ k∈range (N+1),(-(p:Q)*((-4:Q)^k*(choose N k:Q) *(((3/2:Q)+(p:Q)*q2+(3/4:Q)*(p:Q)*H k) *
   (bk N (-2)-bk k (-2)))) +
   (p:Q)^2*((-4:Q)^k*(choose N k:Q) *(bL N (-2)-bL k (-2))))) =
  (-(1/2:Q)*(p:Q)*j3*c4 p (-2)+(1/3:Q)*(p:Q)^2*j3*H2 M +(p:Q)*((3/2:Q)+(p:Q)*q2) *
   (∑ k∈range (N+1),(-4:Q)^k*(choose N k:Q)*bk k (-2)) -
   (p:Q)^2 *(∑ k∈range (N+1),(-4:Q)^k*(choose N k:Q)*bL k (-2)) +
   (3/4:Q)*(p:Q)^2 *(∑ k∈range (N+1),(-4:Q)^k*(choose N k:Q)*(H k*bk k (-2)))) +
  ((p:Q)*((3/2:Q)+(p:Q)*q2)*(j3-(-3:Q)^N)*bk N (-2) -(3/4:Q)*(p:Q)^2*bk N (-2) *
   (∑ k∈range (N+1),(-4:Q)^k*(choose N k:Q)*H k)) +
  (-(p:Q)^2*(j3-(-3:Q)^N)*bL N (-2)):=by
  rw[←h9]
  have heq:∑ k∈range (N+1),(-(p:Q)*((-4:Q)^k*(choose N k:Q) *
   (((3/2:Q)+(p:Q)*q2+(3/4:Q)*(p:Q)*H k) *(bk N (-2)-bk k (-2)))) +
   (p:Q)^2*((-4:Q)^k*(choose N k:Q) *(bL N (-2)-bL k (-2)))) =
   -(p:Q)*((3/2:Q)+(p:Q)*q2)*bk N (-2) *(∑ k∈range (N+1),(-4:Q)^k*(choose N k:Q)) +
    (p:Q)*((3/2:Q)+(p:Q)*q2) *(∑ k∈range (N+1),(-4:Q)^k*(choose N k:Q)*bk k (-2)) -
    (3/4:Q)*(p:Q)^2*bk N (-2) *(∑ k∈range (N+1),(-4:Q)^k*(choose N k:Q)*H k) +
    (3/4:Q)*(p:Q)^2 *(∑ k∈range (N+1),(-4:Q)^k*(choose N k:Q)*(H k*bk k (-2))) +
    (p:Q)^2*bL N (-2) *(∑ k∈range (N+1),(-4:Q)^k*(choose N k:Q)) -
    (p:Q)^2 *(∑ k∈range (N+1),(-4:Q)^k*(choose N k:Q) *bL k (-2)):=by
   simp only[mS,←sA,←sB];exact sC rfl fun _ _=> by ring
  linarith
 refine bg hp hE ?_
 rw[h3];simpa using br hp (br hp (bo p 3 _) g) i
/-- First conjecture of Sun for `A245329`: for every prime `p > 3`,
`∑_{k=0}^{p-1} (-1)^k a(k) ≡ (p/3) - (p^2 / 12) B_{p-2}(1/3) (mod p^3)`. -/
theorem alternating_sum_mod_cube :
    ∀ p : ℕ, p.Prime → 3 < p →
      RatCong p 3 (∑ k ∈ Finset.range p, ((-1) ^ k * a k : ℚ))
        ((jacobiSym p 3 : ℚ) - (p : ℚ) ^ 2 / 12 * B (p - 2)) := by
 intro p hp hp3;let _:Fact p.Prime:=⟨hp⟩;set N:=(p-1)/2;set M:=p/3;set D:=3*N
 set j3:=(jacobiSym (p:ℤ) 3:Q);set q2:=fQ p 2;set q3:=fQ p 3;have h2N:2*N=p-1:=d0 hp hp3
 have o:¬(p∣2):=eR hp3;have e:¬(p∣3):=ey hp3
 have w:¬(p∣4):=J (p:=p) (k:=4) (by omega) (by
  have h4:p≠4:=by rintro rfl;have:=hp.eq_one_or_self_of_dvd 2 ⟨2,rfl⟩;omega
  omega)
 have y:¬(p∣6):=fun hd=>(hp.dvd_mul.mp (show p∣2*3 from hd)).elim o e
 have hM:¬(p∣9):=fun hd=>(hp.dvd_mul.mp (show p∣3*3 from hd)).elim e e
 have hB:¬(p∣12):=fun hd=>(hp.dvd_mul.mp (show p∣4*3 from hd)).elim w e;have hq2:bq p q2:=bK hp o
 have hq3:bq p q3:=bK hp e;have hm3:bq p (-3:Q):=bj hp (-3)
 have hN:bq p (-(1/3:Q)):=by simpa[one_div] using bl (bb hp e)
 let c:ℕ→Q:=fun d=>(-2:Q)^d*∑ j∈range (d/3+1),(choose (2*j) j*choose (3*j) j*choose d (3*j):Q) *
  (-3:Q)^(d-3*j)*(choose (p+j) (d+1):Q)
 have z:∑ k∈range p,((-1)^k*a k:Q) =(∑ d∈range (p-1),c d)+c (p-1) +∑ r∈Icc 1 N,c (p-1+r):=by
  have h1:∑ k∈range p,((-1)^k*a k:Q) =∑ d∈range (D+1),c d:=by
   trans ∑ k∈range p,∑ d∈range (D+1),(-2:Q)^d *∑ j∈range (d/3+1),
    (choose (2*j) j*choose (3*j) j*choose d (3*j):Q) *(-3:Q)^(d-3*j)*(choose (k+j) d:Q)
   · refine sC rfl fun k hk=> by
      have:=z3 hk;have q:=cG (Int.cast (R:=Q)) (c7 k D (by omega));push_cast at q;exact q
   · rw[sV];refine sC rfl fun d _=> by
      dsimp only[c];rw[←mS];congr 1;rw[sV]
      refine sC rfl fun j hj=> by
       have : j≤ d :=(by have:=z3 hj;omega);rw[←mS,←Nat.cast_sum,dZ p j d this]
  have h2:∑ d∈range (D+1),c d=∑ d∈range (p+N),c d :=
   (sS (Finset.range_mono (by omega)) fun d hd hnd=> by
    dsimp only[c];convert m0 ((-2:Q)^d)
    refine sZ fun j hj => ?_
    have h3j:3*j≤ d:=(by have:=z3 hj;omega);have : p+j< d+1 :=by simp only[mR] at hd hnd;omega
    simp[Nat.choose_eq_zero_of_lt this]).symm
  have hu:range (p+N)=range p∪Icc p (p-1+N):=by ext x;simp only[mR,mI,mU];omega
  rw[h1,h2,hu,sU (z7 fun _ a b=> by
   simp only[mR,mI] at a b;omega),
   show p=(p-1)+1 by omega,sR,
   show (p-1)+1=p by omega]
  congr 1
  exact sJ (fun d _=> d-(p-1)) (fun d hd=> z2 ⟨by have:=(z1 hd).1;omega,by have:=(z1 hd).2;omega⟩)
   (fun d1 hd1 d2 hd2 h=> by
    have:=(z1 hd1).1;have:=(z1 hd2).1;omega)
   (fun r hr=>⟨p-1+r,z2 ⟨by have:=(z1 hr).1;omega,by have:=(z1 hr).2;omega⟩,by omega⟩)
   (fun d hd=> by rw[show p-1+(d-(p-1))=d by
    have:=(z1 hd).1;omega])
 have t:RC p 3 (∑ d∈range (p-1),c d) ((p:Q)*(∑ d∈range (p-1),(-2:Q)^d/((d:Q)+1)*Ad d) +
  (p:Q)^2*(∑ d∈range (p-1),(-2:Q)^d/((d:Q)+1)*Gd d)):=by
  rw[mS,mS,←sA];refine bD hp _ _ _ fun d hd => ?_
  have hdp:d< p-1:=z3 hd;have hP:¬(p∣d+1):=J (by omega) (by omega)
  have g:RC p 3 (∑ j∈range (d/3+1),(choose (2*j) j*choose (3*j) j*choose d (3*j):Q) *
   (-3:Q)^(d-3*j)*(choose (p+j) (d+1):Q))
   (∑ j∈range (d/3+1),((p:Q)/((d:Q)+1)*bN d j +(p:Q)^2/((d:Q)+1)*(bN d j*(H j-H (d-j))))):=by
   refine bD hp _ _ _ fun j hj => ?_
   have h3j:3*j≤ d:=by have:=z3 hj;omega
   have hC:(choose (3*j) j*choose d (3*j):Q) =(choose (d-j) (2*j)*choose d j:Q):=by
    have h1:choose d (3*j)*choose (3*j) j =choose d j*choose (d-j) (2*j):=by
     exact Nat.mul_left_cancel (cP (by omega:j≤ 2*j)) (by
      have hcr:=cu h3j;linarith)
    exact_mod_cast (by linarith:choose (3*j) j*choose d (3*j) =choose (d-j) (2*j)*choose d j)
   have u:RC p 3 (choose (p+j) (d+1):Q) ((p:Q)*(-1:Q)^(d-j)/(((d:Q)+1)*(choose d j:Q)) *
    (1+(p:Q)*(H j-H (d-j)))):=by
    rw[dh p j (d+1) (by omega),Nat.cast_sum]
    have hD:RC p 3 (∑ s∈range (j+1),(choose j s:Q)*(choose p (d+1-s):Q))
     (∑ s∈range (j+1),(choose j s:Q) *((p:Q)*(-1:Q)^(d-s)/((d:Q)+1-(s:Q)) *
      (1-(p:Q)*H (d-s)))) :=
     bD hp _ _ _ fun s hs=> by
      have hsj:s≤ j:=by have:=z3 hs;omega
      have h3:=bt hp (db hp hp3 (k:=d+1-s) (by omega) (by omega));have hE:(p:Q)≠0:=z5 hp.ne_zero
      rw[mul_div_cancel₀ _ hE,show d+1-s-1=d-s by omega,cB (by omega:s≤ d+1),cA,cO] at h3
      refine bd hp (G hp _) ?_
      convert h3 using 1;ring
    simp_rw[cM];refine bg hp hD ?_
    have h5:=fm j (d+1) (by omega);have h6:=eg j d (by omega)
    have i:((d:Q)+1-(j:Q))*(choose (d+1) j:Q) =((d:Q)+1)*(choose d j:Q):=by
     have h0:=mC d (d-j);have hF:d.choose (d-j)=d.choose j:=cY (by omega:j≤ d)
     have hG:(d+1).choose (d-j+1)=(d+1).choose j:=by
      rw[show d-j+1=d+1-j by omega];exact cY (by omega:j≤ d+1)
     rw[hF,hG,show d-j+1=d+1-j by omega] at h0
     have h1:((d+1-j:ℕ):Q)*(choose (d+1) j:Q) =((d+1:ℕ):Q)*(choose d j:Q):=by
      exact_mod_cast (by linarith : (d+1-j)*choose (d+1) j=(d+1)*choose d j)
     rw[cB (by omega:j≤ d+1)] at h1;push_cast at h1;exact h1
    have hH:∑ s∈range (j+1),(choose j s:Q) *((p:Q)*(-1:Q)^(d-s)/((d:Q)+1-(s:Q)) *
     (1-(p:Q)*H (d-s))) =
     (p:Q)*(-1:Q)^d *(∑ s∈range (j+1),(-1:Q)^s*(choose j s:Q)/(((d+1:ℕ):Q)-(s:Q))) -
     (p:Q)^2*(-1:Q)^d *(∑ s∈range (j+1),(-1:Q)^s*(choose j s:Q)*H (d-s)/((d:Q)+1-(s:Q))):=by
     rw[mS,mS,←sB]
     refine sC rfl fun s hs=> by
      have hsj:s≤ j:=by have:=z3 hs;omega
      have hsn:(-1:Q)^(d-s)=(-1:Q)^d*(-1:Q)^s:=by
       have : (-1:Q)^d=(-1:Q)^(d-s)*(-1:Q)^s:=by rw[←pA,show d-s+s=d by omega]
       rw[this,mA,←pA,←tM,(eT s).neg_one_pow,m1]
      rw[hsn];push_cast;ring
    have h7:(-1:Q)^d*(-1:Q)^j=(-1:Q)^(d-j):=by
     have : (-1:Q)^d=(-1:Q)^(d-j)*(-1:Q)^j:=by rw[←pA,show d-j+j=d by omega]
     rw[this,mA,←pA,←tM,(eT j).neg_one_pow,m1]
    rw[hH,h5,h6];push_cast at i ⊢;rw[i];convert bo p 3 _ using 2
    symm
    calc (p:Q)*(-1:Q)^d*((-1:Q)^j/(((d:Q)+1)*(choose d j:Q))) -
          (p:Q)^2*(-1:Q)^d *((-1:Q)^j*(H (d-j)-H j)/(((d:Q)+1)*(choose d j:Q)))
        = (p:Q)*((-1:Q)^d*(-1:Q)^j)/(((d:Q)+1)*(choose d j:Q)) *(1+(p:Q)*(H j-H (d-j))):=by ring
      _=_:=by rw[h7]
   have hm:=bd hp (V hp (G hp (choose (2*j) j*choose (3*j) j*choose d (3*j)))
    (bc hp (bl (bB hp 3)) (d-3*j))) u
   simp only[cM] at hm;convert hm using 1
   have hR:(choose d j:Q)≠0 :=z5 (cP (by omega)).ne';have hS:(d:Q)+1≠0:=by positivity
   have hsn:(-3:Q)^(d-3*j)*(-1:Q)^(d-j)=(3:Q)^(d-3*j):=by
    rw[show (-3:Q)=(-1)*3 by norm_num,mP,mR2,←pA,show d-3*j+(d-j)=2*(d-2*j) by omega,
     (eT _).neg_one_pow,oM]
   unfold bN
   have hJ:(choose (2*j) j:Q)*(choose (3*j) j:Q) *
    (choose d (3*j):Q)*(-3:Q)^(d-3*j)*(-1:Q)^(d-j) =
    (choose (d-j) (2*j):Q)*(choose (2*j) j:Q) *(3:Q)^(d-3*j)*(choose d j:Q):=by
    calc (choose (2*j) j:Q)*(choose (3*j) j:Q) *
          (choose d (3*j):Q)*(-3:Q)^(d-3*j)*(-1:Q)^(d-j)
        = (choose (2*j) j:Q)*((choose (3*j) j:Q) *
            (choose d (3*j):Q))*((-3:Q)^(d-3*j)*(-1:Q)^(d-j)):=by
          ring
      _=_:=by rw[hC,hsn];ring
   field_simp;linear_combination -(1+(p:Q)*(H j-H (d-j)))*hJ
  rw[sA,←mS,←mS,dH d,dl d] at g;dsimp only[c];convert bd hp (bc hp (bl (bB hp 2)) d) g using 1
  ring
 have hL:=fa hp hp3;have f:=eQ hp hp3
 dsimp only at f
 have l:=bt hp (bt hp (e5 hp hp3));have v:=fd hp hp3;rw[z]
 have m:=br hp (br hp t v) (bo p 3 (∑ r∈Icc 1 N,c (p-1+r)))
 have n:=br hp (br hp (bg hp hL f) l) (bo p 3 (j3+(p:Q)*j3*q2+(7/3:Q)*(p:Q)^2*j3*H2 M))
 have h8:RC p 3 (∑ d∈range (p-1),c d+c (p-1) +∑ r∈Icc 1 N,c (p-1+r))
  (j3-(1/6:Q)*(p:Q)^2*j3*H2 M) :=
  bg hp (by convert m using 1;dsimp only[c];rw[show p-1+1=p by omega])
   (by convert n using 1<;> ring)
 refine bg hp h8 ?_
 have h9:j3^2=1:=cr hp hp3
 have hA:=bt hp (bt hp (bd hp (V hp (be hp (bl (bC hp)) y) (bj hp (jacobiSym (p:ℤ) 3)))
  (ee hp hp3)))
 convert br hp (bo p 3 j3) hA using 1
 · push_cast;ring
 · push_cast;linear_combination ((1/12:Q)*(p:Q)^2*B (p-2))*h9
/-- Companion first-moment supercongruence modulo `p^3`: for every prime `p > 3`,
`∑_{k=0}^{p-1} k (-1)^k a(k) ≡ -(5/6) (p/3) + (1/2) p + (1/3) p^2 (1 + 4 q_p(2))
+ (5/72) p^2 B_{p-2}(1/3) (mod p^3)`. -/
theorem alternating_first_moment_mod_cube :
    ∀ p : ℕ, p.Prime → 3 < p →
      RatCong p 3 (∑ k ∈ Finset.range p, ((k : ℤ) * (-1) ^ k * a k : ℚ))
        (-(5 / 6 : ℚ) * (jacobiSym p 3 : ℚ) + (1 / 2 : ℚ) * (p : ℚ) +
          (1 / 3 : ℚ) * (p : ℚ) ^ 2 * (1 + 4 * (((2 : ℚ) ^ (p - 1) - 1) / (p : ℚ))) +
          (5 / 72 : ℚ) * (p : ℚ) ^ 2 * B (p - 2)) := by
 intro p hp hp3;rcases weighted_sum_mod_cube p hp hp3 with ⟨m,hm⟩
 have c:¬(p∣2):=eR hp3;have d:¬(p∣3):=ey hp3
 have e:¬(p∣6):=fun hd=>(hp.dvd_mul.mp (show p∣2*3 from hd)).elim c d
 have hf:(p:ℤ)∣(2:ℤ)^(p-1)-1:=by
  let _:Fact p.Prime:=⟨hp⟩;rw[←zD];push_cast;have g:(2:Zp p)≠0:=by simpa using bh c
  rw[zP g,s0]
 rcases hf with ⟨q,hq⟩
 have f:8*((2:ℤ)^(p-1)-1)/(p:ℤ)=8*q:=by
  rw[hq,show 8*((p:ℤ)*q)=(p:ℤ)*(8*q) by ring,Int.mul_ediv_cancel_left _ (z5 hp.ne_zero)]
 have b:((2:Q)^(p-1)-1)/(p:Q)=(q:Q):=by
  have h:(2:Q)^(p-1)-1=(p:Q)*(q:Q):=by exact_mod_cast hq
  rw[h,mul_div_cancel_left₀ _ (z5 hp.ne_zero)]
 have hw:RC p 3 (∑ k∈range p,((6*(k:ℤ)+5)*(-1)^k*a k:Q))
  (3*(p:Q)+(p:Q)^2*(2+8*(((2:Q)^(p-1)-1)/(p:Q)))):=by
  apply bi;rw[b]
  have i:(∑ k∈range p,((6*(k:ℤ)+5)*(-1)^k*a k:Q)) -(3*(p:Q)+(p:Q)^2*(2+8*(q:Q)))=(p:Q)^3*(m:Q):=by
   rw[f] at hm;exact_mod_cast hm
  rw[i];exact Y hp 3 (bj hp m)
 have hc:=bd hp (be hp (bC hp) e) (bJ hp hw (bd hp (G hp 5) (alternating_sum_mod_cube p hp hp3)))
 convert hc using 1
 · rw[mS,←sB,mS];exact sC rfl fun _ _=> by push_cast;ring
 · push_cast;ring
/-- Full five-part theorem resolving all conjectures of Zhi-Wei Sun for `A245329`. -/
theorem oeis_a245329 :
    (∀ p : ℕ, p.Prime → 3 < p →
      RatCong p 3 (∑ k ∈ Finset.range p, ((-1) ^ k * a k : ℚ))
        ((jacobiSym p 3 : ℚ) - (p : ℚ) ^ 2 / 12 * B (p - 2))) ∧
    (∀ p : ℕ, p.Prime → 3 < p →
      RatCong p 1 (∑ k ∈ Finset.range p, ((-1) ^ k * a k : ℚ) * H2 k) (B (p - 2))) ∧
    (∀ p : ℕ, p.Prime →
      RatCong p 1 (∑ k ∈ Finset.Ico 1 p, ((-1) ^ k * a k : ℚ) / k)
        (-3 * ((2 : ℚ) ^ p - 2) / p)) ∧
    (∀ n : ℕ, 1 ≤ n → ∃ m : ℤ, Odd m ∧
      ∑ k ∈ Finset.range n, (6 * (k : ℤ) + 5) * (-1) ^ k * a k = n * m) ∧
    (∀ p : ℕ, p.Prime → ∃ m : ℤ,
      ∑ k ∈ Finset.range p, (6 * (k : ℤ) + 5) * (-1) ^ k * a k - 3 * p = (p : ℤ) ^ 2 * m) :=
  ⟨alternating_sum_mod_cube, alternating_harmonic_sq_sum_mod_prime,
    alternating_reciprocal_sum_mod_prime, weighted_sum_div_odd, weighted_sum_mod_sq⟩
end OeisA245329

theorem OMA.solution : type_of% @OMA.S_oeis_a245329.main := OeisA245329.oeis_a245329
