import OMAReductions.R_oeis_a015134_R1_H2_R1

/-!
# The increase in the Fibonacci orbit count at an ordinary prime power

For an odd prime other than five, multiplication by the Fibonacci root encodes the
recurrence on residue pairs. An ordinary first lift fixes the rate of growth of the
primitive periods. At primes with one Fibonacci zero in the base period, points on
one eigenline have half the ordinary period. Counting these two sets of primitive
points gives both claimed increments. At two the primitive period is obtained directly.

Credit: @jiyongparkphysics. The orbit count was formalized by @jsnider3.
-/

section
open Function Finset

namespace FiveCount

noncomputable def cycleSet {α : Type*} [DecidableEq α] (f : α → α) (x : α) : Finset α :=
  (range (minimalPeriod f x)).image fun i => f^[i] x

private theorem cycleSet_eq {α : Type*} [DecidableEq α] (f : α → α) (x : α) :
    cycleSet f x = (periodicOrbit f x).toFinset := by
  ext z
  simp [cycleSet, periodicOrbit, eq_comm]

theorem cycleSet_card {α : Type*} [DecidableEq α] (f : α → α) (x : α) :
    (cycleSet f x).card = minimalPeriod f x := by
  unfold cycleSet
  rw [card_image_of_injOn, card_range]
  simpa using (iterate_injOn_Iio_minimalPeriod (f := f) (x := x))

theorem cycleSet_weight {α : Type*} [Fintype α] [DecidableEq α] (f : α → α)
    (hf : Injective f) :
    (((univ.image (cycleSet f)).card : ℕ) : ℚ) =
      ∑ x : α, (1 : ℚ) / minimalPeriod f x := by
  classical
  have per (x : α) : x ∈ periodicPts f := by
    rw [injective_iff_periodicPts_eq_univ.mp hf]; trivial
  have self (x : α) : x ∈ cycleSet f x :=
    mem_image.mpr ⟨0, mem_range.mpr (minimalPeriod_pos_of_mem_periodicPts (per x)), rfl⟩
  have same {x y : α} (hy : y ∈ cycleSet f x) : cycleSet f y = cycleSet f x := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    simp only [cycleSet_eq, periodicOrbit_apply_iterate_eq (per x) i]
  let orbit := cycleSet f
  have fiber (x : α) : univ.filter (fun y => orbit y = orbit x) = orbit x := by
    ext y
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => h ▸ self y, fun h => same h⟩
  calc
    _ = ∑ _c ∈ univ.image orbit, (1 : ℚ) := by simp [orbit]
    _ = ∑ c ∈ univ.image orbit, ∑ y ∈ univ.filter (fun y => orbit y = c),
          (1 : ℚ) / minimalPeriod f y := by
      apply sum_congr rfl
      intro c hc
      obtain ⟨x,_,rfl⟩ := mem_image.mp hc
      rw [fiber]
      have eqterm {y : α} (hy : y ∈ orbit x) : minimalPeriod f y = minimalPeriod f x := by
        simpa only [← cycleSet_card] using congrArg Finset.card (same hy)
      calc
        1 = (orbit x).card * ((1:ℚ) / minimalPeriod f x) := by
          have hp := minimalPeriod_pos_of_mem_periodicPts (per x)
          simp [orbit, cycleSet_card, ne_of_gt hp]
        _ = ∑ y ∈ orbit x, (1:ℚ) / minimalPeriod f y := by
          rw [← nsmul_eq_mul, ← sum_const]
          exact sum_congr rfl (fun y hy => by rw [eqterm hy])
    _ = _ := by
      exact sum_fiberwise_of_maps_to (fun x hx => mem_image_of_mem orbit hx) _
end FiveCount
end

section
open Function Finset OMA.S_oeis_a015134
namespace FiveCount

private def zstep (n : ℕ) (z : ZMod n × ZMod n) : ZMod n × ZMod n :=
  (z.2, z.1 + z.2)

private def rep (n : ℕ) [NeZero n] : (ZMod n × ZMod n) ↪ (ℕ × ℕ) :=
  ⟨fun z => (z.1.val, z.2.val), fun _ _ h =>
    Prod.ext (ZMod.val_injective n (congrArg Prod.fst h))
      (ZMod.val_injective n (congrArg Prod.snd h))⟩

private theorem rep_iter (n : ℕ) [NeZero n] (x : ZMod n × ZMod n) (i : ℕ) :
    rep n ((zstep n)^[i] x) = (step n)^[i] (rep n x) := by
  have h : Semiconj (rep n) (zstep n) (step n) := fun y => Prod.ext rfl (ZMod.val_add y.1 y.2)
  exact h.iterate_right i x

private theorem zstep_inj (n : ℕ) : Injective (zstep n) := by
  intro x y h
  have h₂ : x.2 = y.2 := congrArg Prod.fst h
  have hs : x.1+x.2=y.1+y.2 := congrArg Prod.snd h
  exact Prod.ext (add_right_cancel (hs.trans (congrArg (y.1+·) h₂.symm))) h₂

private theorem rep_orbit (n : ℕ) [NeZero n] (x : ZMod n × ZMod n) :
    orbit n (rep n x) = (cycleSet (zstep n) x).map (rep n) := by
  classical
  have hper : x ∈ periodicPts (zstep n) := by
    rw [injective_iff_periodicPts_eq_univ.mp (zstep_inj n)]; trivial
  have hpos := minimalPeriod_pos_of_mem_periodicPts hper
  have hle : minimalPeriod (zstep n) x ≤ n*n := by
    simpa using (minimalPeriod_le_card (f := zstep n) (x := x))
  ext y
  constructor
  · rintro hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    refine mem_map.mpr ⟨(zstep n)^[i] x, ?_, rep_iter n x i⟩
    exact mem_image.mpr ⟨i % minimalPeriod (zstep n) x, mem_range.mpr (Nat.mod_lt _ hpos),
      iterate_mod_minimalPeriod_eq⟩
  · rintro hy
    obtain ⟨_,hz,rfl⟩ := mem_map.mp hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact mem_image.mpr ⟨i, mem_range.mpr ((mem_range.mp hi).trans_le hle), (rep_iter n x i).symm⟩

theorem a_eq_sum_inverse_period (n : ℕ) [NeZero n] :
    (a n : ℚ) = ∑ z : ZMod n × ZMod n, (1:ℚ) /
      minimalPeriod (fun v : ZMod n × ZMod n => (v.2,v.1+v.2)) z := by
  classical
  have grid : range n ×ˢ range n = univ.map (rep n) := by
    ext ⟨i,j⟩
    simp only [mem_product, mem_range, mem_map, mem_univ, true_and]
    constructor
    · rintro ⟨hi,hj⟩
      refine ⟨((i:ZMod n),(j:ZMod n)), Prod.ext ?_ ?_⟩
      · exact (ZMod.val_natCast n i).trans (Nat.mod_eq_of_lt hi)
      · exact (ZMod.val_natCast n j).trans (Nat.mod_eq_of_lt hj)
    · rintro ⟨x,h⟩
      have hi : x.1.val = i := congrArg Prod.fst h
      have hj : x.2.val = j := congrArg Prod.snd h
      exact ⟨hi ▸ x.1.val_lt, hj ▸ x.2.val_lt⟩
  have img : ((univ.map (rep n)).image (orbit n)) =
      (univ.image (cycleSet (zstep n))).image (fun c => c.map (rep n)) := by
    rw [map_eq_image, image_image, image_image]
    exact image_congr (fun x _ => rep_orbit n x)
  rw [a, grid, img, card_image_of_injective _ (Finset.map_injective _)]
  exact cycleSet_weight _ (zstep_inj n)

end FiveCount
end

section
namespace A015134.Wss

open OMA.S_oeis_a015134 Function

def zstep (n : ℕ) (v : ZMod n × ZMod n) : ZMod n × ZMod n :=
  (v.2, v.1 + v.2)

private theorem zstep_inj (n : ℕ) : Injective (zstep n) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  simp only [zstep, Prod.mk.injEq] at h ⊢
  exact ⟨add_right_cancel (h.2.trans (by rw [h.1])), h.1⟩

private theorem zstep_formula (n t : ℕ) (u v : ZMod n) :
    (zstep n)^[t] (u,v) =
    (((Nat.fib (t+1) : ZMod n) - Nat.fib t) * u + Nat.fib t * v,
      Nat.fib t * u + Nat.fib (t+1) * v) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [iterate_succ_apply', ih, show t.succ+1=t+2 by omega, Nat.fib_add_two, Nat.cast_add]
    apply Prod.ext <;> dsimp [zstep] <;> ring

theorem zperiodic_iff (n t : ℕ) :
    IsPeriodicPt (zstep n) t (0,1) ↔
    Nat.fib t % n = 0 ∧ Nat.fib (t+1) % n = 1 % n := by
  change (zstep n)^[t] (0,1) = _ ↔ _
  rw [zstep_formula]
  simp only [mul_zero, mul_one, zero_add, Prod.mk.injEq]
  simpa only [Nat.cast_zero, Nat.cast_one, Nat.zero_mod] using
    (and_congr (ZMod.natCast_eq_natCast_iff' (Nat.fib t) 0 n)
      (ZMod.natCast_eq_natCast_iff' (Nat.fib (t+1)) 1 n))

theorem pisano_eq_min {n : ℕ} (hn : 0<n) :
    pisano n = minimalPeriod (zstep n) (0,1) := by
  let : NeZero n := ⟨hn.ne'⟩
  have hp := minimalPeriod_pos_of_mem_periodicPts ((zstep_inj n).mem_periodicPts (0,1))
  have h := (zperiodic_iff n _).mp (isPeriodicPt_minimalPeriod (zstep n) (0,1))
  let s := {t : ℕ | 0 < t ∧ Nat.fib t % n = 0 ∧ Nat.fib (t+1) % n = 1 % n}
  have hm : minimalPeriod (zstep n) (0,1) ∈ s := ⟨hp,h⟩
  have hs := Nat.sInf_mem (show s.Nonempty from ⟨_,hm⟩)
  apply Nat.le_antisymm (Nat.sInf_le hm)
  exact IsPeriodicPt.minimalPeriod_le hs.1 ((zperiodic_iff _ _).mpr hs.2)

theorem pisano_bounds {n : ℕ} (hn : 0<n) : 0 < pisano n ∧ pisano n ≤ n*n := by
  let : NeZero n := ⟨hn.ne'⟩
  rw [pisano_eq_min hn]
  exact ⟨minimalPeriod_pos_of_mem_periodicPts ((zstep_inj n).mem_periodicPts (0,1)),
    by simpa using (minimalPeriod_le_card (f := zstep n) (x := (0,1)))⟩

end A015134.Wss
end

section
namespace A015134
namespace GoodCount
open Function

abbrev Pairs (p k : ℕ) := ZMod (p^k) × ZMod (p^k)
abbrev move {R : Type*} [Add R] (v : R × R) : R × R := (v.2,v.1+v.2)

def digit (p k : ℕ) (lo : ZMod p) (hi : ZMod (p^k)) : ZMod (p^(k+1)) :=
  ((p*hi.val+lo.val : ℕ) : ZMod (p^(k+1)))

private theorem val_digit (p k : ℕ) [NeZero p] (lo : ZMod p) (hi : ZMod (p^k)) :
    (digit p k lo hi).val = p*hi.val+lo.val := by
  apply ZMod.val_natCast_of_lt
  calc
    _ < p*hi.val+p := Nat.add_lt_add_left lo.val_lt _
    _ = p*(hi.val+1) := (Nat.mul_succ _ _).symm
    _ ≤ p*p^k := Nat.mul_le_mul_left _ hi.val_lt
    _ = p^(k+1) := (pow_succ' _ _).symm

theorem low_digit (p k : ℕ) [NeZero p] (lo : ZMod p) (hi : ZMod (p^k)) :
    ((digit p k lo hi).val : ZMod p) = lo := by
  rw [val_digit]
  simp

def digits (p k : ℕ) [NeZero p] : ZMod (p^(k+1)) ≃ ZMod p × ZMod (p^k) where
  toFun z := (z.val, (z.val / p : ℕ))
  invFun v := digit p k v.1 v.2
  left_inv z := by
    apply ZMod.val_injective
    rw [val_digit, ZMod.val_natCast_of_lt, ZMod.val_natCast]
    · exact (Nat.div_add_mod _ _)
    · exact (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero (NeZero.ne p))).mpr
        ((pow_succ p k) ▸ z.val_lt)
  right_inv v := by
    apply Prod.ext
    · exact low_digit _ _ _ _
    · change (((digit p k v.1 v.2).val / p : ℕ) : ZMod (p^k)) = v.2
      rw [val_digit, Nat.mul_add_div (Nat.pos_of_ne_zero (NeZero.ne p)),
        Nat.div_eq_of_lt v.1.val_lt, Nat.add_zero, ZMod.natCast_zmod_val]

def join (p k : ℕ) (lo : ZMod p × ZMod p) (hi : Pairs p k) : Pairs p (k+1) :=
  (digit p k lo.1 hi.1,digit p k lo.2 hi.2)

def pairDigits (p k : ℕ) [NeZero p] : Pairs p (k+1) ≃ (ZMod p × ZMod p) × Pairs p k :=
  ((digits p k).prodCongr (digits p k)).trans (Equiv.prodProdProdComm _ _ _ _)

private theorem digit_zero_add (p k : ℕ) [NeZero p] (x y : ZMod (p^k)) :
    digit p k 0 (x+y) = digit p k 0 x + digit p k 0 y := by
  apply ZMod.val_injective
  rw [val_digit,ZMod.val_add,ZMod.val_add,val_digit,val_digit,pow_succ']
  simp only [ZMod.val_zero, Nat.add_zero]
  rw [← Nat.mul_add, Nat.mul_mod_mul_left]

theorem period_join_zero (p k : ℕ) [NeZero p] (v : Pairs p k) :
    minimalPeriod move (join p k 0 v) = minimalPeriod move v := by
  have inj : Injective (join p k 0) := fun x y h =>
    (Prod.mk.inj ((pairDigits p k).symm.injective
      (show (pairDigits p k).symm (0,x) = (pairDigits p k).symm (0,y) from h))).2
  have sc : Semiconj (join p k 0) move move :=
    fun x => Prod.ext rfl (digit_zero_add p k x.1 x.2)
  apply minimalPeriod_eq_minimalPeriod_iff.mpr
  intro n
  change move^[n] (join p k 0 v) = join p k 0 v ↔ move^[n] v = v
  rw [← sc.iterate_right n v, inj.eq_iff]

theorem sum_period_step (p k L : ℕ) [NeZero p] (w : ℕ → ℚ)
    (prim : ∀ z : Pairs p (k+1), ((z.1.val : ZMod p) ≠ 0 ∨ (z.2.val : ZMod p) ≠ 0) →
      minimalPeriod move z = L) :
    (∑ z : Pairs p (k+1), w (minimalPeriod move z)) =
    (∑ z : Pairs p k, w (minimalPeriod move z)) + ((p:ℚ)^2-1)*(p:ℚ)^(2*k)*w L := by
  classical
  have row (hi : Pairs p k) :
      (∑ lo : ZMod p × ZMod p, w (minimalPeriod move (join p k lo hi))) =
      w (minimalPeriod move hi) + ((p:ℚ)^2-1)*w L := by
    have value (lo : ZMod p × ZMod p) :
        w (minimalPeriod move (join p k lo hi)) =
        (if lo=0 then w (minimalPeriod move hi) - w L else 0) + w L := by
      by_cases h : lo=0
      · simp [h,period_join_zero]
      · have hn : lo.1≠0 ∨ lo.2≠0 := by
          by_contra! eq
          exact h (Prod.ext eq.1 eq.2)
        rw [prim _ (by simpa only [join, low_digit] using hn)]
        simp [h]
    simp_rw [value]
    rw [Finset.sum_add_distrib]
    simp [ZMod.card]
    ring
  calc
    _ = ∑ d : (ZMod p × ZMod p) × Pairs p k, w (minimalPeriod move (join p k d.1 d.2)) :=
      ((pairDigits p k).symm.sum_comp (fun z => w (minimalPeriod move z))).symm
    _ = ∑ hi : Pairs p k, (w (minimalPeriod move hi) + ((p:ℚ)^2-1)*w L) := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      exact Finset.sum_congr rfl (fun hi _ => row hi)
    _ = _ := by
      rw [Finset.sum_add_distrib]
      congr 1
      simp [Pairs,ZMod.card,pow_mul]
      ring

end GoodCount
end A015134
end

section
namespace A015134.GoodPeriods
open Function

abbrev QA (R : Type*) [CommRing R] := QuadraticAlgebra R (1 : R) 1
abbrev w {R : Type*} [CommRing R] : QA R := QuadraticAlgebra.omega

theorem w_coords {R : Type*} [CommRing R] (m : ℕ) : (w : QA R)^(m+1) =
    ⟨Nat.fib m, Nat.fib (m+1)⟩ := by
  induction m with
  | zero => simp [w,QuadraticAlgebra.omega]
  | succ m ih =>
    rw [pow_succ', ih]
    apply QuadraticAlgebra.ext <;>
      simp [w,QuadraticAlgebra.omega_mul_mk,Nat.fib_add_two]
abbrev move {R : Type*} [Add R] (v : R × R) : R × R := (v.2, v.1+v.2)
def encode {R : Type*} [CommRing R] (v : R × R) : QA R := ⟨v.1,v.2⟩

theorem encode_inj {R : Type*} [CommRing R] : Injective (encode (R := R)) :=
  fun _ _ h => Prod.ext (congrArg QuadraticAlgebra.re h) (congrArg QuadraticAlgebra.im h)

theorem encode_iterate {R : Type*} [CommRing R] (z : R × R) (m : ℕ) :
    encode (move^[m] z) = w^m * encode z := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iterate_succ_apply', pow_succ', mul_assoc, ← ih]
    generalize move^[m] z = v
    simp [encode, QuadraticAlgebra.omega_mul_mk]

def reduceQA (R : Type*) [CommRing R] : QA ℤ →+* QA R where
  toFun z := ⟨z.re,z.im⟩
  map_one' := by
    exact QuadraticAlgebra.ext (show ((1:ℤ):R)=1 by simp) (show ((0:ℤ):R)=0 by simp)
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp
  map_mul' x y := by ext <;> simp [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]

private theorem taylor2 {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    ∃ b : R, (1+x)^n = 1+n*x+x^2*b := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨b,hb⟩ := ih
    exact ⟨b+n+b*x, by rw [pow_succ,hb,Nat.cast_succ]; ring⟩

def Cert (p m e : ℕ) : Prop := ∃ u v c : QA ℤ,
  w^m = 1+(p:QA ℤ)^e*u ∧ u*v = 1+(p:QA ℤ)*c

private theorem taylor3 {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    ∃ b : R, (1+x)^n = 1+n*x+(n.choose 2)*x^2+x^3*b := by
  induction n with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨b,hb⟩ := ih
    refine ⟨b+n.choose 2+b*x, ?_⟩
    rw [pow_succ,hb,Nat.cast_succ,Nat.choose_succ_succ n 1,Nat.choose_one_right,Nat.cast_add]
    ring

theorem cert_next {p d : ℕ} (hp : p.Prime) (h3 : 2<p) (h : Cert p d 1) :
    Cert p (d*p) 2 := by
  obtain ⟨u,v,c,hu,hv⟩ := h
  let P : QA ℤ := p
  obtain ⟨a,ha⟩ := hp.dvd_choose_self (by decide : 2≠0) h3
  obtain ⟨b,hb⟩ := taylor3 (P*u) p
  let j := (a : QA ℤ)*u^2+u^3*b
  refine ⟨u+P*j,v,c+j*v,?_,?_⟩
  · simp only [pow_one] at hu
    rw [pow_mul,hu]
    change (1+P*u)^p = 1+P^2*(u+P*j)
    rw [hb,ha,Nat.cast_mul]
    change 1+P*(P*u)+(P*a)*(P*u)^2+(P*u)^3*b=_
    dsimp only [j]
    ring
  · change (u+P*j)*v=1+P*(c+j*v)
    rw [add_mul,hv]
    change 1+P*c+P*j*v=_
    ring

private theorem cert_lift {p m e : ℕ} (he : 2≤e) (h : Cert p m e) :
    Cert p (m*p) (e+1) := by
  obtain ⟨u,v,c,hu,hv⟩ := h
  obtain ⟨s, rfl⟩ : ∃ s : ℕ, e=s+2 := ⟨e-2,by omega⟩
  let P : QA ℤ := p
  obtain ⟨b,hb⟩ := taylor2 (P^(s+2)*u) p
  let j := P^s*u^2*b
  refine ⟨u+P*j,v,c+j*v,?_,?_⟩
  · rw [pow_mul,hu]
    change (1+P^(s+2)*u)^p=1+P^(s+2+1)*(u+P*j)
    rw [hb]
    change 1+P*(P^(s+2)*u)+(P^(s+2)*u)^2*b=_
    simp only [pow_succ, j]
    ring
  · change (u+P*j)*v = 1+P*(c+j*v)
    rw [add_mul,hv]
    change 1+P*c+P*j*v=_
    ring

theorem cert_power {p d : ℕ} (base : Cert p d 1) (next : Cert p (d*p) 2)
    (k : ℕ) : Cert p (d*p^k) (k+1) := by
  cases k with
  | zero => simpa using base
  | succ k =>
    induction k with
    | zero => simpa using next
    | succ k ih => simpa only [pow_succ p (k+1), ← mul_assoc] using cert_lift (by omega) ih

theorem return_test {p d s m : ℕ} (hp : 0<p) (cert : Cert p d s)
    (z : ZMod (p^m) × ZMod (p^m)) :
    IsPeriodicPt move d z ↔ p^m ∣ p^s*z.1.val ∧ p^m ∣ p^s*z.2.val := by
  let R := ZMod (p^m)
  let : NeZero (p^m) := ⟨pow_ne_zero _ hp.ne'⟩
  let P : QA R := p
  have hN : IsNilpotent P := by
    refine ⟨m, ?_⟩
    have h : (p : R)^m = 0 := by
      change (p : ZMod (p^m))^m=0
      exact_mod_cast ZMod.natCast_self (p^m)
    change (algebraMap R (QA R) (p : R))^m=0
    rw [← map_pow,h,map_zero]
  let f := reduceQA R
  have fw : f w = w := by ext <;> simp [f,reduceQA,w,QuadraticAlgebra.omega]
  obtain ⟨u,v,c,hu,hv⟩ := cert
  have hu' := congrArg f hu
  have hv' := congrArg f hv
  simp only [map_pow,map_add,map_one,map_mul,map_natCast,fw] at hu' hv'
  have nil : IsNilpotent (P * f c) := by
    obtain ⟨i,hi⟩ := hN
    exact ⟨i,by rw [mul_pow,hi,zero_mul]⟩
  have unit : IsUnit (f u) := isUnit_of_mul_isUnit_left
    (show IsUnit (f u*f v) by rw [hv']; exact nil.isUnit_one_add)
  change move^[d] z=z ↔ _
  rw [← encode_inj.eq_iff,encode_iterate,hu',add_mul,one_mul,add_eq_left]
  rw [show (p : QA R)^s*f u*encode z=f u*((p : QA R)^s*encode z) by ring,
    unit.mul_right_eq_zero]
  have coeff : (p:QA R)^s = algebraMap R (QA R) ((p:R)^s) := by rw [map_pow,map_natCast]
  rw [coeff,QuadraticAlgebra.algebraMap_eq,QuadraticAlgebra.ext_iff]
  simp only [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,encode,
    zero_mul,mul_zero,add_zero]
  change ((p:R)^s*z.1=0 ∧ (p:R)^s*z.2=0) ↔ _
  rw [← ZMod.natCast_eq_zero_iff,← ZMod.natCast_eq_zero_iff]
  simp only [Nat.cast_mul,Nat.cast_pow,ZMod.natCast_zmod_val]

def Table (p d : ℕ) : Prop :=
  ∀ z : ZMod p × ZMod p, ∀ r : Fin d, (z.1 ≠ 0 ∨ z.2 ≠ 0) →
    move^[r.val] z=z → d ∣ r.val

theorem primitive_period {p d : ℕ} (hp : p.Prime) (hd : 0<d)
    (base : Cert p d 1) (next : Cert p (d*p) 2) (table : Table p d)
    (k : ℕ) (z : ZMod (p^(k+1)) × ZMod (p^(k+1)))
    (hz : (z.1.val : ZMod p) ≠ 0 ∨ (z.2.val : ZMod p) ≠ 0) :
    minimalPeriod move z = d*p^k := by
  let t := minimalPeriod move z
  have top : IsPeriodicPt move (d*p^k) z := by
    rw [return_test hp.pos (cert_power base next k)]
    exact ⟨dvd_mul_right _ _,dvd_mul_right _ _⟩
  have ppos := hp.pos
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero (p^(k+1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let f := ZMod.castHom (show p ∣ p^(k+1) from dvd_pow_self p (by omega)) (ZMod p)
  let red (v : ZMod (p^(k+1)) × ZMod (p^(k+1))) := (f v.1, f v.2)
  have hs : Semiconj red move move := fun x => Prod.ext rfl (f.map_add ..)
  have hred : IsPeriodicPt move t (red z) := (hs.iterate_right t z).symm.trans
    (congrArg red (isPeriodicPt_minimalPeriod move z))
  have hdp : IsPeriodicPt move d (red z) := by
    have hh {q : ℕ} (hq : p^1=q) (v : ZMod q × ZMod q) : IsPeriodicPt move d v := by
      subst q
      exact (return_test hp.pos base v).mpr ⟨dvd_mul_right ..,dvd_mul_right ..⟩
    exact hh (pow_one p) _
  have low := table (red z) ⟨t%d, Nat.mod_lt _ hd⟩
      (by simpa only [red,f,ZMod.castHom_apply,ZMod.cast_eq_val] using hz) (hred.mod hdp)
  change d ∣ t%d at low
  have d_t : d ∣ t := (Nat.dvd_mod_iff (dvd_refl d)).mp low
  obtain ⟨b,hb⟩ := d_t
  have ht : t ∣ d*p^k := top.minimalPeriod_dvd
  rw [hb] at ht
  obtain ⟨i,hi,hib⟩ := (Nat.dvd_prime_pow hp).mp (Nat.dvd_of_mul_dvd_mul_left hd ht)
  suffices i=k by simpa only [hib,this] using hb
  by_contra hn
  cases k with
  | zero => omega
  | succ k =>
    have l : i≤k := by omega
    have hper : IsPeriodicPt move (d*p^k) z := by
      rw [isPeriodicPt_iff_minimalPeriod_dvd]
      change t ∣ d*p^k
      rw [hb,hib]
      exact Nat.mul_dvd_mul_left _ (pow_dvd_pow _ l)
    have hh := (return_test (m := k+1+1) hp.pos (cert_power base next k) z).mp hper
    have cancel (x : ℕ) (h : p^(k+1+1) ∣ p^(k+1)*x) : p ∣ x := by
      rwa [pow_succ p (k+1),Nat.mul_dvd_mul_iff_left (pow_pos hp.pos _)] at h
    rcases hz with h | h
    · exact h ((ZMod.natCast_eq_zero_iff ..).mpr (cancel _ hh.1))
    · exact h ((ZMod.natCast_eq_zero_iff ..).mpr (cancel _ hh.2))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
theorem primitive_period_two (k : ℕ) (z : ZMod (2^(k+1)) × ZMod (2^(k+1)))
    (hz : (z.1.val : ZMod 2) ≠ 0 ∨ (z.2.val : ZMod 2) ≠ 0) :
    minimalPeriod (fun a : ZMod (2^(k+1)) × ZMod (2^(k+1)) => (a.2,a.1+a.2)) z = 3*2^k := by
  apply primitive_period (by decide : Nat.Prime 2) (by decide : 0<3) _ _ _ k z hz
  · refine ⟨⟨0,1⟩, ⟨1,1⟩, ⟨0,1⟩, ?_, by decide⟩
    change (w : QA ℤ)^(2+1) = _
    rw [w_coords]
    apply QuadraticAlgebra.ext <;> norm_num [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul] <;> decide
  · refine ⟨⟨1,2⟩, ⟨1,0⟩, ⟨0,1⟩, ?_, by decide⟩
    change (w : QA ℤ)^(5+1) = _
    rw [w_coords]
    apply QuadraticAlgebra.ext <;> norm_num [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul] <;> decide
  · unfold Table
    decide

end A015134.GoodPeriods
end

section
namespace A015134.SplitPrimes
open Function

def SplitSpectrum (p d : ℕ) : Prop := ∀ k : ℕ, ∃ c : ZMod (p^(k+1)),
  ∀ z : ZMod (p^(k+1)) × ZMod (p^(k+1)),
    ((z.1.val : ZMod p) ≠ 0 ∨ (z.2.val : ZMod p) ≠ 0) →
    minimalPeriod (fun v : ZMod (p^(k+1)) × ZMod (p^(k+1)) => (v.2,v.1+v.2)) z =
      if z.2=c*z.1 then d*p^k else 2*(d*p^k)

end A015134.SplitPrimes
end

section
namespace A015134.SplitPrimes
open Function GoodPeriods

private abbrev twice {R : Type*} [Add R] := (move (R := R))^[2]

private theorem twice_period {R : Type*} [Add R] (z : R × R) (t : ℕ) :
    IsPeriodicPt twice t z ↔ IsPeriodicPt move (2*t) z := by
  simp only [twice, IsPeriodicPt, iterate_mul]

def NormTable (p d : ℕ) : Prop :=
  ∀ j : Fin (d-1), let a : ZMod p := (Nat.fastFib (2*j.val+1) : ZMod p)-1
                   let b : ZMod p := Nat.fastFib (2*j.val+2)
                   a*a+a*b-b*b ≠ 0

private theorem base_dvd {p d : ℕ} (hp : p.Prime) (hd : 0<d) (table : NormTable p d)
    (base : Cert p (2*d) 1) (z : ZMod p × ZMod p) (hz : z.1≠0 ∨ z.2≠0)
    {t : ℕ} (h : IsPeriodicPt twice t z) : d ∣ t := by
  let : Fact p.Prime := ⟨hp⟩
  have per : IsPeriodicPt twice d z := by
    apply (twice_period ..).mpr
    have hh {q : ℕ} (hq : p^1=q) (v : ZMod q × ZMod q) : IsPeriodicPt move (2*d) v := by
      subst q
      exact (return_test hp.pos base v).mpr ⟨dvd_mul_right ..,dvd_mul_right ..⟩
    exact hh (pow_one p) _
  have hm := (twice_period ..).mp (h.mod per)
  have lt := Nat.mod_lt t hd
  generalize hr : t%d=r at hm lt
  suffices r=0 from Nat.dvd_of_mod_eq_zero (hr.trans this)
  cases r with
  | zero => rfl
  | succ j =>
    exfalso
    have hn := table ⟨j,by omega⟩
    have hu : IsUnit ((w : QA (ZMod p))^(2*(j+1))-1) := by
      rw [QuadraticAlgebra.isUnit_iff_norm_isUnit,isUnit_iff_ne_zero,
        show 2*(j+1)=2*j+1+1 by omega,w_coords]
      simpa [QuadraticAlgebra.norm_def,Nat.fastFib_eq,
        show (1 : QA (ZMod p)).re = 1 from rfl,
        show (1 : QA (ZMod p)).im = 0 from rfl] using hn
    have he := congrArg encode hm
    change encode (move^[2*(j+1)] z)=encode z at he
    rw [encode_iterate] at he
    have hz0 := hu.mul_right_eq_zero.mp
      (show ((w : QA (ZMod p))^(2*(j+1))-1)*encode z=0 by rw [sub_mul,one_mul,he,sub_self])
    rcases hz with h | h
    · exact h (congrArg QuadraticAlgebra.re hz0)
    · exact h (congrArg QuadraticAlgebra.im hz0)

private theorem primitive_twice {p d : ℕ} (hp : p.Prime) (hp3 : 2<p) (hd : 0<d)
    (base : Cert p (2*d) 1) (table : NormTable p d)
    (k : ℕ) (z : ZMod (p^(k+1)) × ZMod (p^(k+1)))
    (hz : (z.1.val : ZMod p) ≠ 0 ∨ (z.2.val : ZMod p) ≠ 0) :
    minimalPeriod twice z = d*p^k := by
  let t := minimalPeriod twice z
  have cert (i : ℕ) := cert_power base (cert_next hp hp3 base) i
  have top : IsPeriodicPt twice (d*p^k) z := by
    rw [twice_period,← mul_assoc,return_test hp.pos (cert k)]
    exact ⟨dvd_mul_right _ _,dvd_mul_right _ _⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero (p^(k+1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let f := ZMod.castHom (show p ∣ p^(k+1) from dvd_pow_self p (by omega)) (ZMod p)
  let red (v : ZMod (p^(k+1)) × ZMod (p^(k+1))) := (f v.1, f v.2)
  have hs : Semiconj red move move := fun x => Prod.ext rfl (f.map_add ..)
  have hs2 : Semiconj red twice twice := hs.iterate_right 2
  have hred : IsPeriodicPt twice t (red z) := (hs2.iterate_right t z).symm.trans
    (congrArg red (isPeriodicPt_minimalPeriod twice z))
  have dt := base_dvd hp hd table base (red z)
    (by simpa only [red,f,ZMod.castHom_apply,ZMod.cast_eq_val] using hz) hred
  obtain ⟨b,hb⟩ := dt
  have ht : t ∣ d*p^k := top.minimalPeriod_dvd
  rw [hb] at ht
  obtain ⟨i,hi,hib⟩ := (Nat.dvd_prime_pow hp).mp (Nat.dvd_of_mul_dvd_mul_left hd ht)
  suffices i=k by simpa only [hib,this] using hb
  by_contra hn
  cases k with
  | zero => omega
  | succ k =>
    have l : i≤k := by omega
    have hper : IsPeriodicPt twice (d*p^k) z := by
      rw [isPeriodicPt_iff_minimalPeriod_dvd]
      change t ∣ d*p^k
      rw [hb,hib]
      exact Nat.mul_dvd_mul_left _ (pow_dvd_pow _ l)
    rw [twice_period,← mul_assoc] at hper
    have hh := (return_test (m := k+1+1) hp.pos (cert k) z).mp hper
    have cancel (x : ℕ) (h : p^(k+1+1) ∣ p^(k+1)*x) : p ∣ x := by
      rwa [pow_succ p (k+1),Nat.mul_dvd_mul_iff_left (pow_pos hp.pos _)] at h
    rcases hz with h | h
    · exact h ((ZMod.natCast_eq_zero_iff ..).mpr (cancel _ hh.1))
    · exact h ((ZMod.natCast_eq_zero_iff ..).mpr (cancel _ hh.2))

private theorem involution_line {R : Type*} [CommRing R] (h2 : IsUnit (2 : R))
    (q : QA R) (hq : q^2=1) (hn : q.norm = -1) :
    ∃ c : R, ∀ x y : R, q*encode (x,y)=encode (x,y) ↔ y=c*x := by
  have qu : IsUnit q := isUnit_of_mul_isUnit_left
    (show IsUnit (q*q) by rw [← pow_two,hq]; exact isUnit_one)
  have tr := qu.mul_right_eq_zero.mp
    (show q*(q+star q)=0 by rw [mul_add,← pow_two,hq,
      ← QuadraticAlgebra.algebraMap_norm_eq_mul_star,hn,map_neg,map_one,add_neg_cancel])
  have seq := congrArg QuadraticAlgebra.re hq
  simp only [pow_two,QuadraticAlgebra.re_mul,one_mul] at seq
  have sq : q.re*q.re+q.im*q.im=1 := seq
  have trace := congrArg QuadraticAlgebra.re tr
  simp only [QuadraticAlgebra.re_add,QuadraticAlgebra.re_star,one_mul] at trace
  change q.re+(q.re+q.im)=0 at trace
  have bval : q.im= -(2*q.re) := by linear_combination trace
  have aunit : IsUnit q.re := isUnit_of_mul_isUnit_left
    (show IsUnit (q.re*(5*q.re)) by
      rw [show q.re*(5*q.re)=1 by rw [bval] at sq; linear_combination sq]
      exact isUnit_one)
  have bunit : IsUnit q.im := by rw [bval]; exact (h2.mul aunit).neg
  let b := bunit.unit
  have hb : (b : R)=q.im := bunit.unit_spec
  let c := (↑b⁻¹ : R)*(1-q.re)
  have bc : q.im*c=1-q.re := by
    dsimp only [c]
    rw [←hb,←mul_assoc]
    simp
  have norm : q.re*q.re+q.re*q.im-q.im*q.im = -1 := by
    simpa only [QuadraticAlgebra.norm_def, one_mul] using hn
  have slope : q.im+(q.re+q.im-1)*c=0 := by
    apply bunit.mul_right_eq_zero.mp
    calc
      q.im*(q.im+(q.re+q.im-1)*c) =
        q.im*q.im+(q.re+q.im-1)*(q.im*c) := by ring
      _ = 0 := by rw [bc]; linear_combination trace-norm
  refine ⟨c,fun x y => ⟨?_,?_⟩⟩
  · intro h
    have hr := congrArg QuadraticAlgebra.re h
    simp only [QuadraticAlgebra.re_mul,encode,one_mul] at hr
    apply bunit.mul_left_cancel
    rw [← mul_assoc,bc]
    linear_combination hr
  · rintro rfl
    apply QuadraticAlgebra.ext
    · simp only [QuadraticAlgebra.re_mul,encode,one_mul]
      rw [← mul_assoc,bc]
      ring
    · simp only [QuadraticAlgebra.im_mul,encode,one_mul]
      linear_combination x*slope

theorem split_spectrum {p d : ℕ} (hp : p.Prime) (hp3 : 2<p) (hd : 0<d)
    (hodd : Odd d) (base : Cert p (2*d) 1) (table : NormTable p d) : SplitSpectrum p d := by
  intro k
  let R := ZMod (p^(k+1))
  let t := d*p^k
  let q : QA R := w^t
  have cert := cert_power base (cert_next hp hp3 base) k
  have all (z : R × R) : IsPeriodicPt move (2*t) z := by
    dsimp only [t]
    rw [←mul_assoc,return_test hp.pos cert]
    exact ⟨dvd_mul_right _ _,dvd_mul_right _ _⟩
  have sq : q^2=1 := by
    have hz : encode (1,0) = (1 : QA R) := rfl
    have h := congrArg encode (all (1,0))
    change encode (move^[2*t] ((1:R),0))=encode (1,0) at h
    rw [encode_iterate,hz,mul_one, mul_comm 2 t,pow_mul] at h
    exact h
  have oddp : Odd p := hp.odd_of_ne_two (by omega)
  have norm : q.norm= -1 := by
    have hw : (w : QA R).norm= -1 := by
      simp [w,QuadraticAlgebra.norm_def,QuadraticAlgebra.omega]
    change QuadraticAlgebra.norm ((w : QA R)^t)=_
    rw [map_pow,hw,(hodd.mul (oddp.pow)).neg_one_pow]
  have h2 : IsUnit (2:R) := by
    change IsUnit ((2:ℕ) : ZMod (p^(k+1)))
    rw [ZMod.isUnit_iff_coprime]
    exact (Nat.coprime_two_left.mpr oddp).pow_right _
  obtain ⟨c,hc⟩ := involution_line h2 q sq norm
  refine ⟨c, ?_⟩
  intro z hz
  have small : minimalPeriod twice z=t := primitive_twice hp hp3 hd base table k z hz
  have pt : IsPeriodicPt move t z ↔ z.2=c*z.1 := by
    change move^[t] z=z ↔ _
    constructor
    · intro h
      apply (hc z.1 z.2).mp
      simpa only [Prod.mk.eta,encode_iterate] using congrArg encode h
    · intro h
      have hq := (hc z.1 z.2).mpr h
      apply Prod.ext
      · exact congrArg QuadraticAlgebra.re ((encode_iterate z t).trans hq)
      · exact congrArg QuadraticAlgebra.im ((encode_iterate z t).trans hq)
  have low : t ∣ minimalPeriod move z := by
    rw [←small,←isPeriodicPt_iff_minimalPeriod_dvd,twice_period,isPeriodicPt_iff_minimalPeriod_dvd]
    exact dvd_mul_left _ _
  have hi := (all z).minimalPeriod_dvd
  change minimalPeriod move z=if z.2=c*z.1 then t else 2*t
  split
  next he => exact Nat.dvd_antisymm ((pt.mpr he).minimalPeriod_dvd) low
  next he =>
    obtain ⟨b,hb⟩ := low
    rw [hb, mul_comm 2 t] at hi
    have ht : 0<t := Nat.mul_pos hd (pow_pos hp.pos _)
    have hb2 := Nat.prime_two.eq_one_or_self_of_dvd b (Nat.dvd_of_mul_dvd_mul_left ht hi)
    rcases hb2 with h1 | h2
    · exfalso
      apply he
      apply pt.mp
      rw [isPeriodicPt_iff_minimalPeriod_dvd,hb,h1,mul_one]
    · rw [hb,h2,mul_comm]

end A015134.SplitPrimes
end

section
namespace A015134.SplitCount

open Function GoodCount SplitPrimes OMA.S_oeis_a015134

private theorem baseline_sum (p k : ℕ) [NeZero p] (F : Pairs p (k+1) → ℚ)
    (G : Pairs p k → ℚ) (w : ℚ) (value : ∀ lo hi,
      F (join p k lo hi) = (if lo=0 then G hi else w)) :
    ∑ z, F z = (∑ z, G z) + ((p:ℚ)^2-1)*(p:ℚ)^(2*k)*w := by
  classical
  have row (hi : Pairs p k) :
      (∑ lo : ZMod p × ZMod p, F (join p k lo hi)) = G hi + ((p:ℚ)^2-1)*w := by
    have h (lo : ZMod p × ZMod p) : F (join p k lo hi) =
        (if lo=0 then G hi-w else 0)+w := by rw [value]; split <;> simp_all
    simp_rw [h]
    rw [Finset.sum_add_distrib]
    simp [ZMod.card]
    ring
  calc
    _ = ∑ d : (ZMod p × ZMod p) × Pairs p k, F (join p k d.1 d.2) := ((pairDigits p k).symm.sum_comp F).symm
    _ = ∑ hi : Pairs p k, (G hi + ((p:ℚ)^2-1)*w) := by
      rw [Fintype.sum_prod_type,Finset.sum_comm]
      exact Finset.sum_congr rfl (fun hi _ => row hi)
    _ = _ := by
      rw [Finset.sum_add_distrib]
      congr 1
      simp [Pairs,ZMod.card,pow_mul]
      ring

private def bonus (p k : ℕ) (c : ZMod (p^(k+1))) (w : ℚ) (z : Pairs p (k+1)) : ℚ :=
  if (z.1.val : ZMod p)=0 then 0 else if z.2=c*z.1 then w else 0

private theorem bonus_sum (p k : ℕ) [NeZero p] (c : ZMod (p^(k+1))) (w : ℚ) :
    ∑ z, bonus p k c w z = ((p:ℚ)-1)*(p:ℚ)^k*w := by
  classical
  have row (x : ZMod (p^(k+1))) : (∑ y : ZMod (p^(k+1)), bonus p k c w (x,y)) =
      if (x.val : ZMod p)=0 then 0 else w := by
    by_cases hx : (x.val : ZMod p)=0 <;> simp [bonus,hx]
  calc
    _ = ∑ x : ZMod (p^(k+1)), (if (x.val : ZMod p)=0 then 0 else w) := by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl (fun x _ => row x)
    _ = ∑ d : ZMod p × ZMod (p^k), (if ((digit p k d.1 d.2).val : ZMod p)=0 then 0 else w) :=
      ((digits p k).symm.sum_comp (fun x => if (x.val : ZMod p)=0 then (0:ℚ) else w)).symm
    _ = _ := by
      simp_rw [low_digit]
      rw [Fintype.sum_prod_type,Finset.sum_comm]
      have h (lo : ZMod p) : (if lo=0 then 0 else w) = w - (if lo=0 then w else 0) := by
        by_cases e : lo=0 <;> simp [e]
      simp_rw [h,Finset.sum_sub_distrib]
      simp [ZMod.card]
      ring

theorem split_step {p d : ℕ} [NeZero p] (hspec : SplitSpectrum p d) (k : ℕ) :
    (a (p^(k+1)) : ℚ) = a (p^k) + (((p:ℚ)^2-1)*(p:ℚ)^k+((p:ℚ)-1))/(2*d) := by
  classical
  obtain ⟨c,hc⟩ := hspec k
  let L := d*p^k
  let w : ℚ := 1/((2*L : ℕ):ℚ)
  let f {i : ℕ} (z : Pairs p i) : ℚ := 1 / minimalPeriod GoodCount.move z
  let b := bonus p k c w
  let F (z : Pairs p (k+1)) := f z-b z
  have value (lo : ZMod p × ZMod p) (hi : Pairs p k) :
      F (join p k lo hi) = if lo=0 then f hi else w := by
    by_cases h : lo=0
    · subst lo
      have hx : ((join p k 0 hi).1.val : ZMod p)=0 := low_digit p k 0 hi.1
      simp only [F,f,b,bonus,hx,period_join_zero,if_true,sub_zero]
    · have hn : lo.1≠0 ∨ lo.2≠0 := by by_contra! e; exact h (Prod.ext e.1 e.2)
      let z := join p k lo hi
      have hz : (z.1.val : ZMod p)≠0 ∨ (z.2.val : ZMod p)≠0 := by
        simpa only [z,join,low_digit] using hn
      have per := hc z hz
      change minimalPeriod GoodCount.move z = if z.2=c*z.1 then L else 2*L at per
      by_cases line : z.2=c*z.1
      · let red := ZMod.castHom (show p ∣ p^(k+1) from dvd_pow_self p (by omega)) (ZMod p)
        have hr := congrArg red line
        rw [map_mul] at hr
        simp only [red,ZMod.castHom_apply,ZMod.cast_eq_val] at hr
        have hx : (z.1.val : ZMod p)≠0 := by
          intro eq
          exact hz.elim (fun a => a eq) (fun a => a (by rw [hr,eq,mul_zero]))
        simp only [if_pos line] at per
        rw [if_neg h]
        change (1:ℚ)/minimalPeriod GoodCount.move z - bonus p k c w z = w
        rw [per]
        simp only [bonus,if_neg hx,if_pos line,w,Nat.cast_mul,Nat.cast_ofNat]
        ring
      · rw [if_neg h]
        change (1:ℚ)/minimalPeriod GoodCount.move z - bonus p k c w z = w
        simp only [if_neg line] at per
        rw [per]
        simp [bonus,line,w]
  have base := baseline_sum p k F (fun z => f z) w value
  have extra := bonus_sum p k c w
  change ∑ z, b z = _ at extra
  rw [FiveCount.a_eq_sum_inverse_period,FiveCount.a_eq_sum_inverse_period]
  change ∑ z : Pairs p (k+1), f z = (∑ z : Pairs p k, f z)+_
  calc
    _ = (∑ z, F z)+(∑ z, b z) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun z _ => by simp [F])
    _ = _ := by
      rw [base,extra,add_assoc]
      congr 1
      dsimp only [w,L]
      push_cast
      rw [two_mul k,pow_add]
      have hp : (p:ℚ) ≠ 0 := by exact_mod_cast NeZero.ne p
      by_cases hd : d=0
      · simp [hd]
      · have hd' : (d:ℚ) ≠ 0 := by exact_mod_cast hd
        field_simp

end A015134.SplitCount
end

section
namespace A015134.Unramified
open Function GoodPeriods OMA.S_oeis_a015134

theorem fw (R : Type*) [CommRing R] : reduceQA R w=w := by
  ext <;> simp [reduceQA,w,QuadraticAlgebra.omega]

theorem w_unit {R : Type*} [CommRing R] : IsUnit (w : QA R) :=
  isUnit_of_mul_isUnit_left (show IsUnit (w*(w-1) : QA R) by
    rw [mul_sub,QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
    simp [w])

theorem w_norm {R : Type*} [CommRing R] : (w : QA R).norm = -1 := by
  simp [w,QuadraticAlgebra.norm_def,QuadraticAlgebra.omega]

theorem omega_period {n : ℕ} (hn : 0<n) (t : ℕ) :
    (w : QA (ZMod n))^t=1 ↔ pisano n ∣ t := by
  rw [Wss.pisano_eq_min hn, ←isPeriodicPt_iff_minimalPeriod_dvd]
  change _ ↔ move^[t] ((0:ZMod n),1)=(0,1)
  rw [←encode_inj.eq_iff,encode_iterate]
  have hw : encode ((0:ZMod n),1)=w := rfl
  rw [hw]
  constructor
  · intro h; rw [h,one_mul]
  · intro h; exact w_unit.mul_right_cancel (h.trans (one_mul _).symm)

theorem pisano_dvd_of_modulus_dvd {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (h : n ∣ m) :
    pisano n ∣ pisano m := by
  have per (i : ℕ) (hi : 0 < i) (t : ℕ) : pisano i ∣ t ↔
      Nat.ModEq i (Nat.fib t) 0 ∧ Nat.ModEq i (Nat.fib (t+1)) 1 := by
    rw [Wss.pisano_eq_min hi, ← isPeriodicPt_iff_minimalPeriod_dvd, Wss.zperiodic_iff]
    simp [Nat.ModEq]
  obtain ⟨x,y⟩ := (per m hm _).mp (dvd_refl _)
  exact (per n hn _).mpr ⟨x.of_dvd h,y.of_dvd h⟩

theorem pisano_even {p : ℕ} (hp : p.Prime) (h3 : 2<p) : Even (pisano p) := by
  have hn := congrArg QuadraticAlgebra.norm ((omega_period hp.pos (pisano p)).mpr (dvd_refl _))
  rw [map_pow,w_norm,map_one] at hn
  rcases Nat.even_or_odd (pisano p) with he | ho
  · exact he
  · rw [ho.neg_one_pow] at hn
    have h2 : ((2:ℕ) : ZMod p)=0 := by
      change (2:ZMod p)=0
      linear_combination -hn
    have dvd := (ZMod.natCast_eq_zero_iff ..).mp h2
    exact False.elim ((not_le.mpr h3) (Nat.le_of_dvd (by decide) dvd))

private theorem kernel (p : ℕ) (x : QA ℤ) (h : reduceQA (ZMod p) x=0) :
    ∃ y : QA ℤ, x=p*y := by
  have hr := congrArg QuadraticAlgebra.re h
  have hi := congrArg QuadraticAlgebra.im h
  change (x.re : ZMod p)=0 at hr
  change (x.im : ZMod p)=0 at hi
  obtain ⟨a,ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hr
  obtain ⟨b,hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hi
  refine ⟨⟨a,b⟩, ?_⟩
  rw [← show (algebraMap ℤ (QA ℤ)) (p:ℤ) = p by simp, QuadraticAlgebra.algebraMap_eq]
  exact QuadraticAlgebra.ext (by simpa [QuadraticAlgebra.re_mul] using ha)
    (by simpa [QuadraticAlgebra.im_mul] using hb)

theorem nil_trace_norm {p : ℕ} (hp : p.Prime) (h5 : p≠5) (x : QA (ZMod p))
    (ht : 2*x.re+x.im=0) (hn : x.norm=0) : x=0 := by
  let : Fact p.Prime := ⟨hp⟩
  have ne : (5:ZMod p) ≠ 0 := by
    intro h
    have hd : p∣5 := (ZMod.natCast_eq_zero_iff 5 p).mp h
    exact h5 ((Nat.prime_five.eq_one_or_self_of_dvd p hd).resolve_left hp.ne_one)
  have hq : x.re*x.re+x.re*x.im-x.im*x.im=0 := by simpa [QuadraticAlgebra.norm_def] using hn
  have hx : x.im= -(2*x.re) := by linear_combination ht
  rw [hx] at hq
  have hz : (5:ZMod p)*(x.re*x.re)=0 := by linear_combination -hq
  have hr : x.re=0 := (mul_self_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left ne))
  exact QuadraticAlgebra.ext hr (by simp [hx,hr])

private theorem norm_expand {R : Type*} [CommRing R] (p : ℕ) (u : QA R) :
    (1+(p:QA R)*u).norm = 1+(p:R)*(2*u.re+u.im)+(p:R)^2*u.norm := by
  rw [←show algebraMap R (QA R) (p:R) = p by simp,QuadraticAlgebra.algebraMap_eq]
  simp only [QuadraticAlgebra.norm_def,QuadraticAlgebra.re_add,QuadraticAlgebra.re_mul,
    QuadraticAlgebra.im_add,QuadraticAlgebra.im_mul,show (1:QA R).re=1 from rfl,
    show (1:QA R).im=0 from rfl]
  ring

theorem good_certificate {p : ℕ} (hp : p.Prime) (h3 : 2<p) (h5 : p≠5)
    (hex : pisano (p^2) ≠ pisano p) : Cert p (pisano p) 1 := by
  let d := pisano p
  let f := reduceQA (ZMod p)
  have h0 : f ((w:QA ℤ)^d-1)=0 := by
    rw [map_sub,map_pow,map_one,fw]
    exact sub_eq_zero.mpr ((omega_period hp.pos _).mpr (dvd_refl _))
  obtain ⟨u,hu⟩ := kernel p _ h0
  have hwu : (w:QA ℤ)^d = 1+p*u := by linear_combination hu
  have hnorm : ((w:QA ℤ)^d).norm=1 := by
    rw [map_pow,w_norm,(pisano_even hp h3).neg_one_pow]
  rw [hwu,norm_expand] at hnorm
  have hpz : (p:ℤ)≠0 := by exact_mod_cast hp.ne_zero
  have ht : 2*u.re+u.im= -(p*u.norm) := by
    apply mul_left_cancel₀ hpz
    linear_combination hnorm
  have htrace : 2*(f u).re+(f u).im=0 := by
    change 2*(u.re : ZMod p)+(u.im : ZMod p)=0
    have hh := congrArg (fun x : ℤ => (x : ZMod p)) ht
    simpa only [Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_neg,Int.cast_natCast,
      ZMod.natCast_self,zero_mul,neg_zero] using hh
  have nzero : f u≠0 := by
    intro h
    obtain ⟨v,hv⟩ := kernel p u h
    have hpp : 0<p^2 := pow_pos hp.pos _
    have h1 : pisano (p^2) ∣ d := by
      apply (omega_period hpp d).mp
      have hh := congrArg (reduceQA (ZMod (p^2))) hwu
      rw [hv,←mul_assoc,←pow_two,map_pow,fw,map_add,map_one,map_mul,map_pow,map_natCast] at hh
      have zero : (p:QA (ZMod (p^2)))^2=0 := by
        rw [←show algebraMap (ZMod (p^2)) (QA (ZMod (p^2))) (p:ZMod (p^2))=p by simp,←map_pow]
        rw [←Nat.cast_pow,ZMod.natCast_self,map_zero]
      simpa [zero] using hh
    exact hex (Nat.dvd_antisymm h1 (pisano_dvd_of_modulus_dvd hp.pos hpp (dvd_pow_self _ (by decide))))
  let : Fact p.Prime := ⟨hp⟩
  have fu : IsUnit (f u) := QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr
    (isUnit_iff_ne_zero.mpr (fun hh => nzero (nil_trace_norm hp h5 _ htrace hh)))
  let v := (↑fu.unit⁻¹ : QA (ZMod p))
  let lift : QA ℤ := ⟨v.re.val,v.im.val⟩
  have fl : f lift=v := by
    ext <;> simp [f,lift,reduceQA]
  have hz : f (u*lift-1)=0 := by
    rw [map_sub,map_mul,map_one,fl,←fu.unit_spec]
    simp [v]
  obtain ⟨c,hc⟩ := kernel p _ hz
  exact ⟨u,lift,c,by simpa using hwu, by linear_combination hc⟩

end A015134.Unramified
end

section
namespace A015134.Unramified
open Function GoodPeriods OMA.S_oeis_a015134

private theorem norm_sub_one {R : Type*} [CommRing R] (x : QA R) :
    (x-1).norm = x.norm-(2*x.re+x.im)+1 := by
  simp only [QuadraticAlgebra.norm_def,QuadraticAlgebra.re_sub,QuadraticAlgebra.im_sub,
    show (1:QA R).re=1 from rfl,show (1:QA R).im=0 from rfl]
  ring

private theorem one_of_norms {p : ℕ} (hp : p.Prime) (h5 : p ≠ 5) (x : QA (ZMod p))
    (h1 : x.norm=1) (h0 : (x-1).norm=0) : x=1 := by
  rw [←sub_eq_zero]
  apply nil_trace_norm hp h5 (x-1) _ h0
  rw [norm_sub_one,h1] at h0
  simp only [QuadraticAlgebra.re_sub,QuadraticAlgebra.im_sub,
    show (1:QA (ZMod p)).re=1 from rfl,show (1:QA (ZMod p)).im=0 from rfl]
  linear_combination -h0

private theorem square_of_norms {R : Type*} [CommRing R] (x : QA R)
    (h1 : x.norm= -1) (h0 : (x-1).norm=0) : x^2=1 := by
  rw [norm_sub_one,h1] at h0
  have ht : x.trace=0 := by
    rw [QuadraticAlgebra.trace_def,one_mul]
    linear_combination -h0
  have h := x.sq_sub_trace_smul_add_norm_eq_zero
  rw [ht,h1,zero_smul,sub_zero,map_neg,map_one] at h
  exact sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using h)

theorem regular_table {p d : ℕ} (hp : p.Prime) (h5 : p≠5) (hd : pisano p=d)
    (h4 : 4 ∣ d) : GoodPeriods.Table p d := by
  let : Fact p.Prime := ⟨hp⟩
  intro z r hz hr
  have h := congrArg encode hr
  change encode (move^[r.val] z)=encode z at h
  rw [encode_iterate] at h
  let x : QA (ZMod p) := w^r.val
  have h0 : (x-1).norm=0 := by
    by_contra hn
    have hu := QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr (isUnit_iff_ne_zero.mpr hn)
    have he := hu.mul_right_eq_zero.mp
      (show (x-1)*encode z=0 by rw [sub_mul,one_mul,show x*encode z=encode z from h,sub_self])
    rcases hz with hh | hh
    · exact hh (congrArg QuadraticAlgebra.re he)
    · exact hh (congrArg QuadraticAlgebra.im he)
  have hnorm : x.norm = (-1)^r.val := by rw [show x=(w:QA (ZMod p))^r.val from rfl,map_pow,w_norm]
  rcases Nat.even_or_odd r.val with even | odd
  · rw [even.neg_one_pow] at hnorm
    have ret := (omega_period hp.pos _).mp (one_of_norms hp h5 x hnorm h0)
    rwa [hd] at ret
  · rw [odd.neg_one_pow] at hnorm
    have hq := square_of_norms x hnorm h0
    change ((w : QA (ZMod p))^r.val)^2=1 at hq
    rw [←pow_mul] at hq
    have hdv := (omega_period hp.pos _).mp hq
    rw [hd] at hdv
    have hsmall := dvd_trans h4 hdv
    obtain ⟨k,hk⟩ := odd
    omega

theorem regular_spectrum {p : ℕ} (hp : p.Prime) (h3 : 2<p) (h5 : p≠5)
    (h4 : 4 ∣ pisano p) (hex : pisano (p^2) ≠ pisano p)
    (k : ℕ) (z : ZMod (p^(k+1)) × ZMod (p^(k+1)))
    (hz : (z.1.val : ZMod p) ≠ 0 ∨ (z.2.val : ZMod p) ≠ 0) :
    minimalPeriod move z=pisano p*p^k := by
  have h := good_certificate hp h3 h5 hex
  exact GoodPeriods.primitive_period hp (Wss.pisano_bounds hp.pos).1 h
    (cert_next hp h3 h) (regular_table hp h5 rfl h4) k z hz

theorem split_spectrum_generic {p e : ℕ} (hp : p.Prime) (h3 : 2<p) (h5 : p≠5)
    (he : pisano p=2*e) (ho : Odd e) (hex : pisano (p^2) ≠ pisano p) :
    SplitPrimes.SplitSpectrum p e := by
  have hb := good_certificate hp h3 h5 hex
  rw [he] at hb
  apply SplitPrimes.split_spectrum hp h3 (by obtain ⟨i,hi⟩ := ho; omega) ho hb
  intro j
  have hj := j.isLt
  let q : QA (ZMod p) := w^(2*(j.val+1))
  have h1 : q.norm=1 := by
    rw [show q=(w:QA (ZMod p))^(2*(j.val+1)) from rfl,map_pow,w_norm]
    exact (even_two.mul_right _).neg_one_pow
  dsimp only
  intro hbad
  have h0 : (q-1).norm=0 := by
    change (((w : QA (ZMod p))^(2*(j.val+1)))-1).norm=0
    rw [show 2*(j.val+1)=2*j.val+1+1 by omega,w_coords]
    simpa [QuadraticAlgebra.norm_def,Nat.fastFib_eq,show (1:QA (ZMod p)).re=1 from rfl,
      show (1:QA (ZMod p)).im=0 from rfl] using hbad
  have hd := (omega_period hp.pos _).mp (one_of_norms hp h5 q h1 h0)
  rw [he] at hd
  have le := Nat.le_of_dvd (by omega : 0<2*(j.val+1)) hd
  omega

end A015134.Unramified
end

section
namespace A015134.ScalarZeros

open GoodPeriods

theorem omega_im {R : Type*} [CommRing R] (t : ℕ) :
    ((w : QA R)^t).im = Nat.fib t := by
  cases t with
  | zero => simp only [pow_zero,Nat.fib_zero,Nat.cast_zero]; rfl
  | succ t => rw [w_coords]

private theorem norm_of_scalar {R : Type*} [CommRing R] (q : QA R) (hi : q.im=0) :
    q.norm = q.re^2 := by simp [QuadraticAlgebra.norm_def,hi,pow_two]

private theorem scalar_pow_two {R : Type*} [CommRing R] (q : QA R) (hi : q.im=0) :
    q^2 = algebraMap R (QA R) q.norm := by
  have h : q = algebraMap R (QA R) q.re := QuadraticAlgebra.ext rfl hi
  rw [norm_of_scalar q hi,map_pow]
  exact congrArg (·^2) h

private theorem omega_norm {R : Type*} [CommRing R] : (w : QA R).norm = -1 := by
  simp [w,QuadraticAlgebra.norm_def,QuadraticAlgebra.omega]

theorem omega_four_mul_of_fib {p : ℕ} (k : ℕ) (hk : p ∣ Nat.fib k) :
    (w : QA (ZMod p))^(4*k)=1 := by
  let q := (w : QA (ZMod p))^k
  have hi : q.im=0 := (omega_im k).trans ((ZMod.natCast_eq_zero_iff ..).mpr hk)
  have hn : q.norm^2=1 := by
    dsimp only [q]
    rw [map_pow,omega_norm,← pow_mul,mul_comm,pow_mul]
    norm_num
  rw [show 4*k=k*2*2 by omega,pow_mul,pow_mul]
  change (q^2)^2=1
  rw [scalar_pow_two q hi, ← map_pow,hn,map_one]

theorem omega_half_fib_of_even {p e : ℕ} (hp : p.Prime) (h3 : 2<p)
    (he : Even e) (hpow : (w : QA (ZMod p))^(2*e)=1) : p ∣ Nat.fib e := by
  let : Fact p.Prime := ⟨hp⟩
  let q := (w : QA (ZMod p))^e
  have hq : q*q=1 := by simpa only [q,←pow_two,←pow_mul,mul_comm e 2] using hpow
  have hn : q.norm=1 := by simp only [q,map_pow,omega_norm,he.neg_one_pow]
  have hstar : q=star q := by
    apply (isUnit_of_mul_isUnit_left (x:=q) (y:=q) (show IsUnit (q*q) from hq.symm ▸ isUnit_one)).mul_left_cancel
    rw [hq, ← QuadraticAlgebra.algebraMap_norm_eq_mul_star,hn,map_one]
  have him : q.im = -q.im := congrArg QuadraticAlgebra.im hstar
  have htwo : (2:ZMod p) ≠ 0 := by
    intro hz
    have d := (ZMod.natCast_eq_zero_iff 2 p).mp hz
    exact (not_le.mpr h3) (Nat.le_of_dvd (by decide) d)
  have hi : q.im=0 := (mul_eq_zero.mp (show (2:ZMod p)*q.im=0 by linear_combination him)).resolve_left htwo
  exact (ZMod.natCast_eq_zero_iff ..).mp ((omega_im e).symm.trans hi)

theorem omega_half_not_fib_of_odd {p e : ℕ} (_hp : p.Prime) (h3 : 2<p)
    (he : Odd e) (hpow : (w : QA (ZMod p))^(2*e)=1) : ¬ p ∣ Nat.fib e := by
  intro hd
  let q := (w : QA (ZMod p))^e
  have hq : q^2=1 := by simpa only [q,←pow_mul,mul_comm e 2] using hpow
  have hi : q.im=0 := (omega_im e).trans ((ZMod.natCast_eq_zero_iff ..).mpr hd)
  have hn : q.norm= -1 := by simp only [q,map_pow,omega_norm,he.neg_one_pow]
  rw [scalar_pow_two q hi,hn,map_neg,map_one] at hq
  have hr : -(1:ZMod p)=1 := congrArg QuadraticAlgebra.re hq
  have hz : (2:ZMod p)=0 := by linear_combination -hr
  have d := (ZMod.natCast_eq_zero_iff 2 p).mp hz
  exact (not_le.mpr h3) (Nat.le_of_dvd (by decide) d)

end A015134.ScalarZeros
end

section
namespace A015134.Unramified

open GoodPeriods ScalarZeros OMA.S_oeis_a015134

/-- The only Fibonacci zero in one Pisano period is the initial zero precisely
when the half-period is odd. -/
theorem one_zero_iff_odd_half' {p e : ℕ} (hp : p.Prime) (h3 : 2<p)
    (hd : pisano p = 2*e) : InA053032 p ↔ Odd e := by
  let S := (Finset.range (pisano p)).filter (fun k => p ∣ Nat.fib k)
  have hdpos := (Wss.pisano_bounds hp.pos).1
  have hep : 0<e := by omega
  have zmem : 0∈S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hdpos,by simp⟩
  have hpow : (w : QA (ZMod p))^(2*e)=1 := (omega_period hp.pos _).mpr (hd ▸ dvd_refl _)
  constructor
  · intro h
    by_contra no
    have ev : Even e := (Nat.even_or_odd e).resolve_right no
    have mem : e∈S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      omega_half_fib_of_even hp h3 ev hpow⟩
    have hc : S.card=1 := h.2.2
    obtain ⟨r,hr⟩ := Finset.card_eq_one.mp hc
    rw [hr] at zmem mem
    exact (Nat.ne_of_gt hep) ((Finset.eq_of_mem_singleton mem).trans
      (Finset.eq_of_mem_singleton zmem).symm)
  · intro ho
    refine ⟨hp,hp.odd_of_ne_two (by omega),?_⟩
    change S.card=1
    apply Finset.card_eq_one.mpr
    refine ⟨0,Finset.ext (fun k => ?_)⟩
    constructor
    · intro hk
      obtain ⟨kr,kfib⟩ := Finset.mem_filter.mp hk
      have klt := Finset.mem_range.mp kr
      have d4 := (omega_period hp.pos _).mp (omega_four_mul_of_fib k kfib)
      rw [hd,show 4*k=2*(2*k) by omega,Nat.mul_dvd_mul_iff_left (by decide : 0<2)] at d4
      have hcop := Nat.coprime_two_right.mpr ho
      have de : e ∣ k := hcop.dvd_of_dvd_mul_left d4
      obtain ⟨q,hq⟩ := de
      have qlt : q<2 := by
        apply Nat.lt_of_mul_lt_mul_left (a:=e)
        calc e*q = k := hq.symm
             _ < e*2 := by omega
      have kzero : k=0 := by
        have qq : q=0 ∨ q=1 := by omega
        rcases qq with he|he
        · simpa [he] using hq
        · exfalso
          exact omega_half_not_fib_of_odd hp h3 ho hpow (by simpa [hq,he] using kfib)
      simp [kzero]
    · intro hk
      exact (Finset.eq_of_mem_singleton hk).symm ▸ zmem

theorem one_zero_iff_odd_half {p e : ℕ} (hp : p.Prime) (h3 : 2<p)
    (_h5 : p≠5) (hd : pisano p=2*e) : InA053032 p ↔ Odd e :=
  one_zero_iff_odd_half' hp h3 hd

end A015134.Unramified
end

section
namespace A015134.H2
open Function OMA.S_oeis_a015134

theorem regular_count {p d : ℕ} [NeZero p] (hd : 0<d)
    (prim : ∀ k, ∀ z : GoodCount.Pairs p (k+1),
      ((z.1.val : ZMod p) ≠ 0 ∨ (z.2.val : ZMod p) ≠ 0) →
      minimalPeriod GoodCount.move z = d*p^k) (n : ℕ) :
    (a (p^n) : ℚ) = 1+((p+1)*((p:ℚ)^n-1))/d := by
  induction n with
  | zero =>
    have h : a 1 = 1 := by decide
    simp [h]
  | succ k ih =>
    rw [FiveCount.a_eq_sum_inverse_period] at ih ⊢
    have h := GoodCount.sum_period_step p k (d*p^k) (fun t => (1:ℚ)/t) (prim k)
    change (∑ z : GoodCount.Pairs p k, 1/(minimalPeriod GoodCount.move z : ℚ)) = _ at ih
    change (∑ z : GoodCount.Pairs p (k+1), 1/(minimalPeriod GoodCount.move z : ℚ)) = _
    rw [h,ih]
    push_cast
    have hp : (0:ℚ)<p := by exact_mod_cast NeZero.pos p
    have hd' : (0:ℚ)<d := by exact_mod_cast hd
    rw [two_mul k,pow_add,pow_succ]
    field_simp
    ring

theorem split_count {p e : ℕ} [NeZero p] (spec : SplitPrimes.SplitSpectrum p e) (n : ℕ) :
    (a (p^n):ℚ) = 1+((p+1)*((p:ℚ)^n-1)+n*(p-1))/(2*e) := by
  induction n with
  | zero =>
    have h : a 1 = 1 := by decide
    simp [h]
  | succ k ih =>
    rw [SplitCount.split_step spec,ih,pow_succ]
    push_cast
    ring

private theorem pisano_small {p T : ℕ} (hT : 0<T)
    (good : Nat.fib T % p=0 ∧ Nat.fib (T+1) % p=1%p)
    (first : ∀ r : Fin T, 0<r.val → ¬(Nat.fib r.val % p=0 ∧ Nat.fib (r.val+1) % p=1%p)) :
    pisano p = T := by
  let S := {k : ℕ | 0<k ∧ Nat.fib k % p=0 ∧ Nat.fib (k+1) % p=1%p}
  have mem : T ∈ S := ⟨hT,good⟩
  change sInf S = T
  refine (Nat.sInf_le mem).antisymm ?_
  have hs := Nat.sInf_mem (show S.Nonempty from ⟨T,mem⟩)
  by_contra! hlt
  exact first ⟨sInf S,hlt⟩ hs.1 hs.2

theorem pisano_two : pisano 2 = 3 := pisano_small (by decide) (by decide) (by decide)

theorem pisano_four : pisano 4 = 6 := pisano_small (by decide) (by decide) (by decide)

theorem not_in_two : ¬InA053032 2 := by
  rintro ⟨_,h,_⟩
  exact (by decide : ¬Odd 2) h

end A015134.H2
end

section
namespace A015134.H2
open OMA.S_oeis_a015134
open scoped Classical

/-- Full count at a prime whose period grows at its first lift. -/
theorem count_of_nonexceptional {p : ℕ} (hp : p.Prime) (h5 : p≠5)
    (hex : pisano (p^2) ≠ pisano p) (n : ℕ) :
    (a (p^n) : ℚ) = 1+((p+1)*((p:ℚ)^n-1)+n*(if InA053032 p then (p:ℚ)-1 else 0))/(pisano p) := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  by_cases h2 : p=2
  · subst p
    rw [if_neg not_in_two,pisano_two]
    simpa using regular_count (p:=2) (d:=3) (by decide) GoodPeriods.primitive_period_two n
  have h3 : 2<p := by have := hp.two_le; omega
  obtain ⟨e,h⟩ := Unramified.pisano_even hp h3
  have he : pisano p=2*e := by omega
  have hm := Unramified.one_zero_iff_odd_half hp h3 h5 he
  by_cases hi : InA053032 p
  · rw [if_pos hi,he,Nat.cast_mul,Nat.cast_ofNat]
    exact split_count (Unramified.split_spectrum_generic hp h3 h5 he (hm.mp hi) hex) n
  · obtain ⟨i,hi'⟩ := (Nat.even_or_odd e).resolve_right (fun odd => hi (hm.mpr odd))
    have h4 : 4 ∣ pisano p := ⟨i,by omega⟩
    rw [if_neg hi,mul_zero,add_zero]
    exact regular_count (Wss.pisano_bounds hp.pos).1 (Unramified.regular_spectrum hp h3 h5 h4 hex) n

/-- The increment used by the prime-power recurrence. The occurrence correction
is present exactly when there is a single zero in the base Pisano period. -/
theorem increment_of_nonexceptional {p : ℕ} (hp : p.Prime) (h5 : p≠5)
    (hex : pisano (p^2) ≠ pisano p) (k : ℕ) :
    ((a (p^(k+1)) : ℚ)-(a (p^k) : ℚ))*pisano p =
      ((p:ℚ)^2-1)*(p:ℚ)^k+(if InA053032 p then (p:ℚ)-1 else 0) := by
  classical
  rw [count_of_nonexceptional hp h5 hex, count_of_nonexceptional hp h5 hex, pow_succ, Nat.cast_succ]
  have hd : (0:ℚ)<pisano p := by exact_mod_cast (Wss.pisano_bounds hp.pos).1
  field_simp
  ring

/-- The two branches of the conditional increment, in quotient form. -/
theorem increment_cases {p : ℕ} (hp : p.Prime) (h5 : p≠5)
    (hex : pisano (p^2) ≠ pisano p) (k : ℕ) :
    (¬InA053032 p → (a (p^(k+1)):ℚ) - (a (p^k):ℚ) =
      (((p:ℚ)^2-1)*p^k) / pisano p) ∧
    (InA053032 p → (a (p^(k+1)):ℚ) - (a (p^k):ℚ) =
      (((p:ℚ)^2-1)*p^k+(p-1)) / pisano p) := by
  have d : (pisano p:ℚ)≠0 := by exact_mod_cast (Wss.pisano_bounds hp.pos).1.ne'
  have h := increment_of_nonexceptional hp h5 hex k
  constructor <;> intro hi <;> apply (eq_div_iff d).mpr <;> simpa [hi] using h

end A015134.H2
end

theorem OMA.solution : OMA.R_oeis_a015134_R1_H2_R1.H2 := by
  intro p k hp h5 hfirst
  exact A015134.H2.increment_cases hp h5 hfirst k
