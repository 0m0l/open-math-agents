import OMAStatements.S_mo_243741
import Mathlib

/-! A reduction of the small-rank Frobenius-type fusion-ring problem.
No categorification is assumed. Nonpointed simple rings need at least three
different nonunit dimensions. In rank four, at least two of the three share
a prime factor. The two-dimension argument extends the multiplicity method
of Dong, Proposition 2.2 (2014 preprint), from two primes to coprime integers.
Source: https://mathoverflow.net/questions/243741 . Credit: @seionwon. -/

namespace OMA.R_mo_243741_R1
open Finset OMA.S_mo_243741

variable {r : ℕ} {N : Fin r → Fin r → Fin r → ℕ} {e : Fin r} {dual : Fin r → Fin r}
variable {d : Fin r → ℕ}

theorem unit_dim (F : IsFusionRing N e dual) (D : IsIntegralFPDim N d) : d e = 1 := by
  have h := D.2 e e
  simp [F.unit_left, ite_mul] at h
  exact Nat.eq_of_mul_eq_mul_right (D.1 e) (by simpa using h : d e * d e = 1 * d e)

theorem dual_dim (F : IsFusionRing N e dual) (D : IsIntegralFPDim N d) (i : Fin r) : d (dual i) = d i := by
  have expand (j : Fin r) : d j * FPdim d = ∑ s, ∑ t, N j s t * (d t * d s) := by
    calc
      d j * FPdim d = ∑ s, (d j * d s) * d s := by simp only [FPdim, pow_two, mul_sum, Nat.mul_assoc]
      _ = _ := by simp_rw [D.2 j, sum_mul, Nat.mul_assoc]
  have total_pos : 0 < FPdim d := lt_of_lt_of_le (Nat.pow_pos (D.1 e)) (single_le_sum (f := fun x => d x ^ 2) (fun _ _ => Nat.zero_le _) (mem_univ e))
  apply Nat.eq_of_mul_eq_mul_right total_pos
  rw [expand, expand, Finset.sum_comm (f := fun s t => N (dual i) s t * (d t * d s))]
  exact sum_congr rfl fun s _ => sum_congr rfl fun t _ => by rw [← (F.reciprocity i s t).1, Nat.mul_comm (d s) (d t)]

theorem fixed_le (D : IsIntegralFPDim N d) (i y : Fin r) : N i y y ≤ d i := by
  apply Nat.le_of_mul_le_mul_right _ (D.1 y)
  rw [D.2 i y]
  exact single_le_sum (f := fun k => N i y k * d k) (fun _ _ => Nat.zero_le _) (mem_univ y)

/-- In a simple based ring no nonunit can fix a nonunit with its full dimension
as multiplicity. The indices with maximal diagonal multiplicity form a subring. -/
theorem fixed_lt (F : IsFusionRing N e dual) (D : IsIntegralFPDim N d)
    (S : IsSimpleFusionRing N e dual) {i y : Fin r} (hi : i ≠ e) (hy : y ≠ e) : N i y y < d i := by
  classical
  let A := univ.filter fun j => N j y y = d j
  have mem (j : Fin r) : j ∈ A ↔ N j y y = d j := by simp [A]
  have he : e ∈ A := (mem e).mpr (by simp [F.unit_left, unit_dim F D])
  have hdual : ∀ j ∈ A, dual j ∈ A := by
    intro j hj
    exact (mem _).mpr ((F.reciprocity j y y).1.symm.trans ((mem j).mp hj) |>.trans (dual_dim F D j).symm)
  have hclose : ∀ p ∈ A, ∀ q ∈ A, ∀ k, N p q k ≠ 0 → k ∈ A := by
    intro p hp q hq k hk
    by_contra hn
    have hlt : N k y y < d k := lt_of_le_of_ne (fixed_le D k y) (fun h => hn ((mem k).mpr h))
    have strict : (∑ j, N p q j * N j y y) < ∑ j, N p q j * d j :=
      sum_lt_sum (fun j _ => Nat.mul_le_mul_left _ (fixed_le D j y))
        ⟨k,mem_univ k,Nat.mul_lt_mul_of_pos_left hlt (Nat.pos_of_ne_zero hk)⟩
    rw [F.assoc p q y y, ← D.2 p q] at strict
    have large : N q y y * N p y y ≤ ∑ j, N q y j * N p j y :=
      single_le_sum (f := fun j => N q y j * N p j y) (fun _ _ => Nat.zero_le _) (mem_univ y)
    rw [(mem q).mp hq, (mem p).mp hp, Nat.mul_comm] at large
    exact (not_lt_of_ge large) strict
  have proper : A ≠ univ := by
    intro allmem
    have sat := (mem (dual y)).mp (allmem ▸ mem_univ _)
    let f := fun j => N (dual y) y j * d j
    have strict : (∑ j, if j = y then f j else 0) < ∑ j, f j := by
      apply sum_lt_sum
      · intro j _
        by_cases h : j = y <;> simp [h]
      · exact ⟨e, mem_univ _, by simp [Ne.symm hy, f, F.dual_unit, D.1 e]⟩
    simp [f, ← D.2 (dual y) y, sat] at strict
  apply lt_of_le_of_ne (fixed_le D i y)
  intro h
  rcases S.2 A he hdual hclose with hA | hA
  · exact hi (by simpa [hA] using (mem i).mpr h)
  · exact proper hA

/-- Divisibility of all but one summand transfers to the last summand. -/
theorem dvd_component {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ℕ) (j : ι) {a : ℕ}
    (ht : a ∣ ∑ k, f k) (ho : ∀ k, k ≠ j → a ∣ f k) : a ∣ f j := by
  have rest : a ∣ ∑ k ∈ univ.erase j, f k := dvd_sum fun k hk => ho k (mem_erase.mp hk).1
  exact (Nat.dvd_add_right rest).mp ((univ.sum_erase_add f (mem_univ j)) ▸ ht)

theorem all_one_of_invertible (F : IsFusionRing N e dual) (D : IsIntegralFPDim N d)
    (S : IsSimpleFusionRing N e dual) {x : Fin r} (hne : x ≠ e) (hx : d x = 1) : ∀ i, d i = 1 := by
  classical
  let A := univ.filter fun j => d j = 1
  have mem (j : Fin r) : j ∈ A ↔ d j = 1 := by simp [A]
  have he := (mem e).mpr (unit_dim F D)
  have hdual : ∀ i ∈ A, dual i ∈ A := fun i hi => (mem _).mpr ((dual_dim F D i).trans ((mem _).mp hi))
  have hclose : ∀ i ∈ A, ∀ j ∈ A, ∀ k, N i j k ≠ 0 → k ∈ A := by
    intro i hi j hj k hk
    have one : ∑ t, N i j t * d t = 1 := by rw [← D.2,(mem i).mp hi,(mem j).mp hj,one_mul]
    have bound := single_le_sum (f := fun t => N i j t * d t) (fun _ _ => Nat.zero_le _) (mem_univ k)
    rw [one] at bound
    have low : 1 * d k ≤ N i j k * d k := Nat.mul_le_mul_right (d k) (Nat.pos_of_ne_zero hk)
    simp only [one_mul] at low
    exact (mem k).mpr (le_antisymm (low.trans bound) (D.1 k))
  rcases S.2 A he hdual hclose with trivial | allmem
  · exact False.elim (hne (by simpa [trivial] using (mem x).mpr hx))
  · exact fun j => (mem j).mp (allmem ▸ mem_univ _)


/-- With only the unit singled out, no nontrivial integer divides all other
basis dimensions. Apply the character to x x* and isolate its unit term. -/
theorem common_dvd_is_one (F : IsFusionRing N e dual) (D : IsIntegralFPDim N d)
    (x : Fin r) (m : ℕ) (divx : m ∣ d x) (common : ∀ i, i ≠ e → m ∣ d i) : m = 1 := by
  have total : m ∣ ∑ k, N x (dual x) k * d k := by
    rw [← D.2]; exact divx.trans (dvd_mul_right _ _)
  have atunit := dvd_component _ e total (fun i hi => (common i hi).trans (dvd_mul_left _ _))
  have uc : N x (dual x) e = 1 := by simpa [F.dual_dual] using F.dual_unit (dual x) (dual x)
  exact Nat.dvd_one.mp (by simpa [uc,unit_dim F D] using atunit)

/-- A product of total dimension a² with no unit summand and only dimensions
a,b (1<a<b coprime) cannot have a constituent of dimension b. -/
theorem no_large_in_square {a b : ℕ} (ha : 0 < a) (hab : a < b) (cop : a.Coprime b)
    (f d : Fin r → ℕ) (e : Fin r) (unit : f e = 0) (small_large : ∀ j, j ≠ e → d j = a ∨ d j = b)
    (total : ∑ j, f j * d j = a * a) (k : Fin r) (hk : d k = b) : f k = 0 := by
  classical
  let count := ∑ j, if d j = b then f j else 0
  let rem := ∑ j, if d j = b then 0 else f j * d j
  have split : count * b + rem = a * a := by
    rw [← total]
    simp only [count,rem,sum_mul,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    by_cases h : d j = b <;> simp [h]
  have dr : a ∣ rem := dvd_sum (fun j _ => by
    by_cases h : d j = b
    · simp [h]
    · rw [if_neg h]
      by_cases je : j = e
      · simp [je,unit]
      · rw [(small_large j je).resolve_right h]; exact dvd_mul_left _ _)
  have dc : a ∣ count := cop.dvd_of_dvd_mul_right ((Nat.dvd_add_left dr).mp (split ▸ dvd_mul_right a a))
  have zero : count = 0 := by
    by_contra h
    have bound := Nat.mul_le_mul_right b (Nat.le_of_dvd (Nat.pos_of_ne_zero h) dc)
    have smaller := Nat.mul_lt_mul_of_pos_left hab ha
    omega
  have fk := single_le_sum (f := fun j => if d j = b then f j else 0) (fun _ _ => Nat.zero_le _) (mem_univ k)
  change (if d k = b then f k else 0) ≤ count at fk
  simpa [hk,zero] using fk

/-- A based-ring version of the dimension obstruction in Dong, Proposition 2.2.
It uses coprimality, not primality of the two dimensions. -/
theorem two_values_impossible (F : IsFusionRing N e dual) (D : IsIntegralFPDim N d)
    (a b : ℕ) (x : Fin r) (dx : d x = a) (ha : 1 < a) (hab : a < b)
    (cop : a.Coprime b) (dims : ∀ k, k ≠ e → d k = a ∨ d k = b) : False := by
  have uc : N x (dual x) e = 1 := by simpa [F.dual_dual] using F.dual_unit (dual x) (dual x)
  have xx : ∑ k, N x (dual x) k * d k = a*a := by rw [← D.2,dual_dim F D,dx]
  have big : ∃ y, d y = b ∧ N x (dual x) y ≠ 0 := by
    by_contra! absent
    have co := dvd_component _ e (xx ▸ dvd_mul_right a a) (by
      intro k he
      rcases dims k he with h | h
      · rw [h]; exact dvd_mul_left _ _
      · simp [absent k h])
    exact (Nat.ne_of_gt ha) (Nat.dvd_one.mp (by simpa [uc,unit_dim F D] using co))
  obtain ⟨y,dy,hit⟩ := big
  have dyx : dual y ≠ x := by
    intro eq
    have h := (dual_dim F D y).symm.trans (congrArg d eq)
    omega
  have mixedunit : N y x e = 0 := by simpa [F.dual_dual,dyx] using F.dual_unit (dual y) x
  have unshared (k : Fin r) (hk : k ≠ x) (dk : d k = a) : N y x k = 0 := by
    have diff : dual k ≠ dual x := fun h => hk (by simpa [F.dual_dual] using congrArg dual h)
    have unit : N k (dual x) e = 0 := by simpa [F.dual_dual,diff] using F.dual_unit (dual k) (dual x)
    rw [(F.reciprocity y x k).2]
    apply no_large_in_square (Nat.zero_lt_of_lt ha) hab cop _ d e unit dims _ y dy
    rw [← D.2,dk,dual_dim F D,dx]
  have bigdiv : b ∣ ∑ k, N y x k * d k := by rw [← D.2,dy]; exact dvd_mul_right _ _
  have atx := dvd_component _ x bigdiv (by
    intro k hk
    by_cases he : k = e
    · simp [he,mixedunit]
    · rcases dims k he with dk | dk
      · simp [unshared k hk dk]
      · rw [dk]; exact dvd_mul_left _ _)
  rw [dx] at atx
  have rev := (F.reciprocity y x x).2
  have div : b ∣ N x (dual x) y := rev ▸ cop.symm.dvd_of_dvd_mul_right atx
  have lower := Nat.mul_le_mul_right b (Nat.le_of_dvd (Nat.pos_of_ne_zero hit) div)
  have upper := single_le_sum (f := fun k => N x (dual x) k * d k) (fun _ _ => Nat.zero_le _) (mem_univ y)
  rw [xx,dy] at upper
  nlinarith only [lower,upper,Nat.mul_self_lt_mul_self hab]

/-- A nonpointed simple integral based ring has at least three distinct
dimensions strictly larger than one. No categorification or Frobenius-type
divisibility assumption is used. -/
theorem three_dimensions (F : IsFusionRing N e dual) (D : IsIntegralFPDim N d)
    (S : IsSimpleFusionRing N e dual) (hp : ¬ ∀ i, d i = 1) :
    (∀ i, i ≠ e → 1 < d i) ∧
      ∃ x y z, x ≠ e ∧ y ≠ e ∧ z ≠ e ∧ d x ≠ d y ∧ d x ≠ d z ∧ d y ≠ d z := by
  have large (i : Fin r) (hi : i ≠ e) : 1 < d i :=
    lt_of_le_of_ne (D.1 i) (fun h => hp (all_one_of_invertible F D S hi h.symm))
  refine ⟨large,?_⟩
  have : Nontrivial (Fin r) := Fintype.one_lt_card_iff_nontrivial.mp (by simpa using S.1)
  obtain ⟨x,hx⟩ := exists_ne e
  have different : ∃ y, y ≠ e ∧ d y ≠ d x := by
    by_contra! same
    have h := common_dvd_is_one F D x (d x) dvd_rfl (fun j hj => by rw [same j hj])
    exact (Nat.ne_of_gt (large x hx)) h
  obtain ⟨y,hy,dyx⟩ := different
  have third : ∃ z, z ≠ e ∧ d x ≠ d z ∧ d y ≠ d z := by
    by_contra none
    have dims (j : Fin r) (hj : j ≠ e) : d j = d x ∨ d j = d y := by
      by_cases h : d j = d x
      · exact Or.inl h
      · exact Or.inr (Classical.byContradiction fun h' => none ⟨j,hj,Ne.symm h,Ne.symm h'⟩)
    have cop : (d x).Coprime (d y) :=
      common_dvd_is_one F D x _ (Nat.gcd_dvd_left _ _) (fun j hj => by
        rcases dims j hj with h | h
        · rw [h]; exact Nat.gcd_dvd_left _ _
        · rw [h]; exact Nat.gcd_dvd_right _ _)
    rcases lt_or_gt_of_ne dyx.symm with h | h
    · exact two_values_impossible F D _ _ x rfl (large x hx) h cop dims
    · exact two_values_impossible F D _ _ y rfl (large y hy) h cop.symm (fun j hj => (dims j hj).symm)
  obtain ⟨z,hz,hxz,hyz⟩ := third
  exact ⟨x,y,z,hx,hy,hz,dyx.symm,hxz,hyz⟩

theorem four_le_of_dimensions {e x y z : Fin r} {d : Fin r → ℕ}
    (hx : x ≠ e) (hy : y ≠ e) (hz : z ≠ e) (hxy : d x ≠ d y) (hxz : d x ≠ d z)
    (hyz : d y ≠ d z) : 4 ≤ r := by
  have hyx' : y ≠ x := fun h => hxy (congrArg d h.symm)
  have hzx' : z ≠ x := fun h => hxz (congrArg d h.symm)
  have hzy' : z ≠ y := fun h => hyz (congrArg d h.symm)
  have card4 : ({z,y,x,e} : Finset (Fin r)).card = 4 := by simp [hz,hzy',hzx',hy,hyx',hx]
  simpa [card4] using Finset.card_le_univ ({z,y,x,e} : Finset (Fin r))

/-- When the three nonunit dimensions are distinct and pairwise coprime,
the largest is too large to be produced by multiplying the other two.
The following bound expresses the converse constraint from simplicity. -/
theorem no_dimension_gap (F : IsFusionRing N e dual) (D : IsIntegralFPDim N d)
    (S : IsSimpleFusionRing N e dual) {x y z : Fin r} (hx : x ≠ e) (hy : y ≠ e)
    (hxy : d x ≠ d y) (cop : (d x).Coprime (d y))
    (comm : ∀ i j k, N i j k = N j i k)
    (cover : ∀ i, i = e ∨ i = x ∨ i = y ∨ i = z) : d z ≤ d x * d y := by
  by_contra! gap
  have hz : N x y z = 0 := by
    by_contra nz
    have one : 1 * d z ≤ N x y z * d z := Nat.mul_le_mul_right (d z) (show 1 ≤ N x y z by omega)
    have upper := single_le_sum (f := fun k => N x y k * d k) (fun _ _ => Nat.zero_le _) (mem_univ z)
    rw [← D.2] at upper
    simp only [one_mul] at one
    omega
  have hdu : dual x ≠ y := fun h => hxy ((dual_dim F D x).symm.trans (congrArg d h))
  have he : N x y e = 0 := by simpa [F.dual_dual,hdu] using F.dual_unit (dual x) y
  have term (p q : Fin r) (hp : p ≠ e) (hq : q ≠ e) (hc : (d p).Coprime (d q))
      (hu : N p q e = 0) (zero : N p q z = 0) (cases : ∀ i, i = e ∨ i = p ∨ i = q ∨ i = z) :
      N p q q = 0 := by
    have total : d p ∣ ∑ k, N p q k * d k := by rw [← D.2]; exact dvd_mul_right _ _
    have dq := dvd_component _ q total (by
      intro k h
      rcases cases k with h' | h' | h' | h'
      · simp [h',hu]
      · rw [h']; exact dvd_mul_left _ _
      · exact (h h').elim
      · simp [h',zero])
    exact Nat.eq_zero_of_dvd_of_lt (hc.dvd_of_dvd_mul_right dq) (fixed_lt F D S hp hq)
  have fy := term x y hx hy cop he hz cover
  have fx : N x y x = 0 := by
    rw [comm x y x]
    exact term y x hy hx cop.symm ((comm y x e).trans he) ((comm y x z).trans hz) (by
      intro k; have q := cover k; tauto)
  have allzero : ∑ k, N x y k * d k = 0 := sum_eq_zero (fun k _ => by
    rcases cover k with h | h | h | h <;> simp [h,he,fx,fy,hz])
  rw [← D.2] at allzero
  exact (Nat.mul_pos (D.1 x) (D.1 y)).ne' allzero

/-- Every integral multiplier in 1+a²+b²+c²=kabc is divisible by four. -/
theorem multiplier_mod_four {a b c k : ℕ} (eq : 1 + a^2 + b^2 + c^2 = k*a*b*c) : 4 ∣ k := by
  have finite : ∀ (a b c k : ZMod 4), 1 + a^2 + b^2 + c^2 = k*a*b*c → k = 0 := by decide
  apply (ZMod.natCast_eq_zero_iff k 4).mp
  apply finite (a : ZMod 4) (b : ZMod 4) (c : ZMod 4)
  simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_mul] using congrArg (fun v : ℕ => (v : ZMod 4)) eq

theorem rank_four_shares_prime {N : Fin 4 → Fin 4 → Fin 4 → ℕ} {e : Fin 4}
    {dual : Fin 4 → Fin 4} {d : Fin 4 → ℕ}
    (F : IsFusionRing N e dual) (D : IsIntegralFPDim N d) (S : IsSimpleFusionRing N e dual)
    (T : IsFrobeniusType d) {x y z : Fin 4} (hx : x ≠ e) (hy : y ≠ e) (hz : z ≠ e)
    (ax : 1 < d x) (ay : 1 < d y) (az : 1 < d z) (hxy : d x ≠ d y) (hxz : d x ≠ d z) (hyz : d y ≠ d z) :
    ¬ ((d x).Coprime (d y) ∧ (d x).Coprime (d z) ∧ (d y).Coprime (d z)) := by
  intro ⟨xy,xz,yz⟩
  have hyx' : y ≠ x := fun h => hxy (congrArg d h.symm)
  have hzx' : z ≠ x := fun h => hxz (congrArg d h.symm)
  have hzy' : z ≠ y := fun h => hyz (congrArg d h.symm)
  have u : ({z,y,x,e} : Finset (Fin 4)) = univ := eq_univ_of_card _ (by simp [hz,hzy',hzx',hy,hyx',hx])
  have cover (i : Fin 4) : i = e ∨ i = x ∨ i = y ∨ i = z := by
    have hi := mem_univ i
    rw [← u] at hi
    simp only [mem_insert, mem_singleton] at hi
    tauto
  have inject : Function.Injective d := by
    intro i j eq
    rcases cover i with h | h | h | h <;> rcases cover j with t | t | t | t <;>
      subst_vars <;> simp_all [unit_dim F D]
  have star_id (i : Fin 4) : dual i = i := inject (dual_dim F D i)
  have comm (i j k : Fin 4) : N i j k = N j i k := by
    calc
      N i j k = N k j i := by simpa [star_id] using (F.reciprocity i j k).2
      _ = N k i j := by simpa [star_id] using (F.reciprocity k j i).1
      _ = N j i k := by simpa [star_id] using (F.reciprocity k i j).2
  have cz := no_dimension_gap F D S hx hy hxy xy comm cover
  have cy : d y ≤ d x * d z := no_dimension_gap F D S hx hz hxz xz comm (fun i => by
    have h := cover i; tauto)
  have cx : d x ≤ d y * d z := no_dimension_gap F D S hy hz hyz yz comm (fun i => by
    have h := cover i; tauto)
  have value : FPdim d = 1 + d x ^ 2 + d y ^ 2 + d z ^ 2 := by
    unfold FPdim
    rw [← u]
    simp [hz,hzy',hzx',hy,hyx',hx,unit_dim F D]
    omega
  have div := (xz.mul_left yz).mul_dvd_of_dvd_of_dvd (xy.mul_dvd_of_dvd_of_dvd (T x) (T y)) (T z)
  obtain ⟨k,hk⟩ := div
  have eq : 1 + d x ^ 2 + d y ^ 2 + d z ^ 2 = k * d x * d y * d z := by rw [← value,hk]; ring
  have nonzero : k ≠ 0 := by intro h; simp [h] at eq
  have lk := Nat.le_of_dvd (Nat.pos_of_ne_zero nonzero) (multiplier_mod_four eq)
  have lx := Nat.mul_le_mul_left (d x) cx
  have ly := Nat.mul_le_mul_left (d y) cy
  have lz := Nat.mul_le_mul_left (d z) cz
  have product : 1 < d x * d y * d z := by
    have := Nat.mul_le_mul (Nat.mul_le_mul ax ay) az
    nlinarith
  have kl := Nat.mul_le_mul_right (d x * d y * d z) lk
  nlinarith only [eq, lx, ly, lz, product, kl]

def H1 : Prop := ∀ (N : Fin 4 → Fin 4 → Fin 4 → ℕ) (e : Fin 4) (dual : Fin 4 → Fin 4) (d : Fin 4 → ℕ),
  IsFusionRing N e dual → IsIntegralFPDim N d → IsSimpleFusionRing N e dual → IsFrobeniusType d →
  (∀ i, i ≠ e → 1 < d i) →
  (∃ x y z, x ≠ e ∧ y ≠ e ∧ z ≠ e ∧ d x ≠ d y ∧ d x ≠ d z ∧ d y ≠ d z ∧
      ¬ ((d x).Coprime (d y) ∧ (d x).Coprime (d z) ∧ (d y).Coprime (d z))) →
  FPdim d ≤ 60

def H2 : Prop := ∀ (N : Fin 5 → Fin 5 → Fin 5 → ℕ) (e : Fin 5) (dual : Fin 5 → Fin 5) (d : Fin 5 → ℕ),
  IsFusionRing N e dual → IsIntegralFPDim N d → IsSimpleFusionRing N e dual → IsFrobeniusType d →
  (∀ i, i ≠ e → 1 < d i) →
  (∃ x y z, x ≠ e ∧ y ≠ e ∧ z ≠ e ∧ d x ≠ d y ∧ d x ≠ d z ∧ d y ≠ d z) →
  FPdim d ≤ 60

theorem main : H1 → H2 → type_of% @OMA.S_mo_243741.main := by
  intro rank4 rank5 r N e dual d upper F D S T
  by_cases pointed : ∀ i, d i = 1
  · simpa [FPdim,pointed] using (show r ≤ 60 by omega)
  obtain ⟨large,triple⟩ := three_dimensions F D S pointed
  obtain ⟨x,y,z,hx,hy,hz,hxy,hxz,hyz⟩ := triple
  have lower := four_le_of_dimensions hx hy hz hxy hxz hyz
  have cases : r = 4 ∨ r = 5 := by omega
  rcases cases with h | h <;> subst r
  · have shared := rank_four_shares_prime F D S T hx hy hz (large x hx) (large y hy) (large z hz) hxy hxz hyz
    exact rank4 N e dual d F D S T large ⟨x,y,z,hx,hy,hz,hxy,hxz,hyz,shared⟩
  · exact rank5 N e dual d F D S T large ⟨x,y,z,hx,hy,hz,hxy,hxz,hyz⟩

end OMA.R_mo_243741_R1
