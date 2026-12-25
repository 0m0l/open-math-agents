import OMAStatements.S_mo_301959
import Mathlib

-- Problem: mo-301959
-- Upstream: https://mathoverflow.net/questions/301959
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_301959
open OMA.S_mo_301959 Finset

lemma filt (b : ℕ → Bool) (m : ℕ) :
    ((List.range m).filter b).length = ∑ i ∈ range m, if b i then 1 else 0 := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.range_succ, List.filter_append, List.length_append, ih, sum_range_succ]
                 cases h : b m <;> simp [h]

lemma flat (b : ℕ → List ℕ) (m : ℕ) :
    ((List.range m).flatMap b).length = ∑ i ∈ range m, (b i).length := by
  induction m with
  | zero => simp
  | succ m ih => simp [List.range_succ, sum_range_succ, ih]

lemma digits (a b : ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ range (a*b), f i = ∑ i ∈ range a, ∑ j ∈ range b, f (i+a*j) := by
  rw [sum_comm]
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]
    simp [add_comm]

lemma du (f : UniPoly) (x : ℤ) (k : ℕ) :
    evalUni (derivUniAux k f) x = k * evalUni f x + x * evalUni (derivUni f) x := by
  induction f generalizing k with
  | nil => simp [evalUni, derivUniAux, derivUni]
  | cons c f ih =>
    simp only [derivUniAux, evalUni, derivUni, ih, Int.ofNat_eq_natCast, Nat.cast_add, Nat.cast_one]
    ring

lemma tu (f : UniPoly) (x p a : ℤ) :
    ∃ r : ℤ, evalUni f (x+p*a) = evalUni f x + p*(evalUni (derivUni f) x*a) + p*p*r := by
  induction f with
  | nil => exact ⟨0, by simp [evalUni, derivUni]⟩
  | cons c f ih =>
    obtain ⟨r,h⟩ := ih
    refine ⟨x*r+a*a*evalUni (derivUni f) x+p*a*r, ?_⟩
    simp only [evalUni, derivUni, du, h, Nat.cast_one]
    ring

lemma scale (f : UniPoly) (x c : ℤ) :
    evalUni (f.map (fun d => c*d)) x = c * evalUni f x := by
  induction f with
  | nil => simp [evalUni]
  | cons d f ih => simp only [List.map_cons, evalUni, ih]; ring

lemma db (f : BiPoly) (x y : ℤ) (k : ℕ) :
    evalBi (derivBiYAux k f) x y = k * evalBi f x y + y * evalBi (derivBiY f) x y := by
  induction f generalizing k with
  | nil => simp [evalBi, derivBiYAux, derivBiY]
  | cons c f ih =>
    simp only [derivBiYAux, evalBi, derivBiY, scale, ih, Int.ofNat_eq_natCast, Nat.cast_add, Nat.cast_one]
    ring

def grad (f : BiPoly) (x y a b : ℤ) :=
  evalBi (derivBiX f) x y*a + evalBi (derivBiY f) x y*b

lemma tb (f : BiPoly) (x y p a b : ℤ) :
    ∃ r : ℤ, evalBi f (x+p*a) (y+p*b) = evalBi f x y + p*grad f x y a b + p*p*r := by
  induction f with
  | nil => exact ⟨0, by simp [grad, evalBi, derivBiX, derivBiY]⟩
  | cons c f ih =>
    obtain ⟨r,h⟩ := ih
    obtain ⟨s,t⟩ := tu c x p a
    refine ⟨s+y*r+b*grad f x y a b+p*b*r, ?_⟩
    simp only [evalBi, h, t, grad, derivBiX, List.map_cons, derivBiY, db, Nat.cast_one]
    ring

lemma liftEq (v d p r : ℤ) (hp : 0 < p) :
    (v+p*d+p*p*r) % (p*p) = 0 ↔ v % p = 0 ∧ (v/p+d) % p = 0 := by
  rw [Int.add_mul_emod_self_left, Int.dvd_iff_emod_eq_zero.symm, Int.dvd_iff_emod_eq_zero.symm,
    Int.dvd_iff_emod_eq_zero.symm]
  by_cases hv : p ∣ v
  · have e : v+p*d = p*(v/p+d) := by rw [mul_add, Int.mul_ediv_cancel' hv]
    rw [e, mul_dvd_mul_iff_left hp.ne', and_iff_right hv]
  · simp only [hv, false_and, iff_false]
    intro h
    exact hv ((dvd_add_left (dvd_mul_right p d)).mp (dvd_trans (dvd_mul_right p p) h))

def hit (p : ℕ) (v : ℤ) : ℕ := if v % (p : ℤ) = 0 then 1 else 0

lemma linear {p : ℕ} (hp : Nat.Prime p) (c d : ℤ) (hd : d % (p : ℤ) ≠ 0) :
    ∑ i ∈ range p, hit p (c+d*i) = 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hn : (d : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd, ← Int.dvd_iff_emod_eq_zero.symm]
  let z : ZMod p := - (c : ZMod p) / d
  have key (i : ℕ) (hi : i < p) : (c+d*i) % (p : ℤ) = 0 ↔ i = z.val := by
    rw [Int.dvd_iff_emod_eq_zero.symm, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [add_comm, eq_neg_iff_add_eq_zero.symm, mul_comm, ← eq_div_iff hn]
    change (i : ZMod p) = z ↔ _
    exact ⟨fun h => by rw [← h, ZMod.val_natCast_of_lt hi],
      fun h => by rw [h, ZMod.natCast_zmod_val]⟩
  rw [sum_eq_single_of_mem z.val (mem_range.mpr z.val_lt)]
  · rw [hit, if_pos ((key _ z.val_lt).mpr rfl)]
  · intro i hi h
    rw [hit, if_neg (mt (key i (mem_range.mp hi)).mp h)]

lemma uni (f : UniPoly) (m : ℕ) :
    uniPointCount f m = ∑ i ∈ range m, hit m (evalUni f i) := by
  simp [uniPointCount, filt, hit]

lemma bi (f : BiPoly) (m : ℕ) :
    biPointCount f m = ∑ i ∈ range m, ∑ j ∈ range m, hit m (evalBi f i j) := by
  simp only [biPointCount, flat, filt, hit, decide_eq_true_eq, Int.ofNat_eq_natCast]

lemma green (p : ℕ) (hp : 0 < p) (f : UniPoly) :
    uniPointCount f (p^2) = greenberg2UniCount f p := by
  rw [uni, sq, digits, greenberg2UniCount, flat]
  apply sum_congr rfl
  intro i _
  rw [filt]
  apply sum_congr rfl
  intro j _
  obtain ⟨r,h⟩ := tu f i p j
  simp only [hit, Nat.cast_add, Nat.cast_mul, h, liftEq _ _ _ _ (by exact_mod_cast hp : (0:ℤ) < p),
    Int.ofNat_eq_natCast, decide_eq_true_eq]

lemma smoothU {p : ℕ} (hp : p.Prime) (f : UniPoly) (hf : isSmoothUniModP f p) :
    uniPointCount f (p^2) = uniPointCount f p := by
  rw [green p hp.pos, greenberg2UniCount, flat, uni]
  apply sum_congr rfl
  intro i hi
  rw [filt]
  by_cases h : evalUni f i % (p : ℤ) = 0
  · simp only [Int.ofNat_eq_natCast, h, true_and, decide_eq_true_eq]
    rw [hit, if_pos h]
    exact linear hp _ _ (hf i (mem_range.mp hi) h)
  · simp only [Int.ofNat_eq_natCast, h, false_and, decide_eq_true_eq, hit, if_false, sum_const_zero]

lemma plane {p : ℕ} (hp : p.Prime) (c d e : ℤ)
    (h : d % (p : ℤ) ≠ 0 ∨ e % (p : ℤ) ≠ 0) :
    ∑ a ∈ range p, ∑ b ∈ range p, hit p (c+(d*a+e*b)) = p := by
  rcases h with hd | he
  · rw [sum_comm]
    simp_rw [show ∀ a b : ℕ, c+(d*a+e*b) = c+e*b+d*a from fun a b => by ring,
      linear hp _ d hd]
    simp
  · simp_rw [← add_assoc, linear hp _ e he]
    simp

lemma smoothB {p : ℕ} (hp : p.Prime) (f : BiPoly) (hf : isSmoothBiModP f p) :
    biPointCount f (p^2) = p * biPointCount f p := by
  rw [bi, bi, sq, digits, mul_sum]
  apply sum_congr rfl
  intro i hi
  simp_rw [digits p p]
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro j hj
  have step (a b : ℕ) :
      hit (p*p) (evalBi f (i+p*a : ℕ) (j+p*b : ℕ)) =
      if evalBi f i j % (p : ℤ) = 0 then
        hit p (evalBi f i j / p + grad f i j a b) else 0 := by
    obtain ⟨r,h⟩ := tb f i j p a b
    have pos : (0:ℤ) < p := by exact_mod_cast hp.pos
    simp only [hit, Nat.cast_add, Nat.cast_mul, h, liftEq _ _ _ _ pos, ite_and]
  simp_rw [step]
  by_cases h : evalBi f i j % (p : ℤ) = 0
  · simp only [if_pos h]
    rw [hit, if_pos h, mul_one]
    exact plane hp _ _ _ (hf i j (mem_range.mp hi) (mem_range.mp hj) h)
  · simp only [if_neg h, sum_const_zero, hit, mul_zero]

lemma square {p : ℕ} (hp : p.Prime) (n x : ℕ) :
    p^n ∣ x*x ↔ p^(n-n/2) ∣ x := by
  induction n using Nat.twoStepInduction generalizing x with
  | zero => simp
  | one => simp [hp.dvd_mul]
  | more n ih _ =>
    rw [show n+2-(n+2)/2 = n-n/2+1 by omega, pow_succ p (n-n/2), mul_comm _ p]
    by_cases h : p ∣ x
    · obtain ⟨y,rfl⟩ := h
      rw [pow_add, mul_comm (p^n), sq, mul_mul_mul_comm p y p y,
        mul_dvd_mul_iff_left (Nat.mul_pos hp.pos hp.pos).ne',
        mul_dvd_mul_iff_left hp.ne_zero, ih]
    · have h1 : ¬ p^(n+2) ∣ x*x := fun t =>
        h ((hp.dvd_mul.mp (dvd_trans (dvd_pow_self p (by omega : n+2 ≠ 0)) t)).elim id id)
      exact iff_of_false h1 (fun t => h (dvd_trans (dvd_mul_right _ _) t))

lemma countSq {p : ℕ} (hp : p.Prime) (n : ℕ) :
    uniPointCount polyX2 (p^n) = p^(n/2) := by
  rw [uni]
  have step (i : ℕ) : hit (p^n) (evalUni polyX2 i) =
      if p^(n-n/2) ∣ i then 1 else 0 := by
    simp only [hit, polyX2, evalUni, mul_zero, add_zero, mul_one, zero_add,
      ← Int.dvd_iff_emod_eq_zero, ← Nat.cast_mul, Int.natCast_dvd_natCast, square hp]
  simp_rw [step]
  conv_lhs =>
    arg 1
    rw [← Nat.sub_add_cancel (by omega : n/2 ≤ n), pow_add]
  rw [digits, sum_comm]
  have pos := pow_pos hp.pos (n-n/2)
  have inner (j : ℕ) :
      ∑ i ∈ range (p^(n-n/2)), (if p^(n-n/2) ∣ i+p^(n-n/2)*j then 1 else 0 : ℕ) = 1 := by
    rw [sum_eq_single_of_mem 0 (mem_range.mpr pos)]
    · simp
    · intro i hi hn
      rw [if_neg]
      intro h
      exact (Nat.not_le_of_lt (mem_range.mp hi))
        (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) ((Nat.dvd_add_iff_left (dvd_mul_right (p^(n-n/2)) j)).mpr h))
  simp_rw [inner]
  simp

lemma countSub {p : ℕ} (hp : p.Prime) (n : ℕ) (hn : 2 ≤ n) :
    uniPointCount (polyX2SubP p) (p^n) = 0 := by
  rw [uni]
  apply sum_eq_zero
  intro i _
  rw [hit, if_neg]
  simp only [polyX2SubP, evalUni, mul_zero, add_zero, mul_one, zero_add, Int.ofNat_eq_natCast,
    neg_add_eq_sub, ← Int.dvd_iff_emod_eq_zero, Nat.cast_pow]
  intro h
  have t := dvd_trans (pow_dvd_pow (p : ℤ) hn) h
  have u : (p : ℤ) ∣ (i : ℤ)*i :=
    (dvd_sub_left (dvd_refl (p : ℤ))).mp (dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) t)
  have v : p ∣ i*i := by exact_mod_cast u
  have w : (p : ℤ) ∣ i := by exact_mod_cast (hp.dvd_mul.mp v).elim id id
  have z : (p : ℤ)^2 ∣ (p : ℤ) :=
    (dvd_sub_right (by rw [sq]; exact mul_dvd_mul w w : (p : ℤ)^2 ∣ (i : ℤ)*i)).mp t
  have zz : p^2 ∣ p := by exact_mod_cast z
  have := Nat.le_of_dvd hp.pos zz
  nlinarith [hp.two_le]

lemma pair (p n : ℕ) (hp : IsPrimeNat p) (hn : 2 ≤ n) :
    sameSpecialFiber p polyX2 (polyX2SubP p) ∧
    uniPointCount polyX2 (p^n) = p^(n/2) ∧ uniPointCount (polyX2SubP p) (p^n) = 0 := by
  have h := Nat.prime_def.mpr hp
  refine ⟨?_, countSq h n, countSub h n hn⟩
  simp [sameSpecialFiber, polyX2, polyX2SubP, modUniPoly]

end OMA.Aux_mo_301959

open OMA.Aux_mo_301959 OMA.S_mo_301959

theorem OMA.solution : type_of% @OMA.S_mo_301959.main := by
  refine ⟨pair, ?_, ?_, ?_⟩
  · intro p n hp hn L hL h
    obtain ⟨e,a,b⟩ := pair p n hp hn
    have t := hL _ _ e
    rw [h, h, a, b] at t
    exact (pow_pos (Nat.prime_def.mpr hp).pos (n/2)).ne' (Int.ofNat_inj.mp t)
  · intro p f hp
    refine ⟨?_, green p hp f⟩
    intro x a
    obtain ⟨r,h⟩ := tu f x p a
    simp only [Int.ofNat_eq_natCast, Nat.cast_mul, h, Int.add_mul_emod_self_left]
  · intro p hp
    exact ⟨smoothU (Nat.prime_def.mpr hp), smoothB (Nat.prime_def.mpr hp)⟩
