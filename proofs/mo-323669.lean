import OMAStatements.S_mo_323669
import Mathlib.RingTheory.ZMod
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Fin.VecNotation

-- Credit: @pankajarm

open OMA.S_mo_323669

namespace OMA.P_mo_323669

theorem invariant (n p m M : ℕ) (hm : 1 ≤ m)
    (W : Submodule (ZMod (p ^ M)) (Fin n → ZMod (p ^ M)))
    (hW : IsPrimitiveSubmodule W) :
    (∀ g, InCongruenceSubgroup n p m M g → ∀ v ∈ W, g.mulVec v ∈ W) ↔
      ∀ v : Fin n → ZMod (p ^ M), (p ^ m : ZMod (p ^ M)) • v ∈ W := by
  let q : ZMod (p ^ M) := p ^ m
  constructor
  · intro h w
    obtain ⟨v, hv, i, hi⟩ := hW
    let A : Matrix (Fin n) (Fin n) (ZMod (p ^ M)) :=
      fun j k => if k = i then w j * (v i)⁻¹ else 0
    have ha : A.mulVec v = w := by
      funext j
      simp [Matrix.mulVec, dotProduct, A, ← mul_assoc, mul_assoc, ZMod.inv_mul_of_unit _ hi]
    have hq : q ^ M = 0 := by
      have e : (p : ZMod (p ^ M)) ^ M = 0 := by
        rw [← Nat.cast_pow, ZMod.natCast_self]
      rw [show q = (p : ZMod (p ^ M)) ^ m from rfl, pow_right_comm, e,
        zero_pow (by omega : m ≠ 0)]
    have hn : IsNilpotent (q • A) := by
      refine ⟨M, ?_⟩
      rw [Algebra.smul_def, (Algebra.commute_algebraMap_left q A).mul_pow, ← map_pow,
        hq, map_zero, zero_mul]
    have hg := h (1 + q • A) ⟨(Matrix.isUnit_iff_isUnit_det _).mp hn.isUnit_one_add, ⟨A, rfl⟩⟩ v hv
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, ha] at hg
    simpa using W.sub_mem hg hv
  · rintro h g ⟨_, A, rfl⟩ v hv
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    exact W.add_mem hv (h _)

abbrev R (p m : ℕ) := ZMod (p ^ m)

def red {p m k : ℕ} (hk : k ≤ m) : R p m →+* R p k :=
  ZMod.castHom (pow_dvd_pow p hk) _

theorem ideal_level {p m : ℕ} (hp : p.Prime) (I : Ideal (R p m)) :
    ∃ k, ∃ hk : k ≤ m, I = RingHom.ker (red hk) := by
  let f := Int.castRingHom (R p m)
  let J := I.comap f
  let d := Submodule.IsPrincipal.generator J
  have hJ : Ideal.span {d} = J := Ideal.span_singleton_generator J
  have hd : d.natAbs ∣ p ^ m := by
    rw [← Int.dvd_natCast, ← Ideal.mem_span_singleton, hJ]
    change f (↑(p ^ m)) ∈ I
    rw [map_natCast, ZMod.natCast_self (p ^ m)]
    exact I.zero_mem
  obtain ⟨k, hk, he⟩ := (Nat.dvd_prime_pow hp).mp hd
  refine ⟨k, hk, ?_⟩
  ext x
  obtain ⟨a, rfl⟩ := ZMod.ringHom_surjective f x
  change a ∈ J ↔ red hk (f a) = 0
  rw [← hJ, Ideal.mem_span_singleton, Int.dvd_natAbs.symm, Int.dvd_natCast, he, ← Int.natCast_dvd,
    show red hk (f a) = (a : R p k) by simp [f], ZMod.intCast_zmod_eq_zero_iff_dvd]

def other (i : Fin 2) : Fin 2 := if i = 0 then 1 else 0

def pair {A : Type*} (i : Fin 2) (a b : A) : Fin 2 → A :=
  fun j => if j = i then a else b

@[simp] theorem pair_left {A : Type*} (i : Fin 2) (a b : A) : pair i a b i = a := by
  simp [pair]

@[simp] theorem pair_right {A : Type*} (i : Fin 2) (a b : A) : pair i a b (other i) = b := by
  fin_cases i <;> simp [pair, other]

theorem coord_ext {A : Type*} {i : Fin 2} {v w : Fin 2 → A}
    (h : v i = w i) (h' : v (other i) = w (other i)) : v = w := by
  funext j
  fin_cases i <;> fin_cases j <;> first | exact h | exact h'

def chart {p m k : ℕ} (i : Fin 2) (hk : k ≤ m) (a : R p k) :
    Submodule (R p m) (Fin 2 → R p m) where
  carrier := {v | red hk (v (other i)) = a * red hk (v i)}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change red hk (x (other i)) = _ at hx
    change red hk (y (other i)) = _ at hy
    change red hk (x (other i) + y (other i)) = _
    simp [hx, hy, mul_add]
  smul_mem' := by
    intro c x hx
    change red hk (x (other i)) = _ at hx
    change red hk (c * x (other i)) = a * red hk (c * x i)
    simp [hx, mul_left_comm]

theorem mem_chart {p m k : ℕ} {i : Fin 2} {hk : k ≤ m} {a : R p k} {v} :
    v ∈ chart i hk a ↔ red hk (v (other i)) = a * red hk (v i) := Iff.rfl

theorem chart_lift {p m k : ℕ} {i : Fin 2} (hk : k ≤ m) (b : R p m) :
    pair i 1 b ∈ chart i hk (red hk b) := by simp [mem_chart]

theorem chart_rep {p m : ℕ} (hp : p.Prime) {i : Fin 2}
    (W : Submodule (R p m) (Fin 2 → R p m)) {v} (hv : v ∈ W) (hu : IsUnit (v i)) :
    ∃ k, ∃ hk : k ≤ m, ∃ b : R p m, pair i 1 b ∈ W ∧ W = chart i hk (red hk b) := by
  let b := (v i)⁻¹ * v (other i)
  have hb : pair i 1 b ∈ W := by
    convert W.smul_mem (v i)⁻¹ hv using 1
    exact coord_ext (i := i) (by simp [ZMod.inv_mul_of_unit _ hu]) (by simp [b])
  let I : Ideal (R p m) :=
    { carrier := {x | pair i 0 x ∈ W}
      zero_mem' := by
        change pair i 0 0 ∈ W
        rw [show pair i (0 : R p m) 0 = 0 from coord_ext (i := i) (by simp) (by simp)]
        exact W.zero_mem
      add_mem' := by
        intro x y hx hy
        change pair i 0 (x + y) ∈ W
        rw [show pair i 0 (x + y) = pair i 0 x + pair i 0 y from coord_ext (i := i) (by simp) (by simp)]
        exact W.add_mem hx hy
      smul_mem' := by
        intro c x hx
        change pair i 0 (c • x) ∈ W
        rw [show pair i 0 (c • x) = c • pair i 0 x from coord_ext (i := i) (by simp) (by simp)]
        exact W.smul_mem c hx }
  obtain ⟨k, hk, hI⟩ := ideal_level hp I
  refine ⟨k, hk, b, hb, ?_⟩
  ext w
  have hv' : pair i 0 (w (other i) - w i * b) = w - w i • pair i 1 b :=
    coord_ext (i := i) (by simp) (by simp)
  have hmem : w ∈ W ↔ w - w i • pair i 1 b ∈ W := by
    rw [W.sub_mem_iff_left (W.smul_mem _ hb)]
  rw [hmem, ← hv']
  change (w (other i) - w i * b) ∈ I ↔ _
  rw [hI, RingHom.mem_ker, map_sub, map_mul, sub_eq_zero, mul_comm, mem_chart]

theorem chart_inj {p m k l : ℕ} (hp : p.Prime) {i : Fin 2} {hk : k ≤ m} {hl : l ≤ m}
    {a : R p k} {b : R p l} (h : chart i hk a = chart i hl b) :
    k = l := by
  have test {s t : ℕ} {hs : s ≤ m} {ht : t ≤ m} {c : R p s} {d : R p t}
      (e : chart i hs c = chart i ht d) : t ≤ s := by
    have hmem : pair i 0 (↑(p ^ s)) ∈ chart i hs c := by
      simp only [mem_chart, pair_left, pair_right, map_zero, mul_zero, map_natCast, R, ZMod.natCast_self]
    rw [e] at hmem
    have hz : (↑(p ^ s) : R p t) = 0 := by simpa [mem_chart] using hmem
    exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp ((ZMod.natCast_eq_zero_iff _ _).mp hz)
  exact le_antisymm (test h.symm) (test h)

theorem chart_slope {p m k : ℕ} {i : Fin 2} {hk : k ≤ m} {a b : R p k}
    (h : chart i hk a = chart i hk b) : a = b := by
  obtain ⟨c, rfl⟩ := ZMod.castHom_surjective (pow_dvd_pow p hk) a
  change chart i hk (red hk c) = chart i hk b at h
  have hc := chart_lift (i := i) hk c
  rw [h] at hc
  change red hk c = b
  simpa [mem_chart] using hc

theorem count {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m) :
    fixedPointCount p m = 1 + ∑ k ∈ Finset.range m, (p + 1) * p ^ k := by
  classical
  letI (k : ℕ) : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let A := Σ k : Fin (m + 1), Fin (p ^ (k : ℕ))
  let B := Σ k : Fin m, Fin (p ^ (k : ℕ))
  let f : A ⊕ B → Submodule (R p m) (Fin 2 → R p m) := fun s =>
    match s with
    | .inl ⟨k, a⟩ => chart 0 (Nat.le_of_lt_succ k.isLt) (↑a.val)
    | .inr ⟨k, a⟩ => chart 1 k.isLt (↑(p * a.val))
  have incl {k : ℕ} {hk : k ≤ m} {i : Fin 2} (a : R p k) :
      ∃ v ∈ chart i hk a, v i = 1 := by
    refine ⟨pair i 1 (↑a.val), ?_, by simp⟩
    simp [mem_chart, ZMod.natCast_zmod_val]
  have excl {k : ℕ} (hk : k + 1 ≤ m) (a : ℕ) {v} (hv : v ∈ chart (p := p) 1 hk (↑(p * a))) :
      ¬ IsUnit (v 0) := by
    let r : R p (k + 1) →+* ZMod p := ZMod.castHom (by simpa using pow_dvd_pow p (show 1 ≤ k + 1 by omega)) _
    have e := congrArg r (mem_chart.mp hv)
    have hc : r.comp (red hk) = ZMod.castHom (by simpa using pow_dvd_pow p hm) (ZMod p) := by
      apply RingHom.ext_zmod
    have hz : ZMod.castHom (by simpa using pow_dvd_pow p hm) (ZMod p) (v 0) = 0 := by
      change r (red hk (v 0)) = _ at e
      rw [← hc]
      simpa [r, Nat.cast_mul, ZMod.natCast_self] using e
    letI : Fact (1 < p) := ⟨hp.one_lt⟩
    exact fun h => (h.map (ZMod.castHom (by simpa using pow_dvd_pow p hm) (ZMod p))).ne_zero hz
  have prim (s : A ⊕ B) : IsPrimitiveSubmodule (f s) := by
    rcases s with ⟨k, a⟩ | ⟨k, a⟩
    · obtain ⟨v, hv, e⟩ := incl (hk := Nat.le_of_lt_succ k.isLt) (i := 0) (↑a.val)
      exact ⟨v, hv, 0, e.symm ▸ isUnit_one⟩
    · obtain ⟨v, hv, e⟩ := incl (hk := k.isLt) (i := 1) (↑(p * a.val))
      exact ⟨v, hv, 1, e.symm ▸ isUnit_one⟩
  let g : A ⊕ B → {W : Submodule (R p m) (Fin 2 → R p m) // IsPrimitiveSubmodule W} :=
    fun s => ⟨f s, prim s⟩
  have inj : Function.Injective g := by
    intro s t h
    have e : f s = f t := congrArg Subtype.val h
    rcases s with ⟨k, a⟩ | ⟨k, a⟩ <;> rcases t with ⟨l, b⟩ | ⟨l, b⟩ <;> dsimp [f] at e
    · have he : k = l := Fin.ext (chart_inj hp e)
      subst l
      have hs := congrArg ZMod.val (chart_slope e)
      rw [ZMod.val_natCast_of_lt a.isLt, ZMod.val_natCast_of_lt b.isLt] at hs
      have hab : a = b := Fin.ext hs
      subst b
      rfl
    · obtain ⟨v, hv, ev⟩ := incl (hk := Nat.le_of_lt_succ k.isLt) (i := 0) (↑a.val)
      exact (excl l.isLt _ (e ▸ hv) (ev.symm ▸ isUnit_one)).elim
    · obtain ⟨v, hv, ev⟩ := incl (hk := Nat.le_of_lt_succ l.isLt) (i := 0) (↑b.val)
      exact (excl k.isLt _ (e.symm ▸ hv) (ev.symm ▸ isUnit_one)).elim
    · have he : k = l := Fin.ext (Nat.succ.inj (chart_inj hp e))
      subst l
      have hs := congrArg ZMod.val (chart_slope e)
      rw [ZMod.val_natCast_of_lt (by rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_left a.isLt hp.pos),
        ZMod.val_natCast_of_lt (by rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_left b.isLt hp.pos)] at hs
      have hab : a = b := Fin.ext (Nat.eq_of_mul_eq_mul_left hp.pos hs)
      subst b
      rfl
  have surj : Function.Surjective g := by
    rintro ⟨W, hW⟩
    by_cases H : ∃ v ∈ W, IsUnit (v 0)
    · obtain ⟨v, hv, hu⟩ := H
      obtain ⟨k, hk, b, _, e⟩ := chart_rep hp W hv hu
      let a := red hk b
      refine ⟨.inl ⟨⟨k, by omega⟩, ⟨a.val, a.val_lt⟩⟩, Subtype.ext ?_⟩
      simpa [g, f, ZMod.natCast_zmod_val, a] using e.symm
    · obtain ⟨v, hv, i, hu⟩ := hW
      have hi : i = 1 := by
        fin_cases i
        · exact (H ⟨v, hv, hu⟩).elim
        · rfl
      subst i
      obtain ⟨k, hk, b, hb, e⟩ := chart_rep hp W hv hu
      cases k with
      | zero =>
        have htop : W = ⊤ := by
          rw [e]
          ext x
          simp only [Submodule.mem_top, iff_true, mem_chart]
          exact @Subsingleton.elim (ZMod 1) _ _ _
        exact (H ⟨pair 0 1 0, by simp [htop], by simp⟩).elim
      | succ k =>
        have hnon : ¬ IsUnit b := fun u => H ⟨pair 1 1 b, hb, by simpa [pair] using u⟩
        have hd : p ∣ b.val := by
          by_contra hn
          exact hnon (by simpa [ZMod.natCast_zmod_val] using
            (ZMod.isUnit_natCast_iff_not_dvd_pow (a := b.val) hp hm).mpr hn)
        let a := red hk b
        have ha : a = (↑b.val : R p (k + 1)) := by
          rw [← map_natCast (red hk), ZMod.natCast_zmod_val]
        obtain ⟨t, ht⟩ := hd
        have hval : a.val < p ^ (k + 1) := a.val_lt
        have hd' : p ∣ a.val := by
          rw [ha, ZMod.val_natCast, Nat.dvd_mod_iff (by simpa using pow_dvd_pow p (show 1 ≤ k + 1 by omega))]
          exact ⟨t, ht⟩
        obtain ⟨u, hu⟩ := hd'
        have hul : u < p ^ k := by
          rw [hu, pow_succ'] at hval
          exact Nat.lt_of_mul_lt_mul_left hval
        refine ⟨.inr ⟨⟨k, hk⟩, ⟨u, hul⟩⟩, Subtype.ext ?_⟩
        change chart 1 hk (↑(p * u)) = W
        rw [← hu, ZMod.natCast_zmod_val, e]
  rw [fixedPointCount, ← Nat.card_congr (Equiv.ofBijective g ⟨inj, surj⟩), Nat.card_sum]
  simp only [A, B, Nat.card_sigma, Nat.card_fin, Fin.sum_univ_eq_sum_range]
  rw [Finset.sum_range_succ']
  simp only [pow_succ', pow_zero, add_mul, one_mul, Finset.sum_add_distrib]
  omega

theorem bounds (p m : ℕ) (hp : p.Prime) (hm : 1 ≤ m) :
    (p - 1) * fixedPointCount p m = p ^ (m + 1) + p ^ m - 2 ∧
    p ^ m < fixedPointCount p m ∧ fixedPointCount p m ≤ 3 * p ^ m := by
  have hc := count hp hm
  rw [← Finset.mul_sum] at hc
  have hp' : p - 1 + 1 = p := by have := hp.two_le; omega
  have hs := geom_sum_mul_add (p - 1) m
  rw [hp'] at hs
  have hs' : (p - 1) * (∑ k ∈ Finset.range m, p ^ k) + 1 = p ^ m := by
    rwa [mul_comm]
  have hsum : 0 < ∑ k ∈ Finset.range m, p ^ k :=
    Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨0, Finset.mem_range.mpr hm, by simp⟩
  have he : (p - 1) * fixedPointCount p m + 2 = p ^ (m + 1) + p ^ m := by
    rw [hc, pow_succ]
    nlinarith
  refine ⟨by omega, by nlinarith, ?_⟩
  apply Nat.le_of_mul_le_mul_left (c := p - 1) _ (by have := hp.two_le; omega)
  rw [pow_succ] at he
  have hpc : p + 1 ≤ 3 * (p - 1) := by have := hp.two_le; omega
  have hmul := Nat.mul_le_mul_right (p ^ m) hpc
  nlinarith

end OMA.P_mo_323669

theorem OMA.solution : type_of% @OMA.S_mo_323669.main := by
  open OMA.P_mo_323669 in
  refine ⟨fun n p m M _ _ hm _ W hW => invariant n p m M hm W hW,
    fun p m hp hm => ⟨count hp hm, bounds p m hp hm⟩, ?_⟩
  intro m hm
  have h := (bounds 2 m Nat.prime_two hm).1
  simpa [pow_succ, show (2 : ℕ) - 1 = 1 by decide] using (show fixedPointCount 2 m = 3 * 2 ^ m - 2 by
    rw [pow_succ] at h
    omega)
