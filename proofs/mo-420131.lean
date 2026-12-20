import OMAStatements.S_mo_420131
import Mathlib

-- Problem: mo-420131
-- Upstream: https://mathoverflow.net/questions/420131
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_420131
namespace OMA.Aux_mo_420131

lemma smooth {K : Type} [Field K] (h2 : (2 : K) ≠ 0) (a x y : K) (ha : a ≠ 0)
    (h : y ^ 2 = x ^ 3 + a * x) :
    3 * x ^ 2 + a ≠ 0 ∨ -(2 * y) ≠ 0 := by
  by_contra! hbad
  have hy : y = 0 := (mul_eq_zero.mp (neg_eq_zero.mp hbad.2)).resolve_left h2
  subst y
  have hz : x * (x ^ 2 + a) = 0 := by linear_combination -h
  rcases mul_eq_zero.mp hz with hx | hx
  · subst x
    exact ha (by simpa using hbad.1)
  · exact mul_ne_zero h2 ha (by linear_combination 3 * hx - hbad.1)

lemma free {K : Type} [Field K] [DecidableEq K] (h2 : (2 : K) ≠ 0)
    (a : EPoint K) : tauP a ≠ a := by
  cases a with
  | infty => simp [tauP]
  | affine x y h =>
    by_cases hx : x = 0
    · simp [tauP, hx]
    simp only [tauP, hx, ↓reduceDIte]
    intro eq
    obtain ⟨he, hy⟩ := EPoint.affine.inj eq
    have hs : x ^ 2 = -1 := by
      linear_combination -x * he - inv_mul_cancel₀ hx
    rw [inv_pow, hs] at hy
    have hy0 : y = 0 := by
      simp only [inv_neg, inv_one, mul_neg, mul_one] at hy
      exact (mul_eq_zero.mp (show 2 * y = 0 by linear_combination -hy)).resolve_left h2
    subst y
    exact mul_ne_zero h2 hx (by linear_combination h + x * hs)

lemma sumEq (n : ℕ) (f : Fin n → ℤ) : finSum n f = ∑ i, f i := by
  induction n with
  | zero => simp [finSum]
  | succ n ih => rw [finSum, ih, Fin.sum_univ_castSucc]; rfl

open scoped Fin.CommRing
lemma adj {n : ℕ} [NeZero n] (i j : Fin n) :
    neronAdj n i j ↔ i + 1 = j ∨ j + 1 = i := by
  have step (a : Fin n) : (a + 1).val = (a.val + 1) % n := by
    rw [← Nat.cast_one (R := Fin n), Fin.val_add, Fin.val_natCast, Nat.add_mod_mod]
  rw [neronAdj, ← step, ← step, Fin.ext_iff, Fin.ext_iff (a := j + 1)]

lemma row (v : ℕ) (hv : 1 ≤ v) (i : Fin v) :
    finSum v (kodairaInter v i) = 0 := by
  by_cases h1 : v = 1
  · subst v; simp [sumEq, kodairaInter]
  by_cases h2 : v = 2
  · subst v; fin_cases i <;> decide
  let : NeZero v := ⟨by omega⟩
  have one : (1 : Fin v) ≠ 0 := by
    rw [← Nat.cast_one (R := Fin v), Ne, Fin.natCast_eq_zero]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have two : (1 : Fin v) + 1 ≠ 0 := by
    rw [← Nat.cast_one (R := Fin v), ← Nat.cast_add, Ne, Fin.natCast_eq_zero]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have form (j : Fin v) : kodairaInter v i j =
      (if i = j then -2 else 0) + (if i + 1 = j then 1 else 0) +
      (if i - 1 = j then 1 else 0) := by
    simp only [kodairaInter, h1, h2, ↓reduceIte, adj, sub_eq_iff_eq_add, eq_comm (a := i) (b := j + 1)]
    by_cases e : i = j
    · subst j; simp [one]
    by_cases p : i + 1 = j
    · subst j
      have ne : i + 1 + 1 ≠ i := by simpa [add_assoc] using two
      simp [e, ne]
    simp [e, p]
  rw [sumEq]
  simp_rw [form]
  simp [Finset.sum_add_distrib]

lemma rotations (m v : ℕ) (hm : 2 ≤ m) (hv : 1 ≤ v) :
    ∃ A : FreeCyclicAction m (Fin (m * v)),
      (∀ k i, (A.act k i).val % v = i.val % v) ∧
      (∀ k i j, neronAdj (m * v) i j → neronAdj (m * v) (A.act k i) (A.act k j)) ∧
      (∀ i j : Fin (m * v), i.val % v = j.val % v → ∃ k < m, j = A.act k i) := by
  let : NeZero (m * v) := ⟨by positivity⟩
  let A : FreeCyclicAction m (Fin (m * v)) := {
    act := fun k i => i + ↑(k * v)
    act_zero := by simp
    act_add := by intros; push_cast; ring
    act_period := by
      intro i
      rw [Fin.natCast_eq_zero.mpr (dvd_refl (m * v)), add_zero]
    act_free := by
      intro k i h
      exact Nat.dvd_of_mul_dvd_mul_right hv (Fin.natCast_eq_zero.mp (add_eq_left.mp h))
  }
  have reduce (i j : Fin (m * v)) :
      (i + j).val % v = (i.val + j.val) % v := by
    rw [Fin.val_add, Nat.mod_mod_of_dvd _ (dvd_mul_left v m)]
  refine ⟨A, ?_, ?_, ?_⟩
  · intro k i
    change (i + (↑(k * v) : Fin (m * v))).val % v = _
    rw [reduce, Fin.val_natCast, Nat.add_mod, Nat.mod_mod_of_dvd _ (dvd_mul_left v m)]
    simp
  · intro k i j h
    rw [adj] at h ⊢
    change i + ↑(k * v) + 1 = j + ↑(k * v) ∨ j + ↑(k * v) + 1 = i + ↑(k * v)
    rcases h with rfl | rfl
    · left; ac_rfl
    · right; ac_rfl
  · intro i j h
    let d := j - i
    have e : i + d = j := by simp [d]
    have hd : v ∣ d.val := by
      apply Nat.dvd_of_mod_eq_zero
      have hh : i.val + d.val ≡ i.val + 0 [MOD v] := by
        unfold Nat.ModEq
        rw [← reduce, e, Nat.add_zero, h]
      exact Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) hh
    obtain ⟨k, hk⟩ := hd
    rw [Nat.mul_comm v k] at hk
    refine ⟨k, lt_of_mul_lt_mul_right (hk ▸ d.isLt : k * v < m * v) (Nat.zero_le v), ?_⟩
    change j = i + ↑(k * v)
    rw [← hk, Fin.cast_val_eq_self, e]

end OMA.Aux_mo_420131
open OMA.Aux_mo_420131

theorem OMA.solution : type_of% @OMA.S_mo_420131.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ _ h2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x y h
      simpa [sub_eq_add_neg] using smooth h2 (-1) x y (by simp) (by simpa [sub_eq_add_neg] using h)
    · exact fun x y => smooth h2 4 x y (by convert mul_ne_zero h2 h2 using 1; ring)
    · rintro ⟨a,t⟩
      have ht := (eOrbSetoid K).iseqv.symm (Or.inr rfl : (eOrbSetoid K).r a (tauP a))
      have e := Or.resolve_left ht (free h2 a)
      simp [involution, ← e, free h2 a]
    · intro t ht
      constructor
      · intro a b h
        have eq : Quotient.mk (surfOrbSetoid K) (a,t) = Quotient.mk (surfOrbSetoid K) (b,t) :=
          congrArg Subtype.val h
        rcases Quotient.exact eq with e | e
        · exact congrArg Prod.fst e
        · have bad : t = -t := congrArg Prod.snd e
          exact (mul_ne_zero h2 ht (by linear_combination bad)).elim
      · rintro ⟨q,h⟩
        induction q using Quotient.inductionOn with
        | _ p =>
          rcases p with ⟨a,s⟩
          rcases eq_or_eq_neg_of_sq_eq_sq s t h with rfl | e
          · exact ⟨a,rfl⟩
          · refine ⟨tauP a, Subtype.ext ?_⟩
            symm
            apply Quotient.sound
            exact Or.inr (by simp [involution, e])
    · constructor
      · intro a b
        induction a using Quotient.inductionOn with
        | _ x =>
          induction b using Quotient.inductionOn with
          | _ y =>
            intro h
            have eq : Quotient.mk (surfOrbSetoid K) (x,0) = Quotient.mk (surfOrbSetoid K) (y,0) :=
              congrArg Subtype.val h
            apply Quotient.sound
            rcases Quotient.exact eq with e | e
            · exact Or.inl (congrArg Prod.fst e)
            · exact Or.inr (congrArg Prod.fst e)
      · rintro ⟨q,h⟩
        induction q using Quotient.inductionOn with
        | _ p =>
          rcases p with ⟨a,s⟩
          have e : s = 0 := by simpa [pi2I0] using h
          subst s
          exact ⟨Quotient.mk _ a,rfl⟩
    · intro x y t hx h
      dsimp only
      simp only [inv_neg, inv_inv, mul_pow, h]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring
  · intro K _ m hm E A z hz hm0
    refine ⟨fun k p h => A.act_free k p.1 (congrArg Prod.fst h), ?_, ?_⟩
    · intro t ht
      constructor
      · intro a b h
        have eq : Quotient.mk (prodCyclicSetoid hm0 A z hz.1) (a,t) =
            Quotient.mk (prodCyclicSetoid hm0 A z hz.1) (b,t) := congrArg Subtype.val h
        obtain ⟨k,hk,e⟩ := Quotient.exact eq
        have et : t = z ^ k * t := congrArg Prod.snd e
        have ek : k = 0 := by
          by_contra hn
          exact hz.2.1 k (Nat.pos_of_ne_zero hn) hk
            (mul_right_cancel₀ ht (by rw [one_mul]; exact et.symm))
        subst k
        have eb : b = A.act 0 a := congrArg Prod.fst e
        exact (eb.trans (A.act_zero a)).symm
      · rintro ⟨q,h⟩
        induction q using Quotient.inductionOn with
        | _ p =>
          rcases p with ⟨a,s⟩
          change s ^ m = t ^ m at h
          have hs : s ≠ 0 := fun e => pow_ne_zero m ht (h.symm.trans (by simp [e, hm0.ne']))
          obtain ⟨k,hk,ek⟩ := hz.2.2 (t / s) (by rw [div_pow,h,div_self (pow_ne_zero m ht)])
          refine ⟨A.act k a, Subtype.ext ?_⟩
          symm
          apply Quotient.sound
          exact ⟨k,hk,Prod.ext rfl ((div_eq_iff hs).mp ek)⟩
    · constructor
      · intro a b
        induction a using Quotient.inductionOn with
        | _ x =>
          induction b using Quotient.inductionOn with
          | _ y =>
            intro h
            have eq : Quotient.mk (prodCyclicSetoid hm0 A z hz.1) (x,0) =
                Quotient.mk (prodCyclicSetoid hm0 A z hz.1) (y,0) := congrArg Subtype.val h
            obtain ⟨k,hk,e⟩ := Quotient.exact eq
            exact Quotient.sound ⟨k,hk,congrArg Prod.fst e⟩
      · rintro ⟨q,h⟩
        induction q using Quotient.inductionOn with
        | _ p =>
          rcases p with ⟨a,s⟩
          have e : s = 0 := by
            by_contra hn
            exact pow_ne_zero m hn h
          subst s
          exact ⟨Quotient.mk _ a,rfl⟩
  · intro m v hm hv
    refine ⟨rotations m v hm hv, ?_, ?_⟩
    · intro i
      rw [row v hv i, mul_zero]
      exact ⟨rfl, by unfold kodairaInter; split_ifs <;> norm_num⟩
    · simp_rw [row v hv]
      simp [sumEq]
  · intro B R _ _ V f g sec m w e h
    let : Nontrivial B := ⟨V.u,0,V.u_ne_zero⟩
    have hu : V.u = g w ^ m * g e := by
      simpa only [sec, map_mul, map_pow] using congrArg g h
    have nz : g w ^ m * g e ≠ 0 := hu ▸ V.u_ne_zero
    have ho := V.ord_mul 1 1 one_ne_zero one_ne_zero
    rw [one_mul] at ho
    have unit : V.ord (g e) = 0 := by
      obtain ⟨u,eu⟩ := e.isUnit.map g
      have hh := V.ord_mul _ _ u.ne_zero u⁻¹.ne_zero
      rw [Units.mul_inv, eu] at hh
      omega
    have powers (n : ℕ) (hn : g w ^ n ≠ 0) : V.ord (g w ^ n) = n * V.ord (g w) := by
      induction n with
      | zero => rw [pow_zero, zero_mul]; omega
      | succ n ih =>
        rw [pow_succ] at hn ⊢
        have hn' := left_ne_zero_of_mul hn
        rw [V.ord_mul _ _ hn' (right_ne_zero_of_mul hn), ih hn', Nat.succ_mul]
    have val := V.ord_u
    rw [hu, V.ord_mul _ _ (left_ne_zero_of_mul nz) (right_ne_zero_of_mul nz),
      unit, Nat.add_zero, powers m (left_ne_zero_of_mul nz)] at val
    exact Nat.eq_one_of_mul_eq_one_right val
