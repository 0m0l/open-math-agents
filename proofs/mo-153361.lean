import OMAStatements.S_mo_153361

open OMA.S_mo_153361

namespace OMA.P_mo_153361

lemma irred : Irreducible binaryForm := by
  apply (MulEquiv.irreducible_iff (MvPolynomial.optionEquivLeft ℤ Unit)).mp
  simp only [binaryForm, map_add, map_pow, MvPolynomial.optionEquivLeft_X_none,
    MvPolynomial.optionEquivLeft_X_some]
  rw [← map_pow Polynomial.C]
  rw [Polynomial.Monic.irreducible_iff_roots_eq_zero_of_degree_le_three
    (Polynomial.monic_X_pow_add_C _ (by decide))]
  · apply Multiset.eq_zero_of_forall_notMem
    intro a ha
    have h := (Polynomial.mem_roots (Polynomial.monic_X_pow_add_C
      (MvPolynomial.X () ^ 2 : MvPolynomial Unit ℤ) (by decide : 2 ≠ 0)).ne_zero).mp ha
    have he := congrArg (MvPolynomial.eval (fun _ : Unit => (1 : ℤ))) h
    simp [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_pow] at h
    have he := congrArg (MvPolynomial.eval (fun _ : Unit => (1 : ℤ))) h
    simp at he
    nlinarith
  all_goals rw [Polynomial.natDegree_X_pow_add_C] <;> decide

lemma root (j : ℕ) : ∃ a : ℤ, (5 : ℤ) ^ (j+1) ∣ a^2+1 := by
  induction j with
  | zero => exact ⟨2, 1, by norm_num⟩
  | succ j ih =>
    obtain ⟨a,q,hq⟩ := ih
    refine ⟨a*(1+3*(a^2+1)), q*(-1+5^j*q*(6+9*a^2)), ?_⟩
    rw [pow_succ (5 : ℤ) (j+1), pow_succ (5 : ℤ) j] at *
    calc
      _ = (a^2+1)*(-5+(a^2+1)*(6+9*a^2)) := by ring
      _ = _ := by rw [hq]; ring

def boxEquiv {m : ℕ} (hm : 2*(m/2)+1=m) [NeZero m] :
    Fin (2*(m/2)+1) ≃ ZMod m where
  toFun i := (i.val : ZMod m) - (m/2 : ℕ)
  invFun z := ⟨(z + (m/2 : ℕ)).val, lt_of_lt_of_eq (z + (m/2 : ℕ)).val_lt hm.symm⟩
  left_inv i := by
    apply Fin.ext
    simp only [sub_add_cancel]
    exact ZMod.val_natCast_of_lt (lt_of_lt_of_eq i.isLt hm)
  right_inv z := by
    simp [ZMod.natCast_zmod_val]

lemma zeroLower (k : ℕ) [NeZero (5^k)] :
    k * 5^(k-1) ≤ Fintype.card {v : ZMod (5^k) × ZMod (5^k) // v.1*v.2=0} := by
  let D := Σ i : Fin k, Fin (5^(k-1-i.val)) × Fin (5^i.val)
  have hu (i : Fin k) (x : Fin (5^(k-1-i.val))) :
      5^i.val * (5*x.val+1) < 5^k := by
    have h := x.isLt
    have hp : 5^i.val * 5^(k-1-i.val) * 5 = 5^k := by
      rw [← pow_add, ← pow_succ]
      congr 1
      omega
    calc
      _ < 5^i.val * (5*5^(k-1-i.val)) := by
        exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
      _ = _ := by rw [← hp]; ring
  have hv (i : Fin k) (y : Fin (5^i.val)) : 5^(k-i.val)*y.val < 5^k := by
    calc
      _ < 5^(k-i.val)*5^i.val := Nat.mul_lt_mul_of_pos_left y.isLt (by positivity)
      _ = _ := by rw [← pow_add]; congr 1; omega
  let f : D → {v : ZMod (5^k) × ZMod (5^k) // v.1*v.2=0} := fun ⟨i,x,y⟩ =>
    ⟨((5^i.val*(5*x.val+1) : ℕ), (5^(k-i.val)*y.val : ℕ)), by
      push_cast
      have h : (5 : ZMod (5^k))^k = 0 := by
        exact_mod_cast (ZMod.natCast_self (5^k))
      calc
        _ = (5 : ZMod (5^k))^k * ((5*(x.val : ZMod (5^k))+1)*y.val) := by
          have he : (5 : ZMod (5^k))^i.val * 5^(k-i.val) = 5^k := by
            rw [← pow_add, Nat.add_sub_of_le i.isLt.le]
          rw [← he]
          ring
        _ = 0 := by rw [h, zero_mul]⟩
  have fac (i : Fin k) (x : Fin (5^(k-1-i.val))) :
      (5^i.val*(5*x.val+1)).factorization 5 = i.val := by
    rw [Nat.factorization_mul (by positivity) (by positivity),
      Nat.Prime.factorization_pow (by decide : Nat.Prime 5)]
    simp [Nat.factorization_eq_zero_of_not_dvd (by omega : ¬ 5 ∣ 5*x.val+1)]
  have hf : Function.Injective f := by
    rintro ⟨i,x,y⟩ ⟨i',x',y'⟩ h
    have h1 := congrArg (fun z => ((z.val.1 : ZMod (5^k))).val) h
    have h2 := congrArg (fun z => ((z.val.2 : ZMod (5^k))).val) h
    change ((5^i.val*(5*x.val+1) : ℕ) : ZMod (5^k)).val =
      ((5^i'.val*(5*x'.val+1) : ℕ) : ZMod (5^k)).val at h1
    change ((5^(k-i.val)*y.val : ℕ) : ZMod (5^k)).val =
      ((5^(k-i'.val)*y'.val : ℕ) : ZMod (5^k)).val at h2
    rw [ZMod.val_natCast_of_lt (hu i x), ZMod.val_natCast_of_lt (hu i' x')] at h1
    rw [ZMod.val_natCast_of_lt (hv i y), ZMod.val_natCast_of_lt (hv i' y')] at h2
    have hi : i = i' := Fin.ext (by simpa only [fac] using congrArg (fun n : ℕ => n.factorization 5) h1)
    subst i'
    have hx : x = x' := Fin.ext (by have := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 5^i.val) h1; omega)
    have hy : y = y' := Fin.ext (Nat.eq_of_mul_eq_mul_left (by positivity) h2)
    subst x'; subst y'; rfl
  have hc := Fintype.card_le_of_injective f hf
  change Fintype.card D ≤ _ at hc
  simpa [D, Fintype.card_sigma, Fintype.card_prod, ← pow_add,
    show ∀ i : Fin k, k-1-i.val+i.val=k-1 from fun i => by omega] using hc

lemma oneUpper (m : ℕ) [NeZero m] :
    Fintype.card {v : ZMod m × ZMod m // v.1*v.2=1} ≤ m := by
  refine (Fintype.card_le_of_injective (fun v : {v : ZMod m × ZMod m // v.1*v.2=1} => v.val.1) ?_).trans_eq (ZMod.card m)
  intro a b h
  apply Subtype.ext
  apply Prod.ext h
  have ha := a.property
  have hb := b.property
  change a.val.1*a.val.2=1 at ha
  change b.val.1*b.val.2=1 at hb
  change a.val.1 = b.val.1 at h
  rw [← h] at hb
  calc
    a.val.2 = a.val.2*(a.val.1*b.val.2) := by rw [hb, mul_one]
    _ = (a.val.1*a.val.2)*b.val.2 := by ring
    _ = _ := by rw [ha, one_mul]

lemma counting (j : ℕ) :
    let m := 5^(j+1)
    let B := m/2
    Nonempty (boxSolutions B m 0) ∧ Nonempty (boxSolutions B m 1) ∧
    (j+1)*Fintype.card (boxSolutions B m 1) ≤ 5*Fintype.card (boxSolutions B m 0) := by
  dsimp
  let m := 5^(j+1)
  letI : NeZero m := ⟨by dsimp [m]; positivity⟩
  have hm : 2*(m/2)+1=m := by
    have : m % 2 = 1 := by simp [m, Nat.pow_mod]
    omega
  obtain ⟨a,ha⟩ := root j
  let r : ZMod m := a
  have hr : r^2+1=0 := by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (a^2+1) m).mpr (by simpa [m] using ha)
    simpa [r] using h
  obtain ⟨d,hd⟩ := (ZMod.isUnit_natCast_iff_not_dvd_pow (by decide : Nat.Prime 5)
    (by omega : 0 < j+1) (a := 2)).2 (by decide)
  have hd' : (d⁻¹ : (ZMod m)ˣ).val * 2 = 1 := by change (d⁻¹ : (ZMod m)ˣ).val * ((2 : ℕ) : ZMod m) = 1; rw [← hd]; simp
  let t : ZMod m := (d⁻¹ : (ZMod m)ˣ)
  have ht : t*2=1 := hd'
  let e : ZMod m × ZMod m ≃ ZMod m × ZMod m :=
    { toFun := fun (x,y) => (x+r*y,x-r*y)
      invFun := fun (u,v) => (t*(u+v), -r*t*(u-v))
      left_inv := by
        rintro ⟨x,y⟩
        apply Prod.ext <;> dsimp
        · linear_combination x * ht
        · linear_combination y*ht + (-2*t*y)*hr
      right_inv := by
        rintro ⟨u,v⟩
        apply Prod.ext <;> dsimp
        · linear_combination u*ht + (-t*(u-v))*hr
        · linear_combination v*ht + t*(u-v)*hr }
  let E (c : ℤ) : boxSolutions (m/2) m c ≃ {v : ZMod m × ZMod m // v.1*v.2=(c : ZMod m)} :=
    ((boxEquiv hm).prodCongr (boxEquiv hm) |>.trans e).subtypeEquiv (by
      rintro ⟨x,y⟩
      change (form (boxPoint (m/2) x) (boxPoint (m/2) y) : ZMod m) = _ ↔ _ 
      simp only [form, Int.cast_add, Int.cast_pow, boxPoint, Int.cast_sub, Int.cast_natCast,
        Equiv.trans_apply, Equiv.prodCongr_apply, boxEquiv, e, Equiv.coe_fn_mk, Prod.map, Prod.fst, Prod.snd]
      have hh : r^2 = -1 := by linear_combination hr
      constructor <;> intro h
      · linear_combination h - ((y.val : ZMod m) - (m/2 : ℕ))^2 * hr
      · linear_combination h + ((y.val : ZMod m) - (m/2 : ℕ))^2 * hr)
  have eq0 : Fintype.card (boxSolutions (m/2) m 0) = Fintype.card {v : ZMod m × ZMod m // v.1*v.2=0} := by
    simpa using Fintype.card_congr (E 0)
  have eq1 : Fintype.card (boxSolutions (m/2) m 1) = Fintype.card {v : ZMod m × ZMod m // v.1*v.2=1} := by
    simpa using Fintype.card_congr (E 1)
  refine ⟨⟨(E 0).symm ⟨(0,0), by simp⟩⟩, ⟨(E 1).symm ⟨(1,1), by simp⟩⟩, ?_⟩
  change (j+1)*Fintype.card (boxSolutions (m/2) m 1) ≤ 5*Fintype.card (boxSolutions (m/2) m 0)
  rw [eq1, eq0]
  have h0 := zeroLower (j+1)
  have h1 := oneUpper m
  change (j+1)*5^j ≤ _ at h0
  calc
    _ ≤ (j+1)*m := Nat.mul_le_mul_left _ h1
    _ = 5*((j+1)*5^j) := by dsimp [m]; rw [pow_succ]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ h0

end OMA.P_mo_153361

open OMA.P_mo_153361

theorem OMA.solution : type_of% @OMA.S_mo_153361.main := by
  refine ⟨irred, ?_, ?_, ?_, ?_, counting, ?_, ?_⟩
  · intro x y
    simp [binaryForm, form]
  · apply MvPolynomial.IsHomogeneous.add
    · exact MvPolynomial.isHomogeneous_X_pow none 2
    · exact MvPolynomial.isHomogeneous_X_pow (some ()) 2
  · intro p hp
    exact ⟨1,0,by simpa [form, ← isUnit_iff_dvd_one] using hp.not_unit⟩
  · intro B x
    constructor
    · intro h
      let i : Fin (2*B+1) := ⟨(x+B).toNat, by omega⟩
      refine ⟨i, ?_, ?_⟩
      · dsimp [boxPoint,i]; omega
      · intro j hj
        apply Fin.ext
        dsimp [boxPoint,i] at *
        omega
    · rintro ⟨i,hi,-⟩
      have := i.isLt
      dsimp [boxPoint] at hi
      omega
  · refine ⟨squarefree_one, fun K => ?_⟩
    refine ⟨5*K+2, by omega, ?_⟩
    have h := counting (5*K+1)
    dsimp at h ⊢
    rw [show 5*K+1+1=5*K+2 by omega] at h
    refine ⟨h.2.1, ?_⟩
    have hp := Fintype.card_pos_iff.mpr h.2.1
    nlinarith [h.2.2]
  · refine ⟨?_, fun B => ⟨?_, ?_⟩⟩
    · exact (by decide : Prime (3 : ℤ)).squarefree
    · let f : Fin (B/2+1) → boxSolutions B 4 0 := fun i =>
        ⟨(⟨B, by omega⟩, ⟨B+2*i.val, by have := i.isLt; omega⟩), by
          simp [form, boxPoint]
          push_cast
          ring_nf
          rw [show (4 : ZMod 4) = 0 by decide, mul_zero]⟩
      simpa using Fintype.card_le_of_injective f (by
        intro i j h
        apply Fin.ext
        have hh := congrArg (fun z : boxSolutions B 4 0 => z.val.2.val) h
        change B+2*i.val=B+2*j.val at hh
        omega)
    · refine ⟨fun z => ?_⟩
      have h := z.property
      simp only [form, Int.cast_add, Int.cast_pow] at h
      have H : ∀ x y : ZMod 4, x^2+y^2 ≠ 3 := by decide
      exact H _ _ h
