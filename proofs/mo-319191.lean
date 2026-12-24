import OMAStatements.S_mo_319191
import Mathlib

-- Problem: mo-319191
-- Upstream: https://mathoverflow.net/questions/319191
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_319191
open OMA.S_mo_319191

theorem extG {x y : SL2Z} (a : x.a = y.a) (b : x.b = y.b)
    (c : x.c = y.c) (d : x.d = y.d) : x = y := by
  cases x
  cases y
  simp_all

instance : Group SL2Z where
  mul := SL2Z.mul
  one := SL2Z.one
  inv := SL2Z.inv
  mul_assoc x y z := by change (x.mul y).mul z = x.mul (y.mul z); apply extG <;> simp [SL2Z.mul] <;> ring
  one_mul x := by change SL2Z.one.mul x = x; apply extG <;> simp [SL2Z.mul, SL2Z.one]
  mul_one x := by change x.mul SL2Z.one = x; apply extG <;> simp [SL2Z.mul, SL2Z.one]
  inv_mul_cancel x := by
    change x.inv.mul x = SL2Z.one
    apply extG <;> simp [SL2Z.mul, SL2Z.inv, SL2Z.one] <;> linarith [x.det_eq]

variable {N M K : ℕ} {x y : SL2Z} {R T : List SL2Z} {z : ℂ}

theorem gm (hx : InGamma0 N x) (hy : InGamma0 N y) : InGamma0 N (x * y) :=
  dvd_add (dvd_mul_of_dvd_left hx _) (dvd_mul_of_dvd_right hy _)

theorem gi (hx : InGamma0 N x) : InGamma0 N x⁻¹ := dvd_neg.mpr hx

theorem down (h : N ∣ M) (hx : InGamma0 M x) : InGamma0 N x :=
  dvd_trans (Int.natCast_dvd_natCast.mpr h) hx

theorem selfG (N : ℕ) (x : SL2Z) : InGamma0 N (x * x⁻¹) := by
  rw [mul_inv_cancel]
  exact dvd_zero _

theorem uniq (h : IsRightTransversal M N R) (hx : x ∈ R) (hy : y ∈ R)
    (e : InGamma0 M (x * y⁻¹)) : x = y :=
  (h.2.2 x (h.1 x hx)).unique ⟨hx, selfG M x⟩ ⟨hy, e⟩

theorem jnz (x : SL2Z) (hz : 0 < z.im) : jFactor x z ≠ 0 := by
  intro e
  have a := congrArg Complex.im e
  simp [jFactor] at a
  have c : x.c = 0 := a.resolve_right hz.ne'
  simp [jFactor, c] at e
  have := x.det_eq
  simp [c, e] at this

theorem pos (x : SL2Z) (hz : 0 < z.im) : 0 < (mobius x z).im := by
  have h := Complex.normSq_pos.mpr (jnz x hz)
  have d : (x.a : ℝ) * x.d - x.b * x.c = 1 := by exact_mod_cast x.det_eq
  unfold mobius
  rw [Complex.div_im, ← sub_div]
  apply div_pos _ h
  simp [jFactor]
  nlinarith [congrArg (fun t : ℝ => t * z.im) d]

theorem comp (k : ℤ) (f : ℂ → ℂ) (x y : SL2Z) (hz : 0 < z.im) :
    slash k (slash k f x) y z = slash k f (x * y) z := by
  have h := jnz y hz
  have e : jFactor x (mobius y z) = jFactor (x * y) z / jFactor y z := by
    apply (eq_div_iff h).mpr
    change ((x.c : ℂ) * mobius y z + x.d) * _ = jFactor (SL2Z.mul x y) z
    unfold mobius
    field_simp
    simp [SL2Z.mul, jFactor]
    ring
  have m : mobius x (mobius y z) = mobius (x * y) z := by
    unfold mobius at e ⊢
    rw [e, div_div_eq_mul_div]
    congr 1
    field_simp
    change _ = z * ((SL2Z.mul x y).a : ℂ) + (SL2Z.mul x y).b
    simp [SL2Z.mul, jFactor]
    ring
  unfold slash
  rw [m, ← mul_assoc, ← mul_zpow, e, mul_div_cancel₀ _ h]

theorem scale (h : IsRightTransversal M N R) (k : ℤ) (f : ℂ → ℂ)
    (hf : IsWeightKInvariant k N f) (hz : 0 < z.im) :
    traceOp k R f z = (R.length : ℂ) * f z := by
  unfold traceOp
  rw [List.map_congr_left (g := fun _ => f z) (fun x hx => hf x (h.1 x hx) z hz)]
  simp

theorem ones (M : ℕ) : IsWeightKInvariant 0 M (fun _ => 1) := by
  intro x _ z _
  simp [slash]

theorem act (R : List SL2Z) (k : ℤ) (f : ℂ → ℂ) (g : SL2Z) (hz : 0 < z.im) :
    slash k (traceOp k R f) g z = (R.map fun x => slash k f (x * g) z).sum := by
  unfold slash traceOp
  rw [← List.sum_map_mul_left]
  exact congrArg List.sum (List.map_congr_left fun x _ => comp k f x g hz)

theorem compareSum (h : IsRightTransversal M N R) (t : IsRightTransversal M N T)
    (k : ℤ) (f : ℂ → ℂ) (hf : IsWeightKInvariant k M f) (g : SL2Z)
    (hg : InGamma0 N g) (hz : 0 < z.im) :
    (R.map fun x => slash k f (x * g) z).sum = traceOp k T f z := by
  classical
  unfold traceOp
  rw [← List.sum_toFinset _ h.2.1, ← List.sum_toFinset _ t.2.1]
  have ex (x : SL2Z) (hx : x ∈ R.toFinset) :
      ∃ y ∈ T, InGamma0 M (x * g * y⁻¹) :=
    (t.2.2 _ (gm (h.1 x (List.mem_toFinset.mp hx)) hg)).exists
  choose i hi he using ex
  apply Finset.sum_bij i (fun x hx => List.mem_toFinset.mpr (hi x hx))
  · intro x hx y hy e
    apply uniq h (List.mem_toFinset.mp hx) (List.mem_toFinset.mp hy)
    have a := he x hx
    rw [e] at a
    simpa [mul_assoc] using gm a (gi (he y hy))
  · intro y hy
    obtain ⟨x, hx, e⟩ := (h.2.2 _ (gm (t.1 y (List.mem_toFinset.mp hy)) (gi hg))).exists
    have a := List.mem_toFinset.mpr hx
    refine ⟨x, a, (t.2.2 _ (gm (h.1 x hx) hg)).unique ⟨hi x a, he x a⟩ ⟨List.mem_toFinset.mp hy, ?_⟩⟩
    change InGamma0 M (y * g⁻¹ * x⁻¹) at e
    change InGamma0 M (x * g * y⁻¹)
    simpa [mul_assoc] using gi e
  · intro x hx
    have a := comp k f (x * g * (i x hx)⁻¹) (i x hx) hz
    rw [inv_mul_cancel_right] at a
    rw [← a]
    unfold slash
    rw [show jFactor (x * g * (i x hx)⁻¹) (mobius (i x hx) z) ^ (-k) *
        f (mobius (x * g * (i x hx)⁻¹) (mobius (i x hx) z)) = _ from
        hf _ (he x hx) _ (pos _ hz)]

theorem tower (nk : N ∣ K) (km : K ∣ M)
    (h : IsRightTransversal M K R) (t : IsRightTransversal K N T) :
    IsRightTransversal M N (R.flatMap fun x => T.map fun y => SL2Z.mul x y) := by
  let F : SL2Z × SL2Z → SL2Z := fun p => p.1 * p.2
  have eq : (R.flatMap fun x => T.map fun y => SL2Z.mul x y) =
      (R ×ˢ T).map F := by
    change _ = (List.product R T).map F
    simp [List.product, List.map_flatMap, Function.comp_def, F]
    rfl
  rw [eq]
  have u (d : SL2Z) (p : SL2Z × SL2Z) (hp : p ∈ R ×ˢ T)
      (e : InGamma0 M (d * (F p)⁻¹)) : InGamma0 K (d * p.2⁻¹) := by
    simpa [F, mul_assoc] using gm (down km e) (h.1 _ (List.mem_product.mp hp).1)
  have uniquePair (d : SL2Z) (p q : SL2Z × SL2Z) (hp : p ∈ R ×ˢ T)
      (hq : q ∈ R ×ˢ T) (e : InGamma0 M (d * (F p)⁻¹))
      (a : InGamma0 M (d * (F q)⁻¹)) : p = q := by
    obtain ⟨px, py⟩ := List.mem_product.mp hp
    obtain ⟨qx, qy⟩ := List.mem_product.mp hq
    have b : p.2 = q.2 := by
      apply uniq t py qy
      simpa [mul_assoc] using gm (gi (u d p hp e)) (u d q hq a)
    refine Prod.ext (uniq h px qx ?_) b
    simpa [F, b, mul_assoc] using gm (gi e) a
  refine ⟨?_, List.Nodup.map_on ?_ (h.2.1.product t.2.1), ?_⟩
  · intro r hr
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
    obtain ⟨a,b⟩ := List.mem_product.mp hp
    exact gm (down nk (h.1 _ a)) (t.1 _ b)
  · intro p hp q hq e
    exact uniquePair (F p) p q hp hq (selfG M _) (by rw [e]; exact selfG M _)
  · intro d hd
    obtain ⟨y,hy,ey⟩ := (t.2.2 d hd).exists
    obtain ⟨x,hx,ex⟩ := (h.2.2 _ ey).exists
    have hp : (x,y) ∈ R ×ˢ T := List.mem_product.mpr ⟨hx,hy⟩
    have e : InGamma0 M (d * (F (x,y))⁻¹) := by
      simp only [F, mul_inv_rev, ← mul_assoc]
      exact ex
    refine ⟨_, ⟨List.mem_map.mpr ⟨_,hp,rfl⟩, e⟩, ?_⟩
    rintro r ⟨hr, er⟩
    obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hr
    exact congrArg F (uniquePair d p _ hp' hp er e)

theorem towerSum (R T : List SL2Z) (k : ℤ) (f : ℂ → ℂ) (hz : 0 < z.im) :
    traceOp k T (traceOp k R f) z =
    traceOp k (R.flatMap fun x => T.map fun y => SL2Z.mul x y) f z := by
  unfold traceOp
  change (T.map fun y => slash k (traceOp k R f) y z).sum = _
  simp_rw [fun y => act R k f y hz]
  induction R with
  | nil => simp
  | cons x R ih =>
    simp only [List.map_cons, List.sum_cons, List.sum_map_add, List.flatMap_cons,
      List.map_append, List.sum_append, List.map_map, ih]
    rfl

theorem proj (h : IsRightTransversal M N R) (k l : ℤ) (f g : ℂ → ℂ)
    (hg : IsWeightKInvariant l N g) (hz : 0 < z.im) :
    traceOp (k + l) R (fun w => f w * g w) z = traceOp k R f z * g z := by
  unfold traceOp
  rw [← List.sum_map_mul_right]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x hx
  rw [← hg x (h.1 x hx) z hz]
  unfold slash
  rw [neg_add, zpow_add₀ (jnz x hz)]
  ring

def rep (j : ℕ) := SL2Z.S.mul (SL2Z.Tpow j)

theorem repD (j : ℕ) : (rep j).d = j := by simp [rep, SL2Z.mul, SL2Z.S, SL2Z.Tpow]
theorem repC (j : ℕ) : (rep j).c = 1 := by simp [rep, SL2Z.mul, SL2Z.S, SL2Z.Tpow]

variable {p : ℕ}
theorem canon (p : ℕ) : canonicalPrimeTransversal p = SL2Z.one :: (List.range p).map rep := by
  unfold canonicalPrimeTransversal
  generalize List.range p = l
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp [rep] at ih ⊢
    exact ih


theorem primeTrans (hp : p.Prime) : IsRightTransversal p 1 (canonicalPrimeTransversal p) := by
  let : Fact p.Prime := ⟨hp⟩
  rw [canon]
  refine ⟨by simp [InGamma0], List.nodup_cons.mpr ⟨?_, ?_⟩, ?_⟩
  · intro e
    obtain ⟨j,_,hj⟩ := List.mem_map.mp e
    have := repC j
    rw [hj] at this
    contradiction
  · apply List.Nodup.map_on _ List.nodup_range
    intro i _ j _ e
    simpa only [repD, Int.ofNat_inj] using congrArg SL2Z.d e
  intro d _
  have idiff : InGamma0 p (d.mul SL2Z.one.inv) ↔ (d.c : ZMod p) = 0 := by
    simp [InGamma0, SL2Z.mul, SL2Z.one, SL2Z.inv, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have riff (j : ℕ) : InGamma0 p (d.mul (rep j).inv) ↔
      (d.c : ZMod p) * j = d.d := by
    unfold InGamma0
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [SL2Z.mul, SL2Z.inv, repD, repC, ← sub_eq_add_neg, sub_eq_zero]
  by_cases c : (d.c : ZMod p) = 0
  · refine ⟨SL2Z.one, ⟨List.mem_cons_self, idiff.mpr c⟩, ?_⟩
    rintro r ⟨hr, e⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · rfl
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hr
    have a := (riff j).mp e
    rw [c, zero_mul] at a
    have det := congrArg (fun n : ℤ => (n : ZMod p)) d.det_eq
    simp [c, ← a] at det
  · let w : ZMod p := d.d / (d.c : ZMod p)
    have iffval (j : ℕ) : InGamma0 p (d.mul (rep j).inv) ↔ (j : ZMod p) = w := by
      rw [riff, show w = (d.d : ZMod p) / d.c from rfl, eq_div_iff c, mul_comm (j : ZMod p)]
    refine ⟨rep w.val, ⟨List.mem_cons_of_mem _ (List.mem_map.mpr
      ⟨_,List.mem_range.mpr w.val_lt,rfl⟩), (iffval _).mpr (ZMod.natCast_zmod_val w)⟩, ?_⟩
    rintro r ⟨hr,e⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · exact (c (idiff.mp e)).elim
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hr
    exact congrArg rep ((ZMod.val_natCast_of_lt (List.mem_range.mp hj)).symm.trans
      (congrArg ZMod.val ((iffval _).mp e)))

theorem formula (hp : p.Prime) (k : ℤ) (f : ℂ → ℂ) (z : ℂ) :
    traceOp k (canonicalPrimeTransversal p) f z =
    f z + ∑ j ∈ Finset.range p, frickeAlg k p f ((z + j) / p) := by
  have pn : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have a : slash k f SL2Z.one z = f z := by simp [slash, mobius, jFactor, SL2Z.one]
  have b (j : ℕ) : slash k f (rep j) z = frickeAlg k p f ((z + j) / p) := by
    unfold frickeAlg
    rw [mul_div_cancel₀ _ pn]
    simp [slash, mobius, jFactor, rep, SL2Z.mul, SL2Z.S, SL2Z.Tpow]
  rw [canon]
  change ((SL2Z.one :: (List.range p).map (fun j => rep j)).map fun r => slash k f r z).sum = _
  simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def, a, b]
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]

theorem modes (hp : p.Prime) (n : ℕ) (z : ℂ) :
    (∑ j ∈ Finset.range p, fourierMode n ((z + j) / p)) =
    if p ∣ n then (p : ℂ) * fourierMode (n / p) z else 0 := by
  let w := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / p)
  have hw : IsPrimitiveRoot w p := Complex.isPrimitiveRoot_exp p hp.ne_zero
  have e (j : ℕ) : fourierMode n ((z + j) / p) =
      fourierMode n (z / p) * (w ^ n) ^ j := by
    unfold fourierMode w
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    ring
  simp_rw [e]
  rw [← Finset.mul_sum]
  split_ifs with h
  · rw [(hw.pow_eq_one_iff_dvd n).mpr h]
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [mul_comm]
    congr 1
    obtain ⟨m,rfl⟩ := h
    rw [Nat.mul_div_cancel_left _ hp.pos]
    unfold fourierMode
    congr 1
    push_cast
    have pn : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
    field_simp
  · have a := mt (hw.pow_eq_one_iff_dvd n).mp h
    rw [geom_sum_eq a, pow_right_comm, hw.pow_eq_one, one_pow, sub_self, zero_div, mul_zero]

theorem fourierSum (hp : p.Prime) (L : ℕ) (b : ℕ → ℂ) (z : ℂ) :
    (∑ j ∈ Finset.range p, ∑ n ∈ Finset.range (p * L + 1),
      b n * fourierMode n ((z + j) / p)) =
    ∑ m ∈ Finset.range (L + 1), (p : ℂ) * b (p * m) * fourierMode m z := by
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, modes hp, mul_ite, mul_zero]
  rw [← Finset.sum_filter]
  symm
  apply Finset.sum_bij (fun m _ => p * m)
  · intro m hm
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Nat.mul_le_mul_left p (Nat.le_of_lt_succ (Finset.mem_range.mp hm)))), dvd_mul_right _ _⟩
  · intro m _ n _ e
    exact Nat.eq_of_mul_eq_mul_left hp.pos e
  · intro n hn
    obtain ⟨h, m, rfl⟩ := Finset.mem_filter.mp hn
    exact ⟨m, Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Nat.le_of_mul_le_mul_left (Nat.le_of_lt_succ (Finset.mem_range.mp h)) hp.pos)), rfl⟩
  · intro m _
    rw [Nat.mul_div_cancel_left _ hp.pos]
    ring

theorem indep (h : IsRightTransversal M N R) (t : IsRightTransversal M N T)
    (k : ℤ) (f : ℂ → ℂ) (hf : IsWeightKInvariant k M f) (hz : 0 < z.im) :
    traceOp k R f z = traceOp k T f z := by
  simpa [traceOp] using compareSum h t k f hf 1 (dvd_zero _) hz

end OMA.Aux_mo_319191

open OMA.S_mo_319191 OMA.Aux_mo_319191 in
theorem OMA.solution : type_of% @OMA.S_mo_319191.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro N M _ R h
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k f hf g hg z hz
      rw [act R k f g hz]
      exact compareSum h h k f hf g hg hz
    · intro k f hf z hz
      exact scale h k f hf hz
    · intro k l f g _ hg z hz
      exact proj h k l f g hg hz
    · intro K nk km A B ha hb
      exact ⟨tower nk km ha hb, fun k f _ hz => towerSum A B k f hz⟩
  · intro N M _ R T h t
    refine ⟨?_, fun k f hf _ hz => indep h t k f hf hz⟩
    have hz : 0 < Complex.I.im := by simp
    have e := indep h t _ _ (ones M) hz
    rw [scale h _ _ (ones N) hz, scale t _ _ (ones N) hz] at e
    simpa using e
  · intro N M _ R h hr
    refine ⟨_, _, ones M, ones M, ?_⟩
    intro z hz
    simp only [scale h _ _ (ones N) hz, mul_one]
    exact_mod_cast (show R.length ≠ R.length * R.length by nlinarith)
  · intro p hp
    exact ⟨primeTrans hp, by simp [canon], fun k f z _ => formula hp k f z⟩
  · intro p hp k L a b f ha hb z hz
    have e (j : ℕ) : 0 < ((z + (j : ℂ)) / p).im := by
      have pn := hp.pos
      simp [Complex.div_im]
      positivity
    rw [formula hp, ha z hz]
    simp_rw [fun j => hb _ (e j)]
    rw [fourierSum hp]
    simp_rw [add_mul, Finset.sum_add_distrib]
