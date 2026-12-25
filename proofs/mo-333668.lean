import OMAStatements.S_mo_333668

open OMA.S_mo_333668
variable {G A : Type*} [Group G] [TopologicalSpace G]
  [AddCommGroup A] {p : ℕ} [Fact p.Prime] [Module (ZMod p) A]
  {u : G → ZMod p} {v : G → A} {t : G}

private theorem cpow {B : Type*} [AddCommGroup B] {f : G → B}
    (hf : CharMap f) (x : G) (n : ℕ) : f (x ^ n) = n • f x := by
  induction n with
  | zero =>
    have h := hf.2 1 1
    simp at h
    simpa using h
  | succ n ih => rw [pow_succ, hf.2, ih, succ_nsmul]

private theorem upow (hu : CharMap u) (ht : u t = 1) (n : ℕ) :
    u (t ^ n) = n := by rw [cpow hu, ht, nsmul_eq_mul, mul_one]

omit [TopologicalSpace G] in
private theorem step (v : G → A) (t : G) (n : ℕ) :
    correction v t (n+1) = correction v t n - v (t ^ n) := by
  unfold correction
  rw [Finset.sum_range_succ]
  abel

private theorem decomp (hu : CharMap u) (ht : u t = 1) (x : G) :
    u (x * (t ^ (u x).val)⁻¹) = 0 := by
  have e := hu.2 (x * (t ^ (u x).val)⁻¹) (t ^ (u x).val)
  rw [inv_mul_cancel_right, upow hu ht, ZMod.natCast_zmod_val] at e
  exact (add_right_cancel (e.symm.trans (zero_add _).symm))

private theorem necessary (hu : CharMap u) (ht : u t = 1)
    {b : G → A} (hb : Primitive u v b) :
    Test u v t (fun x => if u x = 0 then b x else 0) := by
  let L := fun x => if u x = 0 then b x else 0
  change Test u v t L
  have onKer (x : G) (hx : u x = 0) : L x = b x := if_pos hx
  refine ⟨?_, fun x hx => if_neg hx, ?_, ?_, ?_⟩
  · rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp hu.1 x,
      (IsLocallyConstant.iff_eventually_eq _).mp hb.1 x] with y hy h
    simp only [L, hy, h]
  · intro x y hx hy
    rw [onKer _ (by rw [hu.2, hx, hy, add_zero]), onKer _ hx, onKer _ hy]
    have e := hb.2 x y
    rw [hx, zero_smul] at e
    exact sub_eq_zero.mp (by linear_combination (norm := abel) -e)
  · intro h hh
    let k := t * h * t⁻¹
    have ek : k * t = t * h := by simp [k]
    have hk : u k = 0 := by
      have e := hu.2 k t
      rw [ek, hu.2, hh, add_zero] at e
      exact add_right_cancel (e.symm.trans (zero_add _).symm)
    rw [onKer _ hk, onKer _ hh]
    have e := hb.2 k t
    rw [hk, zero_smul, ek] at e
    have d := hb.2 t h
    rw [ht, one_smul] at d
    change b k = _
    linear_combination (norm := abel) e - d
  · rw [onKer _ (by rw [upow hu ht, ZMod.natCast_self])]
    have H (n : ℕ) : b (t ^ n) = (n : ZMod p) • b t + correction v t n := by
      induction n with
      | zero =>
        have e := hb.2 1 t
        have h1 := upow hu ht 0
        simp at h1
        simpa [h1, correction] using e
      | succ n ih =>
        have e := hb.2 t (t ^ n)
        rw [ht, one_smul, ih] at e
        rw [pow_succ', step, Nat.cast_succ, add_smul, one_smul]
        linear_combination (norm := abel) -e
    rw [H, ZMod.natCast_self, zero_smul, zero_add]

variable [IsTopologicalGroup G]

private theorem sufficient (hu : CharMap u) (hv : CharMap v) (ht : u t = 1)
    (L : G → A) (hL : Test u v t L) : Primitive u v (formula u v t L) := by
  obtain ⟨lc, _, ha, hc, hp⟩ := hL
  let b := formula u v t L
  constructor
  · rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have hl : IsLocallyConstant (fun y => L (y * (t ^ (u x).val)⁻¹)) :=
      lc.comp_continuous (continuous_id.mul continuous_const)
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp hu.1 x,
      (IsLocallyConstant.iff_eventually_eq _).mp hl x] with y hy h
    simp only [formula, hy, h]
  have evalB (h : G) (hh : u h = 0) (n : ℕ) (hn : n ≤ p) :
      b (h * t ^ n) = L h + correction v t n := by
    change formula _ _ _ _ _ = _
    unfold formula
    rw [hu.2, hh, zero_add, upow hu ht]
    rcases hn.eq_or_lt with rfl | hn
    · rw [ZMod.natCast_self, ZMod.val_zero, pow_zero, inv_one, mul_one,
        ha h _ hh (by rw [upow hu ht, ZMod.natCast_self]), hp]
      simp [correction]
    · rw [ZMod.val_natCast_of_lt hn, mul_inv_cancel_right]
  let Good (x : G) := ∀ y, b y - b (x * y) + b x = u x • v y
  have ker (h : G) (hh : u h = 0) : Good h := by
    intro y
    rw [hh, zero_smul]
    change formula u v t L y - formula u v t L (h * y) + formula u v t L h = _
    unfold formula
    rw [hu.2, hh, zero_add, mul_assoc h y, ha _ _ hh (decomp hu ht y),
      ZMod.val_zero, pow_zero, inv_one, mul_one]
    simp only [correction, Finset.range_zero, Finset.sum_empty, neg_zero]
    abel
  have gt : Good t := by
    have h1 : u 1 = 0 := by simpa using upow hu ht 0
    have l1 : L 1 = 0 := by simpa using ha 1 1 h1 h1
    have v1 : v 1 = 0 := by simpa using cpow hv t 0
    have bt : b t = 0 := by
      simpa [l1, correction, v1] using evalB 1 h1 1 (Nat.Prime.pos (Fact.out : p.Prime))
    intro y
    have aux (h : G) (hh : u h = 0) (n : ℕ) (hn : n < p) :
        b (h * t ^ n) - b (t * (h * t ^ n)) + b t = u t • v (h * t ^ n) := by
      have hk : u (t * h * t⁻¹) = 0 := by
        have e := hu.2 (t * h * t⁻¹) t
        rw [inv_mul_cancel_right, hu.2, hh, add_zero] at e
        exact add_right_cancel (e.symm.trans (zero_add _).symm)
      rw [evalB h hh n hn.le, show t * (h * t ^ n) = t * h * t⁻¹ * t ^ (n+1) by
            rw [pow_succ', ← mul_assoc (t * h * t⁻¹), inv_mul_cancel_right, mul_assoc],
          evalB _ hk _ hn, hc h hh, step, bt, ht, one_smul, hv.2]
      abel
    simpa only [inv_mul_cancel_right] using
      aux _ (decomp hu ht y) _ (ZMod.val_lt (u y))
  have closed (x z : G) (hx : Good x) (hz : Good z) : Good (x * z) := by
    intro y
    rw [mul_assoc, hu.2, add_smul]
    have e := hx (z * y)
    rw [hv.2, smul_add] at e
    linear_combination (norm := abel) e + hz y - hx z
  have powers (n : ℕ) : Good (t ^ n) := by
    induction n with
    | zero => exact ker _ (by rw [upow hu ht, Nat.cast_zero])
    | succ n ih => rw [pow_succ]; exact closed _ _ ih gt
  intro x
  have e := closed _ _ (ker _ (decomp hu ht x)) (powers (u x).val)
  rw [inv_mul_cancel_right] at e
  exact e

private theorem shiftSum {D : Type*} [AddCommMonoid D] (f : ZMod p → D) (a : ZMod p) :
    ∑ i : ZMod p, f (i - a) = ∑ i : ZMod p, f i :=
  Equiv.sum_comp (Equiv.subRight a) f

theorem OMA.solution : type_of% @OMA.S_mo_333668.main := by
  intro G A _ _ _ p _ _ _ u v hu hv
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hz
    constructor
    · rw [IsLocallyConstant.iff_eventually_eq]
      exact fun _ => Filter.Eventually.of_forall fun _ => rfl
    · intro x y
      simp [hz]
  · intro hz
    constructor
    · rw [IsLocallyConstant.iff_eventually_eq]
      exact fun _ => Filter.Eventually.of_forall fun _ => rfl
    · intro x y
      simp [hz]
  · intro h
    obtain ⟨x, hx⟩ := not_forall.mp h
    refine ⟨x ^ ((u x)⁻¹).val, ?_⟩
    rw [cpow hu, nsmul_eq_mul, ZMod.natCast_zmod_val, inv_mul_cancel₀ hx]
  · intro t ht
    refine ⟨⟨?_, ?_⟩, sufficient hu hv ht, ?_⟩
    · rintro ⟨b, hb⟩
      exact ⟨_, necessary hu ht hb⟩
    · rintro ⟨L, hL⟩
      exact ⟨_, sufficient hu hv ht L hL⟩
    · intro B _ _ j readRoot decode inj fixed orbit roots eval reciprocity r kum van
      have tors (x : A) : p • j x = 0 := by
        rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self,
          zero_smul, map_zero]
      have base (g : G) : g • (p • r) = p • r := by
        have h := tors (v g)
        rw [kum, smul_sub, smul_comm p g] at h
        exact sub_eq_zero.mp h
      constructor
      · obtain ⟨z, hz⟩ := (reciprocity _ base).mp van
        obtain ⟨s, hs⟩ := roots z
        exact ⟨z, s, hz, hs⟩
      intro z s hz hs
      let w := fun i : ZMod p => (t ^ i.val) • s
      let c := fun (g : G) (i : ZMod p) => readRoot (ratio u t s g i)
      have trans (g : G) (i : ZMod p) : g • ((t ^ (i - u g).val) • z) =
          (t ^ i.val) • z := by
        let k := (t ^ i.val)⁻¹ * (g * t ^ (i - u g).val)
        have hk : u k = 0 := by
          have e := hu.2 (t ^ i.val) k
          rw [show t ^ i.val * k = g * t ^ (i - u g).val by simp [k],
            hu.2, upow hu ht, upow hu ht, ZMod.natCast_zmod_val,
            ZMod.natCast_zmod_val, add_sub_cancel] at e
          exact add_left_cancel (e.symm.trans (add_zero _).symm)
        rw [← mul_smul, show g * t ^ (i - u g).val = t ^ i.val * k by simp [k],
          mul_smul, hz.1 k hk]
      have read (g : G) (i : ZMod p) : j (c g i) = g • w (i - u g) - w i := by
        apply decode
        unfold ratio
        rw [smul_sub, smul_comm p g, smul_comm p (t ^ (i - u g).val),
          smul_comm p (t ^ i.val), hs, trans, sub_self]
      have trace (g : G) : ∑ i : ZMod p, c g i = v g := by
        have diff : p • ((∑ i, w i) - r) = 0 := by
          rw [smul_sub, Finset.smul_sum]
          simp only [w, smul_comm p (t ^ _), hs, hz.2, sub_self]
        have h := fixed g (readRoot ((∑ i, w i) - r))
        rw [decode _ diff, smul_sub] at h
        apply inj
        rw [map_sum, kum]
        simp_rw [read]
        rw [Finset.sum_sub_distrib, ← Finset.smul_sum, shiftSum w (u g)]
        linear_combination (norm := abel) h
      suffices hb : Primitive u v (moment u t readRoot s) from
        ⟨read, trace, hb, necessary hu ht hb⟩
      constructor
      · rw [IsLocallyConstant.iff_eventually_eq]
        intro x
        have h : ∀ᶠ y in nhds x, ∀ i : ZMod p, y • w i = x • w i :=
          Filter.eventually_all.mpr fun i =>
            (IsLocallyConstant.iff_eventually_eq _).mp (orbit (w i)) x
        filter_upwards [h, (IsLocallyConstant.iff_eventually_eq _).mp hu.1 x] with y hy he
        have eq (i : ZMod p) : c y i = c x i := by
          apply inj
          rw [read, read, he, hy]
        change -(∑ i : ZMod p, i • c y i) = -(∑ i : ZMod p, i • c x i)
        simp_rw [eq]
      · intro x y
        have coc (i : ZMod p) : c (x * y) i = c y (i - u x) + c x i := by
          apply inj
          rw [map_add, read, ← fixed x (c y (i - u x)), read, read, smul_sub,
            hu.2, ← sub_sub, mul_smul]
          abel
        have shift : ∑ i : ZMod p, i • c y (i - u x) =
            (∑ i : ZMod p, i • c y i) + u x • v y := by
          have e := shiftSum (fun i => (i + u x) • c y i) (u x)
          simp only [sub_add_cancel] at e
          rw [e]
          simp_rw [add_smul, Finset.sum_add_distrib, ← Finset.smul_sum, trace]
        change -(∑ i : ZMod p, i • c y i) - -(∑ i : ZMod p, i • c (x*y) i) +
          -(∑ i : ZMod p, i • c x i) = _
        simp_rw [coc, smul_add, Finset.sum_add_distrib, shift]
        abel
