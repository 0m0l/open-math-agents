import OMAStatements.S_mo_163629
import Mathlib

/-!
Use anticommutation and the product rule to expand the bracket.
Apply the two image conditions to correct representatives. Compute
the exterior identities in coordinates and expand the Poisson formula.
-/

open OMA.S_mo_163629 in
theorem OMA.solution : type_of% @OMA.S_mo_163629.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro V A
    let _ : Add V := ⟨A.grp.add⟩
    let _ : Zero V := ⟨A.grp.zero⟩
    let _ : Neg V := ⟨A.grp.neg⟩
    let _ : AddCommGroup V := {
      add := A.grp.add
      neg := A.grp.neg
      zero := A.grp.zero
      add_assoc := A.grp.add_assoc
      add_comm := A.grp.add_comm
      zero_add := A.grp.zero_add
      add_zero := fun x => (A.grp.add_comm _ _).trans (A.grp.zero_add x)
      neg_add_cancel := fun x => (A.grp.add_comm _ _).trans (A.grp.add_neg x)
      nsmul := nsmulRec
      zsmul := zsmulRec }
    have ha : A.grp.add = (· + ·) := rfl
    have hn : A.grp.neg = Neg.neg := rfl
    have hz : A.grp.zero = 0 := rfl
    have aux (f : V → V) (hf : ∀ x y, f (x + y) = f x + f y) :
        f 0 = 0 ∧ ∀ x, f (-x) = -f x := by
      let F : V →+ V := AddMonoidHom.mk' f hf
      exact ⟨map_zero F, map_neg F⟩
    obtain ⟨_, dn⟩ := aux A.d A.d_add
    obtain ⟨sz, _⟩ := aux A.dStar A.dStar_add
    have ac (x : V) : A.d (A.dStar x) = -A.dStar (A.d x) :=
      eq_neg_of_add_eq_zero_left (A.anticomm x)
    have da (x y : V) : A.d (x + y) = A.d x + A.d y := A.d_add x y
    have sa (x y : V) : A.dStar (x + y) = A.dStar x + A.dStar y := A.dStar_add x y
    have wl (x y : V) : A.wedge (-x) y = -A.wedge x y :=
      (aux (fun t => A.wedge t y) (fun u v => A.wedge_add_left u v y)).2 x
    have wr (x y : V) : A.wedge x (-y) = -A.wedge x y :=
      (aux (A.wedge x) (A.wedge_add_right x)).2 y
    have tz := (aux A.tau A.tau_add).1
    have der (x y : V) : A.d (bvBracket A x y) =
        -(bvBracket A (A.d x) y + bvBracket A (A.tau x) (A.d y)) := by
      simp only [bvBracket, abSub, ha, hn, da, dn, ac, A.d_wedge, sa,
        A.tau_d, A.tau_inv, A.tau_dStar, wl, wr]
      abel
    have wz (x : V) : A.wedge 0 x = 0 := A.wedge_zero_left x
    have zw (x : V) : A.wedge x 0 = 0 := A.wedge_zero_right x
    have bz (x : V) : bvBracket A x 0 = 0 := by
      simp [bvBracket, abSub, ha, hn, sz, zw]
    refine ⟨der, ?_, ?_, ?_⟩
    · intro x y hx hy
      rw [der, hx, hy, hz, bz]
      simp [bvBracket, abSub, ha, hn, sz, tz, wz]
    · intro c y hy
      rw [hn, dn, der, hy, hz, bz, add_zero, neg_neg]
    · intro h x y hx hy
      have corr (t : V) (ht : A.d t = 0) : ∃ u, A.dStar t = A.d (A.dStar u) :=
        h _ (by rw [ac, ht, sz, neg_zero, hz]) ⟨t, rfl⟩
      obtain ⟨u, hu⟩ := corr x hx
      obtain ⟨v, hv⟩ := corr y hy
      obtain ⟨w, hw⟩ := corr (A.wedge x y) (by
        rw [A.d_wedge, hx, hy, hz, wz, zw]
        exact zero_add (0 : V))
      refine ⟨A.dStar w + -A.wedge (A.dStar u) y + -A.wedge x (A.dStar v), ?_⟩
      simp [bvBracket, abSub, hw, hu, hv, ha, hn, da, dn, A.d_wedge, hx, hy, hz, wz, zw]
  · intro V A h
    let _ : Add V := ⟨A.grp.add⟩
    let _ : Zero V := ⟨A.grp.zero⟩
    let _ : Neg V := ⟨A.grp.neg⟩
    let _ : AddCommGroup V := {
      add := A.grp.add
      neg := A.grp.neg
      zero := A.grp.zero
      add_assoc := A.grp.add_assoc
      add_comm := A.grp.add_comm
      zero_add := A.grp.zero_add
      add_zero := fun x => (A.grp.add_comm _ _).trans (A.grp.zero_add x)
      neg_add_cancel := fun x => (A.grp.add_comm _ _).trans (A.grp.add_neg x)
      nsmul := nsmulRec
      zsmul := zsmulRec }
    have ha : A.grp.add = (· + ·) := rfl
    have hz : A.grp.zero = 0 := rfl
    have aux (f : V → V) (hf : ∀ x y, f (x + y) = f x + f y) :
        f 0 = 0 ∧ ∀ x, f (-x) = -f x := by
      let F : V →+ V := AddMonoidHom.mk' f hf
      exact ⟨map_zero F, map_neg F⟩
    obtain ⟨_, dn⟩ := aux A.d A.d_add
    obtain ⟨sz, _⟩ := aux A.dStar A.dStar_add
    have ac (x : V) : A.d (A.dStar x) = -A.dStar (A.d x) :=
      eq_neg_of_add_eq_zero_left (A.anticomm x)
    have da (x y : V) : A.d (x + y) = A.d x + A.d y := A.d_add x y
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨z, hz'⟩ := h.2 (A.dStar x) (by rw [ac, hx, hz, sz, neg_zero]) ⟨x, rfl⟩
      refine ⟨x + A.d z, ⟨?_, ?_⟩, z, ?_⟩
      · rw [da, hx, A.d_sq, hz, zero_add]
      · change A.dStar (A.grp.add x (A.d z)) = _
        rw [A.dStar_add, hz']
        exact A.anticomm z
      · change x + A.d z + -x = _
        abel
    · intro x hx
      exact ⟨h.1 x hx.2, fun ⟨z, e⟩ => ⟨A.dStar z, e⟩⟩
    · rintro _ hx ⟨u, v, rfl⟩
      rw [A.d_add, A.d_sq, A.grp.zero_add] at hx
      obtain ⟨z, e⟩ := h.2 _ hx ⟨v, rfl⟩
      exact ⟨A.grp.add u (A.dStar z), by rw [e, A.d_add]⟩
    · intro w hw
      have he : A.dStar (A.d w) = A.grp.zero := by
        have ht := A.anticomm w
        rwa [hw, A.grp.zero_add] at ht
      obtain ⟨z, e⟩ := h.1 _ he ⟨w, rfl⟩
      refine ⟨w + -A.dStar z, ?_, z, ?_⟩
      · rw [da, dn, e, hz, add_neg_cancel]
      · change w + -(w + -A.dStar z) = _
        abel
  · refine ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ?_, ?_, ⟨rfl, rfl, ?_, ?_⟩, rfl, rfl, rfl⟩
    · intro a
      simp [Form4.sub, Form4.wedge, omega1, lambda1, Form4.weightH]
      omega
    · intro a
      simp [dKT, dStar1, lambda1, Form4.add, Form4.sub, Form4.zero]
    · intro e
      exact absurd (congrArg Form4.e12 e) (by decide)
    · intro a _
      simp [dKT, dStar1, lambda1, Form4.sub, Form4.zero]
  · intro R D c
    let _ : Add R := ⟨D.ring.add⟩
    let _ : Neg R := ⟨D.ring.neg⟩
    let _ : Mul R := ⟨D.ring.mul⟩
    let _ : Zero R := ⟨D.ring.zero⟩
    let _ : One R := ⟨D.ring.one⟩
    let _ : CommRing R := CommRing.ofMinimalAxioms D.ring.add_assoc D.ring.zero_add
      (fun x => (D.ring.add_comm _ _).trans (D.ring.add_neg x))
      D.ring.mul_assoc D.ring.mul_comm D.ring.one_mul D.ring.left_distrib
    have ha : D.ring.add = (· + ·) := rfl
    have hm : D.ring.mul = (· * ·) := rfl
    have hn : D.ring.neg = Neg.neg := rfl
    have hz : D.ring.zero = 0 := rfl
    have ho : D.ring.one = 1 := rfl
    have diff (L : R → R) (a : ∀ x y, L (x + y) = L x + L y)
        (m : ∀ x y, L (x * y) = L x * y + x * L y) :
        (∀ x, L (-x) = -L x) ∧ (∀ x y, L (x + y) = L x + L y) ∧
        (∀ x y, L (x * y) = L x * y + x * L y) :=
      ⟨map_neg (AddMonoidHom.mk' L a), a, m⟩
    obtain ⟨qn, qa, qm⟩ := diff D.Dq D.Dq_add D.Dq_mul
    obtain ⟨pn, pa, pm⟩ := diff D.Dp D.Dp_add D.Dp_mul
    have form (t f g : R) : poissonFromDGBV D t f g =
        t * (D.Dq f * D.Dp g + -(D.Dp f * D.Dq g)) := by
      simp only [poissonFromDGBV, darbouxDStar, DarbouxForm.sub, darbouxD, darbouxLambda,
        DarbouxForm.smul, DarbouxForm.ofFn, crSub, qm, pm, D.comm_deriv, ha, hm, hn, hz]
      ring
    have qp (t : R) : poissonFromDGBV D t D.q D.p = t := by
      simp [form, D.Dq_q, D.Dp_p, D.Dq_p, D.Dp_q, hz, ho]
    refine ⟨form c, ?_, ?_, ?_, qp c, ?_⟩
    · intro f g
      rw [form, form, hn]
      ring
    · intro f g h
      simp only [form, qm, pm, hm, ha]
      ring
    · intro hq hp f g h
      simp only [form, qn, qa, qm, pn, pa, pm, D.comm_deriv, hq, hp, ha, hz]
      ring
    · intro t h
      rw [← qp c, ← qp t]
      unfold poissonFromDGBV
      rw [h]
  · intro F A B V K D
    have ev (L : TensorContraction D K) (f g : F) :
        minusDStarAt D L (D.mul f (D.df g)) =
          L.bivector (D.value (D.df f)) (D.value (D.df g)) := by
      rw [minusDStarAt, D.leibniz, D.d_sq, D.scale_zero, D.add_zero, L.wedge_eval]
    refine ⟨ev, ?_⟩
    intro L M h u v
    obtain ⟨f, rfl⟩ := D.exactAt u
    obtain ⟨g, rfl⟩ := D.exactAt v
    rw [← ev, ← ev, h]
