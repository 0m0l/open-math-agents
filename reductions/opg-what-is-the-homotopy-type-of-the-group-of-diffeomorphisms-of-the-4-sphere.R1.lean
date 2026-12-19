import OMAStatements.S_opg_what_is_the_homotopy_type_of_the_group_of_diffeomorphisms_of_the_4_sphere
import Mathlib

/-!
# From rational one-cycles to pointwise powers of a disk loop

The chain group below uses parametrized paths. We divide by the constant
paths and the oriented boundaries of continuous squares. The first input
asks for a finite cycle in the identity component outside this rational
span. The second is a joint continuity assertion for composing two arcs.

Subdivision, reversal and the product formula all follow from explicit
squares. Closing each edge by auxiliary paths gives based loops. The
auxiliary terms cancel in the sum, so one loop survives in the quotient.
-/

namespace OMA.R_opg_what_is_the_homotopy_type_of_the_group_of_diffeomorphisms_of_the_4_sphere_R1

open OMA.S_opg_what_is_the_homotopy_type_of_the_group_of_diffeomorphisms_of_the_4_sphere

noncomputable section

/-- A cycle with no rational filling by squares, with connecting arcs to
the identity at its vertices. The permutation records the end vertices. -/
def H1 : Prop :=
  ∃ (m : ℕ) (e : Equiv.Perm (Fin m))
    (p a : Fin m → Interval → RelativeDiffeomorphism),
    (∀ i, IsContinuousFamily (p i)) ∧ (∀ i, IsContinuousFamily (a i)) ∧
    (∀ i, (a i 0).equiv = Equiv.refl Space) ∧
    (∀ i, a i 1 = p i 0) ∧ (∀ i, p i 1 = p (e i) 0) ∧
    let E := fun f : Interval → RelativeDiffeomorphism => Finsupp.single f (1 : ℚ)
    (∑ i, E (p i)) ∉ Submodule.span ℚ
      ({v | ∃ x, v = E (fun _ => x)} ∪
       {v | ∃ H : Interval × Interval → RelativeDiffeomorphism, IsContinuousFamily H ∧
         v = E (fun t => H (t, 0)) + E (fun t => H (1, t)) -
           E (fun t => H (0, t)) - E (fun t => H (t, 1))})

/-- Composition on independent parameters preserves joint continuity
of all spatial derivatives. -/
def H2 : Prop :=
  ∀ p q : Interval → RelativeDiffeomorphism, IsContinuousFamily p → IsContinuousFamily q →
    ∃ H : Interval × Interval → RelativeDiffeomorphism, IsContinuousFamily H ∧
      ∀ s t : Interval, ∀ x : Space, (H (s, t)).equiv x = (p s).equiv ((q t).equiv x)

section Paths

private abbrev D := RelativeDiffeomorphism
private abbrev Arc := Interval → D
private abbrev Chains := Arc →₀ ℚ
private def edge (p : Arc) : Chains := Finsupp.single p 1
private def rel : Submodule ℚ Chains := Submodule.span ℚ
  ({v | ∃ x, v = edge (fun _ => x)} ∪
   {v | ∃ H : Interval × Interval → D, IsContinuousFamily H ∧
     v = edge (fun t => H (t, 0)) + edge (fun t => H (1, t)) -
       edge (fun t => H (0, t)) - edge (fun t => H (t, 1))})

private def cl (p : Arc) : Chains ⧸ rel := rel.mkQ (edge p)

private lemma const_zero (x : D) : cl (fun _ => x) = 0 :=
  (Submodule.Quotient.mk_eq_zero rel).mpr (Submodule.subset_span (.inl ⟨x, rfl⟩))

private lemma square {H : Interval × Interval → D} (h : IsContinuousFamily H) :
    cl (fun t => H (t, 0)) + cl (fun t => H (1, t)) =
      cl (fun t => H (0, t)) + cl (fun t => H (t, 1)) := by
  rw [← sub_eq_iff_eq_add', ← sub_eq_zero]
  unfold cl
  rw [← map_add, ← map_sub, ← map_sub]
  exact (Submodule.Quotient.mk_eq_zero rel).mpr (Submodule.subset_span (.inr ⟨H, h, rfl⟩))

private lemma extD {x y : D} (h : x.equiv = y.equiv) : x = y := by
  cases x
  cases y
  congr

private lemma pull {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {p : X → D} (hp : IsContinuousFamily p) {f : Y → X} (hf : Continuous f) :
    IsContinuousFamily (fun y => p (f y)) :=
  fun k => (hp k).comp ((hf.comp continuous_fst).prodMk continuous_snd)

private def fstHalf (t : Interval) : Interval :=
  ⟨t.val / 2, by constructor <;> linarith [t.property.1, t.property.2]⟩

private def sndHalf (t : Interval) : Interval :=
  ⟨(1 + t.val) / 2, by constructor <;> linarith [t.property.1, t.property.2]⟩

private def leftArg (t : Interval) : Interval :=
  ⟨min (2 * t.val) 1, le_min (by linarith [t.property.1]) zero_le_one, min_le_right _ _⟩

private def rightArg (t : Interval) : Interval :=
  ⟨max (2 * t.val - 1) 0, le_max_right _ _, max_le (by linarith [t.property.2]) zero_le_one⟩

private def joinArc (p q : Arc) : Arc :=
  fun t => if 2 * t.val ≤ 1 then p (leftArg t) else q (rightArg t)

private lemma join_cts {p q : Arc} (hp : IsContinuousFamily p) (hq : IsContinuousFamily q)
    (h : p 1 = q 0) : IsContinuousFamily (joinArc p q) := by
  have hl : Continuous leftArg := by unfold leftArg; fun_prop
  have hr : Continuous rightArg := by unfold rightArg; fun_prop
  intro k
  have hc := Continuous.if_le (pull hp hl k) (pull hq hr k)
    (show Continuous (fun x : Interval × Disk => 2 * x.1.val) by fun_prop)
    (continuous_const (y := (1 : ℝ))) (by
      intro x hx
      have a : leftArg x.1 = 1 := Subtype.ext (by change min (2 * x.1.val) 1 = 1; rw [hx, min_self])
      have b : rightArg x.1 = 0 := Subtype.ext (by change max (2 * x.1.val - 1) 0 = 0; rw [hx, sub_self, max_self])
      simp only [a, b, h])
  refine hc.congr ?_
  intro x
  unfold joinArc
  split <;> rfl

private lemma join_fst (p q : Arc) (t : Interval) : joinArc p q (fstHalf t) = p t := by
  have a : 2 * (fstHalf t).val = t.val := by change 2 * (t.val / 2) = _; ring
  have b : leftArg (fstHalf t) = t := Subtype.ext (by
    change min (2 * (fstHalf t).val) 1 = _
    rw [a, min_eq_left t.property.2])
  simp only [joinArc, a, if_pos t.property.2, b]

private lemma join_snd {p q : Arc} (h : p 1 = q 0) (t : Interval) :
    joinArc p q (sndHalf t) = q t := by
  have a : 2 * (sndHalf t).val = 1 + t.val := by change 2 * ((1 + t.val) / 2) = _; ring
  unfold joinArc
  split
  next ht =>
    have b : leftArg (sndHalf t) = 1 := Subtype.ext (by
      change min (2 * (sndHalf t).val) 1 = 1
      exact min_eq_right (by linarith [t.property.1]))
    have c : t = 0 := Subtype.ext (by change t.val = 0; linarith [t.property.1])
    rw [b, h, c]
  next =>
    congr 1
    apply Subtype.ext
    change max (2 * (sndHalf t).val - 1) 0 = t.val
    rw [a, add_sub_cancel_left, max_eq_left t.property.1]

private lemma endpoints (p q : Arc) : joinArc p q 0 = p 0 ∧ joinArc p q 1 = q 1 := by
  have a : fstHalf 0 = 0 := Subtype.ext (by change (0 : ℝ) / 2 = 0; norm_num)
  refine ⟨by simpa only [a] using join_fst p q 0, ?_⟩
  have b : rightArg 1 = 1 := Subtype.ext (by change max (2 * (1 : ℝ) - 1) 0 = 1; norm_num)
  rw [joinArc, if_neg (by change ¬ 2 * (1 : ℝ) ≤ 1; norm_num), b]

private lemma join_class {p q : Arc} (hp : IsContinuousFamily p) (hq : IsContinuousFamily q)
    (h : p 1 = q 0) : cl (joinArc p q) = cl p + cl q := by
  have cs : Continuous sndHalf := by unfold sndHalf; fun_prop
  have a (t : Interval) : t * sndHalf 0 = fstHalf t := by
    apply Subtype.ext
    change t.val * ((1 + (0 : ℝ)) / 2) = t.val / 2
    ring
  have b : sndHalf 1 = 1 := Subtype.ext (by change (1 + (1 : ℝ)) / 2 = 1; norm_num)
  have eq := square (pull (join_cts hp hq h)
    (show Continuous (fun x : Interval × Interval => x.1 * sndHalf x.2) by fun_prop))
  simpa only [a, b, one_mul, zero_mul, mul_one, join_fst, join_snd h, const_zero,
    zero_add] using eq.symm

private lemma rev_class {p : Arc} (hp : IsContinuousFamily p) :
    cl (fun t => p (unitInterval.symm t)) = -cl p := by
  have eq := square (pull hp (show Continuous
    (fun x : Interval × Interval => x.1 * unitInterval.symm x.2) by fun_prop))
  simp only [unitInterval.symm_zero, unitInterval.symm_one, mul_zero, zero_mul, mul_one,
    one_mul, const_zero, zero_add] at eq
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact eq)

private lemma survivor (cycle : H1) :
    ∃ p : Arc, IsContinuousFamily p ∧ (p 0).equiv = Equiv.refl Space ∧
      (p 1).equiv = Equiv.refl Space ∧ cl p ≠ 0 := by
  obtain ⟨m, e, p, a, hp, ha, base, start, finish, hn⟩ := cycle
  by_contra! van
  have diff (i : Fin m) : cl (p i) = cl (a (e i)) - cl (a i) := by
    let q := fun t => a (e i) (unitInterval.symm t)
    have hq : IsContinuousFamily q := pull (ha _) unitInterval.continuous_symm
    let b := joinArc (a i) (p i)
    have hb : IsContinuousFamily b := join_cts (ha i) (hp i) (start i)
    have he : b 1 = q 0 := by
      rw [show b 1 = p i 1 from (endpoints _ _).2, finish, ← start]
      simp [q]
    have hv := van (joinArc b q) (join_cts hb hq he)
      (by rw [(endpoints _ _).1, show b 0 = a i 0 from (endpoints _ _).1, base])
      (by rw [(endpoints _ _).2]; simp [q, base])
    rw [join_class hb hq he, join_class (ha i) (hp i) (start i), rev_class (ha (e i))] at hv
    exact eq_sub_iff_add_eq.mpr (by rw [add_comm]; exact sub_eq_zero.mp (by rwa [sub_eq_add_neg]))
  apply hn
  change (∑ i, edge (p i)) ∈ rel
  rw [← Submodule.Quotient.mk_eq_zero]
  change rel.mkQ (∑ i, edge (p i)) = 0
  rw [map_sum]
  change (∑ i, cl (p i)) = 0
  simp_rw [diff]
  rw [Finset.sum_sub_distrib, Equiv.sum_comp e (fun i => cl (a i)), sub_self]

/-- The triangle (s,t) ↦ (s t,t) relates the diagonal product to
the two coordinate edges without concatenating the input loops. -/
private lemma powers (compose : H2) {p : Arc} (hp : IsContinuousFamily p)
    (h0 : (p 0).equiv = Equiv.refl Space) (h1 : (p 1).equiv = Equiv.refl Space)
    (n : ℕ) :
    ∃ q : Arc, IsContinuousFamily q ∧
      (∀ t x, (q t).equiv x = (((p t).equiv : Space → Space)^[n]) x) ∧
      cl q = n • cl p := by
  induction n with
  | zero =>
    refine ⟨fun _ => p 0, pull hp (continuous_const (y := (0 : Interval))), ?_, ?_⟩
    · intro t x
      rw [h0]
      rfl
    · rw [const_zero, zero_smul]
  | succ n ih =>
    obtain ⟨q, hq, hpow, hcl⟩ := ih
    obtain ⟨G, hG, act⟩ := compose p q hp hq
    refine ⟨fun t => G (t, t), pull hG (continuous_id.prodMk continuous_id), ?_, ?_⟩
    · intro t x
      rw [act, hpow, Function.iterate_succ_apply']
    have left (t : Interval) : G (0, t) = q t := by
      apply extD
      ext x
      rw [act, h0]
      rfl
    have top (t : Interval) : G (t, 1) = p t := by
      apply extD
      ext x
      rw [act, hpow, h1]
      simp
    have eq := square (pull hG (show Continuous
      (fun x : Interval × Interval => (x.1 * x.2, x.2)) by fun_prop))
    simpa only [mul_zero, zero_mul, one_mul, mul_one, left, top, const_zero, zero_add,
      hcl, succ_nsmul] using eq

end Paths

theorem main : H1 → H2 →
    type_of% @OMA.S_opg_what_is_the_homotopy_type_of_the_group_of_diffeomorphisms_of_the_4_sphere.main := by
  intro cycle compose
  obtain ⟨p, hp, h0, h1, hne⟩ := survivor cycle
  refine ⟨p, hp, h0, h1, ?_⟩
  intro n hn contract
  obtain ⟨q, -, hpow, hcl⟩ := powers compose hp h0 h1 n
  obtain ⟨H, hc, bot, top, ends⟩ := contract
  have hleft (t : Interval) : H (0, t) = q t :=
    extD (Equiv.ext fun x => (bot t x).trans (hpow t x).symm)
  have hright (t : Interval) : H (1, t) = p 0 := extD ((top t).trans h0.symm)
  have hbot (s : Interval) : H (s, 0) = p 0 := extD ((ends s).1.trans h0.symm)
  have htop (s : Interval) : H (s, 1) = p 0 := extD ((ends s).2.trans h0.symm)
  have eq := square hc
  simp only [hleft, hright, hbot, htop, const_zero, add_zero, hcl] at eq
  rw [← Nat.cast_smul_eq_nsmul ℚ] at eq
  exact hne ((smul_eq_zero.mp eq.symm).resolve_left (by positivity))

end

end OMA.R_opg_what_is_the_homotopy_type_of_the_group_of_diffeomorphisms_of_the_4_sphere_R1
