import OMAStatements.S_mo_334168

open LieAlgebra PolynomialModule
universe u
namespace OMA.X334168
open OMA.S_mo_334168

theorem adTx_single {k : Type u} [Field k] (L : Type u) [LieRing L] [LieAlgebra k L]
    (x y z : L) (n : ℕ) :
    adTxAddY k L x y (ofCoeff k (Finsupp.single n z)) =
      ofCoeff k (Finsupp.single n ⁅y, z⁆ + Finsupp.single (n+1) ⁅x, z⁆) := by
  simp [adTxAddY, coeffLinearEquiv, adLinear]

theorem jac3 {k : Type u} [Field k] [CharP k 3] (L : Type u) [LieRing L] [LieAlgebra k L]
    (x y : L) :
    ∑ i ∈ Finset.Icc 1 (3 - 1), jacobsonSummand k 3 L x y i =
      ⁅y, ⁅y, x⁆⁆ + (2:k)⁻¹ • ⁅x, ⁅y, x⁆⁆ := by
  have h : (adTxAddY k L x y ^ (3 - 1)) (ofCoeff k (Finsupp.single 0 x)) =
      ofCoeff k (Finsupp.single 0 ⁅y, ⁅y, x⁆⁆ + Finsupp.single 1 ⁅x, ⁅y, x⁆⁆) := by
    rw [show 3 - 1 = 2 from rfl, pow_two, Module.End.mul_apply, adTx_single]
    simp only [lie_self, Finsupp.single_zero, add_zero]
    rw [adTx_single]
  have e : Finset.Icc 1 (3 - 1) = {1, 2} := by decide
  rw [e, Finset.sum_pair (by decide)]
  simp only [jacobsonSummand, h, coeff_ofCoeff]
  simp
  

abbrev kk : Type u := ULift.{u} (ZMod 3)
instance : CharP kk.{u} 3 := by
  refine ⟨fun n => ?_⟩
  rw [← ZMod.natCast_eq_zero_iff]  
  constructor
  · intro h; have := congrArg ULift.down h; simpa using this
  · intro h; apply ULift.down_injective; simpa using h

abbrev Γ := Lex (ℤ × ℤ)
abbrev KK : Type u := HahnSeries Γ kk.{u}
example : Finite kk.{u} := inferInstance
instance : CharP KK.{u} 3 :=
  charP_of_injective_algebraMap (algebraMap kk.{u} KK.{u}).injective 3
theorem three_eq : (3 : KK.{u}) = 0 := CharP.cast_eq_zero KK 3


noncomputable def aa : KK.{u} := HahnSeries.single (toLex ((1:ℤ),(0:ℤ))) 1
noncomputable def bb : KK.{u} := HahnSeries.single (toLex ((0:ℤ),(1:ℤ))) 1

def LL : Type u := KK.{u} × KK.{u} × KK.{u}
noncomputable instance : AddCommGroup LL.{u} := inferInstanceAs (AddCommGroup (KK × KK × KK))
noncomputable instance : Module kk.{u} LL.{u} := inferInstanceAs (Module kk (KK × KK × KK))
def c1 (x : LL.{u}) : KK.{u} := Prod.fst (α := KK) (β := KK × KK) x
def c2 (x : LL.{u}) : KK.{u} := (Prod.snd (α := KK) (β := KK × KK) x).1
def c3 (x : LL.{u}) : KK.{u} := (Prod.snd (α := KK) (β := KK × KK) x).2
def mk (p q r : KK.{u}) : LL.{u} := (p, q, r)
@[simp] theorem c1_mk (p q r : KK.{u}) : c1 (mk p q r) = p := rfl
@[simp] theorem c2_mk (p q r : KK.{u}) : c2 (mk p q r) = q := rfl
@[simp] theorem c3_mk (p q r : KK.{u}) : c3 (mk p q r) = r := rfl
@[simp] theorem c1_add (x y : LL.{u}) : c1 (x + y) = c1 x + c1 y := rfl
@[simp] theorem c2_add (x y : LL.{u}) : c2 (x + y) = c2 x + c2 y := rfl
@[simp] theorem c3_add (x y : LL.{u}) : c3 (x + y) = c3 x + c3 y := rfl
@[simp] theorem c1_zero : c1 (0 : LL.{u}) = 0 := rfl
@[simp] theorem c2_zero : c2 (0 : LL.{u}) = 0 := rfl
@[simp] theorem c3_zero : c3 (0 : LL.{u}) = 0 := rfl
@[simp] theorem c1_smul (c : kk.{u}) (x : LL.{u}) : c1 (c • x) = algebraMap kk KK c * c1 x :=
  by rw [← Algebra.smul_def]; rfl
@[simp] theorem c2_smul (c : kk.{u}) (x : LL.{u}) : c2 (c • x) = algebraMap kk KK c * c2 x :=
  by rw [← Algebra.smul_def]; rfl
@[simp] theorem c3_smul (c : kk.{u}) (x : LL.{u}) : c3 (c • x) = algebraMap kk KK c * c3 x :=
  by rw [← Algebra.smul_def]; rfl
theorem LL.ext {x y : LL.{u}} (h1 : c1 x = c1 y) (h2 : c2 x = c2 y) (h3 : c3 x = c3 y) :
    x = y := Prod.ext h1 (Prod.ext h2 h3)

noncomputable instance : Bracket LL.{u} LL.{u} :=
  ⟨fun x y => mk (-bb*(c2 x*c3 y - c3 x*c2 y)) (-aa*(c3 x*c1 y - c1 x*c3 y)) (c1 x*c2 y - c2 x*c1 y)⟩
@[simp] theorem c1_lie (x y : LL.{u}) : c1 ⁅x, y⁆ = -bb*(c2 x*c3 y - c3 x*c2 y) := rfl
@[simp] theorem c2_lie (x y : LL.{u}) : c2 ⁅x, y⁆ = -aa*(c3 x*c1 y - c1 x*c3 y) := rfl
@[simp] theorem c3_lie (x y : LL.{u}) : c3 ⁅x, y⁆ = c1 x*c2 y - c2 x*c1 y := rfl

noncomputable instance : LieRing LL.{u} where
  add_lie := by intros; apply LL.ext <;> simp only [c1_lie, c2_lie, c3_lie, c1_add, c2_add, c3_add, c1_smul, c2_smul, c3_smul, c1_mk, c2_mk, c3_mk, c1_zero, c2_zero, c3_zero] <;> ring
  lie_add := by intros; apply LL.ext <;> simp only [c1_lie, c2_lie, c3_lie, c1_add, c2_add, c3_add, c1_smul, c2_smul, c3_smul, c1_mk, c2_mk, c3_mk, c1_zero, c2_zero, c3_zero] <;> ring
  lie_self := by intros; apply LL.ext <;> simp only [c1_lie, c2_lie, c3_lie, c1_add, c2_add, c3_add, c1_smul, c2_smul, c3_smul, c1_mk, c2_mk, c3_mk, c1_zero, c2_zero, c3_zero] <;> ring
  leibniz_lie := by intros; apply LL.ext <;> simp only [c1_lie, c2_lie, c3_lie, c1_add, c2_add, c3_add, c1_smul, c2_smul, c3_smul, c1_mk, c2_mk, c3_mk, c1_zero, c2_zero, c3_zero] <;> ring

noncomputable instance : LieAlgebra kk.{u} LL.{u} where
  lie_smul := by intros; apply LL.ext <;> simp only [c1_lie, c2_lie, c3_lie, c1_add, c2_add, c3_add, c1_smul, c2_smul, c3_smul, c1_mk, c2_mk, c3_mk, c1_zero, c2_zero, c3_zero] <;> ring

noncomputable def dd (x : LL.{u}) : KK.{u} := aa * c1 x ^ 2 + bb * c2 x ^ 2 - aa * bb * c3 x ^ 2

noncomputable def pp (x : LL.{u}) : LL.{u} := mk (dd x * c1 x) (dd x * c2 x) (dd x * c3 x)

theorem two_inv : (2 : kk.{u})⁻¹ = -1 := by
  apply inv_eq_of_mul_eq_one_right
  have h : (3 : kk.{u}) = 0 := CharP.cast_eq_zero kk 3
  linear_combination -h

noncomputable instance : RestrictedLieAlgebra kk.{u} 3 LL.{u} where
  pOp := pp
  pOp_smul := by intros; apply LL.ext <;> simp only [pp, dd, c1_lie, c2_lie, c3_lie, c1_add, c2_add, c3_add, c1_smul, c2_smul, c3_smul, c1_mk, c2_mk, c3_mk, c1_zero, c2_zero, c3_zero, map_pow] <;> ring
  pOp_ad := by
    intro x; apply LinearMap.ext; intro y
    simp only [pow_succ, pow_zero, one_mul, Module.End.mul_apply, LieAlgebra.ad_apply]
    apply LL.ext <;> simp only [pp, dd, c1_lie, c2_lie, c3_lie, c1_add, c2_add, c3_add, c1_smul, c2_smul, c3_smul, c1_mk, c2_mk, c3_mk, c1_zero, c2_zero, c3_zero, map_pow] <;> ring
  pOp_add := by
    intro x y
    rw [jac3, two_inv]
    apply LL.ext <;> simp only [pp, dd, c1_lie, c2_lie, c3_lie, c1_add, c2_add, c3_add, c1_smul, c2_smul, c3_smul, c1_mk, c2_mk, c3_mk, c1_zero, c2_zero, c3_zero, map_pow, map_neg, map_one]
    · linear_combination ((1)*(aa)*(c1 x)^2*(c1 y) + (1)*(aa)*(c1 x)*(c1 y)^2 + (1)*(bb)*(c1 x)*(c2 x)*(c2 y) + (1)*(bb)*(c2 x)*(c1 y)*(c2 y) + (-1)*(aa)*(bb)*(c1 x)*(c3 x)*(c3 y) + (-1)*(aa)*(bb)*(c3 x)*(c1 y)*(c3 y)) * three_eq
    · linear_combination ((1)*(aa)*(c1 x)*(c2 x)*(c1 y) + (1)*(aa)*(c1 x)*(c1 y)*(c2 y) + (1)*(bb)*(c2 x)^2*(c2 y) + (1)*(bb)*(c2 x)*(c2 y)^2 + (-1)*(aa)*(bb)*(c2 x)*(c3 x)*(c3 y) + (-1)*(aa)*(bb)*(c3 x)*(c2 y)*(c3 y)) * three_eq
    · linear_combination ((1)*(aa)*(c1 x)*(c3 x)*(c1 y) + (1)*(aa)*(c1 x)*(c1 y)*(c3 y) + (1)*(bb)*(c2 x)*(c3 x)*(c2 y) + (1)*(bb)*(c2 x)*(c2 y)*(c3 y) + (-1)*(aa)*(bb)*(c3 x)^2*(c3 y) + (-1)*(aa)*(bb)*(c3 x)*(c3 y)^2) * three_eq

theorem aa_ne : aa.{u} ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
theorem bb_ne : bb.{u} ≠ 0 := HahnSeries.single_ne_zero one_ne_zero

theorem mk_decomp (z : LL.{u}) : z = mk (c1 z) 0 0 + mk 0 (c2 z) 0 + mk 0 0 (c3 z) := by
  apply LL.ext <;> simp

theorem not_abel : ¬ IsLieAbelian LL.{u} := by
  intro h
  have := congrArg c3 (trivial_lie_zero LL LL (mk 1 0 0) (mk 0 1 0))
  simp at this

theorem top_of_e1 (I : LieIdeal kk.{u} LL.{u}) (h : ∀ t : KK.{u}, mk t 0 0 ∈ I) : I = ⊤ := by
  have h3 : ∀ r : KK.{u}, mk 0 0 r ∈ I := by
    intro r
    have e : mk 0 0 r = ⁅mk 0 1 0, mk (-r) 0 0⁆ := by apply LL.ext <;> simp
    rw [e]; exact I.lie_mem (h _)
  have h2 : ∀ r : KK.{u}, mk 0 r 0 ∈ I := by
    intro r
    have e : mk 0 r 0 = ⁅mk 0 0 (-r / aa), mk 1 0 0⁆ := by
      apply LL.ext <;> simp
      field_simp [aa_ne]
    rw [e]; exact I.lie_mem (h _)
  rw [eq_top_iff]
  intro z _
  rw [mk_decomp z]
  exact add_mem (add_mem (h _) (h2 _)) (h3 _)

theorem simple_ideal (I : LieIdeal kk.{u} LL.{u}) (x : LL.{u}) (hx : x ∈ I) (hx0 : x ≠ 0) :
    I = ⊤ := by
  apply top_of_e1
  intro t
  by_cases h2 : c2 x = 0
  · by_cases h3 : c3 x = 0
    · have h1 : c1 x ≠ 0 := by
        intro h1; apply hx0; apply LL.ext <;> simp [h1, h2, h3]
      have e : mk t 0 0 = ⁅mk 0 (t / (bb * c1 x)) 0, ⁅mk 0 1 0, x⁆⁆ := by
        apply LL.ext <;> simp [h2, h3]
        field_simp [bb_ne, h1]
      rw [e]; exact I.lie_mem (I.lie_mem hx)
    · have e : mk t 0 0 = ⁅mk 0 0 (t / (aa * bb * c3 x)), ⁅mk 1 0 0, x⁆⁆ := by
        apply LL.ext <;> simp [h2]
        field_simp [aa_ne, bb_ne, h3]
      rw [e]; exact I.lie_mem (I.lie_mem hx)
  · have e : mk t 0 0 = ⁅mk 0 (-t / (bb * c2 x)) 0, ⁅mk 1 0 0, x⁆⁆ := by
      apply LL.ext <;> simp
      field_simp [bb_ne, h2]
    rw [e]; exact I.lie_mem (I.lie_mem hx)

theorem rsimple : IsRestrictedSimple kk.{u} 3 LL.{u} := by
  refine ⟨not_abel, fun I _ => ?_⟩
  by_cases h : ∃ x ∈ I, x ≠ 0
  · obtain ⟨x, hx, hx0⟩ := h
    exact Or.inr (simple_ideal I x hx hx0)
  · push_neg at h
    exact Or.inl ((LieSubmodule.eq_bot_iff I).2 h)

def par (g : Γ) : ZMod 2 × ZMod 2 := (((ofLex g).1 : ℤ), ((ofLex g).2 : ℤ))

theorem par_add (g h : Γ) : par (g + h) = par g + par h := by
  simp [par, ofLex_add]

theorem par_zero : par 0 = 0 := by simp [par]

def PP (A : Set (ZMod 2 × ZMod 2)) (o : WithTop Γ) : Prop := ∃ g : Γ, o = ↑g ∧ par g ∈ A

theorem orderTop_add_ne {x y : KK.{u}} (h : x.orderTop ≠ y.orderTop) :
    (x + y).orderTop = x.orderTop ∨ (x + y).orderTop = y.orderTop := by
  rcases lt_or_gt_of_ne h with h | h
  · exact Or.inl (HahnSeries.orderTop_add_eq_left h)
  · exact Or.inr (HahnSeries.orderTop_add_eq_right h)

theorem comb {x y : KK.{u}} {A B : Set (ZMod 2 × ZMod 2)} (hAB : Disjoint A B)
    (hx : x = 0 ∨ PP A x.orderTop) (hy : y = 0 ∨ PP B y.orderTop) :
    (x = 0 ∧ y = 0) ∨ PP (A ∪ B) (x + y).orderTop := by
  rcases hx with hx | ⟨gx, hgx, hpx⟩
  · rcases hy with hy | ⟨gy, hgy, hpy⟩
    · exact Or.inl ⟨hx, hy⟩
    · right; refine ⟨gy, by simp [hx, hgy], Or.inr hpy⟩
  · rcases hy with hy | ⟨gy, hgy, hpy⟩
    · right; refine ⟨gx, by simp [hy, hgx], Or.inl hpx⟩
    · right
      have hne : x.orderTop ≠ y.orderTop := by
        rw [hgx, hgy]; intro e
        have : gx = gy := WithTop.coe_injective e
        subst this
        exact Set.disjoint_left.1 hAB hpx hpy
      rcases orderTop_add_ne hne with e | e
      · exact ⟨gx, e.trans hgx, Or.inl hpx⟩
      · exact ⟨gy, e.trans hgy, Or.inr hpy⟩

theorem two_self (a : ZMod 2 × ZMod 2) : a + a = 0 := by
  revert a; decide

theorem term (s : Γ) (u : KK.{u}) :
    HahnSeries.single s (1 : kk.{u}) * u ^ 2 = 0 ∨
      PP {par s} (HahnSeries.single s (1 : kk.{u}) * u ^ 2).orderTop := by
  by_cases hu : u = 0
  · left; simp [hu]
  · right
    obtain ⟨g, hg⟩ : ∃ g : Γ, u.orderTop = ↑g :=
      WithTop.ne_top_iff_exists.1 (fun h => hu (HahnSeries.orderTop_eq_top.1 h)) |>.imp
        fun _ h => h.symm
    refine ⟨s + (g + g), ?_, ?_⟩
    · rw [pow_two, HahnSeries.orderTop_mul, HahnSeries.orderTop_mul,
        HahnSeries.orderTop_single one_ne_zero, hg]
      simp
    · simp [par_add, two_self]

theorem neg_P {x : KK.{u}} {A : Set (ZMod 2 × ZMod 2)} (h : x = 0 ∨ PP A x.orderTop) :
    -x = 0 ∨ PP A (-x).orderTop := by
  rw [HahnSeries.orderTop_neg, neg_eq_zero]; exact h

theorem dd_eq (y : LL.{u}) : dd y =
    HahnSeries.single (toLex ((1:ℤ),(0:ℤ))) (1 : kk.{u}) * c1 y ^ 2 +
    HahnSeries.single (toLex ((0:ℤ),(1:ℤ))) (1 : kk.{u}) * c2 y ^ 2 +
    -(HahnSeries.single (toLex ((1:ℤ),(1:ℤ))) (1 : kk.{u}) * c3 y ^ 2) := by
  have : aa.{u} * bb.{u} = HahnSeries.single (toLex ((1:ℤ),(1:ℤ))) (1 : kk.{u}) := by
    rw [aa, bb, HahnSeries.single_mul_single, one_mul]; rfl
  rw [dd, ← this, aa, bb]; ring

theorem T_zero {s : Γ} {u : KK.{u}} (h : HahnSeries.single s (1 : kk.{u}) * u ^ 2 = 0) :
    u = 0 := by
  rcases mul_eq_zero.1 h with h | h
  · exact absurd h (HahnSeries.single_ne_zero one_ne_zero)
  · exact (pow_eq_zero_iff two_ne_zero).1 h

theorem key (y : LL.{u}) (hy : y ≠ 0) : ∃ g : Γ, (dd y).orderTop = ↑g ∧ g ≠ 0 := by
  have h12 := comb (A := {par (toLex ((1:ℤ),(0:ℤ)))}) (B := {par (toLex ((0:ℤ),(1:ℤ)))})
    (by simp [par]) (term _ (c1 y)) (term _ (c2 y))
  have h12' : (HahnSeries.single (toLex ((1:ℤ),(0:ℤ))) (1 : kk.{u}) * c1 y ^ 2 +
      HahnSeries.single (toLex ((0:ℤ),(1:ℤ))) (1 : kk.{u}) * c2 y ^ 2) = 0 ∨
      PP ({par (toLex ((1:ℤ),(0:ℤ)))} ∪ {par (toLex ((0:ℤ),(1:ℤ)))})
      (HahnSeries.single (toLex ((1:ℤ),(0:ℤ))) (1 : kk.{u}) * c1 y ^ 2 +
      HahnSeries.single (toLex ((0:ℤ),(1:ℤ))) (1 : kk.{u}) * c2 y ^ 2).orderTop := by
    rcases h12 with ⟨a, b⟩ | h
    · left; rw [a, b, add_zero]
    · right; exact h
  have h123 := comb (A := {par (toLex ((1:ℤ),(0:ℤ)))} ∪ {par (toLex ((0:ℤ),(1:ℤ)))})
    (B := {par (toLex ((1:ℤ),(1:ℤ)))}) (by simp [par]) h12' (neg_P (term _ (c3 y)))
  rw [← dd_eq] at h123
  rcases h123 with ⟨h0, h3⟩ | ⟨g, hg, hpg⟩
  · exfalso
    rcases h12 with ⟨a, b⟩ | ⟨g, hg, _⟩
    · apply hy
      apply LL.ext
      · simpa using T_zero a
      · simpa using T_zero b
      · simpa using T_zero (neg_eq_zero.1 h3)
    · rw [h0, HahnSeries.orderTop_zero] at hg
      exact WithTop.top_ne_coe hg
  · refine ⟨g, hg, ?_⟩
    rintro rfl
    revert hpg; simp [par]

theorem dd_pp (y : LL.{u}) : dd (pp y) = dd y * dd y * dd y := by
  simp only [dd, pp, c1_mk, c2_mk, c3_mk]; ring

theorem orderTop_iter (y : LL.{u}) (g : Γ) (hg : (dd y).orderTop = ↑g) (n : ℕ) :
    (dd (pp^[n] y)).orderTop = ↑((3^n : ℕ) • g) := by
  induction n with
  | zero => simpa using hg
  | succ n ih =>
    rw [Function.iterate_succ_apply', dd_pp, HahnSeries.orderTop_mul, HahnSeries.orderTop_mul, ih,
      ← WithTop.coe_add, ← WithTop.coe_add]
    congr 1
    rw [pow_succ, mul_comm, mul_nsmul]
    abel_nf
    exact smul_comm _ _ _

theorem nsmul_inj (g : Γ) (hg : g ≠ 0) (i j : ℕ) (h : (3^i : ℕ) • g = (3^j : ℕ) • g) : i = j := by
  have h1 := congrArg (fun z : Γ => (ofLex z).1) h
  have h2 := congrArg (fun z : Γ => (ofLex z).2) h
  simp at h1 h2
  rcases h1 with h1 | h1
  · exact h1
  rcases h2 with h2 | h2
  · exact h2
  exact absurd (show ofLex g = 0 from Prod.ext h1 h2) hg

theorem nonalg (x : LL.{u}) (hx : x ≠ 0) : ¬ IsPAlgebraic kk.{u} 3 LL.{u} x := by
  intro hfin
  obtain ⟨g, hg, hg0⟩ := key x hx
  unfold IsPAlgebraic at hfin
  change Module.Finite kk (Submodule.span kk (Set.range fun n : ℕ => pp^[n] x)) at hfin
  have := Module.finite_of_finite kk (M := ↥(Submodule.span kk (Set.range fun n : ℕ => pp^[n] x)))
  obtain ⟨i, j, hij, he⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun n : ℕ => (⟨pp^[n] x, Submodule.subset_span ⟨n, rfl⟩⟩ :
      ↥(Submodule.span kk (Set.range fun n : ℕ => pp^[n] x))))
  have := congrArg (fun z : ↥(Submodule.span kk (Set.range fun n : ℕ => pp^[n] x)) =>
    (dd z.1).orderTop) he
  simp only at this
  rw [orderTop_iter x g hg, orderTop_iter x g hg] at this
  exact hij (nsmul_inj g hg0 i j (WithTop.coe_injective this))

end OMA.X334168

theorem OMA.solution : type_of% @OMA.S_mo_334168.main :=
  ⟨OMA.X334168.kk, inferInstance, 3, inferInstance, Nat.prime_three, OMA.X334168.LL,
    inferInstance, inferInstance, inferInstance, OMA.X334168.rsimple, OMA.X334168.nonalg⟩
