import OMAStatements.S_mo_451883
import Mathlib

open OMA.S_mo_451883
open scoped BigOperators

namespace OMA.P_mo_451883

theorem obstruction {G A E R : Type} [Group G] [AddCommGroup A] [Group E] [Group R]
    (α : G → A → A) (β : G → E → E) (γ : G → R → R)
    (ι : A → E) (π : E → R) (s : R → E)
    (ext : IsEquivExt α β γ ι π) (spl : IsSplitting π s) :
    ∃ (ρ : R → A → A) (c : G → R → A),
      (∀ r a, ι (ρ r a) = s r * ι a * (s r)⁻¹) ∧
      (∀ h r, ι (c h r) = β h (s r) * (s (γ h r))⁻¹) ∧
      IsAddGroupAct ρ ∧
      (∀ h r t, c h (r * t) = c h r + ρ (γ h r) (c h t)) ∧
      (∀ h k r, c (h * k) r = α h (c k r) + c h (γ k r)) ∧
      ((∃ s', IsEquivSplitting β γ π s') ↔
        ∃ d, IsOneCocycle ρ d ∧ ∀ h r, c h r = d (γ h r) - α h (d r)) := by
  classical
  obtain ⟨_, ⟨_, βmul, βmap⟩, ⟨_, γmul, γmap⟩, iadd, iinj, pmul, ker, ieq, peq⟩ := ext
  let p := MonoidHom.mk' π pmul
  let u := MonoidHom.mk' s spl.1
  have ik (a : A) : π (ι a) = 1 := (ker _).2 ⟨a, rfl⟩
  have lift (x : E) (r : R) (hx : π x = r) : ∃ a, ι a = x * (s r)⁻¹ := by
    apply (ker _).1
    change p (x * (s r)⁻¹) = 1
    rw [map_mul, map_inv]
    change π x * (π (s r))⁻¹ = 1
    rw [hx, spl.2, mul_inv_cancel]
  choose ρ hρ using fun r a => lift (s r * ι a) r (by rw [pmul, spl.2, ik, mul_one])
  choose c hc using fun h r => lift (β h (s r)) (γ h r) (by rw [peq, spl.2])
  let form (a : A) (r : R) := ι a * s r
  have inj (a b : A) (r : R) (h : form a r = form b r) : a = b :=
    iinj _ _ (mul_right_cancel h)
  have proj (a : A) (r : R) : π (form a r) = r := by
    simp [form, pmul, ik, spl.2]
  have fm (a b : A) (r t : R) :
      form a r * form b t = form (a + ρ r b) (r * t) := by
    dsimp [form]
    rw [iadd, hρ, spl.1]
    group
  have cf (h : G) (r : R) : β h (s r) = form (c h r) (γ h r) := by
    dsimp [form]
    rw [hc]
    group
  have fe (h : G) (a : A) (r : R) :
      β h (form a r) = form (α h a + c h r) (γ h r) := by
    change β h (ι a * s r) = _
    rw [βmap, ← ieq, cf]
    simp [form, iadd, mul_assoc]
  refine ⟨ρ, c, hρ, hc, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro a
    apply iinj
    have sone : s 1 = 1 := u.map_one
    simp [hρ, sone]
  · intro r t a
    apply iinj
    rw [hρ, hρ, hρ, spl.1]
    group
  · intro r a b
    apply iinj
    rw [iadd, hρ, hρ, hρ, iadd]
    group
  · intro h r t
    apply inj _ _ (γ h (r * t))
    rw [← cf, spl.1, βmap, cf, cf, fm, γmap]
  · intro h k r
    apply inj _ _ (γ (h * k) r)
    rw [← cf, βmul, cf k r, fe, ← γmul]
  · constructor
    · rintro ⟨v, hv, he⟩
      choose d hd using fun r => lift (v r) r (hv.2 r)
      have df (r : R) : form (d r) r = v r := by
        dsimp [form]
        rw [hd]
        group
      refine ⟨d, ?_, ?_⟩
      · intro r t
        apply inj _ _ (r * t)
        rw [df, hv.1, ← df r, ← df t, fm]
      · intro h r
        apply eq_sub_iff_add_eq.mpr
        rw [add_comm]
        apply inj _ _ (γ h r)
        rw [← fe, df, df, he]
    · rintro ⟨d, hd, he⟩
      refine ⟨fun r => form (d r) r, ⟨?_, fun r => proj _ r⟩, ?_⟩
      · intro r t
        dsimp
        rw [fm, hd]
      · intro h r
        dsimp
        rw [fe, he]
        congr 1
        abel

theorem average {G A R : Type} [Group G] [Fintype G] [AddCommGroup A] [Group R]
    {α : G → A → A} {γ : G → R → R} {ρ : R → A → A} {c : G → R → A}
    (ha : IsAddGroupAct α) (hr : IsGroupAct γ) (hρ : IsAddGroupAct ρ)
    (cr : ∀ h r t, c h (r * t) = c h r + ρ (γ h r) (c h t))
    (cg : ∀ h k r, c (h * k) r = α h (c k r) + c h (γ k r))
    (divG : A → A) (hd : ∀ a : A, Fintype.card G • divG a = a)
    (hi : ∀ a : A, divG (Fintype.card G • a) = a) :
    ∃ d, IsOneCocycle ρ d ∧ ∀ h r, c h r = d (γ h r) - α h (d r) := by
  classical
  let b (g : G) (r : R) := c g (γ g⁻¹ r)
  let S (r : R) := ∑ g, b g r
  let aHom (h : G) := AddMonoidHom.mk' (α h) (ha.2.2 h)
  let rHom (r : R) := AddMonoidHom.mk' (ρ r) (hρ.2.2 r)
  have cancel (g : G) (r : R) : γ g (γ g⁻¹ r) = r := by
    rw [← hr.2.1, mul_inv_cancel, hr.1]
  have bm (g : G) (r t : R) : b g (r * t) = b g r + ρ r (b g t) := by
    simp only [b, hr.2.2, cr, cancel]
  have sm (r t : R) : S (r * t) = S r + rHom r (S t) := by
    simp only [S, bm, Finset.sum_add_distrib, map_sum]
    rfl
  have be (h g : G) (r : R) :
      b (h * g) (γ h r) = aHom h (b g r) + c h r := by
    have he : γ (h * g)⁻¹ (γ h r) = γ g⁻¹ r := by
      rw [← hr.2.1]
      congr 1
      group
    simp only [b, he, cg, cancel]
    rfl
  have se (h : G) (r : R) : S (γ h r) = aHom h (S r) + Fintype.card G • c h r := by
    calc
      S (γ h r) = ∑ g, b (h * g) (γ h r) :=
        (Equiv.sum_comp (Equiv.mulLeft h) (fun g => b g (γ h r))).symm
      _ = _ := by simp [be, S, Finset.sum_add_distrib, map_sum]
  have ni : Function.Injective (fun a : A => Fintype.card G • a) := fun a b hab => by
    simpa only [hi] using congrArg divG hab
  refine ⟨fun r => divG (S r), ?_, ?_⟩
  · intro r t
    apply ni
    change Fintype.card G • divG (S (r * t)) =
      Fintype.card G • (divG (S r) + rHom r (divG (S t)))
    rw [nsmul_add, ← map_nsmul, hd, hd, hd, sm]
  · intro h r
    apply eq_sub_iff_add_eq.mpr
    apply ni
    change Fintype.card G • (c h r + aHom h (divG (S r))) =
      Fintype.card G • divG (S (γ h r))
    rw [nsmul_add, ← map_nsmul, hd, hd, se, add_comm]

abbrev C := Multiplicative (ZMod 2)
abbrev X := Multiplicative (ZMod 2 × ZMod 2)

def shear (g : C) (x : X) : X :=
  Multiplicative.ofAdd (x.toAdd.1 + g.toAdd * x.toAdd.2, x.toAdd.2)

def includeA (a : ZMod 2) : X := Multiplicative.ofAdd (a, 0)
def projectR (x : X) : C := Multiplicative.ofAdd x.toAdd.2
def sectionR (r : C) : X := Multiplicative.ofAdd (0, r.toAdd)

end OMA.P_mo_451883

open OMA.P_mo_451883

theorem OMA.solution : type_of% @OMA.S_mo_451883.main := by
  refine ⟨@obstruction, ?_, ?_⟩
  · intro G A E R _ _ _ _ _ α β γ ι π s ext spl hdiv
    obtain ⟨divG, hd, hi⟩ := hdiv
    obtain ⟨ρ, c, _, _, hρ, cr, cg, iff⟩ := obstruction α β γ ι π s ext spl
    exact iff.mpr (average ext.1 ext.2.2.1 hρ cr cg divG hd hi)
  · refine ⟨C, ZMod 2, X, C, inferInstance, inferInstance, inferInstance, inferInstance,
        (fun _ a => a), shear, (fun _ r => r), includeA, projectR, ?_, ?_, ?_⟩
    · refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals decide +kernel
    · refine ⟨sectionR, ?_, ?_⟩
      all_goals decide +kernel
    · rintro ⟨v, hv, he⟩
      let one := Multiplicative.ofAdd (1 : ZMod 2)
      have impossible : ∀ x : X, projectR x = one → x = shear one x → False := by
        decide +kernel
      exact impossible (v one) (hv.2 one) (he one one)
