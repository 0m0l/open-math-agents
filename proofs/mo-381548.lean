import OMAStatements.S_mo_381548
import Mathlib

namespace OMA_H_S
open CategoryTheory OMA.S_mo_381548
universe u v

theorem inR {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜] (L : ℤ → 𝒜) (K : Type) [AddCommGroup K] (cl : 𝒜 → K)
    (hiso : ∀ {X Y : 𝒜}, (X ≅ Y) → cl X = cl Y)
    (hadd : ∀ (S : ShortComplex 𝒜), S.ShortExact → cl S.X₂ = cl S.X₁ + cl S.X₃)
    (ι : (FreeAbelianGroup {X : 𝒜 // ExtGen L X} ⧸ extRelSubgroup L) →+ K)
    (h : ∀ X, ι (QuotientAddGroup.mk (FreeAbelianGroup.of X)) = cl X.1) :
    ∀ y, ι y ∈ AddSubgroup.closure (Set.range fun i : ℤ => cl (L i)) := by
  have gen : ∀ X, ExtGen L X → cl X ∈ AddSubgroup.closure (Set.range fun i : ℤ => cl (L i)) := by
    intro X hX
    induction hX with
    | gen i => exact AddSubgroup.subset_closure ⟨i, rfl⟩
    | iso e _ ih => rwa [← hiso e]
    | ext S hS _ _ ih1 ih3 => rw [hadd S hS]; exact add_mem ih1 ih3
  intro y
  induction y using QuotientAddGroup.induction_on with
  | H z =>
    induction z using FreeAbelianGroup.induction_on with
    | zero => rw [QuotientAddGroup.mk_zero, map_zero]; exact zero_mem _
    | of X => rw [h]; exact gen _ X.2
    | neg X ih => rw [QuotientAddGroup.mk_neg, map_neg]; exact neg_mem ih
    | add a b iha ihb => rw [QuotientAddGroup.mk_add, map_add]; exact add_mem iha ihb

theorem notsurj {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜] (L : ℤ → 𝒜) (K : Type) [AddCommGroup K] (cl : 𝒜 → K)
    (hiso : ∀ {X Y : 𝒜}, (X ≅ Y) → cl X = cl Y)
    (hadd : ∀ (S : ShortComplex 𝒜), S.ShortExact → cl S.X₂ = cl S.X₁ + cl S.X₃)
    (ι : (FreeAbelianGroup {X : 𝒜 // ExtGen L X} ⧸ extRelSubgroup L) →+ K)
    (h : ∀ X, ι (QuotientAddGroup.mk (FreeAbelianGroup.of X)) = cl X.1)
    (P : Type) [AddCommGroup P] (det : K →+ P) (p₀ : P) (hd : ∀ i : ℤ, det (cl (L i)) = i • p₀)
    (hq : ∃ q ∈ Set.range det, q ∉ AddSubgroup.zmultiples p₀) : ¬ Function.Surjective ι := by
  intro hs
  obtain ⟨q, ⟨x, rfl⟩, hq⟩ := hq
  obtain ⟨y, rfl⟩ := hs x
  apply hq
  have : AddSubgroup.closure (Set.range fun i : ℤ => cl (L i)) ≤ (AddSubgroup.zmultiples p₀).comap det := by
    rw [AddSubgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨i, (hd i).symm⟩
  exact this (inR L K cl hiso hadd ι h y)

theorem mono (k : Type) [Field k] (u : (AddMonoidAlgebra k (ℤ × ℤ))ˣ) :
    ∃ d : ℤ × ℤ, ∃ c : k, c ≠ 0 ∧ u.val = AddMonoidAlgebra.single d c := by
  have hf : u.val.coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro h
    have : u.val = 0 := AddMonoidAlgebra.coeff_injective (by simpa using h)
    exact u.ne_zero this
  have hg : u.inv.coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro h
    have : u.inv = 0 := AddMonoidAlgebra.coeff_injective (by simpa using h)
    exact u⁻¹.ne_zero this
  have hcard : u.val.coeff.support.card = 1 := by
    by_contra hne
    have h1 := hf.card_pos
    have h2 := hg.card_pos
    have : 1 < u.val.coeff.support.card * u.inv.coeff.support.card := by
      have : 2 ≤ u.val.coeff.support.card := by omega
      nlinarith
    obtain ⟨p1, hp1, p2, hp2, hne, U1, U2⟩ := TwoUniqueSums.uniqueAdd_of_one_lt_card this
    rw [Finset.mem_product] at hp1 hp2
    have key : ∀ p : (ℤ × ℤ) × (ℤ × ℤ), p.1 ∈ u.val.coeff.support → p.2 ∈ u.inv.coeff.support →
        UniqueAdd u.val.coeff.support u.inv.coeff.support p.1 p.2 → p.1 + p.2 = 0 := by
      intro p a b U
      have e := AddMonoidAlgebra.coeff_mul_add_of_uniqueAdd (f := u.val) (g := u.inv) U
      rw [u.val_inv] at e
      by_contra h0
      rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne h0] at e
      exact mul_ne_zero (Finsupp.mem_support_iff.1 a) (Finsupp.mem_support_iff.1 b) e.symm
    have z1 := key p1 hp1.1 hp1.2 U1
    have z2 := key p2 hp2.1 hp2.2 U2
    have := U1 hp2.1 hp2.2 (by rw [z1, z2])
    exact hne (Prod.ext this.1.symm this.2.symm)
  obtain ⟨d, hd⟩ := Finset.card_eq_one.1 hcard
  obtain ⟨h1, h2⟩ := Finsupp.support_eq_singleton.1 hd
  exact ⟨d, _, h1, AddMonoidAlgebra.coeff_injective (by rw [AddMonoidAlgebra.coeff_single]; exact h2)⟩

theorem sinj (k : Type) [Field k] {d d' : ℤ × ℤ} {c c' : k} (hc : c ≠ 0)
    (h : AddMonoidAlgebra.single d c = AddMonoidAlgebra.single d' c') : d = d' ∧ c = c' := by
  have := congrArg AddMonoidAlgebra.coeff h
  rw [AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_single_iff] at this
  rcases this with h | h
  · exact h
  · exact absurd h.1 hc

noncomputable def dg (k : Type) [Field k] : (AddMonoidAlgebra k (ℤ × ℤ))ˣ →* Multiplicative (ℤ × ℤ) :=
  MonoidHom.mk' (fun u => Multiplicative.ofAdd (mono k u).choose) (by
    intro a b
    obtain ⟨c1, h1, e1⟩ := (mono k a).choose_spec
    obtain ⟨c2, h2, e2⟩ := (mono k b).choose_spec
    obtain ⟨c3, h3, e3⟩ := (mono k (a * b)).choose_spec
    have e4 := (congrArg₂ (fun x y => x * y) e1 e2).symm.trans e3
    rw [AddMonoidAlgebra.single_mul_single] at e4
    exact congrArg Multiplicative.ofAdd (sinj k (mul_ne_zero h1 h2) e4).1.symm)

theorem dg_eq (k : Type) [Field k] (u : (AddMonoidAlgebra k (ℤ × ℤ))ˣ) (d : ℤ × ℤ) (c : k) (hc : c ≠ 0)
    (h : u.val = AddMonoidAlgebra.single d c) : dg k u = Multiplicative.ofAdd d := by
  obtain ⟨c', h', e⟩ := (mono k u).choose_spec
  exact congrArg Multiplicative.ofAdd (sinj k hc (h.symm.trans e)).1.symm

theorem shape (k : Type) [Field k] (u : (AddMonoidAlgebra k (ℤ × ℤ))ˣ) (p : ℤ × ℤ → Prop)
    (h1 : laurentSub k p u.val) (h2 : laurentSub k p u.inv) :
    ∃ d : ℤ × ℤ, ∃ c : k, c ≠ 0 ∧ u.val = AddMonoidAlgebra.single d c ∧ p d ∧ p (-d) := by
  obtain ⟨d, c, hc, e⟩ := mono k u
  obtain ⟨d', c', hc', e'⟩ := mono k u⁻¹
  have m := u.val_inv
  change u.val * (u⁻¹).val = 1 at m
  rw [e, e', AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def] at m
  have hd := (sinj k (mul_ne_zero hc hc') m).1
  have : d' = -d := eq_neg_of_add_eq_zero_right hd
  refine ⟨d, c, hc, e, h1 d ?_, ?_⟩
  · rw [e, AddMonoidAlgebra.coeff_single, Finsupp.support_single_ne_zero _ hc]; simp
  · rw [← this]
    apply h2
    change d' ∈ (u⁻¹).val.coeff.support
    rw [e', AddMonoidAlgebra.coeff_single, Finsupp.support_single_ne_zero _ hc']; simp

theorem pic (k : Type) [Field k] :
    Nonempty ((p1xp1CocycleSub k ⧸ p1xp1CoboundarySub k) ≃* Multiplicative (ℤ × ℤ)) := by
  let f : p1xp1CocycleSub k →* Multiplicative (ℤ × ℤ) :=
    MonoidHom.mk' (fun g => Multiplicative.ofAdd
      ((dg k g.1.1).toAdd.1, (dg k g.1.2.2.1).toAdd.2)) (by
      intro a b
      change Multiplicative.ofAdd ((dg k (a.1.1 * b.1.1)).toAdd.1, (dg k (a.1.2.2.1 * b.1.2.2.1)).toAdd.2) = _
      rw [map_mul (dg k) a.1.1 b.1.1, map_mul (dg k) a.1.2.2.1 b.1.2.2.1]; rfl)
  have hs : Function.Surjective f := by
    intro x
    let m : ℤ × ℤ → (AddMonoidAlgebra k (ℤ × ℤ))ˣ := fun d =>
      ⟨AddMonoidAlgebra.single d 1, AddMonoidAlgebra.single (-d) 1,
        by rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one, AddMonoidAlgebra.one_def],
        by rw [AddMonoidAlgebra.single_mul_single, neg_add_cancel, mul_one, AddMonoidAlgebra.one_def]⟩
    have ls : ∀ (p : ℤ × ℤ → Prop) d, p d → laurentSub k p (AddMonoidAlgebra.single d 1) := by
      intro p d hp e he
      rw [AddMonoidAlgebra.coeff_single] at he
      rw [Finset.mem_singleton.1 (Finsupp.support_single_subset he)]; exact hp
    let a := x.toAdd.1
    let b := x.toAdd.2
    refine ⟨⟨(m (a, 0), m (0, b), m (0, b), m (a, 0)), ?_⟩, ?_⟩
    · refine ⟨ls _ _ (by simp), ls _ _ (by simp), ls _ _ (by simp), ls _ _ (by simp),
        ls _ _ (by simp), ls _ _ (by simp), ls _ _ (by simp), ls _ _ (by simp), ?_⟩
      exact mul_comm _ _
    · change Multiplicative.ofAdd ((dg k (m (a, 0))).toAdd.1, (dg k (m (0, b))).toAdd.2) = x
      rw [dg_eq k (m (a,0)) (a,0) 1 one_ne_zero rfl, dg_eq k (m (0,b)) (0,b) 1 one_ne_zero rfl]
      rfl
  have hk : p1xp1CoboundarySub k = f.ker := by
    ext g
    constructor
    · rintro ⟨u0, u1, u2, u3, h1, h2, h3, h4⟩
      have z : ∀ w : kˣ, dg k (Units.map (algebraMap k (AddMonoidAlgebra k (ℤ × ℤ))).toMonoidHom w) = Multiplicative.ofAdd 0 :=
        fun w => dg_eq k _ 0 w.val w.ne_zero rfl
      change Multiplicative.ofAdd ((dg k g.1.1).toAdd.1, (dg k g.1.2.2.1).toAdd.2) = 1
      rw [h1, h3, z, z]; rfl
    · intro hg
      obtain ⟨⟨a, b, c, d⟩, ha, ha', hb, hb', hc, hc', hd, hd', hco⟩ := g
      obtain ⟨α, ca, na, ea, pa, pa'⟩ := shape k a _ ha ha'
      obtain ⟨β, cb, nb, eb, pb, pb'⟩ := shape k b _ hb hb'
      obtain ⟨γ, cc, nc, ec, pc, pc'⟩ := shape k c _ hc hc'
      obtain ⟨δ, cd, nd, ed, pd, pd'⟩ := shape k d _ hd hd'
      change Multiplicative.ofAdd ((dg k a).toAdd.1, (dg k c).toAdd.2) = 1 at hg
      rw [dg_eq k a α ca na ea, dg_eq k c γ cc nc ec] at hg
      have hg' : (α.1, γ.2) = (0 : ℤ × ℤ) := hg
      rw [Prod.ext_iff] at hg'
      simp at hg' pa pa' pb pb' pc pc' pd pd'
      have m : a.val * c.val = b.val * d.val := congrArg Units.val hco
      rw [ea, eb, ec, ed, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single] at m
      obtain ⟨me, mc⟩ := sinj k (mul_ne_zero na nc) m
      rw [Prod.ext_iff] at me
      simp only [Prod.fst_add, Prod.snd_add] at me
      have A : α = 0 := Prod.ext hg'.1 (by simp; omega)
      have C : γ = 0 := Prod.ext (by simp; omega) hg'.2
      have B : β = 0 := Prod.ext (by simp; omega) (by simp; omega)
      have D : δ = 0 := Prod.ext (by simp; omega) (by simp; omega)
      subst A B C D
      refine ⟨1, Units.mk0 ca na, Units.mk0 cb nb, Units.mk0 cc nc * Units.mk0 ca na, ?_, ?_, ?_, ?_⟩
      · apply Units.ext; change a.val = _; rw [ea, inv_one, mul_one]; rfl
      · apply Units.ext; change b.val = _; rw [eb, inv_one, mul_one]; rfl
      · apply Units.ext; change c.val = _; rw [ec, mul_inv_cancel_right]; rfl
      · have : Units.mk0 cc nc * Units.mk0 ca na * (Units.mk0 cb nb)⁻¹ = Units.mk0 cd nd := by
          rw [mul_inv_eq_iff_eq_mul]; apply Units.ext; change cc * ca = cd * cb
          rw [mul_comm cc, mc, mul_comm]
        apply Units.ext; change d.val = _; rw [ed, this]; rfl
  exact ⟨(QuotientGroup.quotientMulEquivOfEq hk).trans (QuotientGroup.quotientKerEquivOfSurjective f hs)⟩

end OMA_H_S

open CategoryTheory OMA.S_mo_381548 in
theorem OMA.solution : type_of% @OMA.S_mo_381548.main := by
  constructor
  · intro 𝒜 _ _ L K _ cl hiso hadd
    let φ : FreeAbelianGroup {X : 𝒜 // ExtGen L X} →+ K := FreeAbelianGroup.lift (fun X => cl X.1)
    have hle : extRelSubgroup L ≤ φ.ker := by
      rw [extRelSubgroup, AddSubgroup.closure_le]
      rintro w (⟨X, Y, ⟨e⟩, rfl⟩ | ⟨S, hS, h1, h2, h3, rfl⟩)
      · simp [φ, hiso e]
      · simp [φ, hadd S hS]
    let ι := QuotientAddGroup.lift (extRelSubgroup L) φ hle
    have h : ∀ X, ι (QuotientAddGroup.mk (FreeAbelianGroup.of X)) = cl X.1 := by
      intro X
      change φ (FreeAbelianGroup.of X) = _
      simp [φ]
    refine ⟨ι, h, ?_, ?_⟩
    · apply le_antisymm
      · rintro _ ⟨y, rfl⟩
        exact OMA_H_S.inR L K cl hiso hadd ι h y
      · rw [AddSubgroup.closure_le]
        rintro _ ⟨i, rfl⟩
        exact ⟨_, h ⟨L i, ExtGen.gen i⟩⟩
    · intro P _ det p₀ hd
      refine ⟨OMA_H_S.notsurj L K cl hiso hadd ι h P det p₀ hd, ?_⟩
      rintro ⟨deg, h0, z, hz, hz0⟩ hds
      refine OMA_H_S.notsurj L K cl hiso hadd ι h P det p₀ hd ⟨z, hds z, ?_⟩
      rintro ⟨n, rfl⟩
      change deg (n • p₀) = 0 at hz
      rw [map_zsmul, smul_eq_mul, mul_eq_zero] at hz
      rcases hz with hz | hz
      · subst hz; simp at hz0
      · exact h0 hz
  · intro k _
    obtain ⟨e⟩ := OMA_H_S.pic k
    refine ⟨e, ?_⟩
    intro o11 o10
    have hno : o10 ∉ Subgroup.zpowers o11 := by
      rintro ⟨n, hn⟩
      have := congrArg e hn
      simp only [o10, o11, map_zpow, MulEquiv.apply_symm_apply] at this
      have h2 : n • ((1, 1) : ℤ × ℤ) = (1, 0) := this
      rw [Prod.ext_iff] at h2
      simp at h2
      omega
    refine ⟨hno, ?_⟩
    intro 𝒜 _ _ L K _ cl hiso hadd det hds hd ι h
    have hq : ∃ q ∈ Set.range det, q ∉ AddSubgroup.zmultiples (Additive.ofMul o11) :=
      ⟨Additive.ofMul o10, hds (Additive.ofMul o10), fun ⟨n, hn⟩ => hno ⟨n, hn⟩⟩
    exact OMA_H_S.notsurj L K cl hiso hadd ι h _ det (Additive.ofMul o11) hd hq
