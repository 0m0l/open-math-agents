import OMAStatements.S_arxiv_2208_01665
import Mathlib

open OMA.S_arxiv_2208_01665
open scoped TensorProduct

namespace OMA2208Proof

private lemma rb_map_zero {R : Type} [CommRing R] {M N : RBimod R} (f : RBimodHom M N) :
    f.toFun 0 = 0 := f.toAddMonoidHom.map_zero

private lemma rb_map_add {R : Type} [CommRing R] {M N : RBimod R} (f : RBimodHom M N)
    (x y : M.carrier) : f.toFun (x + y) = f.toFun x + f.toFun y := f.toAddMonoidHom.map_add x y

private lemma lb_map_zero {R : Type} [CommRing R] {Rs : Subring R} {M N : RBimod R}
    (f : LBimodHom Rs M N) : f.toFun 0 = 0 := f.toAddMonoidHom.map_zero

private lemma lb_map_add {R : Type} [CommRing R] {Rs : Subring R} {M N : RBimod R}
    (f : LBimodHom Rs M N) (x y : M.carrier) :
    f.toFun (x + y) = f.toFun x + f.toFun y := f.toAddMonoidHom.map_add x y

private lemma rb_ext {R : Type} [CommRing R] {M N : RBimod R} {f g : RBimodHom M N}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; congr 1; exact AddMonoidHom.ext h

private lemma lb_ext {R : Type} [CommRing R] {Rs : Subring R} {M N : RBimod R}
    {f g : LBimodHom Rs M N} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; congr 1; exact AddMonoidHom.ext h

private lemma add_self_eq_zero {A : Type} [AddCommGroup A] {x : A} (h : x + x = x) : x = 0 := by
  simpa using congrArg (fun t => t - x) h

private lemma ama_coeff_ne_zero {Λ G : Type} [CommRing Λ] {m : AddMonoidAlgebra Λ G}
    (hm : m ≠ 0) : m.coeff ≠ 0 :=
  fun h0 => hm (AddMonoidAlgebra.coeff_inj.mp (by rw [h0]; rfl))

/-- For ANY nonzero commutative ring `Λ`, any `m ∈ AddMonoidAlgebra Λ (Fin r → ℤ)`,
and any `d ≠ 0` in `Fin r → ℤ`, `m * (single 0 1 - single d 1) = 0 → m = 0`!
Proof: pick a coordinate `j : Fin r` with `d j ≠ 0`. WLOG `d j > 0` (else negate
by multiplying by `single (-d) 1`). Take `M = max_{g ∈ m.coeff.support} g j` and `g0` achieving it;
then at `g0 + d`, `(m * (1 - single d 1)) (g0 + d) = 0 - m g0`! Wait: check sign!
`single 0 1 - single d 1`: at `g0 + d`, coeff of `m * single 0 1` is `m (g0 + d) = 0` (since
`(g0 + d) j = M + d j > M`), while coeff of `m * single d 1` is `m g0 ≠ 0`! -/
private lemma mul_one_sub_single_eq_zero {Λ : Type} [CommRing Λ] {r : ℕ}
    {m : AddMonoidAlgebra Λ (Fin r → ℤ)} {d : Fin r → ℤ} (hd : d ≠ 0)
    (hmul : m * (AddMonoidAlgebra.single (0 : Fin r → ℤ) (1 : Λ) -
        AddMonoidAlgebra.single d (1 : Λ)) = 0) : m = 0 := by
  by_contra hm
  have hsupp : m.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr (ama_coeff_ne_zero hm)
  have hcoord : ∃ j : Fin r, d j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hd (funext hall)
  rcases hcoord with ⟨j, hj⟩
  have hcheck : ∀ (e : Fin r → ℤ), 0 < e j →
      m * (AddMonoidAlgebra.single (0 : Fin r → ℤ) (1 : Λ) -
        AddMonoidAlgebra.single e (1 : Λ)) = 0 → False := by
    intro e he hmul'
    let vals : Finset ℤ := m.coeff.support.image (fun g => g j)
    let M : ℤ := vals.max' (hsupp.image _)
    rcases Finset.mem_image.mp (Finset.max'_mem vals (hsupp.image _)) with ⟨g0, hg0, hg0M⟩
    have hg0_ne : m.coeff g0 ≠ 0 := Finsupp.mem_support_iff.mp hg0
    have hcoeff : (m * (AddMonoidAlgebra.single (0 : Fin r → ℤ) (1 : Λ) -
        AddMonoidAlgebra.single e (1 : Λ))).coeff (g0 + e) = 0 := by
      rw [hmul']; rfl
    rw [mul_sub] at hcoeff; change (m * AddMonoidAlgebra.single (0 : Fin r → ℤ) (1 : Λ)).coeff (g0 + e) - (m * AddMonoidAlgebra.single e (1 : Λ)).coeff (g0 + e) = 0 at hcoeff
    have h1 : (m * AddMonoidAlgebra.single (0 : Fin r → ℤ) (1 : Λ)).coeff (g0 + e) = 0 := by
      rw [AddMonoidAlgebra.coeff_mul_single_apply]
      have hsub : g0 + e + -0 = g0 + e := by abel
      rw [hsub, mul_one]
      by_contra hne
      have hmem : g0 + e ∈ m.coeff.support := Finsupp.mem_support_iff.mpr hne
      have hle : (g0 + e) j ≤ M := Finset.le_max' vals _ (Finset.mem_image_of_mem _ hmem)
      simp only [Pi.add_apply] at hle
      omega
    have h2 : (m * AddMonoidAlgebra.single e (1 : Λ)).coeff (g0 + e) = m.coeff g0 := by
      rw [AddMonoidAlgebra.coeff_mul_single_apply]
      have hsub : g0 + e + -e = g0 := by abel
      rw [hsub, mul_one]
    rw [h1, h2, zero_sub, neg_eq_zero] at hcoeff
    exact hg0_ne hcoeff
  rcases lt_or_gt_of_ne hj with hlt | hgt
  · refine hcheck (-d) (by simp; omega) ?_
    have heq : AddMonoidAlgebra.single (0 : Fin r → ℤ) (1 : Λ) -
        AddMonoidAlgebra.single (-d) (1 : Λ) =
        -(AddMonoidAlgebra.single (-d) (1 : Λ)) *
        (AddMonoidAlgebra.single (0 : Fin r → ℤ) (1 : Λ) - AddMonoidAlgebra.single d (1 : Λ)) := by
      rw [neg_mul, mul_sub, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single]
      simp [neg_add_cancel]
    rw [heq]
    calc m * (-(AddMonoidAlgebra.single (-d) (1 : Λ)) *
          (AddMonoidAlgebra.single (0 : Fin r → ℤ) (1 : Λ) - AddMonoidAlgebra.single d (1 : Λ)))
        = -(AddMonoidAlgebra.single (-d) (1 : Λ)) *
          (m * (AddMonoidAlgebra.single (0 : Fin r → ℤ) (1 : Λ) -
            AddMonoidAlgebra.single d (1 : Λ))) := by ring
      _ = 0 := by rw [hmul, mul_zero]
  · exact hcheck d hgt hmul

private lemma part1a {Λ : Type} [CommRing Λ] {r : ℕ} (w : (Fin r → ℤ) ≃+ (Fin r → ℤ))
    (hw : w ≠ AddEquiv.refl _)
    (φ : RBimodHom (regBimod (AddMonoidAlgebra Λ (Fin r → ℤ)))
           (twistedBimod (AddMonoidAlgebra.mapDomainRingHom Λ w)))
    (x : AddMonoidAlgebra Λ (Fin r → ℤ)) : φ.toFun x = 0 := by
  have hne : ∃ v : Fin r → ℤ, w v ≠ v := by
    by_contra hall
    push Not at hall
    exact hw (AddEquiv.ext hall)
  rcases hne with ⟨v, hv⟩
  set R := AddMonoidAlgebra Λ (Fin r → ℤ)
  set m : R := φ.toFun (1 : R)
  have hrel : m * (AddMonoidAlgebra.single v (1 : Λ) - AddMonoidAlgebra.single (w v) (1 : Λ)) = 0 := by
    have hL : φ.toFun (AddMonoidAlgebra.single v (1 : Λ) * (1 : R)) =
        AddMonoidAlgebra.single v (1 : Λ) * m := φ.map_lsmul' (AddMonoidAlgebra.single v 1) (1 : R)
    have hR : φ.toFun ((1 : R) * AddMonoidAlgebra.single v (1 : Λ)) =
        m * AddMonoidAlgebra.mapDomainRingHom Λ w (AddMonoidAlgebra.single v (1 : Λ)) :=
      φ.map_rsmul' (AddMonoidAlgebra.single v 1) (1 : R)
    rw [mul_one] at hL
    rw [one_mul, AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single] at hR
    have heq : AddMonoidAlgebra.single v (1 : Λ) * m = m * AddMonoidAlgebra.single (w v) (1 : Λ) :=
      hL.symm.trans hR
    rw [mul_sub, sub_eq_zero, mul_comm m (AddMonoidAlgebra.single v 1)]
    exact heq
  have hm0 : m = 0 := by
    have hshift : m * (AddMonoidAlgebra.single (0 : Fin r → ℤ) (1 : Λ) -
        AddMonoidAlgebra.single (w v - v) (1 : Λ)) = 0 := by
      have heq : AddMonoidAlgebra.single (0 : Fin r → ℤ) (1 : Λ) -
          AddMonoidAlgebra.single (w v - v) (1 : Λ) =
          AddMonoidAlgebra.single (-v) (1 : Λ) *
          (AddMonoidAlgebra.single v (1 : Λ) - AddMonoidAlgebra.single (w v) (1 : Λ)) := by
        rw [mul_sub, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single]
        simp [sub_eq_add_neg, add_comm]
      rw [heq]
      calc m * (AddMonoidAlgebra.single (-v) (1 : Λ) *
            (AddMonoidAlgebra.single v (1 : Λ) - AddMonoidAlgebra.single (w v) (1 : Λ)))
          = AddMonoidAlgebra.single (-v) (1 : Λ) *
            (m * (AddMonoidAlgebra.single v (1 : Λ) - AddMonoidAlgebra.single (w v) (1 : Λ))) := by
              ring
        _ = 0 := by rw [hrel, mul_zero]
    exact mul_one_sub_single_eq_zero (sub_ne_zero.mpr hv) hshift
  rename_i x₀
  have h1 : φ.toFun (x₀ * (1 : R)) = x₀ * m := φ.map_lsmul' x₀ (1 : R)
  rw [mul_one, hm0, mul_zero] at h1
  exact h1

/-- Vanishing of `RBimodHom (regBimod R) Q` when `Q` has a finite filtration by `R_w` (`w ≠ 1`). -/
private lemma hom_reg_vanish_of_filt {Λ : Type} [CommRing Λ] {r : ℕ}
    (Q : RBimod (AddMonoidAlgebra Λ (Fin r → ℤ)))
    (m : ℕ) (filt : Fin (m + 1) → RSubbimod Q)
    (hbot : ∀ x, x ∈ (filt 0).toAddSubgroup ↔ x = 0)
    (htop : ∀ x, x ∈ (filt (Fin.last m)).toAddSubgroup)
    (hmono : ∀ j : Fin m, (filt j.castSucc).toAddSubgroup ≤ (filt j.succ).toAddSubgroup)
    (hquot : ∀ j : Fin m, ∃ w : (Fin r → ℤ) ≃+ (Fin r → ℤ), w ≠ AddEquiv.refl _ ∧
      Nonempty (RBimodIso (subquotBimod (filt j.castSucc) (filt j.succ))
        (twistedBimod (AddMonoidAlgebra.mapDomainRingHom Λ w))))
    (ψ : RBimodHom (regBimod (AddMonoidAlgebra Λ (Fin r → ℤ))) Q) :
    ∀ x, ψ.toFun x = 0 := by
  -- Use downward induction on `m - k`:
  have hback : ∀ d : ℕ, (hd : d ≤ m) →
      ∀ x, ψ.toFun x ∈ (filt ⟨m - d, by omega⟩).toAddSubgroup := by
    intro d
    induction d with
    | zero =>
      intro _ x
      have : (⟨m - 0, by omega⟩ : Fin (m + 1)) = Fin.last m := by ext; simp
      rw [this]
      exact htop (ψ.toFun x)
    | succ d ih =>
      intro hd x
      let j : Fin m := ⟨m - (d + 1), by omega⟩
      have hj_succ : j.succ = ⟨m - d, by omega⟩ := by ext; simp [j]; omega
      have hmem_succ : ∀ y, ψ.toFun y ∈ (filt j.succ).toAddSubgroup := fun y =>
        hj_succ ▸ ih (by omega) y
      rcases hquot j with ⟨w, hw, ⟨iso⟩⟩
      let proj_map : RBimodHom (regBimod (AddMonoidAlgebra Λ (Fin r → ℤ)))
          (twistedBimod (AddMonoidAlgebra.mapDomainRingHom Λ w)) :=
        { toFun := fun y => iso.toFun (QuotientAddGroup.mk ⟨ψ.toFun y, hmem_succ y⟩)
          map_zero' := by
            have hz : (QuotientAddGroup.mk ⟨ψ.toFun 0, hmem_succ 0⟩ :
                (subquotBimod (filt j.castSucc) (filt j.succ)).carrier) = 0 := by
              rw [QuotientAddGroup.eq_zero_iff]
              change ψ.toFun 0 ∈ (filt j.castSucc).toAddSubgroup
              rw [rb_map_zero ψ]
              exact (filt j.castSucc).toAddSubgroup.zero_mem
            rw [hz]
            have h0 := iso.map_add' 0 0
            simp only [add_zero] at h0
            exact add_self_eq_zero h0.symm
          map_add' := fun y1 y2 => by
            have hsub : (⟨ψ.toFun (y1 + y2), hmem_succ (y1 + y2)⟩ : (filt j.succ).toAddSubgroup) =
                (⟨ψ.toFun y1, hmem_succ y1⟩ : (filt j.succ).toAddSubgroup) +
                (⟨ψ.toFun y2, hmem_succ y2⟩ : (filt j.succ).toAddSubgroup) :=
              Subtype.ext (rb_map_add ψ y1 y2)
            have hmk : (QuotientAddGroup.mk (⟨ψ.toFun (y1 + y2), hmem_succ (y1 + y2)⟩ : (filt j.succ).toAddSubgroup) :
                (subquotBimod (filt j.castSucc) (filt j.succ)).carrier) =
                QuotientAddGroup.mk (⟨ψ.toFun y1, hmem_succ y1⟩ : (filt j.succ).toAddSubgroup) +
                QuotientAddGroup.mk (⟨ψ.toFun y2, hmem_succ y2⟩ : (filt j.succ).toAddSubgroup) := by
              rw [hsub, QuotientAddGroup.mk_add]
            change iso.toFun (QuotientAddGroup.mk ⟨ψ.toFun (y1 + y2), hmem_succ (y1 + y2)⟩) = _
            rw [hmk]
            exact iso.map_add' _ _
          map_lsmul' := fun (a : AddMonoidAlgebra Λ (Fin r → ℤ)) (y : AddMonoidAlgebra Λ (Fin r → ℤ)) => by
            have hsub : (⟨ψ.toFun (a * y), hmem_succ (a * y)⟩ : (filt j.succ).carrier) =
                ⟨Q.lsmul a (ψ.toFun y), (filt j.succ).lsmul_mem' a _ (hmem_succ y)⟩ :=
              Subtype.ext (ψ.map_lsmul' a y)
            change iso.toFun (QuotientAddGroup.mk ⟨ψ.toFun (a * y), hmem_succ (a * y)⟩) = _
            rw [hsub]
            exact iso.map_lsmul' a (QuotientAddGroup.mk ⟨ψ.toFun y, hmem_succ y⟩)
          map_rsmul' := fun (a : AddMonoidAlgebra Λ (Fin r → ℤ)) (y : AddMonoidAlgebra Λ (Fin r → ℤ)) => by
            have hsub : (⟨ψ.toFun (y * a), hmem_succ (y * a)⟩ : (filt j.succ).carrier) =
                ⟨Q.rsmul a (ψ.toFun y), (filt j.succ).rsmul_mem' a _ (hmem_succ y)⟩ :=
              Subtype.ext (ψ.map_rsmul' a y)
            change iso.toFun (QuotientAddGroup.mk ⟨ψ.toFun (y * a), hmem_succ (y * a)⟩) = _
            rw [hsub]
            exact iso.map_rsmul' a (QuotientAddGroup.mk ⟨ψ.toFun y, hmem_succ y⟩) }
      have hz := part1a w hw proj_map x
      have hq0 : (QuotientAddGroup.mk ⟨ψ.toFun x, hmem_succ x⟩ :
          (subquotBimod (filt j.castSucc) (filt j.succ)).carrier) = 0 := by
        have h1 := iso.left_inv (QuotientAddGroup.mk ⟨ψ.toFun x, hmem_succ x⟩)
        have h2 : iso.invFun 0 = 0 := by
          have h0 : iso.toFun 0 = 0 := by
            have := iso.map_add' 0 0
            simp only [add_zero] at this
            exact add_self_eq_zero this.symm
          rw [← h0, iso.left_inv 0]
        change iso.toFun (QuotientAddGroup.mk ⟨ψ.toFun x, hmem_succ x⟩) = 0 at hz
        rw [hz, h2] at h1
        exact h1.symm
      rw [QuotientAddGroup.eq_zero_iff] at hq0
      exact hq0
  intro x
  have hm0 := hback m le_rfl x
  have hfin0 : (⟨m - m, by omega⟩ : Fin (m + 1)) = 0 := by ext; simp
  rw [hfin0] at hm0
  exact (hbot (ψ.toFun x)).mp hm0

private lemma part1b {Λ : Type} [CommRing Λ] {r : ℕ}
    (Ne N Q : RBimod (AddMonoidAlgebra Λ (Fin r → ℤ)))
    (i : RBimodHom Ne N) (p : RBimodHom N Q)
    (hi_inj : Function.Injective i.toFun)
    (hex : ∀ x, p.toFun x = 0 ↔ ∃ y, i.toFun y = x)
    (m : ℕ) (filt : Fin (m + 1) → RSubbimod Q)
    (hbot : ∀ x, x ∈ (filt 0).toAddSubgroup ↔ x = 0)
    (htop : ∀ x, x ∈ (filt (Fin.last m)).toAddSubgroup)
    (hmono : ∀ j : Fin m, (filt j.castSucc).toAddSubgroup ≤ (filt j.succ).toAddSubgroup)
    (hquot : ∀ j : Fin m, ∃ w : (Fin r → ℤ) ≃+ (Fin r → ℤ), w ≠ AddEquiv.refl _ ∧
      Nonempty (RBimodIso (subquotBimod (filt j.castSucc) (filt j.succ))
        (twistedBimod (AddMonoidAlgebra.mapDomainRingHom Λ w)))) :
    Function.Bijective (fun f : RBimodHom (regBimod (AddMonoidAlgebra Λ (Fin r → ℤ))) Ne =>
      ({ toAddMonoidHom := i.toAddMonoidHom.comp f.toAddMonoidHom
         map_lsmul' := fun r0 m0 => by
           change i.toFun (f.toFun _) = N.lsmul r0 (i.toFun (f.toFun m0)); rw [f.map_lsmul', i.map_lsmul']
         map_rsmul' := fun r0 m0 => by
           change i.toFun (f.toFun _) = N.rsmul r0 (i.toFun (f.toFun m0)); rw [f.map_rsmul', i.map_rsmul'] } :
        RBimodHom (regBimod (AddMonoidAlgebra Λ (Fin r → ℤ))) N)) := by
  constructor
  · intro f1 f2 heq
    have hfun : ∀ x, f1.toFun x = f2.toFun x := fun x =>
      hi_inj (congrArg (fun g : RBimodHom _ N => g.toFun x) heq)
    cases f1 with
    | mk h1 l1 r1 =>
      cases f2 with
      | mk h2 l2 r2 =>
        have hh : h1 = h2 := AddMonoidHom.ext hfun
        subst hh
        rfl
  · intro g
    let ψ : RBimodHom (regBimod (AddMonoidAlgebra Λ (Fin r → ℤ))) Q :=
      { toAddMonoidHom := p.toAddMonoidHom.comp g.toAddMonoidHom
        map_lsmul' := fun r0 m0 => by
          change p.toFun (g.toFun _) = Q.lsmul r0 (p.toFun (g.toFun m0)); rw [g.map_lsmul', p.map_lsmul']
        map_rsmul' := fun r0 m0 => by
          change p.toFun (g.toFun _) = Q.rsmul r0 (p.toFun (g.toFun m0)); rw [g.map_rsmul', p.map_rsmul'] }
    have hψ0 := hom_reg_vanish_of_filt Q m filt hbot htop hmono hquot ψ
    have hpre : ∀ x, ∃ y, i.toFun y = g.toFun x := fun x => (hex (g.toFun x)).mp (hψ0 x)
    choose fval hfval using hpre
    refine ⟨{
      toFun := fval
      map_zero' := hi_inj (by rw [hfval, rb_map_zero g, rb_map_zero i])
      map_add' := fun x y => hi_inj (by rw [hfval, rb_map_add g, rb_map_add i, hfval, hfval])
      map_lsmul' := fun r0 x => hi_inj (by rw [hfval, g.map_lsmul', i.map_lsmul', hfval])
      map_rsmul' := fun r0 x => hi_inj (by rw [hfval, g.map_rsmul', i.map_rsmul', hfval]) }, ?_⟩
    exact rb_ext hfval

private lemma part2_adj {R : Type} [CommRing R] (F : FrobeniusData R) (M N : RBimod R) :
    (∃ e1 : RBimodHom (indBimod F.Rs M) N ≃ LBimodHom F.Rs M N,
      ∀ f m, (e1 f).toFun m = f.toFun (letI := lmoduleOfRBimod F.Rs M; (1 : R) ⊗ₜ[F.Rs] m)) ∧
    (∃ e2 : LBimodHom F.Rs M N ≃ RBimodHom M (indBimod F.Rs N),
      ∀ g m, (e2 g).toFun m =
        letI := lmoduleOfRBimod F.Rs N
        ∑ i : Fin F.m, F.a i ⊗ₜ[F.Rs] g.toFun (M.lsmul (F.b i) m)) := by
  letI : Module F.Rs M.carrier := lmoduleOfRBimod F.Rs M
  letI : Module F.Rs N.carrier := lmoduleOfRBimod F.Rs N
  let lm : R → R ⊗[F.Rs] M.carrier → R ⊗[F.Rs] M.carrier := fun r t => (indBimod F.Rs M).lsmul r t
  let rm : R → R ⊗[F.Rs] M.carrier → R ⊗[F.Rs] M.carrier := fun r t => (indBimod F.Rs M).rsmul r t
  let ln : R → R ⊗[F.Rs] N.carrier → R ⊗[F.Rs] N.carrier := fun r t => (indBimod F.Rs N).lsmul r t
  let rn : R → R ⊗[F.Rs] N.carrier → R ⊗[F.Rs] N.carrier := fun r t => (indBimod F.Rs N).rsmul r t
  have hlm_add : ∀ r u v, lm r (u + v) = lm r u + lm r v := fun r u v => ((indBimod F.Rs M).lsmul r).map_add u v
  have hrm_add : ∀ r u v, rm r (u + v) = rm r u + rm r v := fun r u v => ((indBimod F.Rs M).rsmul r).map_add u v
  have hln_zero : ∀ r, ln r 0 = 0 := fun r => ((indBimod F.Rs N).lsmul r).map_zero
  have hrn_zero : ∀ r, rn r 0 = 0 := fun r => ((indBimod F.Rs N).rsmul r).map_zero
  have hln_add : ∀ r u v, ln r (u + v) = ln r u + ln r v := fun r u v => ((indBimod F.Rs N).lsmul r).map_add u v
  have hrn_add : ∀ r u v, rn r (u + v) = rn r u + rn r v := fun r u v => ((indBimod F.Rs N).rsmul r).map_add u v
  have hln_sum : ∀ (r : R) (f : Fin F.m → R ⊗[F.Rs] N.carrier), ln r (∑ i, f i) = ∑ i, ln r (f i) :=
    fun r f => map_sum ((indBimod F.Rs N).lsmul r) f Finset.univ
  have hlm_tmul : ∀ r x y, lm r (x ⊗ₜ[F.Rs] y) = (r * x) ⊗ₜ[F.Rs] y := fun _ _ _ => rfl
  have hrm_tmul : ∀ r x y, rm r (x ⊗ₜ[F.Rs] y) = x ⊗ₜ[F.Rs] (M.rsmul r y) := fun _ _ _ => rfl
  have hln_tmul : ∀ r x y, ln r (x ⊗ₜ[F.Rs] y) = (r * x) ⊗ₜ[F.Rs] y := fun _ _ _ => rfl
  have hrn_tmul : ∀ r x y, rn r (x ⊗ₜ[F.Rs] y) = x ⊗ₜ[F.Rs] (N.rsmul r y) := fun _ _ _ => rfl
  constructor
  · let ff (f : RBimodHom (indBimod F.Rs M) N) : R ⊗[F.Rs] M.carrier → N.carrier := fun t => f.toFun t
    have hff0 : ∀ f, ff f 0 = 0 := fun f => rb_map_zero f
    have hffa : ∀ f u v, ff f (u + v) = ff f u + ff f v := fun f u v => rb_map_add f u v
    have hffl : ∀ f r t, ff f (lm r t) = N.lsmul r (ff f t) := fun f r t => f.map_lsmul' r t
    have hffr : ∀ f r t, ff f (rm r t) = N.rsmul r (ff f t) := fun f r t => f.map_rsmul' r t
    let toL : RBimodHom (indBimod F.Rs M) N → LBimodHom F.Rs M N := fun f =>
      { toFun := fun m => ff f ((1 : R) ⊗ₜ[F.Rs] m)
        map_zero' := by
          rw [TensorProduct.tmul_zero, hff0]
        map_add' := fun x y => by
          rw [TensorProduct.tmul_add, hffa]
        map_lsmul' := fun s hs m => by
          have h1 : (1 : R) ⊗ₜ[F.Rs] (M.lsmul s m) = lm s ((1 : R) ⊗ₜ[F.Rs] m) := by
            calc (1 : R) ⊗ₜ[F.Rs] (M.lsmul s m)
                = ((⟨s, hs⟩ : F.Rs) • (1 : R)) ⊗ₜ[F.Rs] m :=
                  (TensorProduct.smul_tmul (⟨s, hs⟩ : F.Rs) (1 : R) m).symm
              _ = lm s ((1 : R) ⊗ₜ[F.Rs] m) := by rw [hlm_tmul]; rfl
          rw [h1, hffl]
        map_rsmul' := fun r m => by
          have h1 : (1 : R) ⊗ₜ[F.Rs] (M.rsmul r m) = rm r ((1 : R) ⊗ₜ[F.Rs] m) := by
            rw [hrm_tmul]
          rw [h1, hffr] }
    let invL : LBimodHom F.Rs M N → RBimodHom (indBimod F.Rs M) N := fun g =>
      let bmap : R →ₗ[F.Rs] M.carrier →ₗ[F.Rs] N.carrier :=
        { toFun := fun r =>
            { toFun := fun m => N.lsmul r (g.toFun m)
              map_add' := fun x y => by
                change N.lsmul r (g.toFun (x + y)) = N.lsmul r (g.toFun x) + N.lsmul r (g.toFun y)
                rw [lb_map_add g, map_add (N.lsmul r)]
              map_smul' := fun s m => by
                change N.lsmul r (g.toFun (M.lsmul s.1 m)) = N.lsmul s.1 (N.lsmul r (g.toFun m))
                rw [g.map_lsmul' s.1 s.2 m]
                have h1 : N.lsmul r (N.lsmul s.1 (g.toFun m)) = N.lsmul (r * s.1) (g.toFun m) := by
                  rw [map_mul]; rfl
                have h2 : N.lsmul s.1 (N.lsmul r (g.toFun m)) = N.lsmul (s.1 * r) (g.toFun m) := by
                  rw [map_mul]; rfl
                rw [h1, h2, mul_comm] }
          map_add' := fun r1 r2 => by
            apply LinearMap.ext; intro m
            change N.lsmul (r1 + r2) (g.toFun m) = _
            rw [map_add]; rfl
          map_smul' := fun s r => by
            apply LinearMap.ext; intro m
            change N.lsmul (s.1 * r) (g.toFun m) = N.lsmul s.1 (N.lsmul r (g.toFun m))
            rw [map_mul]; rfl }
      let lmap : R ⊗[F.Rs] M.carrier →ₗ[F.Rs] N.carrier := TensorProduct.lift bmap
      { toAddMonoidHom := lmap.toAddMonoidHom
        map_lsmul' := fun r t => by
          change lmap (lm r t) = N.lsmul r (lmap t)
          induction t using TensorProduct.induction_on with
          | zero =>
            have h0 : lm r 0 = 0 := ((indBimod F.Rs M).lsmul r).map_zero
            rw [h0, map_zero, map_zero]
          | tmul x y =>
            rw [hlm_tmul]
            change N.lsmul (r * x) (g.toFun y) = N.lsmul r (N.lsmul x (g.toFun y))
            rw [map_mul]; rfl
          | add u v hu hv =>
            rw [hlm_add, map_add, map_add, hu, hv, map_add]
        map_rsmul' := fun r t => by
          change lmap (rm r t) = N.rsmul r (lmap t)
          induction t using TensorProduct.induction_on with
          | zero =>
            have h0 : rm r 0 = 0 := ((indBimod F.Rs M).rsmul r).map_zero
            rw [h0, map_zero, map_zero]
          | tmul x y =>
            rw [hrm_tmul]
            change N.lsmul x (g.toFun (M.rsmul r y)) = N.rsmul r (N.lsmul x (g.toFun y))
            rw [g.map_rsmul']; exact N.lr_comm x r (g.toFun y)
          | add u v hu hv =>
            rw [hrm_add, map_add, map_add, hu, hv, map_add] }
    refine ⟨{
      toFun := toL
      invFun := invL
      left_inv := fun f => by
        have hfun : ∀ t : R ⊗[F.Rs] M.carrier, ff (invL (toL f)) t = ff f t := by
          intro t
          induction t using TensorProduct.induction_on with
          | zero => rw [hff0, hff0]
          | tmul x y =>
            change N.lsmul x (ff f ((1 : R) ⊗ₜ[F.Rs] y)) = ff f (x ⊗ₜ[F.Rs] y)
            rw [← hffl, hlm_tmul, mul_one]
          | add u v hu hv => rw [hffa, hffa, hu, hv]
        exact rb_ext hfun
      right_inv := fun g => by
        have hfun : ∀ m : M.carrier, (toL (invL g)).toFun m = g.toFun m := by
          intro m
          change N.lsmul 1 (g.toFun m) = g.toFun m
          rw [map_one]; rfl
        exact lb_ext hfun }, fun _ _ => rfl⟩
  · let trMap : R ⊗[F.Rs] N.carrier →ₗ[F.Rs] N.carrier :=
      TensorProduct.lift
        { toFun := fun r =>
            { toFun := fun n => N.lsmul (F.trace r).1 n
              map_add' := (N.lsmul (F.trace r).1).map_add
              map_smul' := fun s n => by
                change N.lsmul (F.trace r).1 (N.lsmul s.1 n) =
                  N.lsmul s.1 (N.lsmul (F.trace r).1 n)
                have h1 : N.lsmul (F.trace r).1 (N.lsmul s.1 n) = N.lsmul ((F.trace r).1 * s.1) n := by
                  rw [map_mul]; rfl
                have h2 : N.lsmul s.1 (N.lsmul (F.trace r).1 n) = N.lsmul (s.1 * (F.trace r).1) n := by
                  rw [map_mul]; rfl
                rw [h1, h2, mul_comm] }
          map_add' := fun r1 r2 => by
            apply LinearMap.ext; intro n
            change N.lsmul (F.trace (r1 + r2)).1 n = _
            rw [map_add]; change N.lsmul ((F.trace r1).1 + (F.trace r2).1) n = _
            rw [map_add]; rfl
          map_smul' := fun s r => by
            apply LinearMap.ext; intro n
            change N.lsmul (F.trace (s.1 * r)).1 n = N.lsmul s.1 (N.lsmul (F.trace r).1 n)
            rw [F.trace_smul]; change N.lsmul (s.1 * (F.trace r).1) n = _
            rw [map_mul]; rfl }
    have htr_tmul : ∀ r n, trMap (r ⊗ₜ[F.Rs] n) = N.lsmul (F.trace r).1 n := fun _ _ => rfl
    let toR : LBimodHom F.Rs M N → RBimodHom M (indBimod F.Rs N) := fun g =>
      let gf : M.carrier → N.carrier := fun m => g.toFun m
      have hgf0 : gf 0 = 0 := lb_map_zero g
      have hgfa : ∀ x y, gf (x + y) = gf x + gf y := fun x y => lb_map_add g x y
      have hgf_sum : ∀ (f : Fin F.m → M.carrier), gf (∑ i, f i) = ∑ i, gf (f i) :=
        fun f => map_sum g.toAddMonoidHom f Finset.univ
      { toFun := fun m => (∑ i : Fin F.m, F.a i ⊗ₜ[F.Rs] gf (M.lsmul (F.b i) m) : R ⊗[F.Rs] N.carrier)
        map_zero' := by
          change (∑ i : Fin F.m, F.a i ⊗ₜ[F.Rs] gf (M.lsmul (F.b i) 0) : R ⊗[F.Rs] N.carrier) = 0
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [map_zero, hgf0, TensorProduct.tmul_zero]
        map_add' := fun x y => by
          change (∑ i : Fin F.m, F.a i ⊗ₜ[F.Rs] gf (M.lsmul (F.b i) (x + y)) : R ⊗[F.Rs] N.carrier) =
            (∑ i : Fin F.m, F.a i ⊗ₜ[F.Rs] gf (M.lsmul (F.b i) x)) +
            (∑ i : Fin F.m, F.a i ⊗ₜ[F.Rs] gf (M.lsmul (F.b i) y))
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_add, hgfa, TensorProduct.tmul_add]
        map_lsmul' := fun r m => by
          change (∑ i : Fin F.m, F.a i ⊗ₜ[F.Rs] gf (M.lsmul (F.b i) (M.lsmul r m)) : R ⊗[F.Rs] N.carrier) =
            ln r (∑ i : Fin F.m, F.a i ⊗ₜ[F.Rs] gf (M.lsmul (F.b i) m))
          have h1 : ∀ i : Fin F.m,
              F.a i ⊗ₜ[F.Rs] gf (M.lsmul (F.b i) (M.lsmul r m)) =
              ∑ j : Fin F.m,
                (F.a i * (F.trace (F.b i * r * F.a j)).1) ⊗ₜ[F.Rs] gf (M.lsmul (F.b j) m) := by
            intro i
            have hd : F.b i * r = ∑ j : Fin F.m, (F.trace (F.b i * r * F.a j)).1 * F.b j :=
              (F.right_dual (F.b i * r)).symm
            have hact : M.lsmul (F.b i) (M.lsmul r m) =
                ∑ j : Fin F.m, M.lsmul (F.trace (F.b i * r * F.a j)).1 (M.lsmul (F.b j) m) := by
              have hm1 : M.lsmul (F.b i) (M.lsmul r m) = M.lsmul (F.b i * r) m := by
                rw [map_mul]; rfl
              have hmap : M.lsmul (F.b i * r) m = (∑ j : Fin F.m, M.lsmul ((F.trace (F.b i * r * F.a j)).1 * F.b j)) m := by
                conv_lhs => rw [hd]
                rw [map_sum]
              rw [hm1, hmap]
              have hsum_app : ∀ (s : Finset (Fin F.m)) (f : Fin F.m → AddMonoid.End M.carrier),
                  (∑ j ∈ s, f j) m = ∑ j ∈ s, f j m := fun s f => by
                induction s using Finset.induction_on with
                | empty => simp
                | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact congrArg (f a m + ·) ih
              rw [hsum_app]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [map_mul]; rfl
            rw [hact, hgf_sum, TensorProduct.tmul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            have hgl : gf (M.lsmul (F.trace (F.b i * r * F.a j)).1 (M.lsmul (F.b j) m)) =
                N.lsmul (F.trace (F.b i * r * F.a j)).1 (gf (M.lsmul (F.b j) m)) :=
              g.map_lsmul' _ (F.trace _).2 _
            rw [hgl]
            have hsmul : F.a i ⊗ₜ[F.Rs] ((F.trace (F.b i * r * F.a j)) • gf (M.lsmul (F.b j) m)) =
                ((F.trace (F.b i * r * F.a j)) • F.a i) ⊗ₜ[F.Rs] gf (M.lsmul (F.b j) m) :=
              (TensorProduct.smul_tmul (F.trace (F.b i * r * F.a j)) (F.a i) (gf (M.lsmul (F.b j) m))).symm
            change F.a i ⊗ₜ[F.Rs] ((F.trace (F.b i * r * F.a j)) • gf (M.lsmul (F.b j) m)) = _
            rw [hsmul]
            congr 1
            change (F.trace (F.b i * r * F.a j)).1 * F.a i =
              F.a i * (F.trace (F.b i * r * F.a j)).1
            ring
          calc ∑ i : Fin F.m, F.a i ⊗ₜ[F.Rs] gf (M.lsmul (F.b i) (M.lsmul r m))
              = ∑ i : Fin F.m, ∑ j : Fin F.m,
                  (F.a i * (F.trace (F.b i * r * F.a j)).1) ⊗ₜ[F.Rs] gf (M.lsmul (F.b j) m) :=
                Finset.sum_congr rfl fun i _ => h1 i
            _ = ∑ j : Fin F.m, ∑ i : Fin F.m,
                  (F.a i * (F.trace (F.b i * (r * F.a j))).1) ⊗ₜ[F.Rs] gf (M.lsmul (F.b j) m) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
                rw [mul_assoc]
            _ = ∑ j : Fin F.m, (r * F.a j) ⊗ₜ[F.Rs] gf (M.lsmul (F.b j) m) := by
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [← TensorProduct.sum_tmul, F.left_dual (r * F.a j)]
            _ = ln r (∑ j : Fin F.m, F.a j ⊗ₜ[F.Rs] gf (M.lsmul (F.b j) m)) := by
                rw [hln_sum]; rfl
        map_rsmul' := fun r m => by
          change (∑ i : Fin F.m, F.a i ⊗ₜ[F.Rs] gf (M.lsmul (F.b i) (M.rsmul r m)) : R ⊗[F.Rs] N.carrier) =
            rn r (∑ i : Fin F.m, F.a i ⊗ₜ[F.Rs] gf (M.lsmul (F.b i) m))
          have hsr : rn r (∑ i : Fin F.m, F.a i ⊗ₜ[F.Rs] gf (M.lsmul (F.b i) m)) =
              ∑ i : Fin F.m, rn r (F.a i ⊗ₜ[F.Rs] gf (M.lsmul (F.b i) m)) :=
            map_sum ((indBimod F.Rs N).rsmul r) _ Finset.univ
          rw [hsr]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hrn_tmul, M.lr_comm]; congr 1; exact g.map_rsmul' r _ }
    let invR : RBimodHom M (indBimod F.Rs N) → LBimodHom F.Rs M N := fun h =>
      let hf : M.carrier → R ⊗[F.Rs] N.carrier := fun m => h.toFun m
      have hhf0 : hf 0 = 0 := rb_map_zero h
      have hhfa : ∀ x y, hf (x + y) = hf x + hf y := fun x y => rb_map_add h x y
      have hhfl : ∀ r m, hf (M.lsmul r m) = ln r (hf m) := fun r m => h.map_lsmul' r m
      have hhfr : ∀ r m, hf (M.rsmul r m) = rn r (hf m) := fun r m => h.map_rsmul' r m
      { toFun := fun m => trMap (hf m)
        map_zero' := by change trMap (hf 0) = 0; rw [hhf0, map_zero]
        map_add' := fun x y => by change trMap (hf (x + y)) = trMap (hf x) + trMap (hf y); rw [hhfa, map_add]
        map_lsmul' := fun s hs m => by
          change trMap (hf (M.lsmul s m)) = N.lsmul s (trMap (hf m))
          rw [hhfl]
          have hcomm : ∀ t : R ⊗[F.Rs] N.carrier, trMap (ln s t) = N.lsmul s (trMap t) := by
            intro t
            induction t using TensorProduct.induction_on with
            | zero => rw [hln_zero, map_zero, map_zero]
            | tmul x y =>
              rw [hln_tmul, htr_tmul, htr_tmul]
              have hs' : (F.trace (s * x)).1 = s * (F.trace x).1 :=
                congrArg Subtype.val (F.trace_smul ⟨s, hs⟩ x)
              rw [hs', map_mul]; rfl
            | add u v hu hv =>
              rw [hln_add, map_add, map_add, hu, hv, map_add]
          exact hcomm (hf m)
        map_rsmul' := fun r m => by
          change trMap (hf (M.rsmul r m)) = N.rsmul r (trMap (hf m))
          rw [hhfr]
          have hcomm : ∀ t : R ⊗[F.Rs] N.carrier, trMap (rn r t) = N.rsmul r (trMap t) := by
            intro t
            induction t using TensorProduct.induction_on with
            | zero => rw [hrn_zero, map_zero, map_zero]
            | tmul x y =>
              rw [hrn_tmul, htr_tmul, htr_tmul]
              exact N.lr_comm _ r y
            | add u v hu hv =>
              rw [hrn_add, map_add, map_add, hu, hv, map_add]
          exact hcomm (hf m) }
    refine ⟨{
      toFun := toR
      invFun := invR
      left_inv := fun g => by
        let gf : M.carrier → N.carrier := fun m => g.toFun m
        have hgf_sum : ∀ (f : Fin F.m → M.carrier), gf (∑ i, f i) = ∑ i, gf (f i) :=
          fun f => map_sum g.toAddMonoidHom f Finset.univ
        have hfun : ∀ m : M.carrier, (invR (toR g)).toFun m = gf m := by
          intro m
          change trMap (∑ i : Fin F.m, F.a i ⊗ₜ[F.Rs] gf (M.lsmul (F.b i) m)) = gf m
          rw [map_sum]
          calc ∑ i : Fin F.m, N.lsmul (F.trace (F.a i)).1 (gf (M.lsmul (F.b i) m))
              = ∑ i : Fin F.m, gf (M.lsmul (F.trace (F.a i)).1 (M.lsmul (F.b i) m)) :=
                Finset.sum_congr rfl fun i _ => (g.map_lsmul' _ (F.trace _).2 _).symm
            _ = gf (∑ i : Fin F.m, M.lsmul ((F.trace (1 * F.a i)).1 * F.b i) m) := by
                rw [hgf_sum]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [one_mul, map_mul]; rfl
            _ = gf (M.lsmul (∑ i : Fin F.m, (F.trace (1 * F.a i)).1 * F.b i) m) := by
                congr 1; rw [map_sum]
                have hsum_app : ∀ (s : Finset (Fin F.m)) (f : Fin F.m → AddMonoid.End M.carrier),
                    (∑ j ∈ s, f j) m = ∑ j ∈ s, f j m := fun s f => by
                  induction s using Finset.induction_on with
                  | empty => simp
                  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact congrArg (f a m + ·) ih
                exact (hsum_app Finset.univ _).symm
            _ = gf m := by rw [F.right_dual 1, map_one]; rfl
        exact lb_ext hfun
      right_inv := fun h => by
        let hf : M.carrier → R ⊗[F.Rs] N.carrier := fun m => h.toFun m
        have hhfl : ∀ r m, hf (M.lsmul r m) = ln r (hf m) := fun r m => h.map_lsmul' r m
        have hfun : ∀ m : M.carrier, (toR (invR h)).toFun m = hf m := by
          intro m
          change (∑ i : Fin F.m, F.a i ⊗ₜ[F.Rs] trMap (hf (M.lsmul (F.b i) m)) : R ⊗[F.Rs] N.carrier) = hf m
          have hlhs : ∑ i : Fin F.m, F.a i ⊗ₜ[F.Rs] trMap (hf (M.lsmul (F.b i) m)) =
              ∑ i : Fin F.m, F.a i ⊗ₜ[F.Rs] trMap (ln (F.b i) (hf m)) :=
            Finset.sum_congr rfl fun i _ => by rw [hhfl]
          rw [hlhs]
          have hcore : ∀ t : R ⊗[F.Rs] N.carrier,
              ∑ i : Fin F.m, F.a i ⊗ₜ[F.Rs] trMap (ln (F.b i) t) = t := by
            intro t
            induction t using TensorProduct.induction_on with
            | zero =>
              refine Finset.sum_eq_zero fun i _ => ?_
              rw [hln_zero, map_zero, TensorProduct.tmul_zero]
            | tmul x y =>
              have hstep : ∀ i : Fin F.m,
                  F.a i ⊗ₜ[F.Rs] trMap (ln (F.b i) (x ⊗ₜ[F.Rs] y)) =
                  ((F.trace (F.b i * x)).1 * F.a i) ⊗ₜ[F.Rs] y := fun i => by
                rw [hln_tmul, htr_tmul]
                exact (TensorProduct.smul_tmul (F.trace (F.b i * x)) (F.a i) y).symm
              rw [Finset.sum_congr rfl fun i _ => hstep i, ← TensorProduct.sum_tmul]
              have hsum2 : ∑ i : Fin F.m, (F.trace (F.b i * x)).1 * F.a i = x := by
                have hcomm : ∑ i : Fin F.m, (F.trace (F.b i * x)).1 * F.a i =
                    ∑ i : Fin F.m, F.a i * (F.trace (F.b i * x)).1 :=
                  Finset.sum_congr rfl fun i _ => mul_comm _ _
                rw [hcomm, F.left_dual x]
              rw [hsum2]
            | add u v hu hv =>
              calc ∑ i : Fin F.m, F.a i ⊗ₜ[F.Rs] trMap (ln (F.b i) (u + v))
                  = ∑ i : Fin F.m, (F.a i ⊗ₜ[F.Rs] trMap (ln (F.b i) u) +
                      F.a i ⊗ₜ[F.Rs] trMap (ln (F.b i) v)) :=
                    Finset.sum_congr rfl fun i _ => by
                      rw [hln_add, map_add, TensorProduct.tmul_add]
                _ = u + v := by rw [Finset.sum_add_distrib, hu, hv]
          exact hcore (hf m)
        exact rb_ext hfun }, fun _ _ => rfl⟩

/-- The `A_1` Demazure trace `(x r - x⁻¹ s(r)) / (x - x⁻¹)` as an additive map into `R^s`. -/
private lemma demazureBasis_spec {Λ : Type} [CommRing Λ] (k : ℤ) :
    (AddMonoidAlgebra.single (1 : ℤ) (1 : Λ) - AddMonoidAlgebra.single (-1 : ℤ) (1 : Λ)) *
      demazureBasis Λ k =
    AddMonoidAlgebra.single (k + 1) (1 : Λ) - AddMonoidAlgebra.single (-(k + 1)) (1 : Λ) := by
  have htel : ∀ n : ℕ, ∀ c : ℤ,
      (AddMonoidAlgebra.single (1 : ℤ) (1 : Λ) - AddMonoidAlgebra.single (-1 : ℤ) (1 : Λ)) *
        (∑ j ∈ Finset.range (n + 1), AddMonoidAlgebra.single (c - 2 * (j : ℤ)) (1 : Λ)) =
      AddMonoidAlgebra.single (c + 1) (1 : Λ) -
        AddMonoidAlgebra.single (c - 2 * (n : ℤ) - 1) (1 : Λ) := by
    intro n c
    induction n with
    | zero =>
      rw [Finset.range_one, Finset.sum_singleton, sub_eq_add_neg, add_mul, neg_mul,
        AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single]; simp [sub_eq_add_neg, add_comm]
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      have hterm : (AddMonoidAlgebra.single (1 : ℤ) (1 : Λ) -
          AddMonoidAlgebra.single (-1 : ℤ) (1 : Λ)) *
          AddMonoidAlgebra.single (c - 2 * ((n + 1 : ℕ) : ℤ)) (1 : Λ) =
          AddMonoidAlgebra.single (c - 2 * (n : ℤ) - 1) (1 : Λ) -
          AddMonoidAlgebra.single (c - 2 * ((n + 1 : ℕ) : ℤ) - 1) (1 : Λ) := by
        rw [sub_mul, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single]
        congr 1 <;> congr 1 <;> push_cast <;> ring
      rw [hterm]
      abel
  unfold demazureBasis
  by_cases hk0 : 0 ≤ k
  · rw [if_pos hk0, htel k.toNat k]
    have hk_eq : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk0
    congr 1; congr 1; omega
  · rw [if_neg hk0]
    by_cases hk1 : k = -1
    · rw [if_pos hk1, mul_zero, hk1]; simp
    · rw [if_neg hk1, mul_neg]
      have hm : ∃ m : ℕ, (-k - 1).toNat = m + 1 := ⟨(-k - 2).toNat, by omega⟩
      rcases hm with ⟨m, hm⟩
      have hk_eq : k = -((m : ℤ) + 2) := by omega
      rw [hm]
      have hsum_eq : ∑ j ∈ Finset.range (m + 1),
          AddMonoidAlgebra.single (k + 2 + 2 * (j : ℤ)) (1 : Λ) =
          ∑ j ∈ Finset.range (m + 1),
            AddMonoidAlgebra.single ((m : ℤ) - 2 * (j : ℤ)) (1 : Λ) := by
        refine Finset.sum_bij (fun j _ => m - j) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_range] at hj ⊢; omega
        · intro j1 hj1 j2 hj2 heq; simp only [Finset.mem_range] at hj1 hj2; omega
        · intro b hb; simp only [Finset.mem_range] at hb
          exact ⟨m - b, Finset.mem_range.mpr (by omega), by omega⟩
        · intro j hj; simp only [Finset.mem_range] at hj
          congr 1; omega
      rw [hsum_eq, htel m m]
      have he1 : (m : ℤ) + 1 = -(k + 1) := by omega
      have he2 : (m : ℤ) - 2 * (m : ℤ) - 1 = k + 1 := by omega
      rw [he1, he2]
      abel

private lemma laurentInv_single {Λ : Type} [CommRing Λ] (k : ℤ) (c : Λ) :
    laurentInv Λ (AddMonoidAlgebra.single k c) = AddMonoidAlgebra.single (-k) c := by
  unfold laurentInv
  rw [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]
  rfl

private lemma laurentInv_invol {Λ : Type} [CommRing Λ] (f : AddMonoidAlgebra Λ ℤ) :
    laurentInv Λ (laurentInv Λ f) = f := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | single k c => rw [laurentInv_single, laurentInv_single, neg_neg]

private lemma mul_x_sub_xinv_cancel {Λ : Type} [CommRing Λ] {f : AddMonoidAlgebra Λ ℤ}
    (h : (AddMonoidAlgebra.single (1 : ℤ) (1 : Λ) -
          AddMonoidAlgebra.single (-1 : ℤ) (1 : Λ)) * f = 0) : f = 0 := by
  have heq : AddMonoidAlgebra.single (1 : ℤ) (1 : Λ) - AddMonoidAlgebra.single (-1 : ℤ) (1 : Λ) =
      AddMonoidAlgebra.single (1 : ℤ) (1 : Λ) *
        (AddMonoidAlgebra.single (0 : ℤ) (1 : Λ) - AddMonoidAlgebra.single (-2 : ℤ) (1 : Λ)) := by
    rw [mul_sub, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single]
    simp
  have h0 : f * (AddMonoidAlgebra.single (0 : ℤ) (1 : Λ) -
      AddMonoidAlgebra.single (-2 : ℤ) (1 : Λ)) = 0 := by
    have h1 := congrArg (AddMonoidAlgebra.single (-1 : ℤ) (1 : Λ) * ·) h
    rw [heq, mul_zero, ← mul_assoc, ← mul_assoc, AddMonoidAlgebra.single_mul_single] at h1
    simp only [neg_add_cancel, mul_one] at h1
    have hone : AddMonoidAlgebra.single (0 : ℤ) (1 : Λ) = 1 := rfl
    rw [hone, one_mul, mul_comm] at h1
    exact h1
  by_contra hf
  have hsupp : f.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr (ama_coeff_ne_zero hf)
  let g0 : ℤ := f.coeff.support.min' hsupp
  have hg0_ne : f.coeff g0 ≠ 0 := Finsupp.mem_support_iff.mp (Finset.min'_mem _ hsupp)
  have hcoeff : (f * (AddMonoidAlgebra.single (0 : ℤ) (1 : Λ) -
      AddMonoidAlgebra.single (-2 : ℤ) (1 : Λ))).coeff (g0 - 2) = 0 := by rw [h0]; rfl
  rw [mul_sub] at hcoeff; change (f * AddMonoidAlgebra.single (0 : ℤ) (1 : Λ)).coeff (g0 - 2) - (f * AddMonoidAlgebra.single (-2 : ℤ) (1 : Λ)).coeff (g0 - 2) = 0 at hcoeff; rw [AddMonoidAlgebra.coeff_mul_single_apply, AddMonoidAlgebra.coeff_mul_single_apply] at hcoeff
  have hsub1 : g0 - 2 + -0 = g0 - 2 := by ring
  have hsub2 : g0 - 2 + -(-2) = g0 := by ring
  rw [hsub1, hsub2, mul_one, mul_one] at hcoeff
  have h1 : f.coeff (g0 - 2) = 0 := by
    by_contra hne
    have hle : g0 ≤ g0 - 2 := Finset.min'_le _ _ (Finsupp.mem_support_iff.mpr hne)
    omega
  rw [h1, zero_sub, neg_eq_zero] at hcoeff
  exact hg0_ne hcoeff

private lemma demazureBasis_inv {Λ : Type} [CommRing Λ] (k : ℤ) :
    laurentInv Λ (demazureBasis Λ k) = demazureBasis Λ k := by
  apply sub_eq_zero.mp
  apply mul_x_sub_xinv_cancel
  rw [mul_sub]
  have hinv_d : laurentInv Λ (AddMonoidAlgebra.single (1 : ℤ) (1 : Λ) -
      AddMonoidAlgebra.single (-1 : ℤ) (1 : Λ)) =
      -(AddMonoidAlgebra.single (1 : ℤ) (1 : Λ) - AddMonoidAlgebra.single (-1 : ℤ) (1 : Λ)) := by
    rw [map_sub, laurentInv_single, laurentInv_single]; simp
  have hlhs : (AddMonoidAlgebra.single (1 : ℤ) (1 : Λ) - AddMonoidAlgebra.single (-1 : ℤ) (1 : Λ)) *
      laurentInv Λ (demazureBasis Λ k) =
      -(laurentInv Λ ((AddMonoidAlgebra.single (1 : ℤ) (1 : Λ) -
        AddMonoidAlgebra.single (-1 : ℤ) (1 : Λ)) * demazureBasis Λ k)) := by
    rw [map_mul, hinv_d]; ring
  rw [hlhs, demazureBasis_spec, map_sub, laurentInv_single, laurentInv_single, neg_neg]
  abel

private lemma part3_witness (Λ : Type) [CommRing Λ] :
    ∃ F : FrobeniusData (AddMonoidAlgebra Λ ℤ),
      (∀ f : AddMonoidAlgebra Λ ℤ, f ∈ F.Rs ↔ laurentInv Λ f = f) ∧
      (∀ k : ℤ, (F.trace (AddMonoidAlgebra.single k (1 : Λ))).1 = demazureBasis Λ k) ∧
      F.m = 2 ∧
      (Nontrivial Λ →
        ∀ φ : RBimodHom (regBimod (AddMonoidAlgebra Λ ℤ)) (twistedBimod (laurentInv Λ)),
          ∀ x, φ.toFun x = 0) := by
  set R := AddMonoidAlgebra Λ ℤ
  set D : R := AddMonoidAlgebra.single (1 : ℤ) (1 : Λ) - AddMonoidAlgebra.single (-1 : ℤ) (1 : Λ)
  let Rs : Subring R :=
    { carrier := { f | laurentInv Λ f = f }
      one_mem' := map_one _
      mul_mem' := fun ha hb => by change laurentInv Λ _ = _; rw [map_mul, ha, hb]
      zero_mem' := map_zero _
      add_mem' := fun ha hb => by change laurentInv Λ _ = _; rw [map_add, ha, hb]
      neg_mem' := fun ha => by change laurentInv Λ _ = _; rw [map_neg, ha] }
  let Δ_fun : R →+ R :=
    { toFun := fun f => f.coeff.sum fun k c => AddMonoidAlgebra.single 0 c * demazureBasis Λ k
      map_zero' := by simp
      map_add' := fun a b => by
        change (a.coeff + b.coeff).sum _ = _
        exact Finsupp.sum_add_index' (fun _ => by simp) (fun k c1 c2 => by
          have : AddMonoidAlgebra.single (0 : ℤ) (c1 + c2) =
              AddMonoidAlgebra.single 0 c1 + AddMonoidAlgebra.single 0 c2 :=
            AddMonoidAlgebra.single_add 0 c1 c2
          rw [this, add_mul]) }
  have hΔ_single : ∀ k c, Δ_fun (AddMonoidAlgebra.single k c) =
      AddMonoidAlgebra.single 0 c * demazureBasis Λ k := fun k c => by
    change (Finsupp.single k c).sum (fun k' c' => AddMonoidAlgebra.single (0 : ℤ) c' * demazureBasis Λ k') = _
    rw [Finsupp.sum_single_index (by simp)]
  have hD_Δ : ∀ f : R, D * Δ_fun f =
      AddMonoidAlgebra.single (1 : ℤ) (1 : Λ) * f -
      AddMonoidAlgebra.single (-1 : ℤ) (1 : Λ) * laurentInv Λ f := by
    intro f
    induction f using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb =>
      rw [map_add, mul_add, ha, hb, mul_add, map_add, mul_add]; abel
    | single k c =>
      rw [hΔ_single, laurentInv_single]
      have hcomm : D * (AddMonoidAlgebra.single (0 : ℤ) c * demazureBasis Λ k) =
          AddMonoidAlgebra.single (0 : ℤ) c * (D * demazureBasis Λ k) := by ring
      rw [hcomm, demazureBasis_spec, mul_sub,
        AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
        AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single]
      simp [add_comm]
  have hΔ_inv : ∀ f : R, laurentInv Λ (Δ_fun f) = Δ_fun f := by
    intro f
    apply sub_eq_zero.mp
    apply mul_x_sub_xinv_cancel
    have hinv_D : laurentInv Λ D = -D := by
      change laurentInv Λ (AddMonoidAlgebra.single (1 : ℤ) (1 : Λ) -
        AddMonoidAlgebra.single (-1 : ℤ) (1 : Λ)) =
        -(AddMonoidAlgebra.single (1 : ℤ) (1 : Λ) - AddMonoidAlgebra.single (-1 : ℤ) (1 : Λ))
      rw [map_sub, laurentInv_single, laurentInv_single, neg_neg]
      abel
    calc D * (laurentInv Λ (Δ_fun f) - Δ_fun f)
        = -(laurentInv Λ (D * Δ_fun f)) - D * Δ_fun f := by
          rw [mul_sub, map_mul, hinv_D, neg_mul, neg_neg]
      _ = 0 := by
          rw [hD_Δ f, map_sub, map_mul, map_mul, laurentInv_single, laurentInv_single,
            laurentInv_invol]
          abel
  have hΔ_smul : ∀ (s : Rs) (f : R), Δ_fun (s.1 * f) = s.1 * Δ_fun f := by
    intro s f
    apply sub_eq_zero.mp
    apply mul_x_sub_xinv_cancel
    change D * (Δ_fun (s.1 * f) - s.1 * Δ_fun f) = 0
    rw [mul_sub, hD_Δ (s.1 * f), ← mul_assoc D s.1, mul_comm D s.1, mul_assoc s.1 D, hD_Δ f,
      map_mul, s.2]
    simp only [mul_sub, mul_left_comm]
    exact sub_self _
  let x : R := AddMonoidAlgebra.single (1 : ℤ) (1 : Λ)
  let xi : R := AddMonoidAlgebra.single (-1 : ℤ) (1 : Λ)
  have hxxi : x * xi = 1 := by
    change AddMonoidAlgebra.single (1 : ℤ) (1 : Λ) * AddMonoidAlgebra.single (-1 : ℤ) (1 : Λ) = 1
    rw [AddMonoidAlgebra.single_mul_single]
    simp
  have hD_eq : D = x - xi := rfl
  have hleft : ∀ r : R,
      (1 : R) * Δ_fun ((1 : R) * r) + xi * Δ_fun ((-xi) * r) = r := by
    intro r
    apply sub_eq_zero.mp
    apply mul_x_sub_xinv_cancel
    have hstep : ∀ (a b u v : R), a * b = 1 →
        (a * u - b * v) + b * (a * -(b * u) - b * -(a * v)) - (a - b) * u = 0 := by
      intro a b u v hab
      have hba : b * a = 1 := by rw [mul_comm, hab]
      calc (a * u - b * v) + b * (a * -(b * u) - b * -(a * v)) - (a - b) * u
          = (1 - b * a) * (b * u) + (b * (b * a) - b) * v := by ring
        _ = 0 := by rw [hba]; ring
    have hix : laurentInv Λ xi = x := by
      change laurentInv Λ (AddMonoidAlgebra.single (-1 : ℤ) (1 : Λ)) = AddMonoidAlgebra.single (1 : ℤ) (1 : Λ)
      rw [laurentInv_single, neg_neg]
    have h1 : D * ((1 : R) * Δ_fun ((1 : R) * r) + xi * Δ_fun ((-xi) * r) - r) =
        (x * r - xi * laurentInv Λ r) +
        xi * (x * -(xi * r) - xi * -(x * laurentInv Λ r)) - (x - xi) * r := by
      rw [mul_sub, mul_add, one_mul, one_mul, hD_Δ r, ← mul_assoc D xi, mul_comm D xi, mul_assoc xi D,
        hD_Δ ((-xi) * r), neg_mul, map_neg, map_mul, hix, mul_neg, mul_neg]
    rw [h1]
    exact hstep x xi r (laurentInv Λ r) hxxi
  let F : FrobeniusData R :=
    { Rs := Rs
      trace :=
        { toFun := fun r => ⟨Δ_fun r, hΔ_inv r⟩
          map_zero' := Subtype.ext Δ_fun.map_zero
          map_add' := fun a b => Subtype.ext (Δ_fun.map_add a b) }
      trace_smul := fun s r => Subtype.ext (hΔ_smul s r)
      m := 2
      a := ![1, xi]
      b := ![1, -xi]
      left_dual := fun r => by
        rw [Fin.sum_univ_two]
        exact hleft r
      right_dual := fun r => by
        rw [Fin.sum_univ_two]
        have h := hleft r
        simp only [one_mul] at h
        have hneg : xi * Δ_fun (-xi * r) = Δ_fun (r * xi) * -xi := by
          rw [neg_mul, Δ_fun.map_neg, mul_comm xi r, mul_neg, mul_neg, mul_comm (Δ_fun (r * xi)) xi]
        change Δ_fun (r * 1) * 1 + Δ_fun (r * xi) * (-xi) = r
        rw [mul_one, mul_one, ← hneg]
        exact h }
  refine ⟨F, fun _ => Iff.rfl, fun k => ?_, rfl, ?_⟩
  · change Δ_fun (AddMonoidAlgebra.single k 1) = demazureBasis Λ k
    rw [hΔ_single]
    have : AddMonoidAlgebra.single (0 : ℤ) (1 : Λ) = 1 := rfl
    rw [this, one_mul]
  · intro hnt φ y
    let e : (Fin 1 → ℤ) ≃+ ℤ := AddEquiv.funUnique (Fin 1) ℤ
    let w : (Fin 1 → ℤ) ≃+ (Fin 1 → ℤ) := AddEquiv.neg (Fin 1 → ℤ)
    have hw : w ≠ AddEquiv.refl _ := by
      intro heq
      have h1 := congrArg (fun f : (Fin 1 → ℤ) ≃+ (Fin 1 → ℤ) => f (fun _ => 1) 0) heq
      simp [w] at h1
    let toR : AddMonoidAlgebra Λ (Fin 1 → ℤ) ≃+* R :=
      AddMonoidAlgebra.mapDomainRingEquiv Λ e
    let R1 := AddMonoidAlgebra Λ (Fin 1 → ℤ)
    let φf : R → R := fun z => φ.toFun z
    have hφ0 : φf 0 = 0 := rb_map_zero φ
    have hφa : ∀ a b : R, φf (a + b) = φf a + φf b := fun a b => rb_map_add φ a b
    have hφl : ∀ a b : R, φf (a * b) = a * φf b := fun a b => φ.map_lsmul' a b
    have hφr : ∀ a b : R, φf (b * a) = φf b * laurentInv Λ a := fun a b => φ.map_rsmul' a b
    let φ' : RBimodHom (regBimod R1)
        (twistedBimod (AddMonoidAlgebra.mapDomainRingHom Λ w)) :=
      { toFun := fun (z : R1) => toR.symm (φf (toR z))
        map_zero' := by
          change toR.symm (φf (toR 0)) = 0
          rw [map_zero, hφ0, map_zero]
        map_add' := fun (u v : R1) => by
          change toR.symm (φf (toR (u + v))) = _
          rw [map_add, hφa, map_add]; rfl
        map_lsmul' := fun (r0 : R1) (z : R1) => by
          change toR.symm (φf (toR (r0 * z))) =
            r0 * toR.symm (φf (toR z))
          rw [map_mul, hφl, map_mul, toR.symm_apply_apply]
        map_rsmul' := fun (r0 : R1) (z : R1) => by
          change toR.symm (φf (toR (z * r0))) =
            toR.symm (φf (toR z)) * AddMonoidAlgebra.mapDomainRingHom Λ w r0
          rw [map_mul, hφr, map_mul]
          congr 1
          have hcomm : ∀ u : AddMonoidAlgebra Λ (Fin 1 → ℤ),
              toR.symm (laurentInv Λ (toR u)) = AddMonoidAlgebra.mapDomainRingHom Λ w u := by
            intro u
            induction u using AddMonoidAlgebra.induction_linear with
            | zero => simp
            | add a b ha hb => simp [map_add, ha, hb]
            | single g c =>
              apply toR.injective
              rw [toR.apply_symm_apply]
              have ht : ∀ u : Fin 1 → ℤ, toR (AddMonoidAlgebra.single u c) = AddMonoidAlgebra.single (e u) c :=
                fun u => by
                  show AddMonoidAlgebra.mapDomainRingHom Λ e.toAddMonoidHom (AddMonoidAlgebra.single u c) = _
                  rw [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]; rfl
              have hw_s : (AddMonoidAlgebra.mapDomainRingHom Λ w) (AddMonoidAlgebra.single g c) =
                  AddMonoidAlgebra.single (w g) c := by
                rw [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]
                rfl
              rw [ht g, laurentInv_single, hw_s, ht (w g)]
              congr 1
          exact hcomm r0 }
    let yR : R := y
    have hz := part1a w hw φ' (toR.symm yR)
    have h0 : toR.symm (φf yR) = 0 := by
      change toR.symm (φf (toR (toR.symm yR))) = 0 at hz
      rwa [toR.apply_symm_apply] at hz
    have hres : φf y = 0 := toR.symm.injective (by rw [h0, map_zero])
    exact hres

end OMA2208Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_2208_01665.main :=
  ⟨fun _ _ _ _ w hw φ x => OMA2208Proof.part1a w hw φ x,
   fun _ _ _ _ Ne N Q i p hi _ hex ⟨m, filt, hb, ht, hm, hq⟩ =>
     OMA2208Proof.part1b Ne N Q i p hi hex m filt hb ht hm hq,
   fun _ _ F M N => OMA2208Proof.part2_adj F M N,
   fun Λ _ => OMA2208Proof.part3_witness Λ⟩

