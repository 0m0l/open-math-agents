import OMAStatements.S_mo_87800
import Mathlib.Algebra.Algebra.Rat
import Mathlib.CategoryTheory.Localization.Predicate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Disproof of MathOverflow 87800

Over `k = ℚ`, we construct a `4`-dimensional strictly graded-commutative differential graded
algebra `R = S` (concentrated in degrees `0, 2, 3`, with basis `1` in degree `0`, `x, y` in degree
`2`, and `c` in degree `3`, zero differential, and trivial products in positive degree) and an
`8`-dimensional noncommutative dg-algebra `X` (concentrated in degrees `0, 2, 3, 4`, with basis
`1`, `bx, by`, `bc, uxy, uyx`, `wxy, wyx`, products `bx * by = wxy` and `by * bx = wyx`, and
differential `d(uxy) = wxy`, `d(uyx) = wyx`), together with two dg-algebra quasi-isomorphisms
`f, g : X → R` that both send `bx ↦ x`, `by ↦ y`, `bc ↦ c`, `uyx ↦ 0`, `wxy ↦ 0`, `wyx ↦ 0`, while
`f(uxy) = 0` and `g(uxy) = c`.

For the K-projective `2`-cell right dg-`R`-modules `M = R ⊕ s R` (`|s| = 1`, `d(s) = x`) and
`N = R ⊕ t R` (`|t| = 1`, `d(t) = y`), their derived tensor product `M ⊗^L_R N` is represented by
`P₁ = R ⊕ s R ⊕ t R ⊕ u R` (`|u| = 2`, `d(u) = t x - s y`). Under the derived equivalence
`F = (- ⊗^L_X R_g) ∘ Res_f : D(R) ⥤ D(R)`:
* `PM = X ⊕ s X` (`d(s) = bx`) and `PN = X ⊕ t X` (`d(t) = by`) resolve `Res_f M` and `Res_f N` and
  extend along `g` to `M` and `N`, so `F(M) ⊗^L_R F(N)` is represented by `P₁`;
* `PMN = X ⊕ s X ⊕ t X ⊕ u X` (`d(u) = t bx - s by + (uxy - uyx)`) is a K-projective resolution of
  `Res_f P₁` and extends along `g` to `P₂ = R ⊕ s R ⊕ t R ⊕ u R` with `d(u) = t x - s y + c`,
  representing `F(M ⊗^L_R N)`.

Every degree-`0` right dg-`R`-module morphism `Φ : P₂ → P₁` vanishes on the degree-`0` generator
`1`, because `d(Φ(s)) = Φ(x)` and `d(Φ(t)) = Φ(y)` force `Φ(s) = α s` and `Φ(t) = α t` when
`Φ(1) = α · 1`, and then comparing the `c`-coefficient of `d(Φ(u))` with `Φ(t x - s y + c)` forces
`α = 0`. Since `P₂` is K-projective, the homotopy-class functor `Hom_{K(R)}(P₂, -)` and `H⁰(-)`
both invert all quasi-isomorphisms and descend to the categorical localization `D(R)`, proving that
`P₂` and `P₁` are not isomorphic in `D(R)`.
-/

namespace Mo87800

open CategoryTheory OMA.S_mo_87800

/-! ### Section 1: Mapping cones, K-projective homotopy invariance, and localization obstruction -/

section Obstruction

variable {k : Type} [CommRing k] {A : DGAlgebra k}

private lemma negOnePow_succ (n : ℤ) : (n + 1).negOnePow = -n.negOnePow := by
  rw [Int.negOnePow_add, Int.negOnePow_one, mul_neg_one]

private lemma negOnePow_pred (n : ℤ) : (n - 1).negOnePow = -n.negOnePow := by
  have h := negOnePow_succ (n - 1)
  rw [sub_add_cancel] at h
  exact neg_eq_iff_eq_neg.1 h.symm

private lemma negOnePow_sub_two (n : ℤ) : (n - 2).negOnePow = n.negOnePow := by
  rw [show n - 2 = (n - 1) - 1 by ring, negOnePow_pred, negOnePow_pred, neg_neg]

private lemma zsmul_neg_left {V : Type*} [SubtractionMonoid V] (z : ℤˣ) (v : V) :
    (-z) • v = -(z • v) := by
  rw [Units.smul_def, Units.smul_def, Units.val_neg, neg_zsmul]

private lemma zsmul_one_left {V : Type*} [SubNegMonoid V] (v : V) : (1 : ℤˣ) • v = v := by
  rw [Units.smul_def, Units.val_one, one_zsmul]

private lemma zsmul_neg_one_left {V : Type*} [SubtractionMonoid V] (v : V) :
    (-1 : ℤˣ) • v = -v := by
  rw [Units.smul_def, Units.val_neg, Units.val_one, neg_one_zsmul]

private lemma internal_of_prod {V₁ V₂ : Type} [AddCommGroup V₁] [AddCommGroup V₂]
    [Module k V₁] [Module k V₂] {P₁ : ℤ → Submodule k V₁} {P₂ : ℤ → Submodule k V₂}
    (h₁ : DirectSum.IsInternal P₁) (h₂ : DirectSum.IsInternal P₂) (sh : ℤ) :
    DirectSum.IsInternal (fun n : ℤ => (P₁ (n + sh)).prod (P₂ n)) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at h₁ h₂ ⊢
  refine ⟨?_, ?_⟩
  · rw [iSupIndep_def]
    intro i
    rw [Submodule.disjoint_def]
    rintro ⟨x₁, x₂⟩ ⟨hx₁, hx₂⟩ hsup
    have hle : (⨆ (j : ℤ) (_ : j ≠ i), (P₁ (j + sh)).prod (P₂ j)) ≤
        (⨆ (m : ℤ) (_ : m ≠ i + sh), P₁ m).prod (⨆ (j : ℤ) (_ : j ≠ i), P₂ j) := by
      refine iSup₂_le fun j hj => Submodule.prod_mono ?_ ?_
      · exact le_iSup₂_of_le (j + sh) (fun h => hj (add_right_cancel h)) le_rfl
      · exact le_iSup₂_of_le j hj le_rfl
    have hmem := hle hsup
    have h01 : x₁ = 0 := Submodule.disjoint_def.1 (iSupIndep_def.1 h₁.1 (i + sh)) x₁ hx₁ hmem.1
    have h02 : x₂ = 0 := Submodule.disjoint_def.1 (iSupIndep_def.1 h₂.1 i) x₂ hx₂ hmem.2
    rw [h01, h02]
    rfl
  · rw [eq_top_iff]
    rintro ⟨x₁, x₂⟩ _
    have hx₁ : x₁ ∈ ⨆ m : ℤ, P₁ m := by rw [h₁.2]; trivial
    have hx₂ : x₂ ∈ ⨆ n : ℤ, P₂ n := by rw [h₂.2]; trivial
    have hleft : (x₁, (0 : V₂)) ∈ ⨆ n : ℤ, (P₁ (n + sh)).prod (P₂ n) := by
      refine Submodule.iSup_induction P₁ (motive := fun v =>
        (v, (0 : V₂)) ∈ ⨆ n : ℤ, (P₁ (n + sh)).prod (P₂ n)) hx₁ ?_ ?_ ?_
      · intro m v hv
        refine Submodule.mem_iSup_of_mem (m - sh) ?_
        exact ⟨by rwa [sub_add_cancel], zero_mem _⟩
      · exact zero_mem _
      · intro u v hu hv
        simpa only [Prod.mk_add_mk, add_zero] using add_mem hu hv
    have hright : ((0 : V₁), x₂) ∈ ⨆ n : ℤ, (P₁ (n + sh)).prod (P₂ n) := by
      refine Submodule.iSup_induction P₂ (motive := fun v =>
        ((0 : V₁), v) ∈ ⨆ n : ℤ, (P₁ (n + sh)).prod (P₂ n)) hx₂ ?_ ?_ ?_
      · intro n v hv
        exact Submodule.mem_iSup_of_mem n ⟨zero_mem _, hv⟩
      · exact zero_mem _
      · intro u v hu hv
        simpa only [Prod.mk_add_mk, zero_add] using add_mem hu hv
    simpa only [Prod.mk_add_mk, add_zero, zero_add] using add_mem hleft hright

/-- The mapping cone of a right dg-`A`-module morphism `s : N₁ → N₂`, with degree-`n` piece
`N₁^{n+1} × N₂^n` and differential `(x, y) ↦ (-d x, d y - s x)`. -/
private def mappingCone {N₁ N₂ : DGModule A} (s : DGModHom N₁ N₂) : DGModule A where
  carrier := N₁.carrier × N₂.carrier
  smulRight :=
    { toFun := fun p =>
        { toFun := fun a => (N₁.smulRight p.1 a, N₂.smulRight p.2 a)
          map_add' := fun a b => by simp only [map_add]; rfl
          map_smul' := fun c a => by simp only [map_smul, RingHom.id_apply]; rfl }
      map_add' := fun p q => by ext a <;> simp only [LinearMap.coe_mk, AddHom.coe_mk,
        Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]
      map_smul' := fun c p => by ext a <;> simp only [LinearMap.coe_mk, AddHom.coe_mk,
        Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, RingHom.id_apply] }
  smulRight_one p := Prod.ext (N₁.smulRight_one p.1) (N₂.smulRight_one p.2)
  smulRight_mul p a b := Prod.ext (N₁.smulRight_mul p.1 a b) (N₂.smulRight_mul p.2 a b)
  part n := (N₁.part (n + 1)).prod (N₂.part n)
  isInternal := internal_of_prod N₁.isInternal N₂.isInternal 1
  smulRight_mem := by
    rintro p q ⟨x, y⟩ a ⟨hx, hy⟩ ha
    refine ⟨?_, N₂.smulRight_mem hy ha⟩
    rw [show p + q + 1 = p + 1 + q by ring]
    exact N₁.smulRight_mem hx ha
  diff :=
    { toFun := fun p => (-N₁.diff p.1, N₂.diff p.2 - s.toLinearMap p.1)
      map_add' := fun p q => by
        ext <;> simp only [Prod.fst_add, Prod.snd_add, map_add] <;> abel
      map_smul' := fun c p => by
        ext <;> simp only [Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply,
          smul_neg, smul_sub] }
  diff_mem := by
    rintro n ⟨x, y⟩ ⟨hx, hy⟩
    exact ⟨neg_mem (N₁.diff_mem hx), sub_mem (N₂.diff_mem hy) (s.map_mem hx)⟩
  diff_diff p := by
    refine Prod.ext ?_ ?_
    · change -N₁.diff (-N₁.diff p.1) = 0
      rw [map_neg, neg_neg, N₁.diff_diff]
    · change N₂.diff (N₂.diff p.2 - s.toLinearMap p.1) - s.toLinearMap (-N₁.diff p.1) = 0
      rw [map_sub, N₂.diff_diff, map_neg, s.map_diff]
      abel
  leibniz := by
    rintro p ⟨x, y⟩ ⟨hx, hy⟩ a
    have hx' : x ∈ N₁.part (p + 1) := hx
    have hy' : y ∈ N₂.part p := hy
    refine Prod.ext ?_ ?_
    · change -N₁.diff (N₁.smulRight x a) =
        N₁.smulRight (-N₁.diff x) a + p.negOnePow • N₁.smulRight x (A.diff a)
      rw [N₁.leibniz hx' a, negOnePow_succ p, zsmul_neg_left, neg_add, neg_neg, map_neg,
        LinearMap.neg_apply]
    · change N₂.diff (N₂.smulRight y a) - s.toLinearMap (N₁.smulRight x a) =
        N₂.smulRight (N₂.diff y - s.toLinearMap x) a + p.negOnePow • N₂.smulRight y (A.diff a)
      rw [N₂.leibniz hy' a, s.map_smulRight, map_sub, LinearMap.sub_apply]
      abel

private lemma mappingCone_isAcyclic {N₁ N₂ : DGModule A} {s : DGModHom N₁ N₂}
    (hs : s.IsQuasiIso) : IsAcyclic (mappingCone s) := by
  rintro n ⟨x, y⟩ ⟨hx, hy⟩ hd
  have hdx : N₁.diff x = 0 := neg_eq_zero.1 (congr_arg Prod.fst hd)
  have hsx : s.toLinearMap x = N₂.diff y := (sub_eq_zero.1 (congr_arg Prod.snd hd)).symm
  have hyn : y ∈ N₂.part (n + 1 - 1) := by rw [add_sub_cancel_right]; exact hy
  obtain ⟨x', hx', rfl⟩ := hs.2 (n + 1) x hx hdx ⟨y, hyn, hsx⟩
  have hx'n : x' ∈ N₁.part n := by simpa only [add_sub_cancel_right] using hx'
  have hy' : y - s.toLinearMap x' ∈ N₂.part n := sub_mem hy (s.map_mem hx'n)
  have hdy' : N₂.diff (y - s.toLinearMap x') = 0 := by
    rw [map_sub, ← s.map_diff, ← hsx, sub_self]
  obtain ⟨u, hu, hdu, z, hz, huz⟩ := hs.1 n (y - s.toLinearMap x') hy' hdy'
  refine ⟨(-u - x', -z), ⟨?_, neg_mem hz⟩, ?_⟩
  · change -u - x' ∈ N₁.part (n - 1 + 1)
    rw [sub_add_cancel]
    exact sub_mem (neg_mem hu) hx'n
  · refine Prod.ext ?_ ?_
    · change N₁.diff x' = -N₁.diff (-u - x')
      rw [map_sub, map_neg, hdu]
      abel
    · change y = N₂.diff (-z) - s.toLinearMap (-u - x')
      rw [map_neg, ← huz, map_sub, map_neg]
      abel

/-- Desuspension `E[-1]` of a right dg-`A`-module `E`, with degree-`n` piece `E^{n-1}` and
differential `-d_E`. -/
private def desuspend (E : DGModule A) : DGModule A where
  carrier := E.carrier
  smulRight := E.smulRight
  smulRight_one := E.smulRight_one
  smulRight_mul := E.smulRight_mul
  part n := E.part (n - 1)
  isInternal := by
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    have hE := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).1 E.isInternal
    refine ⟨?_, ?_⟩
    · rw [iSupIndep_def]
      intro i
      refine Disjoint.mono_right ?_ (iSupIndep_def.1 hE.1 (i - 1))
      exact iSup₂_le fun j hj => le_iSup₂_of_le (j - 1) (fun h => hj (sub_left_injective h)) le_rfl
    · rw [eq_top_iff, ← hE.2]
      exact iSup_le fun m => le_iSup_of_le (m + 1) (by simp only [add_sub_cancel_right]; exact
        le_rfl)
  smulRight_mem := by
    intro p q m a hm ha
    rw [show p + q - 1 = p - 1 + q by ring]
    exact E.smulRight_mem hm ha
  diff := -E.diff
  diff_mem := by
    intro n m hm
    rw [show n + 1 - 1 = n - 1 + 1 by ring]
    exact neg_mem (E.diff_mem hm)
  diff_diff m := by
    simp only [LinearMap.neg_apply, map_neg, neg_neg, E.diff_diff]
  leibniz := by
    intro p m hm a
    simp only [LinearMap.neg_apply]
    have hp : (p - 1).negOnePow = -p.negOnePow := by
      have h := negOnePow_succ (p - 1)
      rw [sub_add_cancel] at h
      exact neg_eq_iff_eq_neg.1 h.symm
    rw [E.leibniz hm a, hp, neg_add, map_neg, LinearMap.neg_apply, zsmul_neg_left, neg_neg]

private lemma desuspend_isAcyclic {E : DGModule A} (hE : IsAcyclic E) :
    IsAcyclic (desuspend E) := by
  intro n e he hde
  have h0 : E.diff e = 0 := neg_eq_zero.1 hde
  obtain ⟨e', he', rfl⟩ := hE (n - 1) e he h0
  exact ⟨-e', neg_mem he', by change E.diff e' = -E.diff (-e'); rw [map_neg, neg_neg]⟩

private def subHom {M N : DGModule A} (φ ψ : DGModHom M N) : DGModHom M N where
  toLinearMap := φ.toLinearMap - ψ.toLinearMap
  map_smulRight m a := by
    simp only [LinearMap.sub_apply, φ.map_smulRight, ψ.map_smulRight, map_sub]
  map_mem hm := sub_mem (φ.map_mem hm) (ψ.map_mem hm)
  map_diff m := by simp only [LinearMap.sub_apply, φ.map_diff, ψ.map_diff, map_sub]

private def homotopySetoid (P N : DGModule A) : Setoid (DGModHom P N) where
  r φ ψ := IsNullHomotopic (subHom φ ψ)
  iseqv :=
    { refl := fun φ =>
        ⟨0, fun _ => zero_mem _, fun _ _ => by simp, fun m => by simp [subHom]⟩
      symm := by
        rintro φ ψ ⟨h, hmem, hsmul, heq⟩
        refine ⟨-h, fun hm => neg_mem (hmem hm), fun m a => by simp [hsmul], fun m => ?_⟩
        have hm := congr_arg Neg.neg (heq m)
        simp only [subHom, LinearMap.sub_apply, LinearMap.neg_apply, map_neg] at hm ⊢
        abel_nf at hm ⊢
        exact hm
      trans := by
        rintro φ ψ χ ⟨h₁, hm₁, hs₁, he₁⟩ ⟨h₂, hm₂, hs₂, he₂⟩
        refine ⟨h₁ + h₂, fun hm => add_mem (hm₁ hm) (hm₂ hm),
          fun m a => by simp [hs₁, hs₂], fun m => ?_⟩
        have h1 := he₁ m
        have h2 := he₂ m
        simp only [subHom, LinearMap.sub_apply, LinearMap.add_apply, map_add] at h1 h2 ⊢
        calc
          φ.toLinearMap m - χ.toLinearMap m =
              (φ.toLinearMap m - ψ.toLinearMap m) + (ψ.toLinearMap m - χ.toLinearMap m) := by abel
          _ = _ := by rw [h1, h2]; abel }

private def compHom {L M N : DGModule A} (φ : DGModHom L M) (ψ : DGModHom M N) :
    DGModHom L N :=
  CategoryStruct.comp (X := L) (Y := M) (Z := N) φ ψ

private def HomK (P N : DGModule A) : Type := Quotient (homotopySetoid P N)

private def homKMap (P : DGModule A) {N₁ N₂ : DGModule A} (s : DGModHom N₁ N₂) :
    HomK P N₁ → HomK P N₂ :=
  Quotient.lift (fun φ => Quotient.mk (homotopySetoid P N₂) (compHom φ s)) (by
    rintro φ ψ ⟨h, hmem, hsmul, heq⟩
    apply Quotient.sound
    refine ⟨s.toLinearMap.comp h, fun hm => s.map_mem (hmem hm),
      fun m a => by simp [hsmul, s.map_smulRight], fun m => ?_⟩
    have hm := congr_arg s.toLinearMap (heq m)
    change s.toLinearMap (φ.toLinearMap m) - s.toLinearMap (ψ.toLinearMap m) =
      N₂.diff (s.toLinearMap (h m)) + s.toLinearMap (h (P.diff m))
    rw [← map_sub]; exact hm.trans (by rw [map_add, s.map_diff]))

private lemma homKMap_bijective {P N₁ N₂ : DGModule A} (hP : IsKProjective P)
    {s : DGModHom N₁ N₂} (hs : s.IsQuasiIso) : Function.Bijective (homKMap P s) := by
  have hacyc : IsAcyclic (mappingCone s) := mappingCone_isAcyclic hs
  refine ⟨?_, ?_⟩
  · intro q₁ q₂ hq
    refine Quotient.inductionOn₂ q₁ q₂ (fun φ₁ φ₂ hq => ?_) hq
    obtain ⟨kL, hkmem, hksmul, hkeq⟩ : IsNullHomotopic (subHom (compHom φ₁ s) (compHom φ₂ s)) :=
      Quotient.exact (s := homotopySetoid P N₂) hq
    set δ : DGModHom P N₁ := subHom φ₁ φ₂
    let θ : DGModHom P (desuspend (mappingCone s)) :=
      { toLinearMap :=
          { toFun := fun p => (δ.toLinearMap p, kL p)
            map_add' := fun p q => by simp only [map_add]; rfl
            map_smul' := fun c p => by simp only [map_smul, RingHom.id_apply]; rfl }
        map_smulRight := fun p a => Prod.ext (δ.map_smulRight p a) (hksmul p a)
        map_mem := fun {n} {p} hp => by
          refine ⟨?_, hkmem hp⟩
          change δ.toLinearMap p ∈ N₁.part (n - 1 + 1)
          rw [sub_add_cancel]
          exact δ.map_mem hp
        map_diff := fun p => by
          refine Prod.ext ?_ ?_
          · change δ.toLinearMap (P.diff p) = -(-N₁.diff (δ.toLinearMap p))
            rw [neg_neg, δ.map_diff]
          · have hk : s.toLinearMap (φ₁.toLinearMap p) - s.toLinearMap (φ₂.toLinearMap p) =
                N₂.diff (kL p) + kL (P.diff p) := hkeq p
            rw [← map_sub] at hk
            change kL (P.diff p) =
              -(N₂.diff (kL p) - s.toLinearMap (φ₁.toLinearMap p - φ₂.toLinearMap p))
            rw [eq_sub_of_add_eq' hk.symm]
            abel }
    obtain ⟨h, hhmem, hhsmul, hheq⟩ := hP (desuspend (mappingCone s)) (desuspend_isAcyclic hacyc) θ
    apply Quotient.sound
    refine ⟨(LinearMap.fst k N₁.carrier N₂.carrier).comp h, ?_, ?_, ?_⟩
    · intro n p hp
      have hm : (h p).1 ∈ N₁.part (n - 1 - 1 + 1) := (hhmem hp).1
      rwa [sub_add_cancel] at hm
    · intro p a
      exact congr_arg Prod.fst (hhsmul p a)
    · intro p
      have hp : δ.toLinearMap p = -(-N₁.diff (h p).1) + (h (P.diff p)).1 :=
        congr_arg Prod.fst (hheq p)
      rw [neg_neg] at hp
      exact hp
  · intro qψ
    refine Quotient.inductionOn qψ (fun ψ => ?_)
    let ιψ : DGModHom P (mappingCone s) :=
      { toLinearMap := (LinearMap.inr k N₁.carrier N₂.carrier).comp ψ.toLinearMap
        map_smulRight := fun p a => Prod.ext
          (by change (0 : N₁.carrier) = N₁.smulRight 0 a; rw [map_zero, LinearMap.zero_apply])
          (ψ.map_smulRight p a)
        map_mem := fun hp => ⟨zero_mem _, ψ.map_mem hp⟩
        map_diff := fun p => Prod.ext
          (by change (0 : N₁.carrier) = -N₁.diff 0; rw [map_zero, neg_zero])
          (by change ψ.toLinearMap (P.diff p) = N₂.diff (ψ.toLinearMap p) - s.toLinearMap 0
              rw [map_zero, sub_zero, ψ.map_diff]) }
    obtain ⟨h, hhmem, hhsmul, hheq⟩ := hP (mappingCone s) hacyc ιψ
    let φ : DGModHom P N₁ :=
      { toLinearMap := -((LinearMap.fst k N₁.carrier N₂.carrier).comp h)
        map_smulRight := fun p a => by
          have h1 : (h (P.smulRight p a)).1 = N₁.smulRight (h p).1 a :=
            congr_arg Prod.fst (hhsmul p a)
          change -(h (P.smulRight p a)).1 = N₁.smulRight (-(h p).1) a
          rw [h1, map_neg, LinearMap.neg_apply]
        map_mem := fun {n} {p} hp => by
          have hm := (hhmem hp).1
          rw [sub_add_cancel] at hm
          exact neg_mem hm
        map_diff := fun p => by
          have hp := congr_arg Prod.fst (hheq p)
          change (0 : N₁.carrier) = -N₁.diff (h p).1 + (h (P.diff p)).1 at hp
          have h1 : (h (P.diff p)).1 = N₁.diff (h p).1 := by
            have := eq_neg_of_add_eq_zero_right hp.symm
            rwa [neg_neg] at this
          change -(h (P.diff p)).1 = N₁.diff (-(h p).1)
          rw [h1, map_neg] }
    refine ⟨Quotient.mk (homotopySetoid P N₁) φ, Quotient.sound ?_⟩
    refine ⟨-((LinearMap.snd k N₁.carrier N₂.carrier).comp h),
      fun hp => neg_mem (hhmem hp).2,
      fun p a => by
        have h1 : (h (P.smulRight p a)).2 = N₂.smulRight (h p).2 a :=
          congr_arg Prod.snd (hhsmul p a)
        change -(h (P.smulRight p a)).2 = N₂.smulRight (-(h p).2) a
        rw [h1, map_neg, LinearMap.neg_apply],
      fun p => ?_⟩
    have hp := congr_arg Prod.snd (hheq p)
    change ψ.toLinearMap p = (N₂.diff (h p).2 - s.toLinearMap (h p).1) + (h (P.diff p)).2 at hp
    change s.toLinearMap (-(h p).1) - ψ.toLinearMap p = N₂.diff (-(h p).2) + -(h (P.diff p)).2
    rw [hp, map_neg, map_neg]
    abel

private def homKFunctor (P : DGModule A) : DGModule A ⥤ Type where
  obj N := HomK P N
  map s := TypeCat.ofHom (homKMap P s)
  map_id _ := by
    ext x
    exact Quotient.inductionOn x fun _ => rfl
  map_comp _ _ := by
    ext x
    exact Quotient.inductionOn x fun _ => rfl

private def Cocycle0 (N : DGModule A) : Type :=
  { y : N.carrier // y ∈ N.part 0 ∧ N.diff y = 0 }

private def coboundary0Setoid (N : DGModule A) : Setoid (Cocycle0 N) where
  r u v := ∃ z : N.carrier, z ∈ N.part (-1) ∧ u.1 - v.1 = N.diff z
  iseqv :=
    { refl := fun _ => ⟨0, zero_mem _, by simp⟩
      symm := by
        rintro _ _ ⟨z, hz, heq⟩
        exact ⟨-z, neg_mem hz, by rw [map_neg, ← heq]; abel⟩
      trans := by
        rintro _ _ _ ⟨z₁, hz₁, he₁⟩ ⟨z₂, hz₂, he₂⟩
        refine ⟨z₁ + z₂, add_mem hz₁ hz₂, ?_⟩
        rw [map_add, ← he₁, ← he₂]
        abel }

private def Cohom0 (N : DGModule A) : Type := Quotient (coboundary0Setoid N)

private def cohom0Mk {N : DGModule A} (u : Cocycle0 N) : Cohom0 N :=
  Quotient.mk (coboundary0Setoid N) u

private def cohom0Zero (N : DGModule A) : Cohom0 N :=
  cohom0Mk ⟨0, zero_mem _, map_zero _⟩

private def cohom0Map {N₁ N₂ : DGModule A} (s : DGModHom N₁ N₂) : Cohom0 N₁ → Cohom0 N₂ :=
  Quotient.lift
    (fun u : Cocycle0 N₁ => cohom0Mk
      ⟨s.toLinearMap u.1, s.map_mem u.2.1, by rw [← s.map_diff, u.2.2, map_zero]⟩)
    (by
      rintro u v ⟨z, hz, heq⟩
      apply Quotient.sound
      exact ⟨s.toLinearMap z, s.map_mem hz, by rw [← map_sub, heq, s.map_diff]⟩)

private def cohom0Functor (A : DGAlgebra k) : DGModule A ⥤ Type where
  obj N := Cohom0 N
  map s := TypeCat.ofHom (cohom0Map s)
  map_id _ := by
    ext x
    exact Quotient.inductionOn x fun _ => rfl
  map_comp _ _ := by
    ext x
    exact Quotient.inductionOn x fun _ => rfl

private lemma cohom0Map_bijective {N₁ N₂ : DGModule A} {s : DGModHom N₁ N₂}
    (hs : s.IsQuasiIso) : Function.Bijective (cohom0Map s) := by
  refine ⟨?_, ?_⟩
  · intro q₁ q₂ hq
    refine Quotient.inductionOn₂ q₁ q₂ (fun u v hq => ?_) hq
    obtain ⟨z, hz, heq⟩ := Quotient.exact (s := coboundary0Setoid N₂) hq
    change s.toLinearMap u.1 - s.toLinearMap v.1 = N₂.diff z at heq
    rw [← map_sub] at heq
    obtain ⟨x', hx', hx'eq⟩ := hs.2 0 (u.1 - v.1) (sub_mem u.2.1 v.2.1)
      (by rw [map_sub, u.2.2, v.2.2, sub_zero]) ⟨z, by simpa using hz, heq⟩
    exact Quotient.sound ⟨x', by simpa using hx', hx'eq⟩
  · intro qy
    refine Quotient.inductionOn qy (fun y => ?_)
    obtain ⟨x, hx, hdx, z, hz, hxz⟩ := hs.1 0 y.1 y.2.1 y.2.2
    exact ⟨cohom0Mk ⟨x, hx, hdx⟩, Quotient.sound ⟨z, by simpa using hz, hxz⟩⟩

private def evalMap {P : DGModule A} (p₀ : P.carrier) (hp₀ : p₀ ∈ P.part 0)
    (hdp₀ : P.diff p₀ = 0) (N : DGModule A) : HomK P N → Cohom0 N :=
  Quotient.lift
    (fun φ : DGModHom P N => cohom0Mk
      ⟨φ.toLinearMap p₀, φ.map_mem hp₀, by rw [← φ.map_diff, hdp₀, map_zero]⟩)
    (by
      rintro φ ψ ⟨h, hhmem, _, hheq⟩
      apply Quotient.sound
      refine ⟨h p₀, by simpa using hhmem hp₀, ?_⟩
      have := hheq p₀
      rw [hdp₀, map_zero, add_zero] at this
      exact this)

private def evalNatTrans {P : DGModule A} (p₀ : P.carrier) (hp₀ : p₀ ∈ P.part 0)
    (hdp₀ : P.diff p₀ = 0) : homKFunctor P ⟶ cohom0Functor A where
  app N := TypeCat.ofHom (evalMap p₀ hp₀ hdp₀ N)
  naturality _ _ _ := by
    ext x
    exact Quotient.inductionOn x fun _ => rfl

private def zeroNatTrans (A : DGAlgebra k) :
    (Functor.const (DGModule A)).obj PUnit.{1} ⟶ cohom0Functor A where
  app N := TypeCat.ofHom (fun _ => cohom0Zero N)
  naturality _ _ _ := by
    ext _
    exact Quotient.sound ⟨0, zero_mem _, by simp⟩

/-- If `P₂` is K-projective and possesses a non-bounding `0`-cocycle `p₀` killed by every morphism
`P₂ → P₁`, then `P₂` and `P₁` are not isomorphic in the derived category `D(A)`. -/
private lemma not_derivedIso_of_hom_vanish {P₂ P₁ : DGModule A} (hP₂ : IsKProjective P₂)
    (p₀ : P₂.carrier) (hp₀ : p₀ ∈ P₂.part 0) (hdp₀ : P₂.diff p₀ = 0)
    (hnb : ¬ ∃ z : P₂.carrier, z ∈ P₂.part (-1) ∧ p₀ = P₂.diff z)
    (hkill : ∀ Φ : DGModHom P₂ P₁, Φ.toLinearMap p₀ = 0) :
    ¬ DerivedIso P₂ P₁ := by
  rintro ⟨iso⟩
  let W := quasiIso A
  have typeIso : ∀ {U V : Type} (fn : U → V), Function.Bijective fn →
      IsIso (TypeCat.ofHom fn) := fun fn hfn => by
    let eqv := Equiv.ofBijective fn hfn
    exact ⟨TypeCat.ofHom eqv.symm,
      by ext u; exact eqv.symm_apply_apply u,
      by ext v; exact eqv.apply_symm_apply v⟩
  let C0 : DGModule A ⥤ Type := (Functor.const (DGModule A)).obj PUnit.{1}
  have hF : W.IsInvertedBy (homKFunctor P₂) := fun _ _ s hs =>
    typeIso (homKMap P₂ s) (homKMap_bijective hP₂ hs)
  have hH : W.IsInvertedBy (cohom0Functor A) := fun _ _ s hs =>
    typeIso (cohom0Map s) (cohom0Map_bijective hs)
  have hC : W.IsInvertedBy C0 := fun _ _ _ _ =>
    typeIso id Function.bijective_id
  let LF : W.Localization ⥤ Type := Localization.lift (homKFunctor P₂) hF W.Q
  let LH : W.Localization ⥤ Type := Localization.lift (cohom0Functor A) hH W.Q
  let LC : W.Localization ⥤ Type := Localization.lift C0 hC W.Q
  let eF : W.Q ⋙ LF ≅ homKFunctor P₂ := Localization.fac (homKFunctor P₂) hF W.Q
  let eH : W.Q ⋙ LH ≅ cohom0Functor A := Localization.fac (cohom0Functor A) hH W.Q
  let eC : W.Q ⋙ LC ≅ C0 := Localization.fac C0 hC W.Q
  let τ : LF ⟶ LH :=
    Localization.liftNatTrans W.Q W (homKFunctor P₂) (cohom0Functor A) LF LH
      (evalNatTrans p₀ hp₀ hdp₀)
  let ζ : LC ⟶ LH :=
    Localization.liftNatTrans W.Q W C0 (cohom0Functor A) LC LH (zeroNatTrans A)
  let idHom : DGModHom P₂ P₂ := 𝟙 P₂
  let idClass : LF.obj (W.Q.obj P₂) :=
    eF.inv.app P₂ (Quotient.mk (homotopySetoid P₂ P₂) idHom)
  let c₀ : LH.obj (W.Q.obj P₂) := eH.inv.app P₂ (cohom0Mk ⟨p₀, hp₀, hdp₀⟩)
  let z₂ : LH.obj (W.Q.obj P₂) := eH.inv.app P₂ (cohom0Zero P₂)
  let z₁ : LH.obj (W.Q.obj P₁) := eH.inv.app P₁ (cohom0Zero P₁)
  have hτ_app : ∀ (N : DGModule A) (u : HomK P₂ N),
      τ.app (W.Q.obj N) (eF.inv.app N u) = eH.inv.app N (evalMap p₀ hp₀ hdp₀ N u) := by
    intro N u
    have happ := Localization.liftNatTrans_app W.Q W (homKFunctor P₂) (cohom0Functor A) LF LH
      (evalNatTrans p₀ hp₀ hdp₀) N
    have h1 := ConcreteCategory.congr_hom happ (eF.inv.app N u)
    have h2 : eF.hom.app N (eF.inv.app N u) = u :=
      ConcreteCategory.congr_hom (eF.inv_hom_id_app N) u
    change τ.app (W.Q.obj N) (eF.inv.app N u) =
      eH.inv.app N (evalMap p₀ hp₀ hdp₀ N (eF.hom.app N (eF.inv.app N u))) at h1
    rwa [h2] at h1
  have hζ_app : ∀ (N : DGModule A) (u : PUnit.{1}),
      ζ.app (W.Q.obj N) (eC.inv.app N u) = eH.inv.app N (cohom0Zero N) := by
    intro N u
    have happ := Localization.liftNatTrans_app W.Q W C0 (cohom0Functor A) LC LH (zeroNatTrans A) N
    have h1 := ConcreteCategory.congr_hom happ (eC.inv.app N u)
    exact h1
  have hτ_id : τ.app (W.Q.obj P₂) idClass = c₀ := hτ_app P₂ _
  have hmap_c₀ : LH.map iso.hom c₀ = z₁ := by
    rw [← hτ_id]
    have hnat := ConcreteCategory.congr_hom (τ.naturality iso.hom) idClass
    simp only [comp_apply] at hnat
    rw [← hnat]
    set y : LF.obj (W.Q.obj P₁) := LF.map iso.hom idClass
    set x : HomK P₂ P₁ := eF.hom.app P₁ y
    have hy : y = eF.inv.app P₁ x := by simp [x]
    have hevx : evalMap p₀ hp₀ hdp₀ P₁ x = cohom0Zero P₁ := by
      refine Quotient.inductionOn x fun Φ => ?_
      apply Quotient.sound
      exact ⟨0, zero_mem _, by simp [hkill Φ]⟩
    rw [hy, hτ_app P₁ x, hevx]
  have hmap_z₂ : LH.map iso.hom z₂ = z₁ := by
    let u₂ : LC.obj (W.Q.obj P₂) := eC.inv.app P₂ PUnit.unit
    have hz₂ : ζ.app (W.Q.obj P₂) u₂ = z₂ := hζ_app P₂ PUnit.unit
    have hnat := ConcreteCategory.congr_hom (ζ.naturality iso.hom) u₂
    simp only [comp_apply] at hnat
    rw [← hz₂, ← hnat]
    set v₁ : LC.obj (W.Q.obj P₁) := LC.map iso.hom u₂
    have hv₁ : v₁ = eC.inv.app P₁ (eC.hom.app P₁ v₁) := by simp
    rw [hv₁, hζ_app P₁ _]
  have hc₀_eq_z₂ : c₀ = z₂ := by
    have heq : LH.map iso.hom c₀ = LH.map iso.hom z₂ := hmap_c₀.trans hmap_z₂.symm
    have h1 := congr_arg (LH.map iso.inv) heq
    have hcomp : ∀ w, LH.map iso.inv (LH.map iso.hom w) = w := fun w => by
      have := ConcreteCategory.congr_hom (LH.map_comp iso.hom iso.inv).symm w
      rw [iso.hom_inv_id, LH.map_id] at this
      exact this
    rwa [hcomp, hcomp] at h1
  have hq_eq : cohom0Mk ⟨p₀, hp₀, hdp₀⟩ = cohom0Zero P₂ := by
    have h1 := congr_arg (eH.hom.app P₂) hc₀_eq_z₂
    have hL : eH.hom.app P₂ c₀ = cohom0Mk ⟨p₀, hp₀, hdp₀⟩ :=
      ConcreteCategory.congr_hom (eH.inv_hom_id_app P₂) (cohom0Mk ⟨p₀, hp₀, hdp₀⟩)
    have hR : eH.hom.app P₂ z₂ = cohom0Zero P₂ :=
      ConcreteCategory.congr_hom (eH.inv_hom_id_app P₂) (cohom0Zero P₂)
    exact hL.symm.trans (h1.trans hR)
  obtain ⟨z, hz, heq⟩ := Quotient.exact (s := coboundary0Setoid P₂) hq_eq
  change p₀ - 0 = P₂.diff z at heq
  rw [sub_zero] at heq
  exact hnb ⟨z, hz, heq⟩

end Obstruction

/-! ### Section 2: Finite-cell right dg-modules (2-cell and 4-cell) and K-projectivity -/

section Cells

variable {k : Type} [CommRing k]

private lemma internal_pi_fin {A : DGAlgebra k} {r : ℕ} (sh : Fin r → ℤ) :
    DirectSum.IsInternal (fun n : ℤ =>
      Submodule.pi Set.univ (fun i : Fin r => A.part (n - sh i))) := by
  have hA := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).1 A.isInternal
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨?_, ?_⟩
  · rw [iSupIndep_def]
    intro n
    rw [Submodule.disjoint_def]
    intro v hv hsup
    funext i
    have hle : (⨆ (m : ℤ) (_ : m ≠ n),
        Submodule.pi Set.univ (fun j : Fin r => A.part (m - sh j))) ≤
        (⨆ (d : ℤ) (_ : d ≠ n - sh i), A.part d).comap
          (LinearMap.proj (R := k) (φ := fun _ : Fin r => A.carrier) i) := by
      refine iSup₂_le fun m hm => ?_
      intro w hw
      exact Submodule.mem_iSup_of_mem (m - sh i)
        (Submodule.mem_iSup_of_mem (fun h => hm (sub_left_injective h)) (hw i trivial))
    exact Submodule.disjoint_def.1 (iSupIndep_def.1 hA.1 (n - sh i))
      (v i) (hv i trivial) (hle hsup)
  · rw [eq_top_iff]
    intro v _
    have hsum : v = ∑ i : Fin r, Pi.single i (v i) := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hsum]
    refine sum_mem fun i _ => ?_
    have hvi : v i ∈ ⨆ d : ℤ, A.part d := by rw [hA.2]; trivial
    refine Submodule.iSup_induction A.part (motive := fun a =>
      Pi.single i a ∈ ⨆ n : ℤ, Submodule.pi Set.univ (fun j : Fin r => A.part (n - sh j)))
      hvi ?_ ?_ ?_
    · intro d a ha
      refine Submodule.mem_iSup_of_mem (d + sh i) ?_
      intro j _
      by_cases hij : j = i
      · subst hij
        simpa [add_sub_cancel_right] using ha
      · simp [Pi.single_eq_of_ne hij]
    · simp only [Pi.single_zero]; exact zero_mem _
    · intro a b ha hb
      rw [Pi.single_add]
      exact add_mem ha hb

private def piSmulRight (A : DGAlgebra k) (r : ℕ) :
    (Fin r → A.carrier) →ₗ[k] A.carrier →ₗ[k] (Fin r → A.carrier) where
  toFun v :=
    { toFun := fun a i => v i * a
      map_add' := fun a b => by funext i; exact mul_add (v i) a b
      map_smul' := fun c a => by funext i; exact mul_smul_comm c (v i) a }
  map_add' v w := by
    ext a i
    exact add_mul (v i) (w i) a
  map_smul' c v := by
    ext a i
    exact smul_mul_assoc c (v i) a

/-- Helper checking that attaching one free cell of degree `sh` with cocycle `z` preserves
K-projectivity: given a prior null-homotopy on `z`, finds the homotopy value on the new cell. -/
private lemma lift_cell {A : DGAlgebra k} {E : DGModule A} (hE : IsAcyclic E)
    (sh : ℤ) (fe hz : E.carrier) (hfe : fe ∈ E.part sh) (hhz : hz ∈ E.part sh)
    (hd : E.diff fe = E.diff hz) :
    ∃ w : E.carrier, w ∈ E.part (sh - 1) ∧ fe = E.diff w + hz := by
  obtain ⟨w, hw, hweq⟩ := hE sh (fe - hz) (sub_mem hfe hhz) (by rw [map_sub, hd, sub_self])
  exact ⟨w, hw, eq_add_of_sub_eq hweq⟩

/-- The `2`-cell semi-free right dg-`A`-module `A ⊕ s A` with `|1| = 0`, `|s| = 1`, `d(s) = dz`
(for `dz ∈ A²` with `d_A(dz) = 0`). -/
private def cell2 (A : DGAlgebra k) (dz : A.carrier) (hdz_mem : dz ∈ A.part 2)
    (hdz_diff : A.diff dz = 0) : DGModule A where
  carrier := Fin 2 → A.carrier
  smulRight := piSmulRight A 2
  smulRight_one v := by funext i; exact mul_one (v i)
  smulRight_mul v a b := by funext i; exact mul_assoc (v i) a b
  part n := Submodule.pi Set.univ (fun i : Fin 2 => A.part (n - if i = 0 then 0 else 1))
  isInternal := internal_pi_fin (fun i : Fin 2 => if i = 0 then 0 else 1)
  smulRight_mem := by
    intro p q v a hv ha i _
    change v i * a ∈ A.part (p + q - if i = 0 then 0 else 1)
    have heq : p + q - (if i = 0 then (0 : ℤ) else 1) = (p - if i = 0 then 0 else 1) + q := by ring
    rw [heq]
    exact A.mul_mem (hv i trivial) ha
  diff :=
    { toFun := fun v i =>
        if i = 0 then A.diff (v 0) + dz * v 1 else -A.diff (v 1)
      map_add' := fun v w => by
        funext i
        by_cases hi : i = 0
        · simp only [hi, ↓reduceIte, Pi.add_apply, map_add, mul_add]; abel
        · simp only [hi, ↓reduceIte, Pi.add_apply, map_add]; abel
      map_smul' := fun c v => by
        funext i
        by_cases hi : i = 0
        · simp only [hi, ↓reduceIte, Pi.smul_apply, map_smul, mul_smul_comm, smul_add,
            RingHom.id_apply]
        · simp only [hi, ↓reduceIte, Pi.smul_apply, map_smul, smul_neg, RingHom.id_apply] }
  diff_mem := by
    intro n v hv i _
    by_cases hi : i = 0
    · subst hi
      simp only [↓reduceIte, sub_zero]
      have h0 : A.diff (v 0) ∈ A.part (n + 1) := by simpa using A.diff_mem (hv 0 trivial)
      have h1 : dz * v 1 ∈ A.part (n + 1) := by
        rw [show n + 1 = 2 + (n - 1) by ring]
        exact A.mul_mem hdz_mem (hv 1 trivial)
      exact add_mem h0 h1
    · have h1 : v 1 ∈ A.part (n - 1) := hv 1 trivial
      change (if i = 0 then A.diff (v 0) + dz * v 1 else -A.diff (v 1)) ∈
        A.part (n + 1 - if i = 0 then 0 else 1)
      simp only [hi, ↓reduceIte, add_sub_cancel_right]
      have hd1 : A.diff (v 1) ∈ A.part n := by simpa only [sub_add_cancel] using A.diff_mem h1
      exact neg_mem hd1
  diff_diff v := by
    have h2 : (2 : ℤ).negOnePow = 1 := rfl
    funext i; fin_cases i
    · change A.diff (A.diff (v 0) + dz * v 1) + dz * (-A.diff (v 1)) = 0
      rw [map_add, A.diff_diff, A.leibniz hdz_mem (v 1), hdz_diff, h2, zsmul_one_left, zero_mul,
        mul_neg]
      abel
    · change -A.diff (-A.diff (v 1)) = 0
      rw [map_neg, neg_neg, A.diff_diff]
  leibniz := by
    intro p v hv a
    have hv0 : v 0 ∈ A.part p := by simpa using hv 0 trivial
    have hv1 : v 1 ∈ A.part (p - 1) := hv 1 trivial
    have hp1 : (p - 1).negOnePow = -p.negOnePow := negOnePow_pred p
    funext i; fin_cases i
    · change A.diff (v 0 * a) + dz * (v 1 * a) =
        (A.diff (v 0) + dz * v 1) * a + p.negOnePow • (v 0 * A.diff a)
      rw [A.leibniz hv0 a, add_mul, mul_assoc]
      abel
    · change -A.diff (v 1 * a) = -A.diff (v 1) * a + p.negOnePow • (v 1 * A.diff a)
      rw [A.leibniz hv1 a, hp1, zsmul_neg_left, neg_add, neg_neg, neg_mul]

private lemma diff_one_aux (A : DGAlgebra k) : A.diff 1 = 0 := by
  have h : A.diff (1 * 1) = A.diff 1 * 1 + (0 : ℤ).negOnePow • (1 * A.diff 1) :=
    A.leibniz A.one_mem 1
  rw [mul_one, mul_one, one_mul, Int.negOnePow_zero, zsmul_one_left] at h
  have h2 : A.diff 1 - (A.diff 1 + A.diff 1) = 0 := sub_eq_zero.2 h
  rw [sub_add_cancel_left, neg_eq_zero] at h2
  exact h2

private def eBas {A : DGAlgebra k} {r : ℕ} (i : Fin r) : Fin r → A.carrier :=
  fun j => if j = i then 1 else 0

private lemma cell2_isKProjective {A : DGAlgebra k} (dz : A.carrier) (hdz_mem : dz ∈ A.part 2)
    (hdz_diff : A.diff dz = 0) : IsKProjective (cell2 A dz hdz_mem hdz_diff) := by
  set P := cell2 A dz hdz_mem hdz_diff
  intro E hE φ
  let e₀ : P.carrier := eBas 0
  let e₁ : P.carrier := eBas 1
  have he₀ : e₀ ∈ P.part 0 := by
    intro i _; fin_cases i <;> simp [e₀, eBas, P, A.one_mem]
  have he₁ : e₁ ∈ P.part 1 := by
    intro i _; fin_cases i <;> simp [e₁, eBas, P, A.one_mem]
  have hd1 : A.diff 1 = 0 := diff_one_aux A
  have hde₀ : P.diff e₀ = 0 := by
    funext i; fin_cases i
    · change A.diff (e₀ 0) + dz * e₀ 1 = 0; simp [e₀, eBas, hd1]
    · change -A.diff (e₀ 1) = 0; simp [e₀, eBas]
  have hde₁ : P.diff e₁ = P.smulRight e₀ dz := by
    funext i; fin_cases i
    · change A.diff (e₁ 0) + dz * e₁ 1 = e₀ 0 * dz; simp [e₀, eBas, e₁]
    · change -A.diff (e₁ 1) = e₀ 1 * dz; simp [e₀, eBas, e₁, hd1]
  obtain ⟨w₀, hw₀, hw₀_eq⟩ := hE 0 (φ.toLinearMap e₀) (φ.map_mem he₀)
    (by rw [← φ.map_diff, hde₀, map_zero])
  have hzw₀_mem : E.smulRight w₀ dz ∈ E.part 1 := by
    rw [show (1 : ℤ) = (0 - 1) + 2 by ring]
    exact E.smulRight_mem hw₀ hdz_mem
  have hzw₀_diff : E.diff (φ.toLinearMap e₁) = E.diff (E.smulRight w₀ dz) := by
    rw [← φ.map_diff, hde₁, φ.map_smulRight, hw₀_eq, E.leibniz hw₀ dz, hdz_diff, map_zero,
      smul_zero, add_zero]
  obtain ⟨w₁, hw₁, hw₁_eq⟩ := lift_cell hE 1 (φ.toLinearMap e₁) (E.smulRight w₀ dz)
    (φ.map_mem he₁) hzw₀_mem hzw₀_diff
  let h : P.carrier →ₗ[k] E.carrier :=
    (E.smulRight w₀).comp (LinearMap.proj 0) + (E.smulRight w₁).comp (LinearMap.proj 1)
  refine ⟨h, ?_, ?_, ?_⟩
  · intro n v hv
    have h0 : E.smulRight w₀ (v 0) ∈ E.part (n - 1) := by
      rw [show n - 1 = (0 - 1) + (n - 0) by ring]
      exact E.smulRight_mem hw₀ (hv 0 trivial)
    have h1 : E.smulRight w₁ (v 1) ∈ E.part (n - 1) := by
      rw [show n - 1 = (1 - 1) + (n - 1) by ring]
      exact E.smulRight_mem hw₁ (hv 1 trivial)
    exact add_mem h0 h1
  · intro v a
    change E.smulRight w₀ (v 0 * a) + E.smulRight w₁ (v 1 * a) =
      E.smulRight (E.smulRight w₀ (v 0) + E.smulRight w₁ (v 1)) a
    rw [map_add, LinearMap.add_apply, E.smulRight_mul, E.smulRight_mul]
  · intro v
    have hv_decomp : v = P.smulRight e₀ (v 0) + P.smulRight e₁ (v 1) := by
      funext i; fin_cases i
      · change v 0 = e₀ 0 * v 0 + e₁ 0 * v 1; simp [e₀, eBas, e₁]
      · change v 1 = e₀ 1 * v 0 + e₁ 1 * v 1; simp [e₀, eBas, e₁]
    have h0_id : (-1 : ℤ).negOnePow = -1 := rfl
    have h1_id : (0 : ℤ).negOnePow = 1 := rfl
    conv_lhs => rw [hv_decomp]
    rw [map_add, φ.map_smulRight, φ.map_smulRight, hw₀_eq, hw₁_eq, map_add, LinearMap.add_apply,
      E.smulRight_mul]
    change E.smulRight (E.diff w₀) (v 0) +
        (E.smulRight (E.diff w₁) (v 1) + E.smulRight w₀ (dz * v 1)) =
      E.diff (E.smulRight w₀ (v 0) + E.smulRight w₁ (v 1)) +
        (E.smulRight w₀ (A.diff (v 0) + dz * v 1) + E.smulRight w₁ (-A.diff (v 1)))
    rw [map_add, E.leibniz hw₀ (v 0), E.leibniz hw₁ (v 1), map_add, map_neg]
    simp only [zero_sub, sub_self, h0_id, h1_id, zsmul_neg_one_left, zsmul_one_left]
    abel

private def sh4 : Fin 4 → ℤ
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 2

/-- The `4`-cell semi-free right dg-`A`-module `A ⊕ s A ⊕ t A ⊕ u A` with `|1| = 0`,
`|s| = |t| = 1`, `|u| = 2`, `d(s) = dx`, `d(t) = dy`, `d(u) = t dx - s dy + dc`, where
`dx, dy ∈ A²` are cocycles and `dc ∈ A³` satisfies `d_A(dc) = dx * dy - dy * dx`. -/
private def cell4 (A : DGAlgebra k) (dx dy dc : A.carrier)
    (hdx : dx ∈ A.part 2) (hdy : dy ∈ A.part 2) (hdc : dc ∈ A.part 3)
    (hddx : A.diff dx = 0) (hddy : A.diff dy = 0)
    (hddc : A.diff dc = dx * dy - dy * dx) : DGModule A where
  carrier := Fin 4 → A.carrier
  smulRight := piSmulRight A 4
  smulRight_one v := by funext i; exact mul_one (v i)
  smulRight_mul v a b := by funext i; exact mul_assoc (v i) a b
  part n := Submodule.pi Set.univ (fun i : Fin 4 => A.part (n - sh4 i))
  isInternal := internal_pi_fin sh4
  smulRight_mem := by
    intro p q v a hv ha i _
    change v i * a ∈ A.part (p + q - sh4 i)
    rw [show p + q - sh4 i = (p - sh4 i) + q by ring]
    exact A.mul_mem (hv i trivial) ha
  diff :=
    { toFun := fun v i =>
        match i with
        | 0 => A.diff (v 0) + dx * v 1 + dy * v 2 + dc * v 3
        | 1 => -A.diff (v 1) - dy * v 3
        | 2 => -A.diff (v 2) + dx * v 3
        | 3 => A.diff (v 3)
      map_add' := fun v w => by
        funext i; fin_cases i <;>
          simp only [Pi.add_apply, map_add, mul_add] <;> abel
      map_smul' := fun c v => by
        funext i; fin_cases i <;>
          simp only [Pi.smul_apply, map_smul, mul_smul_comm, smul_add, smul_sub, smul_neg,
            RingHom.id_apply] }
  diff_mem := by
    intro n v hv i _
    fin_cases i
    · have h0 : A.diff (v 0) ∈ A.part (n + 1) := by simpa [sh4] using A.diff_mem (hv 0 trivial)
      have h1 : dx * v 1 ∈ A.part (n + 1) := by
        rw [show n + 1 = 2 + (n - sh4 1) by dsimp [sh4]; ring]
        exact A.mul_mem hdx (hv 1 trivial)
      have h2 : dy * v 2 ∈ A.part (n + 1) := by
        rw [show n + 1 = 2 + (n - sh4 2) by dsimp [sh4]; ring]
        exact A.mul_mem hdy (hv 2 trivial)
      have h3 : dc * v 3 ∈ A.part (n + 1) := by
        rw [show n + 1 = 3 + (n - sh4 3) by dsimp [sh4]; ring]
        exact A.mul_mem hdc (hv 3 trivial)
      change _ ∈ A.part (n + 1 - 0)
      rw [sub_zero]
      exact add_mem (add_mem (add_mem h0 h1) h2) h3
    · have h1 : -A.diff (v 1) ∈ A.part (n + 1 - sh4 1) := by
        rw [show n + 1 - sh4 1 = (n - sh4 1) + 1 by ring]
        exact neg_mem (A.diff_mem (hv 1 trivial))
      have h3 : dy * v 3 ∈ A.part (n + 1 - sh4 1) := by
        have heq : n + 1 - sh4 1 = 2 + (n - sh4 3) := by dsimp [sh4]; ring
        rw [heq]; exact A.mul_mem hdy (hv 3 trivial)
      exact sub_mem h1 h3
    · have h2 : -A.diff (v 2) ∈ A.part (n + 1 - sh4 2) := by
        rw [show n + 1 - sh4 2 = (n - sh4 2) + 1 by ring]
        exact neg_mem (A.diff_mem (hv 2 trivial))
      have h3 : dx * v 3 ∈ A.part (n + 1 - sh4 2) := by
        have heq : n + 1 - sh4 2 = 2 + (n - sh4 3) := by dsimp [sh4]; ring
        rw [heq]; exact A.mul_mem hdx (hv 3 trivial)
      exact add_mem h2 h3
    · change A.diff (v 3) ∈ A.part (n + 1 - sh4 3)
      rw [show n + 1 - sh4 3 = (n - sh4 3) + 1 by ring]
      exact A.diff_mem (hv 3 trivial)
  diff_diff v := by
    have h2s : (2 : ℤ).negOnePow = 1 := rfl
    have h3s : (3 : ℤ).negOnePow = -1 := rfl
    funext i
    fin_cases i
    · change A.diff (A.diff (v 0) + dx * v 1 + dy * v 2 + dc * v 3) +
        dx * (-A.diff (v 1) - dy * v 3) + dy * (-A.diff (v 2) + dx * v 3) +
        dc * A.diff (v 3) = 0
      rw [map_add, map_add, map_add, A.diff_diff, A.leibniz hdx (v 1), A.leibniz hdy (v 2),
        A.leibniz hdc (v 3), hddx, hddy, hddc, h2s, h3s, zsmul_one_left, zsmul_one_left,
        zsmul_neg_one_left,
        zero_mul, zero_mul, sub_mul, mul_sub, mul_add, mul_neg, mul_neg, mul_assoc, mul_assoc]
      abel
    · change -A.diff (-A.diff (v 1) - dy * v 3) - dy * A.diff (v 3) = 0
      rw [map_sub, map_neg, A.diff_diff, A.leibniz hdy (v 3), hddy, h2s, zsmul_one_left, zero_mul]
      abel
    · change -A.diff (-A.diff (v 2) + dx * v 3) + dx * A.diff (v 3) = 0
      rw [map_add, map_neg, A.diff_diff, A.leibniz hdx (v 3), hddx, h2s, zsmul_one_left, zero_mul]
      abel
    · exact A.diff_diff (v 3)
  leibniz := by
    intro p v hv a
    have hp1 : (p - 1).negOnePow = -p.negOnePow := negOnePow_pred p
    have hp2 : (p - 2).negOnePow = p.negOnePow := negOnePow_sub_two p
    have hv0 : v 0 ∈ A.part p := by simpa [sh4] using hv 0 trivial
    have hv1 : v 1 ∈ A.part (p - 1) := hv 1 trivial
    have hv2 : v 2 ∈ A.part (p - 1) := hv 2 trivial
    have hv3 : v 3 ∈ A.part (p - 2) := hv 3 trivial
    funext i
    fin_cases i
    · change A.diff (v 0 * a) + dx * (v 1 * a) + dy * (v 2 * a) + dc * (v 3 * a) =
        (A.diff (v 0) + dx * v 1 + dy * v 2 + dc * v 3) * a +
          p.negOnePow • (v 0 * A.diff a)
      rw [A.leibniz hv0 a, add_mul, add_mul, add_mul, mul_assoc, mul_assoc, mul_assoc]
      abel
    · change -A.diff (v 1 * a) - dy * (v 3 * a) =
        (-A.diff (v 1) - dy * v 3) * a + p.negOnePow • (v 1 * A.diff a)
      rw [A.leibniz hv1 a, hp1, zsmul_neg_left, sub_mul, neg_mul, mul_assoc]
      abel
    · change -A.diff (v 2 * a) + dx * (v 3 * a) =
        (-A.diff (v 2) + dx * v 3) * a + p.negOnePow • (v 2 * A.diff a)
      rw [A.leibniz hv2 a, hp1, zsmul_neg_left, add_mul, neg_mul, mul_assoc]
      abel
    · change A.diff (v 3 * a) = A.diff (v 3) * a + p.negOnePow • (v 3 * A.diff a)
      rw [A.leibniz hv3 a, hp2]

private lemma cell4_isKProjective {A : DGAlgebra k} (dx dy dc : A.carrier)
    (hdx : dx ∈ A.part 2) (hdy : dy ∈ A.part 2) (hdc : dc ∈ A.part 3)
    (hddx : A.diff dx = 0) (hddy : A.diff dy = 0)
    (hddc : A.diff dc = dx * dy - dy * dx) :
    IsKProjective (cell4 A dx dy dc hdx hdy hdc hddx hddy hddc) := by
  set P := cell4 A dx dy dc hdx hdy hdc hddx hddy hddc
  have hd1 : A.diff 1 = 0 := diff_one_aux A
  intro E hE φ
  let e : Fin 4 → P.carrier := eBas
  have he_val : ∀ i j : Fin 4, e i j = if j = i then 1 else 0 := fun _ _ => rfl
  have he_mem : ∀ i : Fin 4, e i ∈ P.part (sh4 i) := by
    intro i j _
    change e i j ∈ A.part (sh4 i - sh4 j)
    rw [he_val]
    split_ifs with hij
    · subst hij; rw [sub_self]; exact A.one_mem
    · exact zero_mem _
  have hde0 : P.diff (e 0) = 0 := by
    funext i; fin_cases i
    · change A.diff (e 0 0) + dx * e 0 1 + dy * e 0 2 + dc * e 0 3 = 0; simp [e, eBas, hd1]
    · change -A.diff (e 0 1) - dy * e 0 3 = 0; simp [e, eBas]
    · change -A.diff (e 0 2) + dx * e 0 3 = 0; simp [e, eBas]
    · change A.diff (e 0 3) = 0; simp [e, eBas]
  have hde1 : P.diff (e 1) = P.smulRight (e 0) dx := by
    funext i; fin_cases i
    · change A.diff (e 1 0) + dx * e 1 1 + dy * e 1 2 + dc * e 1 3 = e 0 0 * dx; simp [e, eBas]
    · change -A.diff (e 1 1) - dy * e 1 3 = e 0 1 * dx; simp [e, eBas, hd1]
    · change -A.diff (e 1 2) + dx * e 1 3 = e 0 2 * dx; simp [e, eBas]
    · change A.diff (e 1 3) = e 0 3 * dx; simp [e, eBas]
  have hde2 : P.diff (e 2) = P.smulRight (e 0) dy := by
    funext i; fin_cases i
    · change A.diff (e 2 0) + dx * e 2 1 + dy * e 2 2 + dc * e 2 3 = e 0 0 * dy; simp [e, eBas]
    · change -A.diff (e 2 1) - dy * e 2 3 = e 0 1 * dy; simp [e, eBas]
    · change -A.diff (e 2 2) + dx * e 2 3 = e 0 2 * dy; simp [e, eBas, hd1]
    · change A.diff (e 2 3) = e 0 3 * dy; simp [e, eBas]
  have hde3 : P.diff (e 3) =
      P.smulRight (e 2) dx - P.smulRight (e 1) dy + P.smulRight (e 0) dc := by
    funext i; fin_cases i
    · change A.diff (e 3 0) + dx * e 3 1 + dy * e 3 2 + dc * e 3 3 =
        e 2 0 * dx - e 1 0 * dy + e 0 0 * dc; simp [e, eBas]
    · change -A.diff (e 3 1) - dy * e 3 3 = e 2 1 * dx - e 1 1 * dy + e 0 1 * dc; simp [e, eBas]
    · change -A.diff (e 3 2) + dx * e 3 3 = e 2 2 * dx - e 1 2 * dy + e 0 2 * dc; simp [e, eBas]
    · change A.diff (e 3 3) = e 2 3 * dx - e 1 3 * dy + e 0 3 * dc; simp [e, eBas, hd1]
  obtain ⟨w₀, hw₀, hw₀_eq⟩ := hE 0 (φ.toLinearMap (e 0)) (φ.map_mem (he_mem 0))
    (by rw [← φ.map_diff, hde0, map_zero])
  have hw₀x : E.smulRight w₀ dx ∈ E.part 1 := by
    rw [show (1 : ℤ) = (0 - 1) + 2 by ring]; exact E.smulRight_mem hw₀ hdx
  have hw₀y : E.smulRight w₀ dy ∈ E.part 1 := by
    rw [show (1 : ℤ) = (0 - 1) + 2 by ring]; exact E.smulRight_mem hw₀ hdy
  obtain ⟨w₁, hw₁, hw₁_eq⟩ := lift_cell hE 1 (φ.toLinearMap (e 1)) (E.smulRight w₀ dx)
    (φ.map_mem (he_mem 1)) hw₀x
    (by rw [← φ.map_diff, hde1, φ.map_smulRight, hw₀_eq, E.leibniz hw₀ dx, hddx, map_zero,
      smul_zero, add_zero])
  obtain ⟨w₂, hw₂, hw₂_eq⟩ := lift_cell hE 1 (φ.toLinearMap (e 2)) (E.smulRight w₀ dy)
    (φ.map_mem (he_mem 2)) hw₀y
    (by rw [← φ.map_diff, hde2, φ.map_smulRight, hw₀_eq, E.leibniz hw₀ dy, hddy, map_zero,
      smul_zero, add_zero])
  set z₃ : E.carrier := E.smulRight w₂ dx - E.smulRight w₁ dy + E.smulRight w₀ dc
  have hz₃_mem : z₃ ∈ E.part 2 := by
    have ha : E.smulRight w₂ dx ∈ E.part 2 := by
      rw [show (2 : ℤ) = (1 - 1) + 2 by ring]; exact E.smulRight_mem hw₂ hdx
    have hb : E.smulRight w₁ dy ∈ E.part 2 := by
      rw [show (2 : ℤ) = (1 - 1) + 2 by ring]; exact E.smulRight_mem hw₁ hdy
    have hc : E.smulRight w₀ dc ∈ E.part 2 := by
      rw [show (2 : ℤ) = (0 - 1) + 3 by ring]; exact E.smulRight_mem hw₀ hdc
    exact add_mem (sub_mem ha hb) hc
  have hz₃_diff : E.diff (φ.toLinearMap (e 3)) = E.diff z₃ := by
    have hm1 : (-1 : ℤ).negOnePow = -1 := rfl
    rw [← φ.map_diff, hde3, map_add, map_sub, φ.map_smulRight, φ.map_smulRight, φ.map_smulRight,
      hw₂_eq, hw₁_eq, hw₀_eq]
    simp only [z₃, map_add, map_sub, LinearMap.add_apply, E.smulRight_mul, E.leibniz hw₂ dx,
      E.leibniz hw₁ dy,
      E.leibniz hw₀ dc, hddx, hddy, hddc, zero_sub, hm1, zsmul_neg_one_left, map_zero, smul_zero,
      add_zero]
    abel
  obtain ⟨w₃, hw₃, hw₃_eq⟩ := lift_cell hE 2 (φ.toLinearMap (e 3)) z₃
    (φ.map_mem (he_mem 3)) hz₃_mem hz₃_diff
  let h : P.carrier →ₗ[k] E.carrier :=
    (E.smulRight w₀).comp (LinearMap.proj 0) +
    (E.smulRight w₁).comp (LinearMap.proj 1) +
    (E.smulRight w₂).comp (LinearMap.proj 2) +
    (E.smulRight w₃).comp (LinearMap.proj 3)
  refine ⟨h, ?_, ?_, ?_⟩
  · intro n v hv
    have h0 : E.smulRight w₀ (v 0) ∈ E.part (n - 1) := by
      rw [show n - 1 = (0 - 1) + (n - sh4 0) by dsimp [sh4]; ring]
      exact E.smulRight_mem hw₀ (hv 0 trivial)
    have h1 : E.smulRight w₁ (v 1) ∈ E.part (n - 1) := by
      rw [show n - 1 = (1 - 1) + (n - sh4 1) by dsimp [sh4]; ring]
      exact E.smulRight_mem hw₁ (hv 1 trivial)
    have h2 : E.smulRight w₂ (v 2) ∈ E.part (n - 1) := by
      rw [show n - 1 = (1 - 1) + (n - sh4 2) by dsimp [sh4]; ring]
      exact E.smulRight_mem hw₂ (hv 2 trivial)
    have h3 : E.smulRight w₃ (v 3) ∈ E.part (n - 1) := by
      rw [show n - 1 = (2 - 1) + (n - sh4 3) by dsimp [sh4]; ring]
      exact E.smulRight_mem hw₃ (hv 3 trivial)
    exact add_mem (add_mem (add_mem h0 h1) h2) h3
  · intro v a
    change E.smulRight w₀ (v 0 * a) + E.smulRight w₁ (v 1 * a) + E.smulRight w₂ (v 2 * a) +
        E.smulRight w₃ (v 3 * a) =
      E.smulRight (E.smulRight w₀ (v 0) + E.smulRight w₁ (v 1) + E.smulRight w₂ (v 2) +
        E.smulRight w₃ (v 3)) a
    simp only [map_add, LinearMap.add_apply, E.smulRight_mul]
  · intro v
    have hv_eq : v = P.smulRight (e 0) (v 0) + P.smulRight (e 1) (v 1) +
        P.smulRight (e 2) (v 2) + P.smulRight (e 3) (v 3) := by
      funext i; fin_cases i <;>
        change v _ = e 0 _ * v 0 + e 1 _ * v 1 + e 2 _ * v 2 + e 3 _ * v 3 <;>
        simp [he_val]
    have hm1 : (-1 : ℤ).negOnePow = -1 := rfl
    have h0s : (0 : ℤ).negOnePow = 1 := rfl
    have h1s : (1 : ℤ).negOnePow = -1 := rfl
    conv_lhs => rw [hv_eq]
    simp only [map_add, φ.map_smulRight, hw₀_eq, hw₁_eq, hw₂_eq, hw₃_eq, z₃, map_sub,
      LinearMap.add_apply, LinearMap.sub_apply, E.smulRight_mul]
    change E.smulRight (E.diff w₀) (v 0) +
        (E.smulRight (E.diff w₁) (v 1) + E.smulRight w₀ (dx * v 1)) +
        (E.smulRight (E.diff w₂) (v 2) + E.smulRight w₀ (dy * v 2)) +
        (E.smulRight (E.diff w₃) (v 3) +
          (E.smulRight w₂ (dx * v 3) - E.smulRight w₁ (dy * v 3) + E.smulRight w₀ (dc * v 3))) =
      E.diff (E.smulRight w₀ (v 0) + E.smulRight w₁ (v 1) + E.smulRight w₂ (v 2) +
        E.smulRight w₃ (v 3)) +
      (E.smulRight w₀ (A.diff (v 0) + dx * v 1 + dy * v 2 + dc * v 3) +
        E.smulRight w₁ (-A.diff (v 1) - dy * v 3) +
        E.smulRight w₂ (-A.diff (v 2) + dx * v 3) +
        E.smulRight w₃ (A.diff (v 3)))
    simp only [map_add, map_sub, map_neg, E.leibniz hw₀ (v 0), E.leibniz hw₁ (v 1),
      E.leibniz hw₂ (v 2), E.leibniz hw₃ (v 3), zero_sub, sub_self,
      show (2 : ℤ) - 1 = 1 by ring, hm1, h0s, h1s, zsmul_neg_one_left, zsmul_one_left]
    abel

/-- Universal property of extension of scalars `P ⊗_X S` for the `2`-cell complex `cell2`. -/
private lemma cell2_isExtension {X S : DGAlgebra k} (g : DGAlgHom X S)
    (dz : X.carrier) (hdz : dz ∈ X.part 2) (hddz : X.diff dz = 0) :
    ∃ ι, IsExtensionOfScalars g (cell2 X dz hdz hddz)
      (cell2 S (g.toAlgHom dz) (g.map_mem hdz) (by rw [← g.map_diff, hddz, map_zero])) ι := by
  set P := cell2 X dz hdz hddz
  set Q := cell2 S (g.toAlgHom dz) (g.map_mem hdz) (by rw [← g.map_diff, hddz, map_zero])
  let ι : P.carrier →ₗ[k] S.carrier →ₗ[k] Q.carrier :=
    { toFun := fun v =>
        { toFun := fun s i => g.toAlgHom (v i) * s
          map_add' := fun s t => by funext i; exact mul_add _ s t
          map_smul' := fun c s => by funext i; exact mul_smul_comm c _ s }
      map_add' := fun v w => by
        ext s; funext i
        change g.toAlgHom (v i + w i) * s = g.toAlgHom (v i) * s + g.toAlgHom (w i) * s
        rw [map_add, add_mul]
      map_smul' := fun c v => by
        ext s; funext i
        change g.toAlgHom (c • v i) * s = c • (g.toAlgHom (v i) * s)
        rw [map_smul, smul_mul_assoc] }
  refine ⟨ι, ?_, ?_, ?_, ?_, ?_⟩
  · intro v x s; funext i
    change g.toAlgHom (v i * x) * s = g.toAlgHom (v i) * (g.toAlgHom x * s)
    rw [map_mul, mul_assoc]
  · intro v s s'; funext i; exact mul_assoc _ s s'
  · intro a b v s hv hs i _
    change g.toAlgHom (v i) * s ∈ S.part (a + b - if i = 0 then 0 else 1)
    have heq : a + b - (if i = 0 then (0 : ℤ) else 1) =
      (a - if i = 0 then 0 else 1) + b := by ring
    rw [heq]
    exact S.mul_mem (g.map_mem (hv i trivial)) hs
  · intro a v hv s
    have hv0 : g.toAlgHom (v 0) ∈ S.part a := g.map_mem (by simpa using hv 0 trivial)
    have hv1 : g.toAlgHom (v 1) ∈ S.part (a - 1) := g.map_mem (hv 1 trivial)
    have ha1 : (a - 1).negOnePow = -a.negOnePow := negOnePow_pred a
    funext i; fin_cases i
    · change S.diff (g.toAlgHom (v 0) * s) + g.toAlgHom dz * (g.toAlgHom (v 1) * s) =
        g.toAlgHom (X.diff (v 0) + dz * v 1) * s +
          a.negOnePow • (g.toAlgHom (v 0) * S.diff s)
      rw [S.leibniz hv0 s, map_add, map_mul, ← g.map_diff, add_mul, mul_assoc]
      abel
    · change -S.diff (g.toAlgHom (v 1) * s) =
        g.toAlgHom (-X.diff (v 1)) * s + a.negOnePow • (g.toAlgHom (v 1) * S.diff s)
      rw [S.leibniz hv1 s, ha1, zsmul_neg_left, map_neg, g.map_diff, neg_mul]
      abel
  · intro V _ _ β hβ
    let e₀ : P.carrier := eBas 0
    let e₁ : P.carrier := eBas 1
    let ψ : Q.carrier →ₗ[k] V :=
      (β e₀).comp (LinearMap.proj 0) + (β e₁).comp (LinearMap.proj 1)
    refine ⟨ψ, ?_, ?_⟩
    · intro v s
      have hv : v = P.smulRight e₀ (v 0) + P.smulRight e₁ (v 1) := by
        funext i; fin_cases i <;> change v _ = e₀ _ * v 0 + e₁ _ * v 1 <;> simp [e₀, eBas, e₁]
      have h1 : β v s = β (P.smulRight e₀ (v 0)) s + β (P.smulRight e₁ (v 1)) s := by
        conv_lhs => rw [hv]
        rw [map_add, LinearMap.add_apply]
      rw [h1, hβ, hβ]
      rfl
    · intro ψ' hψ'
      ext w
      have hw : w = ι e₀ (w 0) + ι e₁ (w 1) := by
        funext i; fin_cases i <;>
          change w _ = g.toAlgHom (e₀ _) * w 0 + g.toAlgHom (e₁ _) * w 1 <;> simp [e₀, eBas, e₁]
      conv_lhs => rw [hw]
      rw [map_add, hψ', hψ']
      rfl

/-- Universal property of extension of scalars `P ⊗_X S` for the `4`-cell complex `cell4`. -/
private lemma cell4_isExtension {X S : DGAlgebra k} (g : DGAlgHom X S)
    (dx dy dc : X.carrier) (hdx : dx ∈ X.part 2) (hdy : dy ∈ X.part 2) (hdc : dc ∈ X.part 3)
    (hddx : X.diff dx = 0) (hddy : X.diff dy = 0) (hddc : X.diff dc = dx * dy - dy * dx) :
    ∃ ι, IsExtensionOfScalars g (cell4 X dx dy dc hdx hdy hdc hddx hddy hddc)
      (cell4 S (g.toAlgHom dx) (g.toAlgHom dy) (g.toAlgHom dc)
        (g.map_mem hdx) (g.map_mem hdy) (g.map_mem hdc)
        (by rw [← g.map_diff, hddx, map_zero])
        (by rw [← g.map_diff, hddy, map_zero])
        (by rw [← g.map_diff, hddc, map_sub, map_mul, map_mul])) ι := by
  set P := cell4 X dx dy dc hdx hdy hdc hddx hddy hddc
  set Q := cell4 S (g.toAlgHom dx) (g.toAlgHom dy) (g.toAlgHom dc)
    (g.map_mem hdx) (g.map_mem hdy) (g.map_mem hdc)
    (by rw [← g.map_diff, hddx, map_zero])
    (by rw [← g.map_diff, hddy, map_zero])
    (by rw [← g.map_diff, hddc, map_sub, map_mul, map_mul])
  let ι : P.carrier →ₗ[k] S.carrier →ₗ[k] Q.carrier :=
    { toFun := fun v =>
        { toFun := fun s i => g.toAlgHom (v i) * s
          map_add' := fun s t => by funext i; exact mul_add _ s t
          map_smul' := fun c s => by funext i; exact mul_smul_comm c _ s }
      map_add' := fun v w => by
        ext s; funext i
        change g.toAlgHom (v i + w i) * s = g.toAlgHom (v i) * s + g.toAlgHom (w i) * s
        rw [map_add, add_mul]
      map_smul' := fun c v => by
        ext s; funext i
        change g.toAlgHom (c • v i) * s = c • (g.toAlgHom (v i) * s)
        rw [map_smul, smul_mul_assoc] }
  refine ⟨ι, ?_, ?_, ?_, ?_, ?_⟩
  · intro v x s; funext i
    change g.toAlgHom (v i * x) * s = g.toAlgHom (v i) * (g.toAlgHom x * s)
    rw [map_mul, mul_assoc]
  · intro v s s'; funext i; exact mul_assoc _ s s'
  · intro a b v s hv hs i _
    change g.toAlgHom (v i) * s ∈ S.part (a + b - sh4 i)
    rw [show a + b - sh4 i = (a - sh4 i) + b by ring]
    exact S.mul_mem (g.map_mem (hv i trivial)) hs
  · intro a v hv s
    have ha1 : (a - 1).negOnePow = -a.negOnePow := negOnePow_pred a
    have ha2 : (a - 2).negOnePow = a.negOnePow := negOnePow_sub_two a
    have hv0 : g.toAlgHom (v 0) ∈ S.part a := g.map_mem (by simpa [sh4] using hv 0 trivial)
    have hv1 : g.toAlgHom (v 1) ∈ S.part (a - 1) := g.map_mem (hv 1 trivial)
    have hv2 : g.toAlgHom (v 2) ∈ S.part (a - 1) := g.map_mem (hv 2 trivial)
    have hv3 : g.toAlgHom (v 3) ∈ S.part (a - 2) := g.map_mem (hv 3 trivial)
    funext i; fin_cases i
    · change S.diff (g.toAlgHom (v 0) * s) + g.toAlgHom dx * (g.toAlgHom (v 1) * s) +
          g.toAlgHom dy * (g.toAlgHom (v 2) * s) + g.toAlgHom dc * (g.toAlgHom (v 3) * s) =
        g.toAlgHom (X.diff (v 0) + dx * v 1 + dy * v 2 + dc * v 3) * s +
          a.negOnePow • (g.toAlgHom (v 0) * S.diff s)
      simp only [S.leibniz hv0 s, map_add, map_mul, g.map_diff, add_mul, mul_assoc]
      abel
    · change -S.diff (g.toAlgHom (v 1) * s) - g.toAlgHom dy * (g.toAlgHom (v 3) * s) =
        g.toAlgHom (-X.diff (v 1) - dy * v 3) * s +
          a.negOnePow • (g.toAlgHom (v 1) * S.diff s)
      simp only [S.leibniz hv1 s, ha1, zsmul_neg_left, map_sub, map_neg, map_mul, g.map_diff,
        sub_mul,
        neg_mul, mul_assoc]
      abel
    · change -S.diff (g.toAlgHom (v 2) * s) + g.toAlgHom dx * (g.toAlgHom (v 3) * s) =
        g.toAlgHom (-X.diff (v 2) + dx * v 3) * s +
          a.negOnePow • (g.toAlgHom (v 2) * S.diff s)
      simp only [S.leibniz hv2 s, ha1, zsmul_neg_left, map_add, map_neg, map_mul, g.map_diff,
        add_mul,
        neg_mul, mul_assoc]
      abel
    · change S.diff (g.toAlgHom (v 3) * s) =
        g.toAlgHom (X.diff (v 3)) * s + a.negOnePow • (g.toAlgHom (v 3) * S.diff s)
      rw [S.leibniz hv3 s, ha2, g.map_diff]
  · intro V _ _ β hβ
    let e : Fin 4 → P.carrier := eBas
    let ψ : Q.carrier →ₗ[k] V :=
      (β (e 0)).comp (LinearMap.proj 0) + (β (e 1)).comp (LinearMap.proj 1) +
      (β (e 2)).comp (LinearMap.proj 2) + (β (e 3)).comp (LinearMap.proj 3)
    refine ⟨ψ, ?_, ?_⟩
    · intro v s
      have he_val : ∀ i j : Fin 4, e i j = if j = i then 1 else 0 := fun _ _ => rfl
      have hv : v = P.smulRight (e 0) (v 0) + P.smulRight (e 1) (v 1) +
          P.smulRight (e 2) (v 2) + P.smulRight (e 3) (v 3) := by
        funext i; fin_cases i <;>
          change v _ = e 0 _ * v 0 + e 1 _ * v 1 + e 2 _ * v 2 + e 3 _ * v 3 <;> simp [he_val]
      have h1 : β v s = β (P.smulRight (e 0) (v 0)) s + β (P.smulRight (e 1) (v 1)) s +
          β (P.smulRight (e 2) (v 2)) s + β (P.smulRight (e 3) (v 3)) s := by
        conv_lhs => rw [hv]
        simp only [map_add, LinearMap.add_apply]
      rw [h1, hβ, hβ, hβ, hβ]
      rfl
    · intro ψ' hψ'
      have he_val : ∀ i j : Fin 4, e i j = if j = i then 1 else 0 := fun _ _ => rfl
      ext w
      have hw : w = ι (e 0) (w 0) + ι (e 1) (w 1) + ι (e 2) (w 2) + ι (e 3) (w 3) := by
        funext i; fin_cases i <;>
          change w _ = g.toAlgHom (e 0 _) * w 0 + g.toAlgHom (e 1 _) * w 1 +
            g.toAlgHom (e 2 _) * w 2 + g.toAlgHom (e 3 _) * w 3 <;>
          simp [he_val]
      conv_lhs => rw [hw]
      simp only [map_add, hψ']
      rfl

end Cells

/-! ### Section 3: Explicit 4-dim commutative `R = S` and 8-dim noncommutative `X` over `ℚ` -/

section Counterexample

private structure Vec (m : ℕ) where
  fn : Fin m → ℚ

private instance instCoeFunVec (m : ℕ) : CoeFun (Vec m) (fun _ => Fin m → ℚ) := ⟨Vec.fn⟩

private lemma vec_ext {m : ℕ} {a b : Vec m} (h : ∀ i : Fin m, a i = b i) : a = b := by
  cases a; cases b; congr; exact funext h

private instance instAddCommGroupVec (m : ℕ) : AddCommGroup (Vec m) where
  zero := ⟨0⟩
  add a b := ⟨a.fn + b.fn⟩
  neg a := ⟨-a.fn⟩
  sub a b := ⟨a.fn - b.fn⟩
  nsmul n a := ⟨n • a.fn⟩
  zsmul n a := ⟨n • a.fn⟩
  add_assoc a b c := vec_ext fun i => add_assoc (a i) (b i) (c i)
  zero_add a := vec_ext fun i => zero_add (a i)
  add_zero a := vec_ext fun i => add_zero (a i)
  neg_add_cancel a := vec_ext fun i => neg_add_cancel (a i)
  add_comm a b := vec_ext fun i => add_comm (a i) (b i)
  sub_eq_add_neg a b := vec_ext fun i => sub_eq_add_neg (a i) (b i)
  nsmul_zero a := vec_ext fun i => zero_nsmul (a i)
  nsmul_succ n a := vec_ext fun i => succ_nsmul (a i) n
  zsmul_zero' a := vec_ext fun i => zero_zsmul (a i)
  zsmul_succ' n a := vec_ext fun i => SubNegMonoid.zsmul_succ' n (a i)
  zsmul_neg' n a := vec_ext fun i => SubNegMonoid.zsmul_neg' n (a i)

private instance instModuleVec (m : ℕ) : Module ℚ (Vec m) where
  smul c a := ⟨c • a.fn⟩
  one_smul a := vec_ext fun i => one_smul ℚ (a i)
  mul_smul c d a := vec_ext fun i => mul_smul c d (a i)
  smul_zero c := vec_ext fun _ => smul_zero c
  smul_add c a b := vec_ext fun i => smul_add c (a i) (b i)
  add_smul c d a := vec_ext fun i => add_smul c d (a i)
  zero_smul a := vec_ext fun i => zero_smul ℚ (a i)

private lemma vec_zero_apply {m : ℕ} (i : Fin m) : (0 : Vec m).fn i = 0 := rfl
private lemma vec_add_apply {m : ℕ} (a b : Vec m) (i : Fin m) : (a + b).fn i = a.fn i + b.fn i :=
  rfl
private lemma vec_neg_apply {m : ℕ} (a : Vec m) (i : Fin m) : (-a).fn i = -a.fn i := rfl
private lemma vec_sub_apply {m : ℕ} (a b : Vec m) (i : Fin m) : (a - b).fn i = a.fn i - b.fn i :=
  rfl
private lemma vec_smul_apply {m : ℕ} (c : ℚ) (a : Vec m) (i : Fin m) :
    (c • a).fn i = c * a.fn i := rfl
private lemma vec_zsmul_apply {m : ℕ} (z : ℤˣ) (a : Vec m) (i : Fin m) :
    (z • a).fn i = ((z : ℤ) : ℚ) * a.fn i := by
  rw [Units.smul_def]; exact zsmul_eq_mul (a.fn i) (z : ℤ)

private def vSingle {m : ℕ} (i : Fin m) (c : ℚ) : Vec m :=
  ⟨fun j => if j = i then c else 0⟩

private lemma vSingle_apply {m : ℕ} (i : Fin m) (c : ℚ) (j : Fin m) :
    (vSingle i c).fn j = if j = i then c else 0 := rfl

private def partVec {m : ℕ} (deg : Fin m → ℤ) (n : ℤ) : Submodule ℚ (Vec m) where
  carrier := { v | ∀ i : Fin m, deg i ≠ n → v i = 0 }
  zero_mem' _ _ := rfl
  add_mem' {a b} ha hb i hi := by change a i + b i = 0; rw [ha i hi, hb i hi, add_zero]
  smul_mem' c {a} ha i hi := by change c * a i = 0; rw [ha i hi, mul_zero]

private lemma mem_partVec {m : ℕ} {deg : Fin m → ℤ} {n : ℤ} {v : Vec m} :
    v ∈ partVec deg n ↔ ∀ i : Fin m, deg i ≠ n → v i = 0 := Iff.rfl

private lemma internal_partVec {m : ℕ} (deg : Fin m → ℤ) :
    DirectSum.IsInternal (partVec deg) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨?_, ?_⟩
  · rw [iSupIndep_def]
    intro n
    rw [Submodule.disjoint_def]
    intro v hv hsup
    refine vec_ext fun i => ?_
    by_cases hi : deg i = n
    · let proj : Vec m →ₗ[ℚ] ℚ :=
        { toFun := fun w => w i, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      have hle : (⨆ (d : ℤ) (_ : d ≠ n), partVec deg d) ≤ (⊥ : Submodule ℚ ℚ).comap proj :=
        iSup₂_le fun d hd w hw => hw i (fun h => hd (h.symm.trans hi))
      exact hle hsup
    · exact hv i hi
  · rw [eq_top_iff]
    intro v _
    have hsum : v = ∑ i : Fin m, vSingle i (v i) := vec_ext fun j => by
      have : (∑ i : Fin m, vSingle i (v i)) j = ∑ i : Fin m, vSingle i (v i) j := by
        induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
        | empty => rfl
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, vec_add_apply, ih]
      rw [this]
      simp [vSingle_apply]
    rw [hsum]
    refine sum_mem fun i _ => Submodule.mem_iSup_of_mem (deg i) fun j hj => ?_
    have hji : j ≠ i := fun h => hj (congr_arg deg h)
    simp [vSingle_apply, hji]

private def degR : Fin 4 → ℤ
  | 0 => 0
  | 1 => 2
  | 2 => 2
  | 3 => 3

private def degX : Fin 8 → ℤ
  | 0 => 0
  | 1 => 2
  | 2 => 2
  | 3 => 3
  | 4 => 3
  | 5 => 3
  | 6 => 4
  | 7 => 4

private abbrev RCar : Type := Vec 4

private def mulR (a b : RCar) : RCar :=
  ⟨fun
    | 0 => a 0 * b 0
    | 1 => a 0 * b 1 + a 1 * b 0
    | 2 => a 0 * b 2 + a 2 * b 0
    | 3 => a 0 * b 3 + a 3 * b 0⟩

private instance instOneRCar : One RCar := ⟨vSingle 0 1⟩
private instance instMulRCar : Mul RCar := ⟨mulR⟩
private instance instNatCastRCar : NatCast RCar := ⟨fun n => vSingle 0 (n : ℚ)⟩
private instance instIntCastRCar : IntCast RCar := ⟨fun n => vSingle 0 (n : ℚ)⟩

private lemma mulR_apply (a b : RCar) : a * b = mulR a b := rfl
private lemma oneR_apply : (1 : RCar) = vSingle 0 1 := rfl
private lemma natCastR_apply (n : ℕ) : (n : RCar) = vSingle 0 (n : ℚ) := rfl
private lemma intCastR_apply (n : ℤ) : (n : RCar) = vSingle 0 (n : ℚ) := rfl

private instance instCommRingRCar : CommRing RCar :=
  { instAddCommGroupVec 4 with
    one := 1
    mul := (· * ·)
    npow := npowRec
    natCast := Nat.cast
    intCast := Int.cast
    one_mul := fun a => vec_ext fun i => by
      fin_cases i <;> simp [mulR_apply, oneR_apply, mulR, vSingle_apply]
    mul_one := fun a => vec_ext fun i => by
      fin_cases i <;> simp [mulR_apply, oneR_apply, mulR, vSingle_apply]
    zero_mul := fun a => vec_ext fun i => by
      fin_cases i <;> simp [mulR_apply, mulR, vec_zero_apply]
    mul_zero := fun a => vec_ext fun i => by
      fin_cases i <;> simp [mulR_apply, mulR, vec_zero_apply]
    left_distrib := fun a b c => vec_ext fun i => by
      fin_cases i <;> simp [mulR_apply, mulR, vec_add_apply] <;> ring
    right_distrib := fun a b c => vec_ext fun i => by
      fin_cases i <;> simp [mulR_apply, mulR, vec_add_apply] <;> ring
    mul_assoc := fun a b c => vec_ext fun i => by
      fin_cases i <;> simp [mulR_apply, mulR] <;> ring
    mul_comm := fun a b => vec_ext fun i => by
      fin_cases i <;> simp [mulR_apply, mulR] <;> ring
    natCast_zero := vec_ext fun i => by
      fin_cases i <;> simp [natCastR_apply, vSingle_apply, vec_zero_apply]
    natCast_succ := fun n => vec_ext fun i => by
      fin_cases i <;> simp [natCastR_apply, oneR_apply, vSingle_apply, vec_add_apply]
    intCast_ofNat := fun _ => rfl
    intCast_negSucc := fun n => vec_ext fun i => by
      fin_cases i <;>
        simp [intCastR_apply, natCastR_apply, vSingle_apply, vec_neg_apply, Int.negSucc_eq] }

private lemma mulR_eq (a b : RCar) : a * b = mulR a b := rfl
private lemma oneR_eq : (1 : RCar) = vSingle 0 1 := rfl

private instance instAlgebraRCar : Algebra ℚ RCar :=
  Algebra.ofModule
    (fun c a b => vec_ext fun i => by
      fin_cases i <;> simp [mulR_eq, mulR, vec_smul_apply] <;> ring)
    (fun c a b => vec_ext fun i => by
      fin_cases i <;> simp [mulR_eq, mulR, vec_smul_apply] <;> ring)

private def dgaR : DGAlgebra ℚ where
  carrier := RCar
  part := partVec degR
  isInternal := internal_partVec degR
  one_mem i hi := by fin_cases i <;> simp_all [degR, oneR_eq, vSingle_apply]
  mul_mem := by
    intro p q a b ha hb i hi
    by_cases hp : p = 0
    · subst hp
      have ha1 : a 1 = 0 := ha 1 (by simp [degR])
      have ha2 : a 2 = 0 := ha 2 (by simp [degR])
      have ha3 : a 3 = 0 := ha 3 (by simp [degR])
      have hbi : b i = 0 := hb i (by simpa using hi)
      fin_cases i <;> simp_all [mulR_eq, mulR]
    · have ha0 : a 0 = 0 := ha 0 (by simpa [degR] using Ne.symm hp)
      by_cases hq : q = 0
      · subst hq
        have hb1 : b 1 = 0 := hb 1 (by simp [degR])
        have hb2 : b 2 = 0 := hb 2 (by simp [degR])
        have hb3 : b 3 = 0 := hb 3 (by simp [degR])
        have hai : a i = 0 := ha i (by simpa using hi)
        fin_cases i <;> simp_all [mulR_eq, mulR]
      · have hb0 : b 0 = 0 := hb 0 (by simpa [degR] using Ne.symm hq)
        fin_cases i <;> simp [mulR_eq, mulR, ha0, hb0]
  diff := 0
  diff_mem _ := zero_mem _
  diff_diff _ := rfl
  leibniz _ _ := by simp

private lemma mul_zero_of_pos_deg {p q : ℤ} {a b : RCar} (hp : p ≠ 0) (hq : q ≠ 0)
    (ha : a ∈ dgaR.part p) (hb : b ∈ dgaR.part q) : a * b = 0 := by
  have ha0 : a 0 = 0 := ha 0 (by simpa [degR] using hp.symm)
  have hb0 : b 0 = 0 := hb 0 (by simpa [degR] using hq.symm)
  exact vec_ext fun i => by fin_cases i <;> simp [mulR_eq, mulR, ha0, hb0, vec_zero_apply]

private lemma dgaR_isGradedCommutative : dgaR.IsGradedCommutative := by
  refine ⟨?_, ?_⟩
  · intro p q (a : RCar) (b : RCar) ha hb
    by_cases hp : p = 0
    · subst hp; rw [zero_mul, Int.negOnePow_zero, zsmul_one_left]; exact mul_comm a b
    · by_cases hq : q = 0
      · subst hq; rw [mul_zero, Int.negOnePow_zero, zsmul_one_left]; exact mul_comm a b
      · change mulR a b = (p * q).negOnePow • mulR b a
        rw [show mulR a b = 0 from mul_zero_of_pos_deg hp hq ha hb,
          show mulR b a = 0 from mul_zero_of_pos_deg hq hp hb ha, smul_zero]
  · intro p a hp ha
    have hp0 : p ≠ 0 := by rintro rfl; exact Int.not_odd_zero hp
    exact mul_zero_of_pos_deg hp0 hp0 ha ha

private abbrev XCar : Type := Vec 8

private def mulX (a b : XCar) : XCar :=
  ⟨fun
    | 0 => a 0 * b 0
    | 1 => a 0 * b 1 + a 1 * b 0
    | 2 => a 0 * b 2 + a 2 * b 0
    | 3 => a 0 * b 3 + a 3 * b 0
    | 4 => a 0 * b 4 + a 4 * b 0
    | 5 => a 0 * b 5 + a 5 * b 0
    | 6 => a 0 * b 6 + a 6 * b 0 + a 1 * b 2
    | 7 => a 0 * b 7 + a 7 * b 0 + a 2 * b 1⟩

private instance instOneXCar : One XCar := ⟨vSingle 0 1⟩
private instance instMulXCar : Mul XCar := ⟨mulX⟩
private instance instNatCastXCar : NatCast XCar := ⟨fun n => vSingle 0 (n : ℚ)⟩
private instance instIntCastXCar : IntCast XCar := ⟨fun n => vSingle 0 (n : ℚ)⟩

private lemma mulX_apply (a b : XCar) : a * b = mulX a b := rfl
private lemma oneX_apply : (1 : XCar) = vSingle 0 1 := rfl
private lemma natCastX_apply (n : ℕ) : (n : XCar) = vSingle 0 (n : ℚ) := rfl
private lemma intCastX_apply (n : ℤ) : (n : XCar) = vSingle 0 (n : ℚ) := rfl

private instance instRingXCar : Ring XCar :=
  { instAddCommGroupVec 8 with
    one := 1
    mul := (· * ·)
    npow := npowRec
    natCast := Nat.cast
    intCast := Int.cast
    one_mul := fun a => vec_ext fun i => by
      fin_cases i <;> simp [mulX_apply, oneX_apply, mulX, vSingle_apply]
    mul_one := fun a => vec_ext fun i => by
      fin_cases i <;> simp [mulX_apply, oneX_apply, mulX, vSingle_apply]
    zero_mul := fun a => vec_ext fun i => by
      fin_cases i <;> simp [mulX_apply, mulX, vec_zero_apply]
    mul_zero := fun a => vec_ext fun i => by
      fin_cases i <;> simp [mulX_apply, mulX, vec_zero_apply]
    left_distrib := fun a b c => vec_ext fun i => by
      fin_cases i <;> simp [mulX_apply, mulX, vec_add_apply] <;> ring
    right_distrib := fun a b c => vec_ext fun i => by
      fin_cases i <;> simp [mulX_apply, mulX, vec_add_apply] <;> ring
    mul_assoc := fun a b c => vec_ext fun i => by
      fin_cases i <;> simp [mulX_apply, mulX] <;> ring
    natCast_zero := vec_ext fun i => by
      fin_cases i <;> simp [natCastX_apply, vSingle_apply, vec_zero_apply]
    natCast_succ := fun n => vec_ext fun i => by
      fin_cases i <;> simp [natCastX_apply, oneX_apply, vSingle_apply, vec_add_apply]
    intCast_ofNat := fun _ => rfl
    intCast_negSucc := fun n => vec_ext fun i => by
      fin_cases i <;>
        simp [intCastX_apply, natCastX_apply, vSingle_apply, vec_neg_apply, Int.negSucc_eq] }

private lemma mulX_eq (a b : XCar) : a * b = mulX a b := rfl
private lemma oneX_eq : (1 : XCar) = vSingle 0 1 := rfl

private instance instAlgebraXCar : Algebra ℚ XCar :=
  Algebra.ofModule
    (fun c a b => vec_ext fun i => by
      fin_cases i <;> simp [mulX_eq, mulX, vec_smul_apply] <;> ring)
    (fun c a b => vec_ext fun i => by
      fin_cases i <;> simp [mulX_eq, mulX, vec_smul_apply] <;> ring)

private def diffX : XCar →ₗ[ℚ] XCar where
  toFun a := ⟨fun | 6 => a 4 | 7 => a 5 | _ => 0⟩
  map_add' a b := vec_ext fun i => by fin_cases i <;> simp [vec_add_apply]
  map_smul' c a := vec_ext fun i => by fin_cases i <;> simp [vec_smul_apply]

private lemma prod_term_zero {m₁ m₂ : ℕ} {d₁ : Fin m₁ → ℤ} {d₂ : Fin m₂ → ℤ}
    {p q : ℤ} {a : Vec m₁} {b : Vec m₂} (ha : a ∈ partVec d₁ p) (hb : b ∈ partVec d₂ q)
    (i : Fin m₁) (j : Fin m₂) (hsum : d₁ i + d₂ j ≠ p + q) : a i * b j = 0 := by
  by_cases hi : d₁ i = p
  · have hj : d₂ j ≠ q := fun h => hsum (by rw [hi, h])
    rw [hb j hj, mul_zero]
  · rw [ha i hi, zero_mul]

private def dgaX : DGAlgebra ℚ where
  carrier := XCar
  part := partVec degX
  isInternal := internal_partVec degX
  one_mem i hi := by fin_cases i <;> simp_all [degX, oneX_eq, vSingle_apply]
  mul_mem := by
    intro p q a b ha hb i hi
    have pt := fun u v (h : degX u + degX v ≠ p + q) => prod_term_zero ha hb u v h
    fin_cases i <;> simp only [mulX_eq, mulX]
    · exact pt 0 0 (by simpa [degX] using hi)
    · rw [pt 0 1 (by simpa [degX] using hi), pt 1 0 (by simpa [degX] using hi), add_zero]
    · rw [pt 0 2 (by simpa [degX] using hi), pt 2 0 (by simpa [degX] using hi), add_zero]
    · rw [pt 0 3 (by simpa [degX] using hi), pt 3 0 (by simpa [degX] using hi), add_zero]
    · rw [pt 0 4 (by simpa [degX] using hi), pt 4 0 (by simpa [degX] using hi), add_zero]
    · rw [pt 0 5 (by simpa [degX] using hi), pt 5 0 (by simpa [degX] using hi), add_zero]
    · rw [pt 0 6 (by simpa [degX] using hi), pt 6 0 (by simpa [degX] using hi),
        pt 1 2 (by simpa [degX] using hi), add_zero, add_zero]
    · rw [pt 0 7 (by simpa [degX] using hi), pt 7 0 (by simpa [degX] using hi),
        pt 2 1 (by simpa [degX] using hi), add_zero, add_zero]
  diff := diffX
  diff_mem := by
    intro n a ha i hi
    fin_cases i <;> simp only [diffX, LinearMap.coe_mk, AddHom.coe_mk]
    · exact ha 4 (fun h => hi (by simp [degX] at h ⊢; omega))
    · exact ha 5 (fun h => hi (by simp [degX] at h ⊢; omega))
  diff_diff _ := vec_ext fun i => by fin_cases i <;> rfl
  leibniz := by
    intro p (a : XCar) ha (b : XCar)
    by_cases hp : p = 0
    · subst hp
      have ha4 : a 4 = 0 := ha 4 (by simp [degX])
      have ha5 : a 5 = 0 := ha 5 (by simp [degX])
      rw [Int.negOnePow_zero, zsmul_one_left]
      exact vec_ext fun i => by
        fin_cases i <;> simp [diffX, mulX_apply, mulX, vec_add_apply, ha4, ha5]
    · have ha0 : a 0 = 0 := ha 0 (by simpa [degX] using Ne.symm hp)
      have ha12 : diffX a * b = ⟨fun | 6 => a 4 * b 0 | 7 => a 5 * b 0 | _ => 0⟩ :=
        vec_ext fun i => by fin_cases i <;> simp [diffX, mulX_apply, mulX]
      have h1 : diffX (a * b) = ⟨fun | 6 => a 4 * b 0 | 7 => a 5 * b 0 | _ => 0⟩ :=
        vec_ext fun i => by fin_cases i <;> simp [diffX, mulX_apply, mulX, ha0]
      have h3 : a * diffX b = 0 := vec_ext fun i => by
        fin_cases i <;> simp [diffX, mulX_apply, mulX, ha0, vec_zero_apply]
      change diffX (a * b) = diffX a * b + p.negOnePow • (a * diffX b)
      rw [h1, ha12, h3, smul_zero, add_zero]

/-- Parametric dg-algebra quasi-isomorphism `φ_t : X → R` sending `uxy ↦ t · c` (`f = φ_0`,
`g = φ_1`). -/
private def homXRFun (t : ℚ) (a : XCar) : RCar :=
  ⟨fun | 0 => a 0 | 1 => a 1 | 2 => a 2 | 3 => a 3 + t * a 4⟩

private def homXR (t : ℚ) : DGAlgHom dgaX dgaR where
  toAlgHom :=
    { toFun := homXRFun t
      map_one' := vec_ext fun i => by
        fin_cases i <;> change homXRFun t (vSingle 0 1) _ = vSingle 0 1 _ <;>
          simp [homXRFun, vSingle_apply]
      map_mul' := fun (a b : XCar) => vec_ext fun i => by
        change (homXRFun t (mulX a b)).fn i = (mulR (homXRFun t a) (homXRFun t b)).fn i
        fin_cases i <;> simp [homXRFun, mulX, mulR]; ring
      map_zero' := vec_ext fun i => by
        fin_cases i <;> change homXRFun t 0 _ = 0 <;> simp [homXRFun, vec_zero_apply]
      map_add' := fun (a b : XCar) => vec_ext fun i => by
        change (homXRFun t (a + b)).fn i = (homXRFun t a).fn i + (homXRFun t b).fn i
        fin_cases i <;> simp [homXRFun, vec_add_apply]; ring
      commutes' := fun c => vec_ext fun i => by
        change (homXRFun t (c • vSingle 0 1)).fn i = (c • vSingle 0 1 : RCar).fn i
        fin_cases i <;> simp [homXRFun, vSingle_apply, vec_smul_apply] }
  map_mem := by
    intro n (a : XCar) ha i hi
    fin_cases i
    · exact ha 0 (by simpa [degX, degR] using hi)
    · exact ha 1 (by simpa [degX, degR] using hi)
    · exact ha 2 (by simpa [degX, degR] using hi)
    · change a 3 + t * a 4 = 0
      rw [ha 3 (by simpa [degX, degR] using hi), ha 4 (by simpa [degX, degR] using hi)]; ring
  map_diff (a : XCar) := vec_ext fun i => by
    change (homXRFun t (diffX a)).fn i = 0
    fin_cases i <;> simp [homXRFun, diffX]

private lemma diffX_fn (a : XCar) (i : Fin 8) :
    (diffX a).fn i = match i with | 6 => a.fn 4 | 7 => a.fn 5 | _ => 0 := rfl

private def secRX (b : RCar) : XCar :=
  ⟨fun | 0 => b 0 | 1 => b 1 | 2 => b 2 | 3 => b 3 | _ => 0⟩

private lemma secRX_mem {d : ℤ} {b : RCar} (hb : b ∈ dgaR.part d) :
    secRX b ∈ dgaX.part d := by
  intro j hj
  fin_cases j <;> simp only [secRX]
  · exact hb 0 (by simpa [degR, degX] using hj)
  · exact hb 1 (by simpa [degR, degX] using hj)
  · exact hb 2 (by simpa [degR, degX] using hj)
  · exact hb 3 (by simpa [degR, degX] using hj)

private def corrX (a b : ℚ) : XCar := vSingle 4 a + vSingle 5 b

private lemma corrX_mem {d : ℤ} {a b : ℚ} (ha : d ≠ 3 → a = 0) (hb : d ≠ 3 → b = 0) :
    corrX a b ∈ dgaX.part d := by
  intro j hj
  change (vSingle 4 a + vSingle 5 b : XCar).fn j = 0
  fin_cases j
  · exact add_zero 0
  · exact add_zero 0
  · exact add_zero 0
  · exact add_zero 0
  · exact (add_zero a).trans (ha (by intro hd; apply hj; subst hd; rfl))
  · exact (zero_add b).trans (hb (by intro hd; apply hj; subst hd; rfl))
  · exact add_zero 0
  · exact add_zero 0

private lemma homXR_isQuasiIso (t : ℚ) : (homXR t).IsQuasiIso := by
  refine ⟨?_, ?_⟩
  · intro n (b : RCar) hb _
    refine ⟨secRX b, secRX_mem hb, vec_ext fun i => by fin_cases i <;> rfl, 0, zero_mem _,
      vec_ext fun i => by
        fin_cases i <;> change homXRFun t (secRX b) _ - b _ = 0 <;> simp [homXRFun, secRX]⟩
  · intro n (a : XCar) ha hda ⟨_, _, hfa⟩
    have ha4 : a 4 = 0 := congr_arg (fun w : XCar => w 6) hda
    have ha5 : a 5 = 0 := congr_arg (fun w : XCar => w 7) hda
    have ha0 : a 0 = 0 := congr_arg (fun w : RCar => w 0) hfa
    have ha1 : a 1 = 0 := congr_arg (fun w : RCar => w 1) hfa
    have ha2 : a 2 = 0 := congr_arg (fun w : RCar => w 2) hfa
    have ha3 : a 3 = 0 := by
      have h3 : a 3 + t * a 4 = 0 := congr_arg (fun w : RCar => w 3) hfa
      simp [ha4] at h3; exact h3
    refine ⟨corrX (a 6) (a 7), corrX_mem
      (fun _ => ha 6 (by simp [degX]; omega))
      (fun _ => ha 7 (by simp [degX]; omega)),
      vec_ext fun i => by
        fin_cases i <;> change a _ = diffX (corrX (a 6) (a 7)) _ <;>
          simp [corrX, diffX, vec_add_apply, vSingle_apply, ha0, ha1, ha2, ha3, ha4, ha5]⟩

private def rX : dgaR.carrier := (vSingle 1 1 : RCar)
private def rY : dgaR.carrier := (vSingle 2 1 : RCar)
private def rC : dgaR.carrier := (vSingle 3 1 : RCar)

private def xX : dgaX.carrier := (vSingle 1 1 : XCar)
private def xY : dgaX.carrier := (vSingle 2 1 : XCar)
private def xU : dgaX.carrier := (vSingle 4 1 - vSingle 5 1 : XCar)

private lemma rX_mem : rX ∈ dgaR.part 2 := fun i hi => by
  fin_cases i <;> simp_all [rX, degR, vSingle_apply]
private lemma rY_mem : rY ∈ dgaR.part 2 := fun i hi => by
  fin_cases i <;> simp_all [rY, degR, vSingle_apply]
private lemma rC_mem : rC ∈ dgaR.part 3 := fun i hi => by
  fin_cases i <;> simp_all [rC, degR, vSingle_apply]
private lemma xX_mem : xX ∈ dgaX.part 2 := fun i hi => by
  fin_cases i <;> simp_all [xX, degX, vSingle_apply]
private lemma xY_mem : xY ∈ dgaX.part 2 := fun i hi => by
  fin_cases i <;> simp_all [xY, degX, vSingle_apply]
private lemma xU_mem : xU ∈ dgaX.part 3 := fun i hi => by
  fin_cases i <;> simp_all [xU, degX, vec_sub_apply, vSingle_apply]

private lemma xX_diff : dgaX.diff xX = 0 := vec_ext fun i => by fin_cases i <;> rfl
private lemma xY_diff : dgaX.diff xY = 0 := vec_ext fun i => by fin_cases i <;> rfl
private lemma xU_diff : dgaX.diff xU = xX * xY - xY * xX := vec_ext fun i => by
  change (diffX xU).fn i = (mulX xX xY).fn i - (mulX xY xX).fn i
  fin_cases i <;> simp [diffX_fn, mulX, xU, xX, xY, vec_sub_apply, vSingle_apply]

private lemma dgaR_mul_comm (a b : dgaR.carrier) : a * b = b * a :=
  vec_ext fun i => by
    change (mulR a b).fn i = (mulR b a).fn i
    fin_cases i <;> simp [mulR] <;> ring

private lemma dgaR_diff_zero (a : dgaR.carrier) : dgaR.diff a = 0 := rfl

private lemma dgaR_mul_fn (a b : dgaR.carrier) (i : Fin 4) : (a * b).fn i = (mulR a b).fn i := rfl

private lemma dgaR_neg_fn (a : dgaR.carrier) (i : Fin 4) : (-a).fn i = -a.fn i := rfl

private lemma dgaR_one_fn (i : Fin 4) : (1 : dgaR.carrier).fn i = if i = 0 then 1 else 0 := rfl

private lemma rXY_comm : dgaR.diff 0 = rX * rY - rY * rX := by
  rw [map_zero, dgaR_mul_comm, sub_self]

private lemma rC_diff_comm : dgaR.diff rC = rX * rY - rY * rX := by
  rw [dgaR_diff_zero, dgaR_mul_comm, sub_self]

private def modM : DGModule dgaR := cell2 dgaR rX rX_mem rfl
private def modN : DGModule dgaR := cell2 dgaR rY rY_mem rfl
private def modP1 : DGModule dgaR :=
  cell4 dgaR rX rY 0 rX_mem rY_mem (zero_mem _) rfl rfl rXY_comm
private def modP2 : DGModule dgaR :=
  cell4 dgaR rX rY rC rX_mem rY_mem rC_mem rfl rfl rC_diff_comm

private def modPM : DGModule dgaX := cell2 dgaX xX xX_mem xX_diff
private def modPN : DGModule dgaX := cell2 dgaX xY xY_mem xY_diff
private def modPMN : DGModule dgaX :=
  cell4 dgaX xX xY xU xX_mem xY_mem xU_mem xX_diff xY_diff xU_diff

private def fHom : DGAlgHom dgaX dgaR := homXR 0
private def gHom : DGAlgHom dgaX dgaR := homXR 1

private lemma map_xX (t : ℚ) : (homXR t).toAlgHom xX = rX :=
  vec_ext fun i => by
    change (homXRFun t xX).fn i = rX.fn i
    fin_cases i <;> simp [homXRFun, xX, rX, vSingle_apply]
private lemma map_xY (t : ℚ) : (homXR t).toAlgHom xY = rY :=
  vec_ext fun i => by
    change (homXRFun t xY).fn i = rY.fn i
    fin_cases i <;> simp [homXRFun, xY, rY, vSingle_apply]
private lemma f_map_xX : fHom.toAlgHom xX = rX := map_xX 0
private lemma f_map_xY : fHom.toAlgHom xY = rY := map_xY 0
private lemma f_map_xU : fHom.toAlgHom xU = 0 :=
  vec_ext fun i => by
    change (homXRFun 0 xU).fn i = 0
    fin_cases i <;> simp [homXRFun, xU, vec_sub_apply, vSingle_apply]
private lemma g_map_xU : gHom.toAlgHom xU = rC :=
  vec_ext fun i => by
    change (homXRFun 1 xU).fn i = rC.fn i
    fin_cases i <;> simp [homXRFun, xU, rC, vec_sub_apply, vSingle_apply]

private def qMHom : DGModHom modPM (restrictScalars fHom modM) where
  toLinearMap :=
    { toFun := fun v i => fHom.toAlgHom (v i)
      map_add' := fun v w => by funext i; exact map_add fHom.toAlgHom (v i) (w i)
      map_smul' := fun c v => by funext i; exact map_smul fHom.toAlgHom c (v i) }
  map_smulRight v a := by funext i; exact map_mul fHom.toAlgHom (v i) a
  map_mem hv i _ := fHom.map_mem (hv i trivial)
  map_diff v := by
    funext i; fin_cases i
    · change fHom.toAlgHom (dgaX.diff (v 0) + xX * v 1) = 0 + rX * fHom.toAlgHom (v 1)
      rw [map_add, fHom.map_diff, dgaR_diff_zero, map_mul, f_map_xX]
    · change fHom.toAlgHom (-dgaX.diff (v 1)) = -0
      rw [map_neg, fHom.map_diff]; rfl

private def qNHom : DGModHom modPN (restrictScalars fHom modN) where
  toLinearMap :=
    { toFun := fun v i => fHom.toAlgHom (v i)
      map_add' := fun v w => by funext i; exact map_add fHom.toAlgHom (v i) (w i)
      map_smul' := fun c v => by funext i; exact map_smul fHom.toAlgHom c (v i) }
  map_smulRight v a := by funext i; exact map_mul fHom.toAlgHom (v i) a
  map_mem hv i _ := fHom.map_mem (hv i trivial)
  map_diff v := by
    funext i; fin_cases i
    · change fHom.toAlgHom (dgaX.diff (v 0) + xY * v 1) = 0 + rY * fHom.toAlgHom (v 1)
      rw [map_add, fHom.map_diff, dgaR_diff_zero, map_mul, f_map_xY]
    · change fHom.toAlgHom (-dgaX.diff (v 1)) = -0
      rw [map_neg, fHom.map_diff]; rfl

private def qMNHom : DGModHom modPMN (restrictScalars fHom modP1) where
  toLinearMap :=
    { toFun := fun v i => fHom.toAlgHom (v i)
      map_add' := fun v w => by funext i; exact map_add fHom.toAlgHom (v i) (w i)
      map_smul' := fun c v => by funext i; exact map_smul fHom.toAlgHom c (v i) }
  map_smulRight v a := by funext i; exact map_mul fHom.toAlgHom (v i) a
  map_mem hv i _ := fHom.map_mem (hv i trivial)
  map_diff v := by
    funext i; fin_cases i
    · change fHom.toAlgHom (dgaX.diff (v 0) + xX * v 1 + xY * v 2 + xU * v 3) =
        0 + rX * fHom.toAlgHom (v 1) + rY * fHom.toAlgHom (v 2) + 0 * fHom.toAlgHom (v 3)
      simp only [map_add, map_mul, fHom.map_diff, dgaR_diff_zero, f_map_xX, f_map_xY, f_map_xU]
    · change fHom.toAlgHom (-dgaX.diff (v 1) - xY * v 3) = -0 - rY * fHom.toAlgHom (v 3)
      simp only [map_sub, map_neg, map_mul, fHom.map_diff, dgaR_diff_zero, f_map_xY]
    · change fHom.toAlgHom (-dgaX.diff (v 2) + xX * v 3) = -0 + rX * fHom.toAlgHom (v 3)
      simp only [map_add, map_neg, map_mul, fHom.map_diff, dgaR_diff_zero, f_map_xX]
    · exact fHom.map_diff (v 3)

private lemma c2_mem0 {A : DGAlgebra ℚ} {n : ℤ} {v : Fin 2 → A.carrier}
    (hv : v ∈ Submodule.pi Set.univ (fun i : Fin 2 => A.part (n - if i = 0 then 0 else 1))) :
    v 0 ∈ A.part n := by
  simpa using hv 0 trivial

private lemma c2_mem1 {A : DGAlgebra ℚ} {n : ℤ} {v : Fin 2 → A.carrier}
    (hv : v ∈ Submodule.pi Set.univ (fun i : Fin 2 => A.part (n - if i = 0 then 0 else 1))) :
    v 1 ∈ A.part (n - 1) :=
  hv 1 trivial

private lemma c4_mem {A : DGAlgebra ℚ} {n : ℤ} {v : Fin 4 → A.carrier}
    (hv : v ∈ Submodule.pi Set.univ (fun i : Fin 4 => A.part (n - sh4 i))) (i : Fin 4) :
    v i ∈ A.part (n - sh4 i) :=
  hv i trivial

private lemma qMHom_isQuasiIso : qMHom.IsQuasiIso := by
  refine ⟨?_, ?_⟩
  · intro n y hy hdy
    have hy1_0 : (y 1).fn 0 = 0 := by
      have h : (0 + mulR rX (y 1)) 1 = 0 := congr_arg (fun w : RCar => w.fn 1) (congr_fun hdy 0)
      simpa [mulR, rX, vSingle_apply] using h
    let x : modPM.carrier := fun i =>
      if i = 0 then secRX (y 0) - corrX ((y 1).fn 2) 0 else secRX (y 1)
    refine ⟨x, ?_, ?_, 0, zero_mem _, ?_⟩
    · intro i _; fin_cases i
      · refine sub_mem (secRX_mem (hy 0 trivial))
          (@corrX_mem (n - 0) _ _ (fun hn => ?_) (fun _ => rfl))
        exact c2_mem1 hy 2 (by intro hd; apply hn; simp [degR] at hd; omega)
      · exact secRX_mem (hy 1 trivial)
    · funext i; refine vec_ext fun j => ?_; fin_cases i
      · change (diffX (x 0) + mulX xX (x 1)) j = 0
        fin_cases j <;> simp [x, diffX, mulX, secRX, corrX, xX, vec_add_apply, vec_sub_apply,
          vSingle_apply, hy1_0]
      · change (-diffX (x 1)) j = 0
        fin_cases j <;> simp [x, diffX, secRX, vec_neg_apply]
    · rw [map_zero]
      funext i; refine vec_ext fun j => ?_
      change (homXRFun 0 (x i)).fn j - (y i).fn j = 0
      fin_cases i <;> fin_cases j <;>
        simp [x, homXRFun, secRX, corrX, vec_add_apply, vec_sub_apply, vSingle_apply]
  · intro n v hv hdv ⟨w, hw, hqv⟩
    let v' : modPM.carrier := fun i =>
      if i = 0 then secRX (w 0) + corrX ((v 0).fn 6 - (w 1).fn 2) ((v 0).fn 7)
      else secRX (w 1) - corrX ((v 1).fn 6) ((v 1).fn 7)
    refine ⟨v', ?_, ?_⟩
    · intro i _; fin_cases i
      · refine add_mem (secRX_mem (hw 0 trivial))
          (@corrX_mem ((n - 1) - 0) _ _ (fun hn => ?_) (fun hn => ?_))
        · rw [c2_mem0 hv 6 (by intro hd; apply hn; simp [degX] at hd; omega),
          c2_mem1 hw 2 (by intro hd; apply hn; simp [degR] at hd; omega),
            sub_self]
        · exact c2_mem0 hv 7 (by intro hd; apply hn; simp [degX] at hd; omega)
      · refine sub_mem (secRX_mem (hw 1 trivial))
          (@corrX_mem ((n - 1) - 1) _ _ (fun hn => ?_) (fun hn => ?_))
        · exact c2_mem1 hv 6 (by intro hd; apply hn; simp [degX] at hd; omega)
        · exact c2_mem1 hv 7 (by intro hd; apply hn; simp [degX] at hd; omega)
    · have hv1f : ∀ j : Fin 4, (homXRFun 0 (v 1)).fn j = 0 := fun j => by
        have h : (homXRFun 0 (v 1)).fn j = (-0 : RCar).fn j :=
          congr_arg (fun u : RCar => u.fn j) (congr_fun hqv 1)
        simpa [vec_neg_apply, vec_zero_apply] using h
      have hv0f : ∀ j : Fin 4, (homXRFun 0 (v 0)).fn j = (mulR rX (w 1)).fn j := fun j => by
        have h : (homXRFun 0 (v 0)).fn j = (0 + mulR rX (w 1)).fn j :=
          congr_arg (fun u : RCar => u.fn j) (congr_fun hqv 0)
        simpa [vec_add_apply, vec_zero_apply] using h
      have h10 : (v 1).fn 0 = 0 := hv1f 0
      have h11 : (v 1).fn 1 = 0 := hv1f 1
      have h12 : (v 1).fn 2 = 0 := hv1f 2
      have h13 : (v 1).fn 3 = 0 := by simpa [homXRFun] using hv1f 3
      have h14 : (v 1).fn 4 = 0 :=
        neg_eq_zero.1 (congr_arg (fun u : XCar => u.fn 6) (congr_fun hdv 1))
      have h15 : (v 1).fn 5 = 0 :=
        neg_eq_zero.1 (congr_arg (fun u : XCar => u.fn 7) (congr_fun hdv 1))
      have h04 : (v 0).fn 4 = 0 := by
        have h : (v 0).fn 4 + mulX xX (v 1) 6 = 0 :=
          congr_arg (fun u : XCar => u.fn 6) (congr_fun hdv 0)
        simpa [mulX, xX, vSingle_apply, h10, h12] using h
      have h05 : (v 0).fn 5 = 0 := by
        have h : (v 0).fn 5 + mulX xX (v 1) 7 = 0 :=
          congr_arg (fun u : XCar => u.fn 7) (congr_fun hdv 0)
        simpa [mulX, xX, vSingle_apply, h10] using h
      have h00 : (v 0).fn 0 = 0 := by simpa [homXRFun, mulR, rX, vSingle_apply] using hv0f 0
      have h01 : (v 0).fn 1 = (w 1).fn 0 := by
        simpa [homXRFun, mulR, rX, vSingle_apply] using hv0f 1
      have h02 : (v 0).fn 2 = 0 := by simpa [homXRFun, mulR, rX, vSingle_apply] using hv0f 2
      have h03 : (v 0).fn 3 = 0 := by simpa [homXRFun, mulR, rX, vSingle_apply] using hv0f 3
      funext i; refine vec_ext fun j => ?_; fin_cases i
      · change (v 0).fn j = (diffX (v' 0) + mulX xX (v' 1)) j
        fin_cases j <;> simp [v', diffX, mulX, xX, secRX, corrX, vec_add_apply, vec_sub_apply,
          vSingle_apply, h00, h01, h02, h03, h04, h05]
      · change (v 1).fn j = (-diffX (v' 1)) j
        fin_cases j <;> simp [v', diffX, secRX, corrX, vec_add_apply, vec_sub_apply,
          vec_neg_apply, vSingle_apply, h10, h11, h12, h13, h14, h15]

private lemma qNHom_isQuasiIso : qNHom.IsQuasiIso := by
  refine ⟨?_, ?_⟩
  · intro n y hy hdy
    have hy1_0 : (y 1).fn 0 = 0 := by
      have h : (0 + mulR rY (y 1)) 2 = 0 := congr_arg (fun w : RCar => w.fn 2) (congr_fun hdy 0)
      simpa [mulR, rY, vSingle_apply] using h
    let x : modPN.carrier := fun i =>
      if i = 0 then secRX (y 0) - corrX 0 ((y 1).fn 1) else secRX (y 1)
    refine ⟨x, ?_, ?_, 0, zero_mem _, ?_⟩
    · intro i _; fin_cases i
      · refine sub_mem (secRX_mem (hy 0 trivial))
          (@corrX_mem (n - 0) _ _ (fun _ => rfl) (fun hn => ?_))
        exact c2_mem1 hy 1 (by intro hd; apply hn; simp [degR] at hd; omega)
      · exact secRX_mem (hy 1 trivial)
    · funext i; refine vec_ext fun j => ?_; fin_cases i
      · change (diffX (x 0) + mulX xY (x 1)) j = 0
        fin_cases j <;> simp [x, diffX, mulX, secRX, corrX, xY, vec_add_apply, vec_sub_apply,
          vSingle_apply, hy1_0]
      · change (-diffX (x 1)) j = 0
        fin_cases j <;> simp [x, diffX, secRX, vec_neg_apply]
    · rw [map_zero]
      funext i; refine vec_ext fun j => ?_
      change (homXRFun 0 (x i)).fn j - (y i).fn j = 0
      fin_cases i <;> fin_cases j <;>
        simp [x, homXRFun, secRX, corrX, vec_add_apply, vec_sub_apply, vSingle_apply]
  · intro n v hv hdv ⟨w, hw, hqv⟩
    let v' : modPN.carrier := fun i =>
      if i = 0 then secRX (w 0) + corrX ((v 0).fn 6) ((v 0).fn 7 - (w 1).fn 1)
      else secRX (w 1) - corrX ((v 1).fn 6) ((v 1).fn 7)
    refine ⟨v', ?_, ?_⟩
    · intro i _; fin_cases i
      · refine add_mem (secRX_mem (hw 0 trivial))
          (@corrX_mem ((n - 1) - 0) _ _ (fun hn => ?_) (fun hn => ?_))
        · exact c2_mem0 hv 6 (by intro hd; apply hn; simp [degX] at hd; omega)
        · rw [c2_mem0 hv 7 (by intro hd; apply hn; simp [degX] at hd; omega),
          c2_mem1 hw 1 (by intro hd; apply hn; simp [degR] at hd; omega),
            sub_self]
      · refine sub_mem (secRX_mem (hw 1 trivial))
          (@corrX_mem ((n - 1) - 1) _ _ (fun hn => ?_) (fun hn => ?_))
        · exact c2_mem1 hv 6 (by intro hd; apply hn; simp [degX] at hd; omega)
        · exact c2_mem1 hv 7 (by intro hd; apply hn; simp [degX] at hd; omega)
    · have hv1f : ∀ j : Fin 4, (homXRFun 0 (v 1)).fn j = 0 := fun j => by
        have h : (homXRFun 0 (v 1)).fn j = (-0 : RCar).fn j :=
          congr_arg (fun u : RCar => u.fn j) (congr_fun hqv 1)
        simpa [vec_neg_apply, vec_zero_apply] using h
      have hv0f : ∀ j : Fin 4, (homXRFun 0 (v 0)).fn j = (mulR rY (w 1)).fn j := fun j => by
        have h : (homXRFun 0 (v 0)).fn j = (0 + mulR rY (w 1)).fn j :=
          congr_arg (fun u : RCar => u.fn j) (congr_fun hqv 0)
        simpa [vec_add_apply, vec_zero_apply] using h
      have h10 : (v 1).fn 0 = 0 := hv1f 0
      have h11 : (v 1).fn 1 = 0 := hv1f 1
      have h12 : (v 1).fn 2 = 0 := hv1f 2
      have h13 : (v 1).fn 3 = 0 := by simpa [homXRFun] using hv1f 3
      have h14 : (v 1).fn 4 = 0 :=
        neg_eq_zero.1 (congr_arg (fun u : XCar => u.fn 6) (congr_fun hdv 1))
      have h15 : (v 1).fn 5 = 0 :=
        neg_eq_zero.1 (congr_arg (fun u : XCar => u.fn 7) (congr_fun hdv 1))
      have h04 : (v 0).fn 4 = 0 := by
        have h : (v 0).fn 4 + mulX xY (v 1) 6 = 0 :=
          congr_arg (fun u : XCar => u.fn 6) (congr_fun hdv 0)
        simpa [mulX, xY, vSingle_apply, h10] using h
      have h05 : (v 0).fn 5 = 0 := by
        have h : (v 0).fn 5 + mulX xY (v 1) 7 = 0 :=
          congr_arg (fun u : XCar => u.fn 7) (congr_fun hdv 0)
        simpa [mulX, xY, vSingle_apply, h10, h11] using h
      have h00 : (v 0).fn 0 = 0 := by simpa [homXRFun, mulR, rY, vSingle_apply] using hv0f 0
      have h01 : (v 0).fn 1 = 0 := by simpa [homXRFun, mulR, rY, vSingle_apply] using hv0f 1
      have h02 : (v 0).fn 2 = (w 1).fn 0 := by
        simpa [homXRFun, mulR, rY, vSingle_apply] using hv0f 2
      have h03 : (v 0).fn 3 = 0 := by simpa [homXRFun, mulR, rY, vSingle_apply] using hv0f 3
      funext i; refine vec_ext fun j => ?_; fin_cases i
      · change (v 0).fn j = (diffX (v' 0) + mulX xY (v' 1)) j
        fin_cases j <;> simp [v', diffX, mulX, xY, secRX, corrX, vec_add_apply, vec_sub_apply,
          vSingle_apply, h00, h01, h02, h03, h04, h05]
      · change (v 1).fn j = (-diffX (v' 1)) j
        fin_cases j <;> simp [v', diffX, secRX, corrX, vec_add_apply, vec_sub_apply,
          vec_neg_apply, vSingle_apply, h10, h11, h12, h13, h14, h15]

private lemma qMNHom_isQuasiIso : qMNHom.IsQuasiIso := by
  refine ⟨?_, ?_⟩
  · intro n y hy hdy
    have hy1_0 : (y 1).fn 0 = 0 := by
      have h : (0 + mulR rX (y 1) + mulR rY (y 2) + mulR 0 (y 3)).fn 1 = 0 :=
        congr_arg (fun w : RCar => w.fn 1) (congr_fun hdy 0)
      simpa [mulR, rX, rY, vec_add_apply, vec_zero_apply, vSingle_apply] using h
    have hy2_0 : (y 2).fn 0 = 0 := by
      have h : (0 + mulR rX (y 1) + mulR rY (y 2) + mulR 0 (y 3)).fn 2 = 0 :=
        congr_arg (fun w : RCar => w.fn 2) (congr_fun hdy 0)
      simpa [mulR, rX, rY, vec_add_apply, vec_zero_apply, vSingle_apply] using h
    have hy3_0 : (y 3).fn 0 = 0 := by
      have h : (-0 + mulR rX (y 3)).fn 1 = 0 :=
        congr_arg (fun w : RCar => w.fn 1) (congr_fun hdy 2)
      simpa [mulR, rX, vec_add_apply, vec_neg_apply, vec_zero_apply, vSingle_apply] using h
    let x : modPMN.carrier := fun
      | 0 => secRX (y 0) - corrX ((y 1).fn 2) ((y 2).fn 1)
      | 1 => secRX (y 1) - corrX 0 ((y 3).fn 1)
      | 2 => secRX (y 2) + corrX ((y 3).fn 2) 0
      | 3 => secRX (y 3)
    refine ⟨x, ?_, ?_, 0, zero_mem _, ?_⟩
    · intro i _; fin_cases i
      · refine sub_mem (secRX_mem (hy 0 trivial))
          (@corrX_mem (n - 0) _ _ (fun hn => ?_) (fun hn => ?_))
        · exact c4_mem hy 1 2
            (by intro hd; apply hn; change degR 2 = n - 1 at hd; simp [degR] at hd; omega)
        · exact c4_mem hy 2 1
            (by intro hd; apply hn; change degR 1 = n - 1 at hd; simp [degR] at hd; omega)
      · refine sub_mem (secRX_mem (hy 1 trivial))
          (@corrX_mem (n - 1) _ _ (fun _ => rfl) (fun hn => ?_))
        exact c4_mem hy 3 1
          (by intro hd; apply hn; change degR 1 = n - 2 at hd; simp [degR] at hd; omega)
      · refine add_mem (secRX_mem (hy 2 trivial))
          (@corrX_mem (n - 1) _ _ (fun hn => ?_) (fun _ => rfl))
        exact c4_mem hy 3 2
          (by intro hd; apply hn; change degR 2 = n - 2 at hd; simp [degR] at hd; omega)
      · exact secRX_mem (hy 3 trivial)
    · funext i; refine vec_ext fun j => ?_; fin_cases i
      · change (diffX (x 0) + mulX xX (x 1) + mulX xY (x 2) + mulX xU (x 3)) j = 0
        fin_cases j <;> simp [x, diffX, mulX, secRX, corrX, xX, xY, xU, vec_add_apply,
          vec_sub_apply, vSingle_apply, hy1_0, hy2_0, hy3_0]
      · change (-diffX (x 1) - mulX xY (x 3)) j = 0
        fin_cases j <;> simp [x, diffX, mulX, secRX, corrX, xY, vec_add_apply, vec_sub_apply,
          vec_neg_apply, vSingle_apply, hy3_0]
      · change (-diffX (x 2) + mulX xX (x 3)).fn j = 0
        fin_cases j <;> simp [x, diffX, mulX, secRX, corrX, xX, vec_add_apply,
          vec_neg_apply, vSingle_apply, hy3_0]
      · change diffX (x 3) j = 0
        fin_cases j <;> simp [x, diffX, secRX]
    · rw [map_zero]
      funext i; refine vec_ext fun j => ?_
      change (homXRFun 0 (x i)).fn j - (y i).fn j = 0
      fin_cases i <;> fin_cases j <;>
        simp [x, homXRFun, secRX, corrX, vec_add_apply, vec_sub_apply, vSingle_apply]
  · intro n v hv hdv ⟨w, hw, hqv⟩
    let v' : modPMN.carrier := fun
      | 0 => secRX (w 0) + corrX ((v 0).fn 6 - (w 1).fn 2) ((v 0).fn 7 - (w 2).fn 1)
      | 1 => secRX (w 1) - corrX ((v 1).fn 6) ((v 1).fn 7 + (w 3).fn 1)
      | 2 => secRX (w 2) - corrX ((v 2).fn 6 - (w 3).fn 2) ((v 2).fn 7)
      | 3 => secRX (w 3) + corrX ((v 3).fn 6) ((v 3).fn 7)
    refine ⟨v', ?_, ?_⟩
    · intro i _; fin_cases i
      · refine add_mem (secRX_mem (hw 0 trivial))
          (@corrX_mem ((n - 1) - 0) _ _ (fun hn => ?_) (fun hn => ?_))
        · rw [c4_mem hv 0 6
            (by intro hd; apply hn; change degX 6 = n - 0 at hd; simp [degX] at hd; omega),
            c4_mem hw 1 2
              (by intro hd; apply hn; change degR 2 = (n - 1) - 1 at hd; simp [degR] at hd
                  omega), sub_self]
        · rw [c4_mem hv 0 7
            (by intro hd; apply hn; change degX 7 = n - 0 at hd; simp [degX] at hd; omega),
            c4_mem hw 2 1
              (by intro hd; apply hn; change degR 1 = (n - 1) - 1 at hd; simp [degR] at hd
                  omega), sub_self]
      · refine sub_mem (secRX_mem (hw 1 trivial))
          (@corrX_mem ((n - 1) - 1) _ _ (fun hn => ?_) (fun hn => ?_))
        · exact c4_mem hv 1 6
            (by intro hd; apply hn; change degX 6 = n - 1 at hd; simp [degX] at hd; omega)
        · rw [c4_mem hv 1 7
            (by intro hd; apply hn; change degX 7 = n - 1 at hd; simp [degX] at hd; omega),
            c4_mem hw 3 1
              (by intro hd; apply hn; change degR 1 = (n - 1) - 2 at hd; simp [degR] at hd
                  omega), add_zero]
      · refine sub_mem (secRX_mem (hw 2 trivial))
          (@corrX_mem ((n - 1) - 1) _ _ (fun hn => ?_) (fun hn => ?_))
        · rw [c4_mem hv 2 6
            (by intro hd; apply hn; change degX 6 = n - 1 at hd; simp [degX] at hd; omega),
            c4_mem hw 3 2
              (by intro hd; apply hn; change degR 2 = (n - 1) - 2 at hd; simp [degR] at hd
                  omega), sub_self]
        · exact c4_mem hv 2 7
            (by intro hd; apply hn; change degX 7 = n - 1 at hd; simp [degX] at hd; omega)
      · refine add_mem (secRX_mem (hw 3 trivial))
          (@corrX_mem ((n - 1) - 2) _ _ (fun hn => ?_) (fun hn => ?_))
        · exact c4_mem hv 3 6
            (by intro hd; apply hn; change degX 6 = n - 2 at hd; simp [degX] at hd; omega)
        · exact c4_mem hv 3 7
            (by intro hd; apply hn; change degX 7 = n - 2 at hd; simp [degX] at hd; omega)
    · have h3f : ∀ j : Fin 4, (homXRFun 0 (v 3)).fn j = 0 := fun j =>
        congr_arg (fun u : RCar => u.fn j) (congr_fun hqv 3)
      have h2f : ∀ j : Fin 4, (homXRFun 0 (v 2)).fn j = (mulR rX (w 3)).fn j := fun j => by
        have h : (homXRFun 0 (v 2)).fn j = (-0 + mulR rX (w 3)).fn j :=
          congr_arg (fun u : RCar => u.fn j) (congr_fun hqv 2)
        simpa [vec_add_apply, vec_neg_apply, vec_zero_apply] using h
      have h1f : ∀ j : Fin 4, (homXRFun 0 (v 1)).fn j = -(mulR rY (w 3)).fn j := fun j => by
        have h : (homXRFun 0 (v 1)).fn j = (-0 - mulR rY (w 3)).fn j :=
          congr_arg (fun u : RCar => u.fn j) (congr_fun hqv 1)
        simpa [vec_sub_apply, vec_neg_apply, vec_zero_apply] using h
      have h0f : ∀ j : Fin 4,
        (homXRFun 0 (v 0)).fn j = (mulR rX (w 1)).fn j + (mulR rY (w 2)).fn j :=
        fun j => by
          have h : (homXRFun 0 (v 0)).fn j =
              (0 + mulR rX (w 1) + mulR rY (w 2) + mulR 0 (w 3)).fn j :=
            congr_arg (fun u : RCar => u.fn j) (congr_fun hqv 0)
          have h0w : (mulR 0 (w 3)).fn j = 0 := by fin_cases j <;> simp [mulR, vec_zero_apply]
          simpa [vec_add_apply, vec_zero_apply, h0w] using h
      have hv30 : (v 3).fn 0 = 0 := h3f 0
      have hv31 : (v 3).fn 1 = 0 := h3f 1
      have hv32 : (v 3).fn 2 = 0 := h3f 2
      have hv33 : (v 3).fn 3 = 0 := by simpa [homXRFun] using h3f 3
      have hv34 : (v 3).fn 4 = 0 := congr_arg (fun u : XCar => u.fn 6) (congr_fun hdv 3)
      have hv35 : (v 3).fn 5 = 0 := congr_arg (fun u : XCar => u.fn 7) (congr_fun hdv 3)
      have hv20 : (v 2).fn 0 = 0 := by simpa [homXRFun, mulR, rX, vSingle_apply] using h2f 0
      have hv21 : (v 2).fn 1 = (w 3).fn 0 := by
        simpa [homXRFun, mulR, rX, vSingle_apply] using h2f 1
      have hv22 : (v 2).fn 2 = 0 := by simpa [homXRFun, mulR, rX, vSingle_apply] using h2f 2
      have hv23 : (v 2).fn 3 = 0 := by simpa [homXRFun, mulR, rX, vSingle_apply] using h2f 3
      have hv10 : (v 1).fn 0 = 0 := by simpa [homXRFun, mulR, rY, vSingle_apply] using h1f 0
      have hv11 : (v 1).fn 1 = 0 := by simpa [homXRFun, mulR, rY, vSingle_apply] using h1f 1
      have hv12 : (v 1).fn 2 = -(w 3).fn 0 := by
        simpa [homXRFun, mulR, rY, vSingle_apply] using h1f 2
      have hv13 : (v 1).fn 3 = 0 := by simpa [homXRFun, mulR, rY, vSingle_apply] using h1f 3
      have hv00 : (v 0).fn 0 = 0 := by simpa [homXRFun, mulR, rX, rY, vSingle_apply] using h0f 0
      have hv01 : (v 0).fn 1 = (w 1).fn 0 := by
        simpa [homXRFun, mulR, rX, rY, vSingle_apply] using h0f 1
      have hv02 : (v 0).fn 2 = (w 2).fn 0 := by
        simpa [homXRFun, mulR, rX, rY, vSingle_apply] using h0f 2
      have hv03 : (v 0).fn 3 = 0 := by simpa [homXRFun, mulR, rX, rY, vSingle_apply] using h0f 3
      have hv14 : (v 1).fn 4 = 0 := by
        have h : -(v 1).fn 4 - mulX xY (v 3) 6 = 0 :=
          congr_arg (fun u : XCar => u.fn 6) (congr_fun hdv 1)
        simp [mulX, xY, vSingle_apply, hv30] at h; linarith
      have hv15 : (v 1).fn 5 = 0 := by
        have h : -(v 1).fn 5 - mulX xY (v 3) 7 = 0 :=
          congr_arg (fun u : XCar => u.fn 7) (congr_fun hdv 1)
        simp [mulX, xY, vSingle_apply, hv30, hv31] at h; linarith
      have hv24 : (v 2).fn 4 = 0 := by
        have h : -(v 2).fn 4 + mulX xX (v 3) 6 = 0 :=
          congr_arg (fun u : XCar => u.fn 6) (congr_fun hdv 2)
        simp [mulX, xX, vSingle_apply, hv30, hv32] at h; linarith
      have hv25 : (v 2).fn 5 = 0 := by
        have h : -(v 2).fn 5 + mulX xX (v 3) 7 = 0 :=
          congr_arg (fun u : XCar => u.fn 7) (congr_fun hdv 2)
        simp [mulX, xX, vSingle_apply, hv30] at h; linarith
      have hv04 : (v 0).fn 4 = (w 3).fn 0 := by
        have h : (v 0).fn 4 + mulX xX (v 1) 6 + mulX xY (v 2) 6 + mulX xU (v 3) 6 = 0 :=
          congr_arg (fun u : XCar => u.fn 6) (congr_fun hdv 0)
        simp [mulX, xX, xY, xU, vec_sub_apply, vSingle_apply, hv10, hv12, hv20, hv30] at h
        linarith
      have hv05 : (v 0).fn 5 = -(w 3).fn 0 := by
        have h : (v 0).fn 5 + mulX xX (v 1) 7 + mulX xY (v 2) 7 + mulX xU (v 3) 7 = 0 :=
          congr_arg (fun u : XCar => u.fn 7) (congr_fun hdv 0)
        simp [mulX, xX, xY, xU, vec_sub_apply, vSingle_apply, hv10, hv20, hv21, hv30] at h
        linarith
      have hmul_xX : ∀ u : XCar, mulX xX u = ⟨fun | 1 => u.fn 0 | 6 => u.fn 2 | _ => 0⟩ :=
        fun u => vec_ext fun j => by fin_cases j <;> simp [mulX, xX, vSingle_apply]
      have hmul_xY : ∀ u : XCar, mulX xY u = ⟨fun | 2 => u.fn 0 | 7 => u.fn 1 | _ => 0⟩ :=
        fun u => vec_ext fun j => by fin_cases j <;> simp [mulX, xY, vSingle_apply]
      have hmul_xU : ∀ u : XCar, mulX xU u =
          ⟨fun | 4 => u.fn 0 | 5 => -u.fn 0 | _ => 0⟩ :=
        fun u => vec_ext fun j => by fin_cases j <;> simp [mulX, xU, vec_sub_apply, vSingle_apply]
      funext i; refine vec_ext fun j => ?_; fin_cases i
      · change (v 0).fn j =
          (diffX (v' 0)).fn j + (mulX xX (v' 1)).fn j + (mulX xY (v' 2)).fn j +
            (mulX xU (v' 3)).fn j
        rw [hmul_xX, hmul_xY, hmul_xU]
        fin_cases j <;> simp [diffX_fn, v', secRX, corrX, vec_add_apply, vec_sub_apply,
          vSingle_apply, hv00, hv01, hv02, hv03, hv04, hv05]
      · change (v 1).fn j = -(diffX (v' 1)).fn j - (mulX xY (v' 3)).fn j
        rw [hmul_xY]
        fin_cases j <;> simp [diffX_fn, v', secRX, corrX, vec_add_apply, vec_sub_apply,
          vSingle_apply, hv10, hv11, hv12, hv13, hv14, hv15]
      · change (v 2).fn j = -(diffX (v' 2)).fn j + (mulX xX (v' 3)).fn j
        rw [hmul_xX]
        fin_cases j <;> simp [diffX_fn, v', secRX, corrX, vec_add_apply, vec_sub_apply,
          vSingle_apply, hv20, hv21, hv22, hv23, hv24, hv25]
      · change (v 3).fn j = (diffX (v' 3)).fn j
        fin_cases j <;> simp [diffX_fn, v', secRX, corrX, vec_add_apply, vSingle_apply,
          hv30, hv31, hv32, hv33, hv34, hv35]

/-- Koszul sign action `(-1)^deg` on `R = ℚ ⊕ ℚ x ⊕ ℚ y ⊕ ℚ c`. -/
private def parityR : dgaR.carrier →ₗ[ℚ] dgaR.carrier where
  toFun (a : RCar) := (⟨fun i => if i = 3 then -a.fn 3 else a.fn i⟩ : RCar)
  map_add' (a : RCar) (b : RCar) := vec_ext fun i => by
    change (if i = 3 then -(a + b).fn 3 else (a + b).fn i) =
      (if i = 3 then -a.fn 3 else a.fn i) + (if i = 3 then -b.fn 3 else b.fn i)
    fin_cases i <;> simp [vec_add_apply]; ring
  map_smul' c (a : RCar) := vec_ext fun i => by
    change (if i = 3 then -(c • a).fn 3 else (c • a).fn i) =
      c * (if i = 3 then -a.fn 3 else a.fn i)
    fin_cases i <;> simp [vec_smul_apply]

private lemma parityR_fn (a : dgaR.carrier) (i : Fin 4) :
    (parityR a).fn i = if i = 3 then -a.fn 3 else a.fn i := rfl

private lemma dgaR_zsmul_fn (z : ℤˣ) (a : dgaR.carrier) (i : Fin 4) :
    (z • a).fn i = ((z : ℤ) : ℚ) * a.fn i :=
  vec_zsmul_apply z a i

private lemma parityR_of_mem {p : ℤ} {a : dgaR.carrier} (ha : a ∈ dgaR.part p) :
    parityR a = p.negOnePow • a := by
  refine vec_ext fun i => ?_
  rw [parityR_fn, dgaR_zsmul_fn]
  fin_cases i
  · by_cases hp : p = 0
    · subst hp; simp
    · simp [ha 0 (by simpa [degR] using Ne.symm hp)]
  · by_cases hp : p = 2
    · subst hp; have h2 : (2 : ℤ).negOnePow = 1 := rfl; simp [h2]
    · simp [ha 1 (by simpa [degR] using Ne.symm hp)]
  · by_cases hp : p = 2
    · subst hp; have h2 : (2 : ℤ).negOnePow = 1 := rfl; simp [h2]
    · simp [ha 2 (by simpa [degR] using Ne.symm hp)]
  · by_cases hp : p = 3
    · subst hp; have h3 : (3 : ℤ).negOnePow = -1 := rfl; simp [h3]
    · simp [ha 3 (by simpa [degR] using Ne.symm hp)]

private lemma parityR_mul {p : ℤ} (a : dgaR.carrier) {r : dgaR.carrier} (hr : r ∈ dgaR.part p) :
    parityR (a * r) = p.negOnePow • (parityR a * r) := by
  by_cases hp : p = 0
  · subst hp
    have h1 : r.fn 1 = 0 := hr 1 (by simp [degR])
    have h2 : r.fn 2 = 0 := hr 2 (by simp [degR])
    have h3 : r.fn 3 = 0 := hr 3 (by simp [degR])
    rw [Int.negOnePow_zero, zsmul_one_left]
    refine vec_ext fun i => ?_
    rw [parityR_fn, dgaR_mul_fn]
    fin_cases i <;> simp [dgaR_mul_fn, mulR, parityR_fn, h1, h2, h3]
  · have hr0 : r.fn 0 = 0 := hr 0 (by simpa [degR] using Ne.symm hp)
    by_cases hp2 : p = 2
    · subst hp2
      have h3 : r.fn 3 = 0 := hr 3 (by simp [degR])
      have hs : (2 : ℤ).negOnePow = 1 := rfl
      rw [hs, zsmul_one_left]
      refine vec_ext fun i => ?_
      rw [parityR_fn, dgaR_mul_fn]
      fin_cases i <;> simp [dgaR_mul_fn, mulR, parityR_fn, hr0, h3]
    · by_cases hp3 : p = 3
      · subst hp3
        have h1 : r.fn 1 = 0 := hr 1 (by simp [degR])
        have h2 : r.fn 2 = 0 := hr 2 (by simp [degR])
        have hs : (3 : ℤ).negOnePow = -1 := rfl
        rw [hs, zsmul_neg_one_left]
        refine vec_ext fun i => ?_
        rw [parityR_fn, dgaR_neg_fn, dgaR_mul_fn]
        fin_cases i <;> simp [dgaR_mul_fn, mulR, parityR_fn, hr0, h1, h2]
      · have hr_zero : r = 0 := vec_ext fun i => by
          change r.fn i = 0
          fin_cases i <;> exact hr _ (by simp [degR]; omega)
        simp [hr_zero]

private lemma koszul_mul_eq {p q : ℤ} {r b : dgaR.carrier} (hr : r ∈ dgaR.part p) (hb : b ∈
  dgaR.part q) :
    r * b = (p * q).negOnePow • (b * r) :=
  dgaR_isGradedCommutative.1 hr hb

private lemma koszul_shift_mul {p q : ℤ} (a : dgaR.carrier) {r b : dgaR.carrier}
    (hr : r ∈ dgaR.part p) (hb : b ∈ dgaR.part (q - 1)) :
    parityR (a * r) * b = (p * q).negOnePow • (parityR a * (b * r)) := by
  rw [parityR_mul a hr, smul_mul_assoc, mul_assoc, dgaR_mul_comm r b]
  by_cases hp : p = 0
  · subst hp; simp
  · by_cases hq1 : q - 1 = 0
    · have hq : q = 1 := by omega
      subst hq; simp
    · rw [show b * r = 0 from mul_zero_of_pos_deg hq1 hp hb hr, mul_zero, smul_zero, smul_zero]

private def tensorMN : modM.carrier →ₗ[ℚ] modN.carrier →ₗ[ℚ] modP1.carrier where
  toFun m :=
    { toFun := fun n i =>
        match i with
        | 0 => m 0 * n 0
        | 1 => m 1 * n 0
        | 2 => parityR (m 0) * n 1
        | 3 => parityR (m 1) * n 1
      map_add' := fun n₁ n₂ => by
        funext i; fin_cases i
        · exact mul_add (m 0) (n₁ 0) (n₂ 0)
        · exact mul_add (m 1) (n₁ 0) (n₂ 0)
        · exact mul_add (parityR (m 0)) (n₁ 1) (n₂ 1)
        · exact mul_add (parityR (m 1)) (n₁ 1) (n₂ 1)
      map_smul' := fun c n => by
        funext i; fin_cases i
        · exact mul_smul_comm c (m 0) (n 0)
        · exact mul_smul_comm c (m 1) (n 0)
        · exact mul_smul_comm c (parityR (m 0)) (n 1)
        · exact mul_smul_comm c (parityR (m 1)) (n 1) }
  map_add' m₁ m₂ := by
    ext n; funext i; fin_cases i
    · exact add_mul (m₁ 0) (m₂ 0) (n 0)
    · exact add_mul (m₁ 1) (m₂ 1) (n 0)
    · change parityR (m₁ 0 + m₂ 0) * n 1 = parityR (m₁ 0) * n 1 + parityR (m₂ 0) * n 1
      rw [map_add, add_mul]
    · change parityR (m₁ 1 + m₂ 1) * n 1 = parityR (m₁ 1) * n 1 + parityR (m₂ 1) * n 1
      rw [map_add, add_mul]
  map_smul' c m := by
    ext n; funext i; fin_cases i
    · exact smul_mul_assoc c (m 0) (n 0)
    · exact smul_mul_assoc c (m 1) (n 0)
    · change parityR (c • m 0) * n 1 = c • (parityR (m 0) * n 1)
      rw [map_smul, smul_mul_assoc]
    · change parityR (c • m 1) * n 1 = c • (parityR (m 1) * n 1)
      rw [map_smul, smul_mul_assoc]

private lemma isTensor_MN_P1 : IsTensorDGMod modM modN modP1 tensorMN := by
  have hpr1 : parityR 1 =
    1 := vec_ext fun u => by rw [parityR_fn]; fin_cases u <;> simp [dgaR_one_fn]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p q m r n hr hn
    have hn0 : n 0 ∈ dgaR.part q := by simpa using hn 0 trivial
    have hn1 : n 1 ∈ dgaR.part (q - 1) := hn 1 trivial
    funext i; fin_cases i
    · change (m 0 * r) * n 0 = (p * q).negOnePow • (m 0 * (n 0 * r))
      rw [mul_assoc, koszul_mul_eq hr hn0, mul_smul_comm]
    · change (m 1 * r) * n 0 = (p * q).negOnePow • (m 1 * (n 0 * r))
      rw [mul_assoc, koszul_mul_eq hr hn0, mul_smul_comm]
    · change parityR (m 0 * r) * n 1 = (p * q).negOnePow • (parityR (m 0) * (n 1 * r))
      exact koszul_shift_mul (m 0) hr hn1
    · change parityR (m 1 * r) * n 1 = (p * q).negOnePow • (parityR (m 1) * (n 1 * r))
      exact koszul_shift_mul (m 1) hr hn1
  · intro m n r; funext i; fin_cases i <;> exact mul_assoc _ _ _
  · intro a b m n hm hn i _
    have hm0 : m 0 ∈ dgaR.part a := by simpa using hm 0 trivial
    have hm1 : m 1 ∈ dgaR.part (a - 1) := hm 1 trivial
    have hn0 : n 0 ∈ dgaR.part b := by simpa using hn 0 trivial
    have hn1 : n 1 ∈ dgaR.part (b - 1) := hn 1 trivial
    have hpm0 : parityR (m 0) ∈ dgaR.part a := by
      rw [parityR_of_mem hm0, Units.smul_def]; exact zsmul_mem hm0 _
    have hpm1 : parityR (m 1) ∈ dgaR.part (a - 1) := by
      rw [parityR_of_mem hm1, Units.smul_def]; exact zsmul_mem hm1 _
    fin_cases i
    · change m 0 * n 0 ∈ dgaR.part (a + b - 0)
      rw [sub_zero]; exact dgaR.mul_mem hm0 hn0
    · change m 1 * n 0 ∈ dgaR.part (a + b - 1)
      rw [show a + b - 1 = (a - 1) + b by ring]; exact dgaR.mul_mem hm1 hn0
    · change parityR (m 0) * n 1 ∈ dgaR.part (a + b - 1)
      rw [show a + b - 1 = a + (b - 1) by ring]; exact dgaR.mul_mem hpm0 hn1
    · change parityR (m 1) * n 1 ∈ dgaR.part (a + b - 2)
      rw [show a + b - 2 = (a - 1) + (b - 1) by ring]; exact dgaR.mul_mem hpm1 hn1
  · intro a m hm n
    have hm0 : m 0 ∈ dgaR.part a := by simpa using hm 0 trivial
    have hm1 : m 1 ∈ dgaR.part (a - 1) := hm 1 trivial
    have ha1 : (a - 1).negOnePow = -a.negOnePow := negOnePow_pred a
    have hprX : parityR (rX * m 1) = rX * parityR (m 1) := by
      have h := parityR_mul (m 1) rX_mem
      have h2 : (2 : ℤ).negOnePow = 1 := rfl
      rw [h2, zsmul_one_left, dgaR_mul_comm (m 1) rX, dgaR_mul_comm (parityR (m 1)) rX] at h
      exact h
    funext i; fin_cases i
    · change 0 + rX * (m 1 * n 0) + rY * (parityR (m 0) * n 1) + 0 * (parityR (m 1) * n 1) =
        (0 + rX * m 1) * n 0 + a.negOnePow • (m 0 * (0 + rY * n 1))
      rw [parityR_of_mem hm0]
      simp only [zero_add, zero_mul, add_zero, smul_mul_assoc, mul_smul_comm]
      congr 1
      · exact (mul_assoc rX (m 1) (n 0)).symm
      · rw [← mul_assoc, ← mul_assoc, dgaR_mul_comm rY (m 0)]
    · change -0 - rY * (parityR (m 1) * n 1) =
        (-0 : dgaR.carrier) * n 0 + a.negOnePow • (m 1 * (0 + rY * n 1))
      rw [parityR_of_mem hm1, ha1, zsmul_neg_left]
      simp only [neg_zero, zero_sub, zero_mul, zero_add, mul_neg, neg_mul, neg_neg,
        smul_mul_assoc, mul_smul_comm]
      congr 1
      rw [← mul_assoc, ← mul_assoc, dgaR_mul_comm rY (m 1)]
    · change -0 + rX * (parityR (m 1) * n 1) =
        parityR (0 + rX * m 1) * n 1 + a.negOnePow • (parityR (m 0) * (-0))
      simp only [neg_zero, zero_add, mul_zero, smul_zero, add_zero, hprX, mul_assoc]
    · change (0 : dgaR.carrier) = parityR (-0) * n 1 + a.negOnePow • (parityR (m 1) * (-0))
      simp
  · intro V _ _ β hβ
    let m₀ : modM.carrier := eBas 0
    let m₁ : modM.carrier := eBas 1
    let n₀ : dgaR.carrier →ₗ[ℚ] modN.carrier :=
      { toFun := fun r i => if i = 0 then r else 0
        map_add' := fun r s => by
          funext i
          change (if i = 0 then r + s else 0) = (if i = 0 then r else 0) + (if i = 0 then s else 0)
          fin_cases i <;> simp
        map_smul' := fun c r => by
          funext i
          change (if i = 0 then c • r else 0) = c • (if i = 0 then r else 0)
          fin_cases i <;> simp }
    let n₁ : dgaR.carrier →ₗ[ℚ] modN.carrier :=
      { toFun := fun r i => if i = 1 then r else 0
        map_add' := fun r s => by
          funext i
          change (if i = 1 then r + s else 0) = (if i = 1 then r else 0) + (if i = 1 then s else 0)
          fin_cases i <;> simp
        map_smul' := fun c r => by
          funext i
          change (if i = 1 then c • r else 0) = c • (if i = 1 then r else 0)
          fin_cases i <;> simp }
    let ψ : modP1.carrier →ₗ[ℚ] V :=
      (β m₀).comp (n₀.comp (LinearMap.proj 0)) +
      (β m₁).comp (n₀.comp (LinearMap.proj 1)) +
      (β m₀).comp (n₁.comp (LinearMap.proj 2)) +
      (β m₁).comp (n₁.comp (LinearMap.proj 3))
    let rS : Fin 4 → ℚ → dgaR.carrier := fun j c => (vSingle j c : RCar)
    have hdecomp : ∀ r : dgaR.carrier, r = rS 0 (r.fn 0) + rS 1 (r.fn 1) +
        rS 2 (r.fn 2) + rS 3 (r.fn 3) := fun r =>
      vec_ext fun j => by
        change r.fn j = (vSingle 0 (r.fn 0)).fn j + (vSingle 1 (r.fn 1)).fn j +
          (vSingle 2 (r.fn 2)).fn j + (vSingle 3 (r.fn 3)).fn j
        fin_cases j <;> simp [vSingle_apply]
    have hvmem : ∀ (j : Fin 4) (c : ℚ), rS j c ∈ dgaR.part (degR j) := fun j c l hl => by
      have hlj : l ≠ j := fun h => hl (congr_arg degR h)
      change (vSingle j c).fn l = 0
      simp [vSingle_apply, hlj]
    have hbal : ∀ (e : modM.carrier) a (n : modN.carrier),
        β (modM.smulRight e a) n =
          β e (n₀ (a * n 0)) + β e (n₁ (parityR a * n 1)) := by
      intro e a n
      have hsingle : ∀ (j : Fin 4) (c : ℚ),
          β (modM.smulRight e (rS j c)) n =
            β e (n₀ (rS j c * n 0)) + β e (n₁ (parityR (rS j c) * n 1)) := by
        intro j c
        have hj := hvmem j c
        have hn_split : n = n₀ (n 0) + n₁ (n 1) := by
          funext l; change n l = (if l = 0 then n 0 else 0) + (if l = 1 then n 1 else 0)
          fin_cases l <;> simp
        have hpart0 : ∀ (l : Fin 4) (d : ℚ), n₀ (rS l d) ∈ modN.part (degR l) := by
          intro l d u _; fin_cases u
          · change rS l d ∈ dgaR.part (degR l - 0); rw [sub_zero]; exact hvmem l d
          · exact zero_mem _
        have hpart1 : ∀ (l : Fin 4) (d : ℚ), n₁ (rS l d) ∈ modN.part (degR l + 1) := by
          intro l d u _; fin_cases u
          · exact zero_mem _
          · change rS l d ∈ dgaR.part (degR l + 1 - 1)
            rw [add_sub_cancel_right]; exact hvmem l d
        have hstep0 : ∀ (l : Fin 4) (d : ℚ),
            β (modM.smulRight e (rS j c)) (n₀ (rS l d)) =
              β e (n₀ (rS j c * rS l d)) := by
          intro l d
          rw [hβ e hj (hpart0 l d), Units.smul_def, ← map_zsmul]
          congr 1
          rw [koszul_mul_eq hj (hvmem l d), Units.smul_def]
          funext u
          change ((degR j * degR l).negOnePow : ℤ) • ((if u = 0 then rS l d else 0) * rS j c) =
            if u = 0 then ((degR j * degR l).negOnePow : ℤ) • (rS l d * rS j c) else 0
          fin_cases u <;> simp
        have hstep1 : ∀ (l : Fin 4) (d : ℚ),
            β (modM.smulRight e (rS j c)) (n₁ (rS l d)) =
              β e (n₁ (parityR (rS j c) * rS l d)) := by
          intro l d
          rw [hβ e hj (hpart1 l d), Units.smul_def, ← map_zsmul]
          congr 1
          have hl : rS l d ∈ dgaR.part (degR l + 1 - 1) := by
            rw [add_sub_cancel_right]; exact hvmem l d
          have hk := koszul_shift_mul (1 : dgaR.carrier) hj hl
          rw [one_mul, hpr1, one_mul] at hk
          rw [hk, Units.smul_def]
          funext u
          change ((degR j * (degR l + 1)).negOnePow : ℤ) •
              ((if u = 1 then rS l d else 0) * rS j c) =
            if u = 1 then ((degR j * (degR l + 1)).negOnePow : ℤ) • (rS l d * rS j c) else 0
          fin_cases u <;> simp
        have hb0 : β (modM.smulRight e (rS j c)) (n₀ (n 0)) =
            β e (n₀ (rS j c * n 0)) := by
          conv_lhs => rw [hdecomp (n 0)]
          conv_rhs => rw [hdecomp (n 0)]
          simp only [map_add, mul_add, hstep0]
        have hb1 : β (modM.smulRight e (rS j c)) (n₁ (n 1)) =
            β e (n₁ (parityR (rS j c) * n 1)) := by
          conv_lhs => rw [hdecomp (n 1)]
          conv_rhs => rw [hdecomp (n 1)]
          simp only [map_add, mul_add, hstep1]
        conv_lhs => rw [hn_split]
        rw [map_add, hb0, hb1]
      conv_lhs => rw [hdecomp a]
      conv_rhs => rw [hdecomp a]
      simp only [map_add, LinearMap.add_apply, add_mul, hsingle]
      abel
    refine ⟨ψ, ?_, ?_⟩
    · intro m n
      have hm : m = modM.smulRight m₀ (m 0) + modM.smulRight m₁ (m 1) := by
        funext i; fin_cases i <;> change m _ = m₀ _ * m 0 + m₁ _ * m 1 <;> simp [m₀, m₁, eBas]
      have h1 : β m n = β (modM.smulRight m₀ (m 0)) n + β (modM.smulRight m₁ (m 1)) n := by
        conv_lhs => rw [hm]; rw [map_add, LinearMap.add_apply]
      rw [h1, hbal m₀ (m 0) n, hbal m₁ (m 1) n]
      change β m₀ (n₀ (m 0 * n 0)) + β m₁ (n₀ (m 1 * n 0)) +
          β m₀ (n₁ (parityR (m 0) * n 1)) + β m₁ (n₁ (parityR (m 1) * n 1)) = _
      abel
    · intro ψ' hψ'
      ext w
      have hw : w = tensorMN m₀ (n₀ (w 0)) + tensorMN m₁ (n₀ (w 1)) +
          tensorMN m₀ (n₁ (w 2)) + tensorMN m₁ (n₁ (w 3)) := by
        have hn0_ap : ∀ (r : dgaR.carrier) (u : Fin 2), n₀ r u = if u = 0 then r else 0 :=
          fun _ _ => rfl
        have hn1_ap : ∀ (r : dgaR.carrier) (u : Fin 2), n₁ r u = if u = 1 then r else 0 :=
          fun _ _ => rfl
        funext i; fin_cases i
        · change w 0 = m₀ 0 * n₀ (w 0) 0 + m₁ 0 * n₀ (w 1) 0 +
            m₀ 0 * n₁ (w 2) 0 + m₁ 0 * n₁ (w 3) 0
          simp [m₀, m₁, eBas, hn0_ap, hn1_ap]
        · change w 1 = m₀ 1 * n₀ (w 0) 0 + m₁ 1 * n₀ (w 1) 0 +
            m₀ 1 * n₁ (w 2) 0 + m₁ 1 * n₁ (w 3) 0
          simp [m₀, m₁, eBas, hn0_ap, hn1_ap]
        · change w 2 = parityR (m₀ 0) * n₀ (w 0) 1 + parityR (m₁ 0) * n₀ (w 1) 1 +
            parityR (m₀ 0) * n₁ (w 2) 1 + parityR (m₁ 0) * n₁ (w 3) 1
          simp [m₀, m₁, eBas, hn0_ap, hn1_ap, hpr1]
        · change w 3 = parityR (m₀ 1) * n₀ (w 0) 1 + parityR (m₁ 1) * n₀ (w 1) 1 +
            parityR (m₀ 1) * n₁ (w 2) 1 + parityR (m₁ 1) * n₁ (w 3) 1
          simp [m₀, m₁, eBas, hn0_ap, hn1_ap, hpr1]
      conv_lhs => rw [hw]
      simp only [map_add, hψ']
      rfl

/-- Key obstruction: every degree-`0` right dg-`R`-module morphism `Φ : modP2 → modP1` vanishes on
the degree-`0` generator `eBas 0`. -/
private lemma hom_P2_P1_vanish (Φ : DGModHom modP2 modP1) :
    Φ.toLinearMap (eBas 0) = 0 := by
  let e : Fin 4 → modP2.carrier := eBas
  have he_mem : ∀ i : Fin 4, e i ∈ modP2.part (sh4 i) := by
    intro i j _
    change (if j = i then (1 : RCar) else 0) ∈ dgaR.part (sh4 i - sh4 j)
    split_ifs with hij
    · subst hij; rw [sub_self]; exact dgaR.one_mem
    · exact zero_mem _
  have h0_mem : Φ.toLinearMap (e 0) ∈ modP1.part 0 := Φ.map_mem (he_mem 0)
  have h1_mem : Φ.toLinearMap (e 1) ∈ modP1.part 1 := Φ.map_mem (he_mem 1)
  have h2_mem : Φ.toLinearMap (e 2) ∈ modP1.part 1 := Φ.map_mem (he_mem 2)
  have h3_mem : Φ.toLinearMap (e 3) ∈ modP1.part 2 := Φ.map_mem (he_mem 3)
  set α : ℚ := (Φ.toLinearMap (e 0) 0).fn 0
  have hΦ0 : Φ.toLinearMap (e 0) = fun i => if i = 0 then (vSingle 0 α : RCar) else 0 := by
    funext i; fin_cases i
    · refine vec_ext fun j => ?_
      have hi := h0_mem 0 trivial
      fin_cases j
      · rfl
      · exact hi 1 (by simp [degR, sh4])
      · exact hi 2 (by simp [degR, sh4])
      · exact hi 3 (by simp [degR, sh4])
    · exact vec_ext fun j => h0_mem 1 trivial j (by fin_cases j <;> simp [degR, sh4])
    · exact vec_ext fun j => h0_mem 2 trivial j (by fin_cases j <;> simp [degR, sh4])
    · exact vec_ext fun j => h0_mem 3 trivial j (by fin_cases j <;> simp [degR, sh4])
  have hΦ1_0 : Φ.toLinearMap (e 1) 0 = 0 :=
    vec_ext fun j => h1_mem 0 trivial j (by fin_cases j <;> simp [degR, sh4])
  have hΦ2_0 : Φ.toLinearMap (e 2) 0 = 0 :=
    vec_ext fun j => h2_mem 0 trivial j (by fin_cases j <;> simp [degR, sh4])
  have hΦ3_1_0 : (Φ.toLinearMap (e 3) 1).fn 0 = 0 := h3_mem 1 trivial 0 (by simp [degR, sh4])
  have hΦ3_2_0 : (Φ.toLinearMap (e 3) 2).fn 0 = 0 := h3_mem 2 trivial 0 (by simp [degR, sh4])
  have hde3 : modP2.diff (e 3) =
      modP2.smulRight (e 2) rX - modP2.smulRight (e 1) rY + modP2.smulRight (e 0) rC := by
    funext i; fin_cases i
    · change dgaR.diff (e 3 0) + rX * e 3 1 + rY * e 3 2 + rC * e 3 3 =
        e 2 0 * rX - e 1 0 * rY + e 0 0 * rC
      simp [dgaR_diff_zero, e, eBas]
    · change -dgaR.diff (e 3 1) - rY * e 3 3 = e 2 1 * rX - e 1 1 * rY + e 0 1 * rC
      simp [dgaR_diff_zero, e, eBas]
    · change -dgaR.diff (e 3 2) + rX * e 3 3 = e 2 2 * rX - e 1 2 * rY + e 0 2 * rC
      simp [dgaR_diff_zero, e, eBas]
    · change dgaR.diff (e 3 3) = e 2 3 * rX - e 1 3 * rY + e 0 3 * rC
      simp [dgaR_diff_zero, e, eBas]
  have hd3 : modP1.diff (Φ.toLinearMap (e 3)) =
      modP1.smulRight (Φ.toLinearMap (e 2)) rX -
        modP1.smulRight (Φ.toLinearMap (e 1)) rY +
        modP1.smulRight (Φ.toLinearMap (e 0)) rC := by
    rw [← Φ.map_diff, hde3, map_add, map_sub, Φ.map_smulRight, Φ.map_smulRight, Φ.map_smulRight]
  have hc_coeff := congr_arg (fun w : RCar => w.fn 3) (congr_fun hd3 0)
  have hlhs : (modP1.diff (Φ.toLinearMap (e 3)) 0).fn 3 = 0 := by
    change (0 + mulR rX (Φ.toLinearMap (e 3) 1) + mulR rY (Φ.toLinearMap (e 3) 2) +
      mulR 0 (Φ.toLinearMap (e 3) 3)).fn 3 = 0
    simp [mulR, rX, rY, vec_add_apply, vec_zero_apply, vSingle_apply, hΦ3_1_0, hΦ3_2_0]
  have hrhs : ((modP1.smulRight (Φ.toLinearMap (e 2)) rX -
      modP1.smulRight (Φ.toLinearMap (e 1)) rY +
      modP1.smulRight (Φ.toLinearMap (e 0)) rC) 0).fn 3 = α := by
    change (mulR (Φ.toLinearMap (e 2) 0) rX - mulR (Φ.toLinearMap (e 1) 0) rY +
      mulR (Φ.toLinearMap (e 0) 0) rC).fn 3 = α
    rw [hΦ2_0, hΦ1_0, hΦ0]
    have h0fn : ∀ u : Fin 4, (0 : dgaR.carrier).fn u = 0 := fun _ => rfl
    simp [mulR, rC, vSingle_apply, h0fn]
  have hα : α = 0 := by linarith [hc_coeff, hlhs, hrhs]
  rw [hΦ0, hα]
  funext i; fin_cases i
  · refine vec_ext fun j => ?_
    change (vSingle 0 (0 : ℚ)).fn j = 0
    fin_cases j <;> simp [vSingle_apply]
  all_goals rfl

private lemma ext_modM : ∃ ι, IsExtensionOfScalars gHom modPM modM ι := by
  obtain ⟨ι, hι⟩ := cell2_isExtension gHom xX xX_mem xX_diff
  have heq : cell2 dgaR (gHom.toAlgHom xX) (gHom.map_mem xX_mem)
      (by rw [← gHom.map_diff, xX_diff, map_zero]) = modM := by
    change cell2 dgaR (gHom.toAlgHom xX) _ _ = cell2 dgaR rX rX_mem rfl
    congr 1
    exact map_xX 1
  exact heq ▸ ⟨ι, hι⟩

private lemma ext_modN : ∃ ι, IsExtensionOfScalars gHom modPN modN ι := by
  obtain ⟨ι, hι⟩ := cell2_isExtension gHom xY xY_mem xY_diff
  have heq : cell2 dgaR (gHom.toAlgHom xY) (gHom.map_mem xY_mem)
      (by rw [← gHom.map_diff, xY_diff, map_zero]) = modN := by
    change cell2 dgaR (gHom.toAlgHom xY) _ _ = cell2 dgaR rY rY_mem rfl
    congr 1
    exact map_xY 1
  exact heq ▸ ⟨ι, hι⟩

private lemma ext_modP2 : ∃ ι, IsExtensionOfScalars gHom modPMN modP2 ι := by
  obtain ⟨ι, hι⟩ := cell4_isExtension gHom xX xY xU xX_mem xY_mem xU_mem xX_diff xY_diff xU_diff
  have heq : cell4 dgaR (gHom.toAlgHom xX) (gHom.toAlgHom xY) (gHom.toAlgHom xU)
      (gHom.map_mem xX_mem) (gHom.map_mem xY_mem) (gHom.map_mem xU_mem)
      (by rw [← gHom.map_diff, xX_diff, map_zero])
      (by rw [← gHom.map_diff, xY_diff, map_zero])
      (by rw [← gHom.map_diff, xU_diff, map_sub, map_mul, map_mul]) = modP2 := by
    change cell4 dgaR (gHom.toAlgHom xX) (gHom.toAlgHom xY) (gHom.toAlgHom xU) _ _ _ _ _ _ =
      cell4 dgaR rX rY rC rX_mem rY_mem rC_mem rfl rfl rC_diff_comm
    have hx : gHom.toAlgHom xX = rX := map_xX 1
    have hy : gHom.toAlgHom xY = rY := map_xY 1
    have hu : gHom.toAlgHom xU = rC := g_map_xU
    simp only [hx, hy, hu]
  exact heq ▸ ⟨ι, hι⟩

/-- Main theorem refuting the affirmative statement of MathOverflow 87800. -/
private theorem disproof : ¬ (type_of% @OMA.S_mo_87800.main) := by
  intro hmain
  obtain ⟨ιM, hExtM⟩ := ext_modM
  obtain ⟨ιN, hExtN⟩ := ext_modN
  obtain ⟨ιMN, hExtMN⟩ := ext_modP2
  have hiso : DerivedIso modP2 modP1 :=
    hmain ℚ dgaR dgaR dgaX fHom gHom
      dgaR_isGradedCommutative dgaR_isGradedCommutative
      (homXR_isQuasiIso 0) (homXR_isQuasiIso 1)
      modM modN modP1 tensorMN
      modPM modPN modPMN qMHom qNHom qMNHom
      modM modN modP2 modP1 ιM ιN ιMN tensorMN
      (cell2_isKProjective rX rX_mem rfl)
      (cell2_isKProjective rY rY_mem rfl)
      isTensor_MN_P1
      (cell2_isKProjective xX xX_mem xX_diff)
      (cell2_isKProjective xY xY_mem xY_diff)
      (cell4_isKProjective xX xY xU xX_mem xY_mem xU_mem xX_diff xY_diff xU_diff)
      qMHom_isQuasiIso qNHom_isQuasiIso qMNHom_isQuasiIso
      hExtM hExtN hExtMN isTensor_MN_P1
  let p₀ : modP2.carrier := eBas 0
  have hp₀ : p₀ ∈ modP2.part 0 := by
    intro i _; fin_cases i
    · exact dgaR.one_mem
    all_goals exact zero_mem _
  have hdp₀ : modP2.diff p₀ = 0 := by
    funext i; fin_cases i
    · change dgaR.diff (p₀ 0) + rX * p₀ 1 + rY * p₀ 2 + rC * p₀ 3 = 0
      simp [dgaR_diff_zero, p₀, eBas]
    · change -dgaR.diff (p₀ 1) - rY * p₀ 3 = 0
      simp [dgaR_diff_zero, p₀, eBas]
    · change -dgaR.diff (p₀ 2) + rX * p₀ 3 = 0
      simp [dgaR_diff_zero, p₀, eBas]
    · exact dgaR_diff_zero (p₀ 3)
  have hnb : ¬ ∃ z : modP2.carrier, z ∈ modP2.part (-1) ∧ p₀ = modP2.diff z := by
    rintro ⟨z, _, heq⟩
    have h00 : (1 : ℚ) = (0 + mulR rX (z 1) + mulR rY (z 2) + mulR rC (z 3)).fn 0 :=
      congr_arg (fun w : RCar => w.fn 0) (congr_fun heq 0)
    simp [mulR, rX, rY, rC, vec_add_apply, vSingle_apply] at h00
  exact not_derivedIso_of_hom_vanish
    (cell4_isKProjective rX rY rC rX_mem rY_mem rC_mem rfl rfl rC_diff_comm)
    p₀ hp₀ hdp₀ hnb hom_P2_P1_vanish hiso

end Counterexample

end Mo87800

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_87800.main) := Mo87800.disproof
