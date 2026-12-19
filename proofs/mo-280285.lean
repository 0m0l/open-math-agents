import OMAStatements.S_mo_280285
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Tactic.Abel

/-!
# Constructive Proof of K-Projective/K-Injective Dimensions and Koszul Complexes (mo-280285)

Proves all seven parts of `OMA.S_mo_280285.main` purely constructively (zero `Classical.choice`):
1. Closure of `IsKProjective` under `shiftDG` and `coneDG`.
2. Closure of `IsKInjective` under `shiftDG` and `coneDG`.
3. K-projective lifting up to homotopy along quasi-isomorphisms.
4. K-injective extension up to homotopy along quasi-isomorphisms.
5. Collapse of `HasKProjConeLen D M n` to `IsKProjective D M`.
6. Exact cone length `fs.length` and K-projectivity of `koszulDG R fs`.
7. Top-degree cocycle vanishing for `koszulDG R [f]` when `f` is a non-zero-divisor.
-/

open OMA.S_mo_280285

private lemma add_map_zero {M N : Type} [AddCommGroup M] [AddCommGroup N]
    (f : M → N) (hadd : ∀ x y, f (x + y) = f x + f y) : f 0 = 0 := by
  have h := hadd 0 0
  rw [add_zero] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

private lemma add_map_neg {M N : Type} [AddCommGroup M] [AddCommGroup N]
    (f : M → N) (hadd : ∀ x y, f (x + y) = f x + f y) (x : M) : f (-x) = -f x := by
  have h := hadd (-x) x
  rw [neg_add_cancel, add_map_zero f hadd] at h
  exact eq_neg_of_add_eq_zero_left h.symm

private lemma add_map_sub {M N : Type} [AddCommGroup M] [AddCommGroup N]
    (f : M → N) (hadd : ∀ x y, f (x + y) = f x + f y) (x y : M) : f (x - y) = f x - f y := by
  rw [sub_eq_add_neg, hadd, add_map_neg f hadd, ← sub_eq_add_neg]

private lemma shiftDG_acyclic {A : Type} [Ring A] {D : DGAlg A} {E : DGMod D}
    (hE : IsAcyclic E) : IsAcyclic (shiftDG E) := by
  intro e he
  obtain ⟨y, hy⟩ := hE e (neg_eq_zero.mp he)
  refine ⟨-y, ?_⟩
  show -E.d (-y) = e
  rw [add_map_neg E.d E.d_add, neg_neg, hy]

private lemma shiftDG_kproj {A : Type} [Ring A] {D : DGAlg A} {P : DGMod D}
    (hP : IsKProjective D P) : IsKProjective D (shiftDG P) := by
  intro E hE f
  let ffun : P.carrier → E.carrier := f.toFun
  let f' : DGMor D P (shiftDG E) :=
    { toFun := ffun
      map_add := fun x y => f.map_add x y
      map_smul := fun a x => by
        have h : ffun (P.smul (D.ε (D.ε a)) x) = E.smul (D.ε a) (ffun x) := f.map_smul (D.ε a) x
        rw [D.ε_invol] at h
        exact h
      map_d := fun x => by
        have h : ffun (-P.d (-x)) = E.d (ffun (-x)) := f.map_d (-x)
        have hfn : ffun (-x) = -ffun x := add_map_neg ffun (fun a b => f.map_add a b) x
        rw [add_map_neg P.d P.d_add, neg_neg, hfn, add_map_neg E.d E.d_add] at h
        exact h }
  obtain ⟨h', hh'⟩ := hP (shiftDG E) (shiftDG_acyclic hE) f'
  let hf : P.carrier → E.carrier := h'.toFun
  refine ⟨{ toFun := fun (x : P.carrier) => -hf x
            map_add := fun (x y : P.carrier) => by
              have ha : hf (x + y) = hf x + hf y := h'.map_add x y
              show -hf (x + y) = -hf x + -hf y
              rw [ha, neg_add]
            map_smul := fun a (x : P.carrier) => by
              have hs : hf (P.smul (D.ε a) x) = E.smul (D.ε (D.ε (D.ε a))) (hf x) :=
                h'.map_smul (D.ε a) x
              rw [D.ε_invol] at hs
              show -hf (P.smul (D.ε a) x) = E.smul (D.ε a) (-hf x)
              rw [hs, add_map_neg (E.smul (D.ε a)) (E.smul_add (D.ε a))] },
    fun (x : P.carrier) => ?_⟩
  have hfn : hf (-P.d x) = -hf (P.d x) := add_map_neg hf (fun a b => h'.map_add a b) (P.d x)
  show ffun x = E.d (-hf x) + -hf (-P.d x)
  rw [add_map_neg E.d E.d_add, hfn, neg_neg]
  exact hh' x

private lemma coneDG_kproj {A : Type} [Ring A] {D : DGAlg A} {P Q : DGMod D}
    (φ : DGMor D P Q) (hP : IsKProjective D P) (hQ : IsKProjective D Q) :
    IsKProjective D (coneDG φ) := by
  intro E hE g
  let gfun : P.carrier × Q.carrier → E.carrier := g.toFun
  have gfun_add : ∀ p₁ p₂ : P.carrier × Q.carrier, gfun (p₁ + p₂) = gfun p₁ + gfun p₂ :=
    fun p₁ p₂ => g.map_add p₁ p₂
  have gfun_smul : ∀ (a : A) (p : P.carrier × Q.carrier),
      gfun (P.smul (D.ε a) p.1, Q.smul a p.2) = E.smul a (gfun p) :=
    fun a p => g.map_smul a p
  have gfun_d : ∀ p : P.carrier × Q.carrier,
      gfun (-P.d p.1, φ.toFun p.1 + Q.d p.2) = E.d (gfun p) :=
    fun p => g.map_d p
  let gQ : DGMor D Q E :=
    { toFun := fun q => gfun (0, q)
      map_add := fun q₁ q₂ => by
        have hz : ((0 : P.carrier), q₁ + q₂) = (0, q₁) + (0, q₂) := Prod.ext (add_zero 0).symm rfl
        rw [hz, gfun_add]
      map_smul := fun a q => by
        have hz : ((0 : P.carrier), Q.smul a q) = (P.smul (D.ε a) 0, Q.smul a q) :=
          Prod.ext (add_map_zero (P.smul (D.ε a)) (P.smul_add (D.ε a))).symm rfl
        rw [hz]
        exact gfun_smul a (0, q)
      map_d := fun q => by
        have hz : ((0 : P.carrier), Q.d q) = (-P.d 0, φ.toFun 0 + Q.d q) := by
          refine Prod.ext ?_ ?_
          · show (0 : P.carrier) = -P.d 0
            rw [add_map_zero P.d P.d_add, neg_zero]
          · show Q.d q = φ.toFun 0 + Q.d q
            rw [add_map_zero φ.toFun φ.map_add, zero_add]
        rw [hz]
        exact gfun_d (0, q) }
  obtain ⟨hQ', hhQ⟩ := hQ E hE gQ
  let u : DGMor D (shiftDG P) E :=
    { toFun := fun (p : P.carrier) => gfun (p, 0) - hQ'.toFun (φ.toFun p)
      map_add := fun (p₁ p₂ : P.carrier) => by
        have hp : (p₁ + p₂, (0 : Q.carrier)) = (p₁, 0) + (p₂, 0) :=
          Prod.ext rfl (add_zero 0).symm
        show gfun (p₁ + p₂, 0) - hQ'.toFun (φ.toFun (p₁ + p₂)) = _
        rw [hp, gfun_add, φ.map_add, hQ'.map_add]
        abel
      map_smul := fun a (p : P.carrier) => by
        have hs : (P.smul (D.ε a) p, (0 : Q.carrier)) = (P.smul (D.ε a) p, Q.smul a 0) :=
          Prod.ext rfl (add_map_zero (Q.smul a) (Q.smul_add a)).symm
        show gfun (P.smul (D.ε a) p, 0) - hQ'.toFun (φ.toFun (P.smul (D.ε a) p)) = _
        rw [hs, gfun_smul a (p, 0), φ.map_smul, hQ'.map_smul, D.ε_invol,
          add_map_sub (E.smul a) (E.smul_add a)]
      map_d := fun (p : P.carrier) => by
        show gfun (-P.d p, 0) - hQ'.toFun (φ.toFun (-P.d p)) =
          E.d (gfun (p, 0) - hQ'.toFun (φ.toFun p))
        have hd : E.d (gfun (p, 0)) = gfun (-P.d p, 0) + gfun (0, φ.toFun p) := by
          have hc : ((-P.d p, φ.toFun p + Q.d 0) : P.carrier × Q.carrier) =
              (-P.d p, 0) + (0, φ.toFun p) := by
            refine Prod.ext ?_ ?_
            · show -P.d p = -P.d p + 0
              rw [add_zero]
            · show φ.toFun p + Q.d 0 = 0 + φ.toFun p
              rw [add_map_zero Q.d Q.d_add, add_zero, zero_add]
          rw [← gfun_d (p, 0), hc, gfun_add]
        have hq : gfun (0, φ.toFun p) = E.d (hQ'.toFun (φ.toFun p)) + hQ'.toFun (Q.d (φ.toFun p)) :=
          hhQ (φ.toFun p)
        rw [add_map_sub E.d E.d_add, hd, hq, add_map_neg φ.toFun φ.map_add,
          add_map_neg hQ'.toFun hQ'.map_add, ← φ.map_d]
        abel }
  obtain ⟨hP', hhP⟩ := shiftDG_kproj hP E hE u
  let hPf : P.carrier → E.carrier := hP'.toFun
  refine ⟨{ toFun := fun (pq : P.carrier × Q.carrier) => hPf pq.1 + hQ'.toFun pq.2
            map_add := fun (pq₁ pq₂ : P.carrier × Q.carrier) => by
              have hPa : hPf (pq₁.1 + pq₂.1) = hPf pq₁.1 + hPf pq₂.1 := hP'.map_add pq₁.1 pq₂.1
              show hPf (pq₁.1 + pq₂.1) + hQ'.toFun (pq₁.2 + pq₂.2) = _
              rw [hPa, hQ'.map_add]
              abel
            map_smul := fun a (pq : P.carrier × Q.carrier) => by
              have hPs : hPf (P.smul (D.ε a) pq.1) = E.smul (D.ε a) (hPf pq.1) :=
                hP'.map_smul a pq.1
              show hPf (P.smul (D.ε a) pq.1) + hQ'.toFun (Q.smul a pq.2) = _
              rw [hPs, hQ'.map_smul, E.smul_add] }, fun (pq : P.carrier × Q.carrier) => ?_⟩
  have hsplit : gfun pq = gfun (pq.1, 0) + gfun (0, pq.2) := by
    have h : pq = (pq.1, 0) + (0, pq.2) := Prod.ext (add_zero pq.1).symm (zero_add pq.2).symm
    conv_lhs => rw [h]
    exact gfun_add (pq.1, 0) (0, pq.2)
  have h1 : E.d (hPf pq.1) + hPf (-P.d pq.1) =
      gfun (pq.1, 0) - hQ'.toFun (φ.toFun pq.1) := (hhP pq.1).symm
  have h2 : E.d (hQ'.toFun pq.2) + hQ'.toFun (Q.d pq.2) = gfun (0, pq.2) := (hhQ pq.2).symm
  show gfun pq = E.d (hPf pq.1 + hQ'.toFun pq.2) +
    (hPf (-P.d pq.1) + hQ'.toFun (φ.toFun pq.1 + Q.d pq.2))
  rw [E.d_add, hQ'.map_add, hsplit, ← h2, ← eq_sub_iff_add_eq.mp h1]
  abel

private lemma shiftDG_kinj {A : Type} [Ring A] {D : DGAlg A} {I : DGMod D}
    (hI : IsKInjective D I) : IsKInjective D (shiftDG I) := by
  intro E hE f
  let f' : DGMor D (shiftDG E) I :=
    { toFun := f.toFun
      map_add := f.map_add
      map_smul := fun a x => by
        have h := f.map_smul (D.ε a) x
        show f.toFun (E.smul (D.ε a) x) = I.smul a (f.toFun x)
        rw [h]
        show I.smul (D.ε (D.ε a)) (f.toFun x) = I.smul a (f.toFun x)
        rw [D.ε_invol]
      map_d := fun (x : E.carrier) => by
        let ffun : E.carrier → I.carrier := f.toFun
        have h : ffun (E.d (-x)) = -I.d (ffun (-x)) := f.map_d (-x)
        have hfn : ffun (-x) = -ffun x := add_map_neg ffun (fun a b => f.map_add a b) x
        show ffun (-E.d x) = I.d (ffun x)
        rw [← add_map_neg E.d E.d_add, h, hfn, add_map_neg I.d I.d_add, neg_neg] }
  obtain ⟨h', hh'⟩ := hI (shiftDG E) (shiftDG_acyclic hE) f'
  let hf : E.carrier → I.carrier := h'.toFun
  refine ⟨{ toFun := fun x => -hf x
            map_add := fun x y => by
              have ha : hf (x + y) = hf x + hf y := h'.map_add x y
              show -hf (x + y) = -hf x + -hf y
              rw [ha, neg_add]
            map_smul := fun a x => by
              have h := h'.map_smul (D.ε a) x
              show -h'.toFun (E.smul a x) = I.smul (D.ε (D.ε a)) (-h'.toFun x)
              have h1 : (shiftDG E).smul (D.ε a) x = E.smul a x := by
                show E.smul (D.ε (D.ε a)) x = E.smul a x
                rw [D.ε_invol]
              rw [← h1, h, add_map_neg (I.smul (D.ε (D.ε a))) (I.smul_add (D.ε (D.ε a)))] },
    fun x => ?_⟩
  have hf_neg : hf (-E.d x) = -hf (E.d x) := add_map_neg hf (fun a b => h'.map_add a b) (E.d x)
  show f.toFun x = -I.d (-hf x) + -hf (E.d x)
  rw [add_map_neg I.d I.d_add, neg_neg, ← hf_neg]
  exact hh' x

private lemma coneDG_kinj {A : Type} [Ring A] {D : DGAlg A} {I J : DGMod D}
    (φ : DGMor D I J) (hI : IsKInjective D I) (hJ : IsKInjective D J) :
    IsKInjective D (coneDG φ) := by
  intro E hE g
  let g₁f : E.carrier → I.carrier := fun e => (g.toFun e).1
  let g₂f : E.carrier → J.carrier := fun e => (g.toFun e).2
  let g₁ : DGMor D E (shiftDG I) :=
    { toFun := g₁f
      map_add := fun e₁ e₂ => congrArg Prod.fst (g.map_add e₁ e₂)
      map_smul := fun a e => congrArg Prod.fst (g.map_smul a e)
      map_d := fun e => congrArg Prod.fst (g.map_d e) }
  obtain ⟨h₁, hh₁⟩ := shiftDG_kinj hI E hE g₁
  let h₁f : E.carrier → I.carrier := h₁.toFun
  let v : DGMor D E J :=
    { toFun := fun e => g₂f e - φ.toFun (h₁f e)
      map_add := fun e₁ e₂ => by
        have h2 : g₂f (e₁ + e₂) = g₂f e₁ + g₂f e₂ := congrArg Prod.snd (g.map_add e₁ e₂)
        have h1a : h₁f (e₁ + e₂) = h₁f e₁ + h₁f e₂ := h₁.map_add e₁ e₂
        rw [h2, h1a, φ.map_add]
        abel
      map_smul := fun a e => by
        have h2 : g₂f (E.smul a e) = J.smul a (g₂f e) := congrArg Prod.snd (g.map_smul a e)
        have h1s : h₁f (E.smul a e) = I.smul a (h₁f e) := by
          have hs : h₁f (E.smul a e) = I.smul (D.ε (D.ε a)) (h₁f e) := h₁.map_smul a e
          rw [hs, D.ε_invol]
        rw [h2, h1s, φ.map_smul, add_map_sub (J.smul a) (J.smul_add a)]
      map_d := fun e => by
        have hd2 : g₂f (E.d e) = φ.toFun (g₁f e) + J.d (g₂f e) := congrArg Prod.snd (g.map_d e)
        have h1d : g₁f e = -I.d (h₁f e) + h₁f (E.d e) := hh₁ e
        rw [hd2, h1d, φ.map_add, add_map_neg φ.toFun φ.map_add, add_map_sub J.d J.d_add,
          ← φ.map_d]
        abel }
  obtain ⟨h₂, hh₂⟩ := hJ E hE v
  refine ⟨{ toFun := fun e => (h₁f e, h₂.toFun e)
            map_add := fun e₁ e₂ => Prod.ext (h₁.map_add e₁ e₂) (h₂.map_add e₁ e₂)
            map_smul := fun a e => Prod.ext (h₁.map_smul a e) (h₂.map_smul a e) }, fun e => ?_⟩
  refine Prod.ext ?_ ?_
  · exact hh₁ e
  · show g₂f e = (φ.toFun (h₁f e) + J.d (h₂.toFun e)) + h₂.toFun (E.d e)
    have hv := hh₂ e
    rw [add_assoc, ← hv, add_sub_cancel]

private lemma kproj_lift {A : Type} [Ring A] {D : DGAlg A} {P X Y : DGMod D}
    (q : DGMor D X Y) (u : DGMor D P Y) (hP : IsKProjective D P) (hq : IsQuasiIso q) :
    ∃ v : DGMor D P X, Homotopic u (compDGMor q v) := by
  let g : DGMor D P (coneDG q) :=
    { toFun := fun p => (0, u.toFun p)
      map_add := fun p₁ p₂ => Prod.ext (add_zero 0).symm (u.map_add p₁ p₂)
      map_smul := fun a p =>
        Prod.ext (add_map_zero (X.smul (D.ε a)) (X.smul_add (D.ε a))).symm (u.map_smul a p)
      map_d := fun p => by
        refine Prod.ext ?_ ?_
        · show (0 : X.carrier) = -X.d 0
          rw [add_map_zero X.d X.d_add, neg_zero]
        · show u.toFun (P.d p) = q.toFun 0 + Y.d (u.toFun p)
          rw [add_map_zero q.toFun q.map_add, zero_add, u.map_d] }
  obtain ⟨h, hh⟩ := hP (coneDG q) hq g
  let v : DGMor D P X :=
    { toFun := fun p => (h.toFun p).1
      map_add := fun p₁ p₂ => congrArg Prod.fst (h.map_add p₁ p₂)
      map_smul := fun a p => by
        have hs := congrArg Prod.fst (h.map_smul a p)
        show (h.toFun (P.smul a p)).1 = X.smul a (h.toFun p).1
        rw [hs]
        show X.smul (D.ε (D.ε a)) (h.toFun p).1 = X.smul a (h.toFun p).1
        rw [D.ε_invol]
      map_d := fun p => by
        have h1 : (0 : X.carrier) = -X.d (h.toFun p).1 + (h.toFun (P.d p)).1 :=
          congrArg Prod.fst (hh p)
        exact neg_inj.mp (eq_neg_of_add_eq_zero_left h1.symm).symm }
  let s : DGHomotopy D P Y :=
    { toFun := fun p => (h.toFun p).2
      map_add := fun p₁ p₂ => congrArg Prod.snd (h.map_add p₁ p₂)
      map_smul := fun a p => congrArg Prod.snd (h.map_smul a p) }
  refine ⟨v, s, fun p => ?_⟩
  have h2 : u.toFun p = (q.toFun (v.toFun p) + Y.d (s.toFun p)) + s.toFun (P.d p) :=
    congrArg Prod.snd (hh p)
  show u.toFun p - q.toFun (v.toFun p) = Y.d (s.toFun p) + s.toFun (P.d p)
  rw [h2]
  abel

private lemma kinj_extend {A : Type} [Ring A] {D : DGAlg A} {I X Y : DGMod D}
    (q : DGMor D X Y) (u : DGMor D X I) (hI : IsKInjective D I) (hq : IsQuasiIso q) :
    ∃ v : DGMor D Y I, Homotopic u (compDGMor v q) := by
  let g : DGMor D (coneDG q) (shiftDG I) :=
    { toFun := fun xy => u.toFun xy.1
      map_add := fun xy₁ xy₂ => u.map_add xy₁.1 xy₂.1
      map_smul := fun a xy => u.map_smul (D.ε a) xy.1
      map_d := fun xy => by
        show u.toFun (-X.d xy.1) = -I.d (u.toFun xy.1)
        rw [add_map_neg u.toFun u.map_add, u.map_d] }
  obtain ⟨h, hh⟩ := shiftDG_kinj hI (coneDG q) hq g
  let hfun : X.carrier × Y.carrier → I.carrier := h.toFun
  have hfun_add : ∀ p₁ p₂ : X.carrier × Y.carrier, hfun (p₁ + p₂) = hfun p₁ + hfun p₂ :=
    fun p₁ p₂ => h.map_add p₁ p₂
  have hfun_smul : ∀ (a : A) (p : X.carrier × Y.carrier),
      hfun (X.smul (D.ε a) p.1, Y.smul a p.2) = I.smul a (hfun p) := by
    intro a p
    have hs : hfun (X.smul (D.ε a) p.1, Y.smul a p.2) = I.smul (D.ε (D.ε a)) (hfun p) :=
      h.map_smul a p
    rw [hs, D.ε_invol]
  have hfun_eq : ∀ p : X.carrier × Y.carrier,
      u.toFun p.1 = -I.d (hfun p) + hfun (-X.d p.1, q.toFun p.1 + Y.d p.2) :=
    fun p => hh p
  let v : DGMor D Y I :=
    { toFun := fun y => hfun (0, y)
      map_add := fun y₁ y₂ => by
        have hp : ((0 : X.carrier), y₁ + y₂) = (0, y₁) + (0, y₂) :=
          Prod.ext (add_zero 0).symm rfl
        rw [hp, hfun_add]
      map_smul := fun a y => by
        have hp : ((0 : X.carrier), Y.smul a y) = (X.smul (D.ε a) 0, Y.smul a y) :=
          Prod.ext (add_map_zero (X.smul (D.ε a)) (X.smul_add (D.ε a))).symm rfl
        rw [hp]
        exact hfun_smul a (0, y)
      map_d := fun y => by
        have h0 := hfun_eq (0, y)
        rw [add_map_zero u.toFun u.map_add, add_map_zero X.d X.d_add, neg_zero,
          add_map_zero q.toFun q.map_add, zero_add] at h0
        exact neg_inj.mp (eq_neg_of_add_eq_zero_left h0.symm).symm }
  let s : DGHomotopy D X I :=
    { toFun := fun x => -hfun (x, 0)
      map_add := fun x₁ x₂ => by
        have hp : (x₁ + x₂, (0 : Y.carrier)) = (x₁, 0) + (x₂, 0) :=
          Prod.ext rfl (add_zero 0).symm
        rw [hp, hfun_add, neg_add]
      map_smul := fun a x => by
        have hp : (X.smul a x, (0 : Y.carrier)) =
            (X.smul (D.ε (D.ε a)) x, Y.smul (D.ε a) 0) :=
          Prod.ext (by rw [D.ε_invol])
            (add_map_zero (Y.smul (D.ε a)) (Y.smul_add (D.ε a))).symm
        rw [hp, hfun_smul (D.ε a) (x, 0),
          add_map_neg (I.smul (D.ε a)) (I.smul_add (D.ε a))] }
  refine ⟨v, s, fun x => ?_⟩
  have hx := hfun_eq (x, 0)
  have hc : (-X.d x, q.toFun x + Y.d 0) = (-X.d x, (0 : Y.carrier)) + (0, q.toFun x) := by
    refine Prod.ext ?_ ?_
    · show -X.d x = -X.d x + 0
      rw [add_zero]
    · show q.toFun x + Y.d 0 = 0 + q.toFun x
      rw [add_map_zero Y.d Y.d_add, add_zero, zero_add]
  have hneg : hfun (-X.d x, 0) = -hfun (X.d x, 0) := by
    have h0 : (-X.d x, (0 : Y.carrier)) = -(X.d x, (0 : Y.carrier)) :=
      Prod.ext rfl neg_zero.symm
    rw [h0]
    exact add_map_neg hfun hfun_add (X.d x, 0)
  have hu : u.toFun x = I.d (s.toFun x) + s.toFun (X.d x) + v.toFun (q.toFun x) := by
    show u.toFun x = I.d (-hfun (x, 0)) + -hfun (X.d x, 0) + hfun (0, q.toFun x)
    rw [add_map_neg I.d I.d_add, add_assoc, ← hneg, ← hfun_add, ← hc]
    exact hx
  show u.toFun x - v.toFun (q.toFun x) = I.d (s.toFun x) + s.toFun (X.d x)
  rw [hu, add_sub_cancel_right]

private lemma coneLen_kproj {A : Type} [Ring A] {D : DGAlg A} {M : DGMod D} {n : Nat}
    (h : HasKProjConeLen D M n) : IsKProjective D M := by
  induction h with
  | base hP => exact hP
  | cone φ _ _ ihM ihN => exact coneDG_kproj φ ihM ihN

private lemma freeDG_kproj (R : Type) [CommRing R] : IsKProjective (ringDGA R) (freeDG R) := by
  intro E hE f
  let oneR : (freeDG R).carrier := (1 : R)
  have h1 : E.d (f.toFun oneR) = 0 := by
    rw [← f.map_d]
    exact add_map_zero f.toFun f.map_add
  obtain ⟨y, hy⟩ := hE (f.toFun oneR) h1
  refine ⟨{ toFun := fun (r : R) => E.smul r y
            map_add := fun (r₁ r₂ : R) => E.add_smul r₁ r₂ y
            map_smul := fun (a r : R) => E.mul_smul a r y }, fun r => ?_⟩
  let r' : R := r
  show f.toFun r' = E.d (E.smul r' y) + E.smul (0 : R) y
  have h0 : E.smul (0 : R) y = 0 := add_map_zero (fun a => E.smul a y) (fun a b => E.add_smul a b y)
  have hd : E.d (E.smul r' y) = E.smul r' (E.d y) := by
    rw [E.d_smul]
    show E.smul (0 : R) y + E.smul r' (E.d y) = E.smul r' (E.d y)
    rw [h0, zero_add]
  have hf : f.toFun r' = E.smul r' (f.toFun oneR) := by
    have hr : (r' : (freeDG R).carrier) = (freeDG R).smul r' oneR := (mul_one r').symm
    conv_lhs => rw [hr]
    exact f.map_smul r' oneR
  rw [hd, h0, add_zero, hy, hf]

private lemma koszul_coneLen (R : Type) [CommRing R] (fs : List R) :
    HasKProjConeLen (ringDGA R) (koszulDG R fs) fs.length := by
  induction fs with
  | nil => exact HasKProjConeLen.base (freeDG_kproj R)
  | cons f fs ih =>
    exact HasKProjConeLen.cone (smulEndo f (koszulDG R fs)) ih ih

theorem OMA.solution : type_of% @OMA.S_mo_280285.main := by
  refine ⟨fun _ _ _ φ hP hQ => ⟨shiftDG_kproj hP, coneDG_kproj φ hP hQ⟩,
    fun _ _ _ φ hI hJ => ⟨shiftDG_kinj hI, coneDG_kinj φ hI hJ⟩,
    fun _ _ _ _ q u hP hq => kproj_lift q u hP hq,
    fun _ _ _ _ q u hI hq => kinj_extend q u hI hq,
    fun _ _ _ h => coneLen_kproj h,
    fun R _ fs => ⟨koszul_coneLen R fs, coneLen_kproj (koszul_coneLen R fs)⟩, ?_⟩
  intro R _ f hnzd z hz
  apply hnzd
  exact (add_zero _).symm.trans (congrArg Prod.snd hz)
