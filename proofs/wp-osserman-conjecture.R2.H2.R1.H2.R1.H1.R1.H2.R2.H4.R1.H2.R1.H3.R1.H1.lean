import OMAReductions.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H2_R2_H4_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H2_R2_H4_R1_H2_R1_H3_R1_H1

open CategoryTheory CategoryTheory.Limits Opposite Simplicial

noncomputable section

private abbrev Sphere (n : ℕ) : Type :=
  {u : Fin n → ℝ // dotProduct u u = 1}

private abbrev ProjSpace (n : ℕ) : Type :=
  Quot (fun (x y : Sphere n) => x.val = y.val ∨ x.val = -y.val)

section Covering

private lemma dotProduct_neg_neg {n : ℕ} (x : Fin n → ℝ) : dotProduct (-x) (-x) = dotProduct x x := by
  simp [dotProduct]

private lemma dotProduct_single_one_self {n : ℕ} (k : Fin n) :
    dotProduct (Pi.single k (1 : ℝ)) (Pi.single k (1 : ℝ)) = 1 := by
  simp

private lemma antipodal_rel_equiv (n : ℕ) :
    Equivalence (fun (x y : Sphere n) => x.val = y.val ∨ x.val = -y.val) where
  refl _ := Or.inl rfl
  symm := by
    rintro x y (h | h)
    · exact Or.inl h.symm
    · exact Or.inr (by rw [h, neg_neg])
  trans := by
    rintro x y z (hxy | hxy) (hyz | hyz)
    · exact Or.inl (hxy.trans hyz)
    · exact Or.inr (hxy.trans hyz)
    · exact Or.inr (by rw [hxy, hyz])
    · exact Or.inl (by rw [hxy, hyz, neg_neg])

private lemma quot_mk_eq_iff {n : ℕ} {x y : Sphere n} :
    (Quot.mk _ x : ProjSpace n) = Quot.mk _ y ↔ (x.val = y.val ∨ x.val = -y.val) := by
  let s : Setoid (Sphere n) := ⟨_, antipodal_rel_equiv n⟩
  exact Quotient.eq (r := s)

private def zmod2VAdd {n : ℕ} (g : ZMod 2) (x : Sphere n) : Sphere n :=
  if g = 0 then x else ⟨-x.val, by rw [dotProduct_neg_neg, x.property]⟩

private lemma isCoveringMap_antipodal (n : ℕ) :
    IsCoveringMap (Quot.mk _ : Sphere n → ProjSpace n) := by
  let q : Sphere n → ProjSpace n := Quot.mk _
  let : VAdd (ZMod 2) (Sphere n) := ⟨zmod2VAdd⟩
  let : AddAction (ZMod 2) (Sphere n) :=
    { zero_vadd := fun x => by change zmod2VAdd 0 x = x; simp [zmod2VAdd]
      add_vadd := fun g₁ g₂ x => by
        change zmod2VAdd (g₁ + g₂) x = zmod2VAdd g₁ (zmod2VAdd g₂ x)
        apply Subtype.ext
        have h1 : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide +kernel
        by_cases hg1 : g₁ = 0 <;> by_cases hg2 : g₂ = 0
        · subst hg1; subst hg2; simp [zmod2VAdd]
        · have h2 := h1 g₂ hg2
          subst hg1; subst h2
          simp [zmod2VAdd, hg2]
        · have h1' := h1 g₁ hg1
          subst h1'; subst hg2
          simp [zmod2VAdd, hg1]
        · have h1' := h1 g₁ hg1
          have h2' := h1 g₂ hg2
          subst h1'; subst h2'
          have h11 : (1 : ZMod 2) + 1 = 0 := by decide +kernel
          have hne : (1 : ZMod 2) ≠ 0 := by decide +kernel
          simp [zmod2VAdd, h11, hne] }
  have hcont : ContinuousConstVAdd (ZMod 2) (Sphere n) :=
    ⟨fun g => by
      by_cases hg : g = 0
      · subst hg
        have hid : (fun x : Sphere n => (0 : ZMod 2) +ᵥ x) = id := by
          funext x; change zmod2VAdd 0 x = x; simp [zmod2VAdd]
        rw [hid]
        exact continuous_id
      · have hneg : (fun x : Sphere n => g +ᵥ x) =
            fun x : Sphere n => ⟨-x.val, by rw [dotProduct_neg_neg, x.property]⟩ := by
          funext x
          change zmod2VAdd g x = _
          simp [zmod2VAdd, hg]
        rw [hneg]
        exact continuous_subtype_val.neg.subtype_mk _⟩
  have hadd : IsAddQuotientCoveringMap q (ZMod 2) :=
    { toIsQuotientMap := isQuotientMap_quot_mk
      toContinuousConstVAdd := hcont
      apply_eq_iff_mem_orbit := fun {e₁ e₂} => by
        rw [quot_mk_eq_iff]
        constructor
        · rintro (h | h)
          · exact ⟨0, Subtype.ext (show (zmod2VAdd 0 e₂).val = e₁.val by simp [zmod2VAdd, h])⟩
          · exact ⟨1, Subtype.ext (show (zmod2VAdd 1 e₂).val = e₁.val by simp [zmod2VAdd, h])⟩
        · rintro ⟨g, hg⟩
          fin_cases g
          · left
            have h0 : zmod2VAdd 0 e₂ = e₁ := hg
            simpa [zmod2VAdd] using congrArg Subtype.val h0.symm
          · right
            have h1 : zmod2VAdd 1 e₂ = e₁ := hg
            simpa [zmod2VAdd] using congrArg Subtype.val h1.symm
      disjoint := fun e => by
        let V : Set (Sphere n) := {y | 0 < dotProduct e.val y.val}
        have hVopen : IsOpen V := by
          refine isOpen_lt continuous_const ?_
          change Continuous (fun y : Sphere n => ∑ i : Fin n, e.val i * y.val i)
          exact continuous_finsetSum _ fun i _ =>
            continuous_const.mul ((continuous_apply i).comp continuous_subtype_val)
        have heV : e ∈ V := by
          change 0 < dotProduct e.val e.val
          rw [e.property]
          norm_num
        refine ⟨V, hVopen.mem_nhds heV, fun g ⟨y, ⟨z, hz, hgz⟩, hy⟩ => ?_⟩
        fin_cases g
        · rfl
        · exfalso
          have h1 : 0 < dotProduct e.val z.val := hz
          have h2 : 0 < dotProduct e.val y.val := hy
          have hgz' : zmod2VAdd 1 z = y := hgz
          have hzy : y.val = -z.val := by
            simpa [zmod2VAdd] using congrArg Subtype.val hgz'.symm
          rw [hzy, dotProduct_neg] at h2
          linarith }
  exact hadd.toMultiplicative.isCoveringMap

end Covering

section SectionMap

private def posRep {n : ℕ} (x : Fin n → ℝ) : Prop :=
  ∃ i : Fin n, 0 < x i ∧ ∀ j : Fin n, j < i → x j = 0

private lemma ne_neg_of_dot_one {n : ℕ} {x : Fin n → ℝ} (hx : dotProduct x x = 1) : x ≠ -x := by
  intro h
  have h0 : x = 0 := by
    funext i
    have hi := congrFun h i
    simp only [Pi.neg_apply] at hi
    simp only [Pi.zero_apply]
    linarith
  rw [h0, dotProduct_zero] at hx
  norm_num at hx

private lemma existsUnique_posRep {n : ℕ} (p : ProjSpace n) :
    ∃! u : Sphere n, (Quot.mk _ u : ProjSpace n) = p ∧ posRep u.val := by
  induction p using Quot.inductionOn with
  | _ x =>
    have hne : ∃ i : Fin n, x.val i ≠ 0 := by
      by_contra! h0
      have hx0 : x.val = 0 := funext h0
      have hd := x.property
      rw [hx0, dotProduct_zero] at hd
      norm_num at hd
    let Pnat : ℕ → Prop := fun k => ∃ hk : k < n, x.val ⟨k, hk⟩ ≠ 0
    have hnat : ∃ k, Pnat k := let ⟨i, hi⟩ := hne; ⟨i.val, i.isLt, hi⟩
    classical
    let k := Nat.find hnat
    have hk : Pnat k := Nat.find_spec hnat
    let i₀ : Fin n := ⟨k, hk.1⟩
    have hi₀_ne : x.val i₀ ≠ 0 := hk.2
    have hi₀_lt : ∀ j : Fin n, j < i₀ → x.val j = 0 := by
      intro j hj
      by_contra hjne
      have hle : k ≤ j.val := Nat.find_min' hnat ⟨j.isLt, hjne⟩
      exact absurd hle (not_le_of_gt hj)
    have hex : ∃ u : Sphere n, (Quot.mk _ u : ProjSpace n) = Quot.mk _ x ∧ posRep u.val := by
      rcases lt_or_gt_of_ne hi₀_ne with hneg | hpos
      · refine ⟨⟨-x.val, by rw [dotProduct_neg_neg, x.property]⟩, ?_, i₀, ?_, ?_⟩
        · exact quot_mk_eq_iff.2 (Or.inr rfl)
        · simp only [Pi.neg_apply]; linarith
        · intro j hj
          simp only [Pi.neg_apply, hi₀_lt j hj, neg_zero]
      · exact ⟨x, rfl, i₀, hpos, hi₀_lt⟩
    obtain ⟨u, huq, hup⟩ := hex
    refine ⟨u, ⟨huq, hup⟩, fun v ⟨hvq, hvp⟩ => ?_⟩
    have hrel : v.val = u.val ∨ v.val = -u.val := quot_mk_eq_iff.1 (hvq.trans huq.symm)
    rcases hrel with heq | heq
    · exact Subtype.ext heq
    · exfalso
      obtain ⟨iv, hiv1, hiv2⟩ := hvp
      obtain ⟨iu, hiu1, hiu2⟩ := hup
      have h1 : iv = iu := by
        rcases lt_trichotomy iv iu with hlt | rfl | hgt
        · exfalso
          have := hiu2 iv hlt
          have hveq := congrFun heq iv
          simp only [Pi.neg_apply, this, neg_zero] at hveq
          linarith
        · rfl
        · exfalso
          have := hiv2 iu hgt
          have hveq := congrFun heq iu
          simp only [Pi.neg_apply, this] at hveq
          linarith
      subst h1
      have hveq := congrFun heq iv
      simp only [Pi.neg_apply] at hveq
      linarith

private def canonicalSec (n : ℕ) (p : ProjSpace n) : Sphere n :=
  Classical.choose (existsUnique_posRep p).exists

private lemma canonicalSec_spec {n : ℕ} (p : ProjSpace n) :
    (Quot.mk _ (canonicalSec n p) : ProjSpace n) = p ∧ posRep (canonicalSec n p).val :=
  Classical.choose_spec (existsUnique_posRep p).exists

private lemma canonicalSec_basis {n : ℕ} (k : Fin n)
    (hk : dotProduct (Pi.single k (1 : ℝ)) (Pi.single k (1 : ℝ)) = 1) :
    canonicalSec n (Quot.mk _ ⟨Pi.single k (1 : ℝ), hk⟩) = ⟨Pi.single k (1 : ℝ), hk⟩ := by
  refine (existsUnique_posRep _).unique (canonicalSec_spec _) ⟨rfl, k, ?_, ?_⟩
  · simp
  · intro j hj
    exact Pi.single_eq_of_ne (ne_of_lt hj) _

end SectionMap

section SimplicialLift

private def signAt {n : ℕ} (u₁ u₂ : Sphere n) : ZMod 2 :=
  if u₁ = u₂ then 0 else 1

private lemma signAt_self {n : ℕ} (u : Sphere n) : signAt u u = 0 := by
  simp [signAt]

private lemma signAt_neg_left {n : ℕ} {u₁ u₂ : Sphere n}
    (hq : (Quot.mk _ u₁ : ProjSpace n) = Quot.mk _ u₂) :
    signAt ⟨-u₁.val, by rw [dotProduct_neg_neg, u₁.property]⟩ u₂ = 1 + signAt u₁ u₂ := by
  have hrel := quot_mk_eq_iff.1 hq
  by_cases h : u₁ = u₂
  · subst h
    have hne : (⟨-u₁.val, by rw [dotProduct_neg_neg, u₁.property]⟩ : Sphere n) ≠ u₁ := by
      intro heq
      exact ne_neg_of_dot_one u₁.property (congrArg Subtype.val heq).symm
    simp [signAt, hne]
  · rcases hrel with hval | hneg
    · exact absurd (Subtype.ext hval) h
    · have heq : (⟨-u₁.val, by rw [dotProduct_neg_neg, u₁.property]⟩ : Sphere n) = u₂ :=
        Subtype.ext (show -u₁.val = u₂.val by rw [hneg, neg_neg])
      simp [signAt, h, heq]
      decide +kernel

private def liftSimplex {n k : ℕ} (g : C(stdSimplex ℝ (Fin (k + 1)), ProjSpace n)) :
    C(stdSimplex ℝ (Fin (k + 1)), Sphere n) := by
  have : ContractibleSpace (stdSimplex ℝ (Fin (k + 1))) :=
    (convex_stdSimplex ℝ (Fin (k + 1))).contractibleSpace
      ⟨_, (stdSimplex.vertex (S := ℝ) (0 : Fin (k + 1))).2⟩
  have : SimplyConnectedSpace (stdSimplex ℝ (Fin (k + 1))) :=
    SimplyConnectedSpace.ofContractible _
  have : LocallyPathConnectedSpace (stdSimplex ℝ (Fin (k + 1))) :=
    (convex_stdSimplex ℝ (Fin (k + 1))).locallyPathConnectedSpace
  exact Classical.choose ((isCoveringMap_antipodal n).existsUnique_continuousMap_lifts
    g (stdSimplex.vertex 0) (canonicalSec n (g (stdSimplex.vertex 0)))
    (canonicalSec_spec _).1).exists

private lemma liftSimplex_spec {n k : ℕ} (g : C(stdSimplex ℝ (Fin (k + 1)), ProjSpace n)) :
    liftSimplex g (stdSimplex.vertex 0) = canonicalSec n (g (stdSimplex.vertex 0)) ∧
    Quot.mk _ ∘ liftSimplex g = g := by
  have : ContractibleSpace (stdSimplex ℝ (Fin (k + 1))) :=
    (convex_stdSimplex ℝ (Fin (k + 1))).contractibleSpace
      ⟨_, (stdSimplex.vertex (S := ℝ) (0 : Fin (k + 1))).2⟩
  have : SimplyConnectedSpace (stdSimplex ℝ (Fin (k + 1))) :=
    SimplyConnectedSpace.ofContractible _
  have : LocallyPathConnectedSpace (stdSimplex ℝ (Fin (k + 1))) :=
    (convex_stdSimplex ℝ (Fin (k + 1))).locallyPathConnectedSpace
  exact Classical.choose_spec ((isCoveringMap_antipodal n).existsUnique_continuousMap_lifts
    g (stdSimplex.vertex 0) (canonicalSec n (g (stdSimplex.vertex 0)))
    (canonicalSec_spec _).1).exists

private lemma lift_sign_indep {n k : ℕ}
    (g : C(stdSimplex ℝ (Fin (k + 1)), ProjSpace n))
    (L : C(stdSimplex ℝ (Fin (k + 1)), Sphere n))
    (hL : Quot.mk _ ∘ L = g) (i : Fin (k + 1)) :
    signAt (L (stdSimplex.vertex i)) (canonicalSec n (g (stdSimplex.vertex i))) -
      signAt (L (stdSimplex.vertex 0)) (canonicalSec n (g (stdSimplex.vertex 0))) =
    signAt (liftSimplex g (stdSimplex.vertex i)) (canonicalSec n (g (stdSimplex.vertex i))) := by
  have : ContractibleSpace (stdSimplex ℝ (Fin (k + 1))) :=
    (convex_stdSimplex ℝ (Fin (k + 1))).contractibleSpace
      ⟨_, (stdSimplex.vertex (S := ℝ) (0 : Fin (k + 1))).2⟩
  have : SimplyConnectedSpace (stdSimplex ℝ (Fin (k + 1))) :=
    SimplyConnectedSpace.ofContractible _
  have : LocallyPathConnectedSpace (stdSimplex ℝ (Fin (k + 1))) :=
    (convex_stdSimplex ℝ (Fin (k + 1))).locallyPathConnectedSpace
  have huniq := (isCoveringMap_antipodal n).existsUnique_continuousMap_lifts
    g (stdSimplex.vertex 0) (canonicalSec n (g (stdSimplex.vertex 0))) (canonicalSec_spec _).1
  have h0q : (Quot.mk _ (L (stdSimplex.vertex 0)) : ProjSpace n) =
      Quot.mk _ (canonicalSec n (g (stdSimplex.vertex 0))) := by
    have ha : (Quot.mk _ (L (stdSimplex.vertex 0)) : ProjSpace n) = g (stdSimplex.vertex 0) :=
      congrFun hL _
    exact ha.trans (canonicalSec_spec _).1.symm
  by_cases heq0 : L (stdSimplex.vertex 0) = canonicalSec n (g (stdSimplex.vertex 0))
  · have hLeq : L = liftSimplex g :=
      huniq.unique ⟨heq0, hL⟩ (liftSimplex_spec g)
    rw [hLeq, heq0.symm, ← hLeq]
    have h00 : L (stdSimplex.vertex 0) = canonicalSec n (g (stdSimplex.vertex 0)) := heq0
    rw [h00, signAt_self, sub_zero]
  · let Lneg : C(stdSimplex ℝ (Fin (k + 1)), Sphere n) :=
      ⟨fun t => ⟨-(L t).val, by rw [dotProduct_neg_neg, (L t).property]⟩,
        Continuous.subtype_mk (continuous_subtype_val.comp L.continuous).neg
          (fun t => by dsimp; rw [dotProduct_neg_neg, (L t).property])⟩
    have hLneg_q : Quot.mk _ ∘ Lneg = g := by
      funext t
      have ht : (Quot.mk _ (Lneg t) : ProjSpace n) = Quot.mk _ (L t) :=
        quot_mk_eq_iff.2 (Or.inr rfl)
      rw [Function.comp_apply, ht]
      exact congrFun hL t
    have hLneg0 : Lneg (stdSimplex.vertex 0) = canonicalSec n (g (stdSimplex.vertex 0)) := by
      rcases quot_mk_eq_iff.1 h0q with h | h
      · exact absurd (Subtype.ext h) heq0
      · exact Subtype.ext (show -(L (stdSimplex.vertex 0)).val = _ by rw [h, neg_neg])
    have hLeq : Lneg = liftSimplex g :=
      huniq.unique ⟨hLneg0, hLneg_q⟩ (liftSimplex_spec g)
    have hqi : (Quot.mk _ (L (stdSimplex.vertex i)) : ProjSpace n) =
        Quot.mk _ (canonicalSec n (g (stdSimplex.vertex i))) := by
      have ha : (Quot.mk _ (L (stdSimplex.vertex i)) : ProjSpace n) = g (stdSimplex.vertex i) :=
        congrFun hL _
      exact ha.trans (canonicalSec_spec _).1.symm
    have h1 : signAt (Lneg (stdSimplex.vertex i)) (canonicalSec n (g (stdSimplex.vertex i))) =
        1 + signAt (L (stdSimplex.vertex i)) (canonicalSec n (g (stdSimplex.vertex i))) :=
      signAt_neg_left hqi
    have h2 : signAt (L (stdSimplex.vertex 0)) (canonicalSec n (g (stdSimplex.vertex 0))) = 1 := by
      simp [signAt, heq0]
    rw [← hLeq, h1, h2]
    have hchar : ∀ a : ZMod 2, a - 1 = 1 + a := by decide +kernel
    exact (hchar _).symm

private def barModel : SSet.{0} where
  obj Δ := {v : Fin (Δ.unop.len + 1) → ZMod 2 // v 0 = 0}
  map f := ↾fun v => ⟨fun i =>
    v.val (f.unop.toOrderHom i) - v.val (f.unop.toOrderHom 0), sub_self _⟩
  map_id := by
    intro Δ; ext v i; change v.val i - v.val 0 = v.val i
    rw [v.property, sub_zero]
  map_comp := by
    intro Δ Δ' Δ'' f g; ext v i; dsimp; abel

private def classifyingMap (n : ℕ) :
    TopCat.toSSet.obj (TopCat.of (ProjSpace n)) ⟶ barModel where
  app Δ := ↾fun σ =>
    let g := TopCat.toSSetObjEquiv (TopCat.of (ProjSpace n)) Δ σ
    ⟨fun i => signAt (liftSimplex g (stdSimplex.vertex i))
        (canonicalSec n (g (stdSimplex.vertex i))),
      by dsimp; rw [(liftSimplex_spec g).1, signAt_self]⟩
  naturality := by
    intro Δ Δ' α
    ext σ
    apply Subtype.ext
    funext i
    dsimp [barModel]
    let g : C(stdSimplex ℝ (Fin (Δ.unop.len + 1)), ProjSpace n) :=
      TopCat.toSSetObjEquiv (TopCat.of (ProjSpace n)) Δ σ
    let g' : C(stdSimplex ℝ (Fin (Δ'.unop.len + 1)), ProjSpace n) :=
      TopCat.toSSetObjEquiv (TopCat.of (ProjSpace n)) Δ'
        ((TopCat.toSSet.obj (TopCat.of (ProjSpace n))).map α σ)
    let M : C(stdSimplex ℝ (Fin (Δ'.unop.len + 1)), Sphere n) :=
      (liftSimplex g).comp ⟨stdSimplex.map α.unop, stdSimplex.continuous_map _⟩
    have hg' : g' = g.comp ⟨stdSimplex.map α.unop, stdSimplex.continuous_map _⟩ := by
      ext t
      exact TopCat.toSSetObjEquiv_naturality_apply (X := TopCat.of (ProjSpace n)) α.unop σ t
    have hM : Quot.mk _ ∘ M = g' := by
      funext t
      change (Quot.mk _ (liftSimplex g (stdSimplex.map α.unop t)) : ProjSpace n) = g' t
      have h1 := congrFun (liftSimplex_spec g).2 (stdSimplex.map α.unop t)
      have h2 := congrFun (congrArg DFunLike.coe hg') t
      exact h1.trans h2.symm
    have hind := lift_sign_indep g' M hM i
    dsimp [M] at hind
    simp_rw [stdSimplex.map_vertex] at hind
    change signAt (liftSimplex g' (stdSimplex.vertex i))
        (canonicalSec n (g' (stdSimplex.vertex i))) =
      signAt (liftSimplex g (stdSimplex.vertex (α.unop.toOrderHom i)))
          (canonicalSec n (g (stdSimplex.vertex (α.unop.toOrderHom i)))) -
        signAt (liftSimplex g (stdSimplex.vertex (α.unop.toOrderHom 0)))
          (canonicalSec n (g (stdSimplex.vertex (α.unop.toOrderHom 0))))
    rw [← hind]
    have hgi : g' (stdSimplex.vertex i) = g (stdSimplex.vertex (α.unop.toOrderHom i)) := by
      rw [hg']
      simp [stdSimplex.map_vertex]
      rfl
    have hg0 : g' (stdSimplex.vertex 0) = g (stdSimplex.vertex (α.unop.toOrderHom 0)) := by
      rw [hg']
      simp [stdSimplex.map_vertex]
      rfl
    rw [hgi, hg0]
    rfl

end SimplicialLift

section CycleAndCocycle

private lemma sum_sq_pos_of_mem_stdSimplex {n : ℕ} (t : stdSimplex ℝ (Fin n)) :
    0 < ∑ i : Fin n, (t i) ^ 2 := by
  have hex : ∃ i : Fin n, 0 < t i := by
    by_contra! hle
    have h0 : ∑ i : Fin n, t i ≤ 0 := Finset.sum_nonpos fun i _ => hle i
    linarith [stdSimplex.sum_eq_one t]
  obtain ⟨i, hi⟩ := hex
  exact lt_of_lt_of_le (sq_pos_of_pos hi)
    (Finset.single_le_sum (fun j _ => sq_nonneg (t j)) (Finset.mem_univ i))

private def crossSimplexLift {n : ℕ} (δ : Fin n → ZMod 2) :
    C(stdSimplex ℝ (Fin n), Sphere n) where
  toFun t :=
    let r := Real.sqrt (∑ i : Fin n, (t i) ^ 2)
    ⟨fun i => (if δ i = 0 then (1 : ℝ) else -1) * t i / r, by
      have hr : 0 < r := Real.sqrt_pos.2 (sum_sq_pos_of_mem_stdSimplex t)
      have hsum : dotProduct (fun i => (if δ i = 0 then (1 : ℝ) else -1) * t i / r)
          (fun i => (if δ i = 0 then (1 : ℝ) else -1) * t i / r) =
          (∑ i : Fin n, (t i) ^ 2) / r ^ 2 := by
        simp only [dotProduct, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases h : δ i = 0 <;> simp [h, pow_two] <;> ring
      rw [hsum, Real.sq_sqrt (le_of_lt (sum_sq_pos_of_mem_stdSimplex t)),
        div_self (ne_of_gt (sum_sq_pos_of_mem_stdSimplex t))]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    have h1 : Continuous (fun t : stdSimplex ℝ (Fin n) =>
        (if δ i = 0 then (1 : ℝ) else -1) * t i) :=
      continuous_const.mul ((continuous_apply i).comp continuous_subtype_val)
    have h2 : Continuous (fun t : stdSimplex ℝ (Fin n) =>
        Real.sqrt (∑ j : Fin n, (t j) ^ 2)) :=
      (continuous_finsetSum _ fun j _ =>
        ((continuous_apply j).comp continuous_subtype_val).pow 2).sqrt
    exact h1.div h2 fun t => ne_of_gt (Real.sqrt_pos.2 (sum_sq_pos_of_mem_stdSimplex t))

private lemma crossSimplexLift_vertex {n : ℕ} (δ : Fin n → ZMod 2) (k : Fin n) :
    (crossSimplexLift δ (stdSimplex.vertex k)).val =
      if δ k = 0 then Pi.single k (1 : ℝ) else -Pi.single k (1 : ℝ) := by
  funext j
  simp only [crossSimplexLift, ContinuousMap.coe_mk, stdSimplex.vertex_coe]
  have hsum : ∑ i : Fin n, ((Pi.single k (1 : ℝ) : Fin n → ℝ) i) ^ 2 = 1 := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb
      simp [Pi.single_eq_of_ne hb]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  rw [hsum, Real.sqrt_one, div_one]
  by_cases hjk : j = k
  · subst hjk
    by_cases h : δ j = 0 <;> simp [h]
  · by_cases h : δ k = 0 <;> simp [h, Pi.single_eq_of_ne hjk]

private def crossSimplex {m : ℕ} (δ : Fin (m + 2) → ZMod 2) :
    (TopCat.toSSet.obj (TopCat.of (ProjSpace (m + 2)))).obj (op ⦋m + 1⦌) :=
  let qC : C(Sphere (m + 2), TopCat.of (ProjSpace (m + 2))) :=
    ⟨Quot.mk _, continuous_quot_mk⟩
  (TopCat.toSSetObjEquiv (TopCat.of (ProjSpace (m + 2))) (op ⦋m + 1⦌)).symm
    (qC.comp (crossSimplexLift δ))

private def flipSign {m : ℕ} (k : Fin (m + 2)) (δ : Fin (m + 2) → ZMod 2) :
    Fin (m + 2) → ZMod 2 :=
  if k = 0 then
    fun i => if i = 0 then δ 0 else δ i + 1
  else
    fun i => if i = k then δ i + 1 else δ i

private lemma flipSign_zero {m : ℕ} (k : Fin (m + 2)) (δ : Fin (m + 2) → ZMod 2) :
    flipSign k δ 0 = δ 0 := by
  by_cases hk : k = 0
  · simp [flipSign, hk]
  · simp [flipSign, hk, Ne.symm hk]

private lemma flipSign_invol {m : ℕ} (k : Fin (m + 2)) (δ : Fin (m + 2) → ZMod 2) :
    flipSign k (flipSign k δ) = δ := by
  funext i
  by_cases hk : k = 0
  · by_cases hi : i = 0
    · simp [flipSign, hk, hi]
    · simp only [flipSign, hk, hi, ↓reduceIte]
      have h2 : ∀ a : ZMod 2, a + 1 + 1 = a := by decide +kernel
      exact h2 _
  · by_cases hik : i = k
    · simp only [flipSign, hk, hik, ↓reduceIte]
      have h2 : ∀ a : ZMod 2, a + 1 + 1 = a := by decide +kernel
      exact h2 _
    · simp [flipSign, hk, hik]

private lemma flipSign_ne {m : ℕ} (k : Fin (m + 2)) (δ : Fin (m + 2) → ZMod 2) :
    flipSign k δ ≠ δ := by
  intro h
  by_cases hk : k = 0
  · have hi := congrFun h 1
    simp [flipSign, hk] at hi
  · have hi := congrFun h k
    simp [flipSign, hk] at hi

private lemma crossSimplex_face_flipSign {m : ℕ} (k : Fin (m + 2)) (δ : Fin (m + 2) → ZMod 2) :
    (TopCat.toSSet.obj (TopCat.of (ProjSpace (m + 2)))).δ k (crossSimplex (flipSign k δ)) =
    (TopCat.toSSet.obj (TopCat.of (ProjSpace (m + 2)))).δ k (crossSimplex δ) := by
  apply (TopCat.toSSetObjEquiv (TopCat.of (ProjSpace (m + 2))) _).injective
  ext1 t
  rw [TopCat.toSSetObjEquiv_δ_apply, TopCat.toSSetObjEquiv_δ_apply]
  dsimp only [crossSimplex]
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  apply quot_mk_eq_iff.2
  by_cases hk : k = 0
  · right
    funext i
    simp only [crossSimplexLift, ContinuousMap.coe_mk, Pi.neg_apply]
    by_cases hi : i = 0
    · subst hi
      have h0 : (stdSimplex.map k.succAbove t) 0 = 0 := by
        rw [hk, stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
        refine Finset.sum_eq_zero fun j hj => ?_
        exfalso
        simp at hj
      simp [h0]
    · have h1 : flipSign k δ i = δ i + 1 := by simp [flipSign, hk, hi]
      rw [h1]
      by_cases hd : δ i = 0
      · simp [hd]
        ring
      · have hd1 : δ i = 1 := (show ∀ z : ZMod 2, z ≠ 0 → z = 1 by decide +kernel) _ hd
        have h11 : (1 : ZMod 2) + 1 = 0 := by decide +kernel
        simp [hd1, h11]
        ring
  · left
    funext i
    simp only [crossSimplexLift, ContinuousMap.coe_mk]
    by_cases hik : i = k
    · subst hik
      have h0 : (stdSimplex.map i.succAbove t) i = 0 := by
        rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
        refine Finset.sum_eq_zero fun j hj => ?_
        exfalso
        simp at hj
      simp [h0]
    · have h1 : flipSign k δ i = δ i := by simp [flipSign, hk, hik]
      rw [h1]

private lemma two_smul_eq_zero_op {M N : (ModuleCat.{0} (ZMod 2))ᵒᵖ} (f : M ⟶ N) :
    (2 : ℤ) • f = 0 := by
  rw [two_zsmul]
  apply Quiver.Hom.unop_inj
  ext x
  change f.unop x + f.unop x = (0 : N.unop ⟶ M.unop) x
  simp only [ModuleCat.hom_zero, LinearMap.zero_apply]
  nth_rw 1 [← one_smul (ZMod 2) (f.unop x)]
  nth_rw 2 [← one_smul (ZMod 2) (f.unop x)]
  rw [← add_smul, show (1 + 1 : ZMod 2) = 0 by decide +kernel, zero_smul]

private lemma neg_eq_self_op {M N : (ModuleCat.{0} (ZMod 2))ᵒᵖ} (f : M ⟶ N) :
    -f = f := by
  have h : f + f = 0 := by
    simpa [two_zsmul] using two_smul_eq_zero_op f
  exact eq_neg_of_add_eq_zero_left h |>.symm

private lemma neg_one_zsmul_eq_self_op {M N : (ModuleCat.{0} (ZMod 2))ᵒᵖ} (k : ℕ) (f : M ⟶ N) :
    ((-1 : ℤ) ^ k) • f = f := by
  rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
  · have he : (-1 : ℤ) ^ k = 1 := by
      rw [hr, ← two_mul, pow_mul]
      norm_num
    rw [he, one_zsmul]
  · have ho : (-1 : ℤ) ^ k = -1 := by
      rw [hr, pow_add, pow_mul]
      norm_num
    rw [ho, neg_one_zsmul]
    exact neg_eq_self_op f

private def cocycleVal {d : ℕ} (v : Fin (d + 1) → ZMod 2) : ZMod 2 :=
  ∏ i : Fin d, (v i.succ - v i.castSucc)

private lemma cocycleVal_eq_one_iff {d : ℕ} (v : Fin (d + 1) → ZMod 2) :
    cocycleVal v = 1 ↔ ∀ i : Fin d, v i.succ ≠ v i.castSucc := by
  simp only [cocycleVal]
  constructor
  · intro h i hi
    have hprod : ∏ j : Fin d, (v j.succ - v j.castSucc) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (sub_eq_zero.2 hi)
    rw [hprod] at h
    exact zero_ne_one h
  · intro h
    refine Finset.prod_eq_one fun i _ => ?_
    have hne : v i.succ - v i.castSucc ≠ 0 := sub_ne_zero.2 (h i)
    exact (show ∀ z : ZMod 2, z ≠ 0 → z = 1 by decide +kernel) _ hne

private def faceOmit {d : ℕ} (P_omit : Fin (d + 1) → ZMod 2) (j : Fin (d + 2)) : ZMod 2 :=
  if h0 : j = 0 then P_omit 0
  else if hl : j = Fin.last (d + 1) then P_omit (Fin.last d)
  else
    let hjvl : j.val < d + 1 := lt_of_le_of_ne (Nat.lt_succ_iff.1 j.isLt)
      (fun h => hl (Fin.ext h))
    P_omit ⟨j.val - 1, by omega⟩ + P_omit ⟨j.val, hjvl⟩

private lemma cocycleVal_sum_faces {d : ℕ} (w : Fin (d + 2) → ZMod 2) :
    ∑ j : Fin (d + 2), cocycleVal (fun i => w (j.succAbove i)) = 0 := by
  let x : Fin (d + 1) → ZMod 2 := fun i => w i.succ - w i.castSucc
  let P_omit : Fin (d + 1) → ZMod 2 := fun r => ∏ s : Fin d, x (r.succAbove s)
  have hface : ∀ j : Fin (d + 2),
      cocycleVal (fun i => w (j.succAbove i)) = faceOmit P_omit j := by
    intro j
    by_cases hj0 : j = 0
    · subst hj0
      simp only [faceOmit, dite_true, cocycleVal, P_omit, Fin.succAbove_zero, x]
      rfl
    · by_cases hjl : j = Fin.last (d + 1)
      · subst hjl
        simp only [faceOmit, dite_false, hj0, dite_true, cocycleVal, P_omit, Fin.succAbove_last, x]
        rfl
      · simp only [faceOmit, dif_neg hj0, dif_neg hjl]
        have hjv0 : 0 < j.val := Nat.pos_of_ne_zero (fun h => hj0 (Fin.ext h))
        have hjvl : j.val < d + 1 := lt_of_le_of_ne (Nat.lt_succ_iff.1 j.isLt)
          (fun h => hjl (Fin.ext h))
        let k : Fin d := ⟨j.val - 1, by omega⟩
        have hksucc : k.castSucc.succ = j := Fin.ext (by dsimp [k]; omega)
        have hlt_succ2 : ∀ a b : Fin (d + 2), a.val < b.val → a < b := fun _ _ h => h
        have hle_succ2 : ∀ a b : Fin (d + 2), a.val ≤ b.val → a ≤ b := fun _ _ h => h
        have hlt_succ1 : ∀ a b : Fin (d + 1), a.val < b.val → a < b := fun _ _ h => h
        have hle_succ1 : ∀ a b : Fin (d + 1), a.val ≤ b.val → a ≤ b := fun _ _ h => h
        have h1 : cocycleVal (fun i => w (j.succAbove i)) =
            (x k.castSucc + x k.succ) *
              ∏ i ∈ Finset.univ.erase k, x (if i < k then i.castSucc else i.succ) := by
          simp only [cocycleVal]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
          congr 1
          · have ha : j.succAbove k.castSucc = k.castSucc.castSucc := by
              rw [← hksucc]
              exact Fin.succAbove_of_castSucc_lt k.castSucc.succ k.castSucc
                (hlt_succ2 _ _ (by simp))
            have hb : j.succAbove k.succ = k.succ.succ := by
              rw [← hksucc]
              exact Fin.succAbove_of_le_castSucc k.castSucc.succ k.succ
                (hle_succ2 _ _ (by simp))
            rw [ha, hb]
            simp only [x, Fin.succ_castSucc]
            ring
          · refine Finset.prod_congr rfl fun i hi => ?_
            have hik : i ≠ k := Finset.ne_of_mem_erase hi
            rcases lt_or_gt_of_ne hik with hlt | hgt
            · have ha : j.succAbove i.castSucc = i.castSucc.castSucc := by
                rw [← hksucc]
                exact Fin.succAbove_of_castSucc_lt k.castSucc.succ i.castSucc
                  (hlt_succ2 _ _ (by change i.val < k.val + 1; omega))
              have hb : j.succAbove i.succ = i.succ.castSucc := by
                rw [← hksucc]
                exact Fin.succAbove_of_castSucc_lt k.castSucc.succ i.succ
                  (hlt_succ2 _ _ (by change i.val + 1 < k.val + 1; omega))
              rw [ha, hb, if_pos hlt]
              rfl
            · have ha : j.succAbove i.castSucc = i.castSucc.succ := by
                rw [← hksucc]
                exact Fin.succAbove_of_le_castSucc k.castSucc.succ i.castSucc
                  (hle_succ2 _ _ (by change k.val + 1 ≤ i.val; omega))
              have hb : j.succAbove i.succ = i.succ.succ := by
                rw [← hksucc]
                exact Fin.succAbove_of_le_castSucc k.castSucc.succ i.succ
                  (hle_succ2 _ _ (by change k.val + 1 ≤ i.val + 1; omega))
              rw [ha, hb, if_neg (not_lt.2 (le_of_lt hgt))]
              rfl
        have h2 : P_omit ⟨j.val - 1, by omega⟩ =
            x k.succ * ∏ i ∈ Finset.univ.erase k, x (if i < k then i.castSucc else i.succ) := by
          change P_omit k.castSucc = _
          simp only [P_omit]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
          rw [Fin.succAbove_castSucc_self]
          congr 1
        have h3 : P_omit ⟨j.val, hjvl⟩ =
            x k.castSucc * ∏ i ∈ Finset.univ.erase k, x (if i < k then i.castSucc else i.succ) := by
          have hkj : (⟨j.val, hjvl⟩ : Fin (d + 1)) = k.succ := Fin.ext (by dsimp [k]; omega)
          rw [hkj]
          simp only [P_omit]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
          congr 1
          · rw [Fin.succAbove_of_castSucc_lt k.succ k (hlt_succ1 _ _ (by simp))]
          · refine Finset.prod_congr rfl fun i hi => ?_
            have hik : i ≠ k := Finset.ne_of_mem_erase hi
            rcases lt_or_gt_of_ne hik with hlt | hgt
            · rw [Fin.succAbove_of_castSucc_lt k.succ i
                (hlt_succ1 _ _ (by change i.val < k.val + 1; omega)), if_pos hlt]
            · rw [Fin.succAbove_of_le_castSucc k.succ i
                (hle_succ1 _ _ (by change k.val + 1 ≤ i.val; omega)), if_neg (not_lt.2 (le_of_lt hgt))]
        rw [h1, h2, h3]
        ring
  simp_rw [hface]
  rw [Fin.sum_univ_succ]
  have hf0 : faceOmit P_omit 0 = P_omit 0 := by simp [faceOmit]
  rw [hf0, Fin.sum_univ_castSucc]
  have hflast : faceOmit P_omit (Fin.last d).succ = P_omit (Fin.last d) := by
    have h2 : (Fin.last d).succ = Fin.last (d + 1) := rfl
    simp [faceOmit, h2]
  rw [hflast]
  have hmid : ∑ k : Fin d, faceOmit P_omit k.castSucc.succ =
      ∑ k : Fin d, (P_omit k.castSucc + P_omit k.succ) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 : k.castSucc.succ ≠ 0 := Fin.succ_ne_zero _
    have h2 : k.castSucc.succ ≠ Fin.last (d + 1) := by
      intro h
      have := congrArg Fin.val h
      simp at this
      omega
    simp only [faceOmit, dif_neg h1, dif_neg h2]
    rfl
  rw [hmid, Finset.sum_add_distrib]
  have hsum1 := Fin.sum_univ_castSucc P_omit
  have hsum2 := Fin.sum_univ_succ P_omit
  have hadd : (∑ i : Fin (d + 1), P_omit i) + (∑ i : Fin (d + 1), P_omit i) = 0 := by
    have : ∀ a : ZMod 2, a + a = 0 := by decide +kernel
    exact this _
  conv_lhs at hadd => lhs; rw [hsum1]
  conv_lhs at hadd => rhs; rw [hsum2]
  calc P_omit 0 + ((∑ k : Fin d, P_omit k.castSucc + ∑ k : Fin d, P_omit k.succ) + P_omit (Fin.last d))
      = (∑ k : Fin d, P_omit k.castSucc + P_omit (Fin.last d)) + (P_omit 0 + ∑ k : Fin d, P_omit k.succ) := by ring
    _ = 0 := hadd

end CycleAndCocycle

theorem main_proof :
    OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H2_R2_H4_R1_H2_R1_H3_R1.H1 := by
  classical
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  dsimp only
  let F := ModuleCat.of (ZMod 2) (ZMod 2)
  let R : (ModuleCat.{0} (ZMod 2))ᵒᵖ := op F
  let H := fun d => (SSet.homologyFunctor R d).leftOp
  let X := TopCat.toSSet.obj (TopCat.of (ProjSpace (m + 2)))
  let f : X ⟶ barModel := classifyingMap (m + 2)
  change ∃ f' : X ⟶ barModel, (H (m + 2 - 1)).map f'.op ≠ 0
  refine ⟨f, ?_⟩
  rw [show m + 2 - 1 = m + 1 by omega]
  intro hzero
  have hmap0 : SSet.homologyMap f R (m + 1) = 0 := Quiver.Hom.unop_inj hzero
  let deltas : Finset (Fin (m + 2) → ZMod 2) :=
    Finset.univ.filter fun δ => δ 0 = 0
  let z : R ⟶ (X.chainComplex R).X (m + 1) :=
    ∑ δ ∈ deltas, X.ιChainComplex (crossSimplex δ)
  have hz : z ≫ (X.chainComplex R).d (m + 1) m = 0 := by
    simp only [z, Preadditive.sum_comp, SSet.ιChainComplex_d]
    have hneg : ∀ δ : Fin (m + 2) → ZMod 2,
        ∑ i : Fin (m + 2), (-1 : ℤ) ^ i.val • X.ιChainComplex (R := R) (X.δ i (crossSimplex δ)) =
        ∑ i : Fin (m + 2), X.ιChainComplex (R := R) (X.δ i (crossSimplex δ)) := by
      intro δ
      refine Finset.sum_congr rfl fun i _ => neg_one_zsmul_eq_self_op i.val _
    simp_rw [hneg]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    refine Finset.sum_involution (fun δ _ => flipSign k δ) ?_ ?_ ?_ ?_
    · intro δ _
      rw [crossSimplex_face_flipSign]
      have h2 := two_smul_eq_zero_op (X.ιChainComplex (R := R) (X.δ k (crossSimplex δ)))
      simpa [two_zsmul] using h2
    · intro δ _ _
      exact flipSign_ne k δ
    · intro δ hδ
      simp only [deltas, Finset.mem_filter, Finset.mem_univ, true_and] at hδ ⊢
      rw [flipSign_zero, hδ]
    · intro δ _
      exact flipSign_invol k δ
  let c : (barModel.chainComplex R).X (m + 1) ⟶ R :=
    Sigma.desc fun (v : barModel.obj (op ⦋m + 1⦌)) =>
      if cocycleVal v.val = 1 then 𝟙 R else 0
  have hc_eval : ∀ (v : barModel.obj (op ⦋m + 1⦌)),
      barModel.ιChainComplex v ≫ c = if cocycleVal v.val = 1 then 𝟙 R else 0 := by
    intro v
    exact Sigma.ι_desc (fun (v : barModel.obj (op ⦋m + 1⦌)) =>
      if cocycleVal v.val = 1 then 𝟙 R else 0) v
  have hc : (barModel.chainComplex R).d (m + 2) (m + 1) ≫ c = 0 := by
    apply barModel.chainComplex_hom_ext
    intro w
    rw [comp_zero, SSet.ιChainComplex_d_assoc, Preadditive.sum_comp]
    have hterm : ∀ j : Fin (m + 3),
        ((-1 : ℤ) ^ j.val • barModel.ιChainComplex (barModel.δ j w)) ≫ c =
          if cocycleVal (fun i => w.val (j.succAbove i)) = 1 then 𝟙 R else 0 := by
      intro j
      rw [Preadditive.zsmul_comp, neg_one_zsmul_eq_self_op, hc_eval]
      have hval : cocycleVal (barModel.δ j w).val =
          cocycleVal (fun i => w.val (j.succAbove i)) := by
        simp only [cocycleVal, barModel]
        refine Finset.prod_congr rfl fun i _ => ?_
        change (w.val (j.succAbove i.succ) - w.val (j.succAbove 0)) -
          (w.val (j.succAbove i.castSucc) - w.val (j.succAbove 0)) =
          w.val (j.succAbove i.succ) - w.val (j.succAbove i.castSucc)
        ring
      rw [hval]
    simp_rw [hterm]
    have hsum : ∀ (S : Finset (Fin (m + 3))) (g : Fin (m + 3) → ZMod 2),
        (∑ j ∈ S, if g j = 1 then 𝟙 R else (0 : R ⟶ R)) =
          if (∑ j ∈ S, g j) = 1 then 𝟙 R else 0 := by
      intro S g
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a s has ih =>
        rw [Finset.sum_insert has, Finset.sum_insert has, ih]
        rcases (show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide +kernel) (g a) with hga | hga <;>
        rcases (show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide +kernel) (∑ j ∈ s, g j) with hgs | hgs
        · simp [hga, hgs]
        · simp [hga, hgs]
        · simp [hga, hgs]
        · have h11 : (1 : ZMod 2) + 1 = 0 := by decide +kernel
          have h2 : 𝟙 R + 𝟙 R = (0 : R ⟶ R) := by
            simpa [two_zsmul] using two_smul_eq_zero_op (𝟙 R)
          simp [hga, hgs, h11, h2]
    rw [hsum, cocycleVal_sum_faces]
    simp
  have hnext : (ComplexShape.down ℕ).next (m + 1) = m := by simp
  have hprev : (ComplexShape.down ℕ).prev (m + 1) = m + 2 := by simp
  let z_cyc := (X.chainComplex R).liftCycles z m hnext hz
  let c_opcyc := (barModel.chainComplex R).descOpcycles c (m + 2) hprev hc
  have hcomp_zero : z ≫ (SSet.chainComplexMap f R).f (m + 1) ≫ c = 0 := by
    have h1 : z = z_cyc ≫ (X.chainComplex R).iCycles (m + 1) :=
      ((X.chainComplex R).liftCycles_i z m hnext hz).symm
    have h2 : c = (barModel.chainComplex R).pOpcycles (m + 1) ≫ c_opcyc :=
      ((barModel.chainComplex R).p_descOpcycles c (m + 2) hprev hc).symm
    have h3 : (X.chainComplex R).iCycles (m + 1) ≫
        (SSet.chainComplexMap f R).f (m + 1) ≫
        (barModel.chainComplex R).pOpcycles (m + 1) =
        (X.chainComplex R).homologyπ (m + 1) ≫
        SSet.homologyMap f R (m + 1) ≫
        (barModel.chainComplex R).homologyι (m + 1) := by
      exact (ShortComplex.π_homologyMap_ι
        ((HomologicalComplex.shortComplexFunctor ((ModuleCat.{0} (ZMod 2))ᵒᵖ) _ (m + 1)).map
          (SSet.chainComplexMap f R))).symm
    calc z ≫ (SSet.chainComplexMap f R).f (m + 1) ≫ c
        = z_cyc ≫ ((X.chainComplex R).iCycles (m + 1) ≫
            (SSet.chainComplexMap f R).f (m + 1) ≫
            (barModel.chainComplex R).pOpcycles (m + 1)) ≫ c_opcyc := by
          rw [h1, h2]
          simp only [Category.assoc]
      _ = z_cyc ≫ ((X.chainComplex R).homologyπ (m + 1) ≫
            SSet.homologyMap f R (m + 1) ≫
            (barModel.chainComplex R).homologyι (m + 1)) ≫ c_opcyc := by rw [h3]
      _ = 0 := by rw [hmap0]; simp
  let δ₀ : Fin (m + 2) → ZMod 2 := fun i => (i.val : ZMod 2)
  have hδ₀_mem : δ₀ ∈ deltas := by
    simp [deltas, δ₀]
  have hf_cross : ∀ δ ∈ deltas,
      (f.app (op ⦋m + 1⦌) (crossSimplex δ)).val = δ := by
    intro δ hδ
    have hδ0 : δ 0 = 0 := (Finset.mem_filter.1 hδ).2
    let g := TopCat.toSSetObjEquiv (TopCat.of (ProjSpace (m + 2))) (op ⦋m + 1⦌) (crossSimplex δ)
    have hL : Quot.mk _ ∘ crossSimplexLift δ = g := by
      funext t
      dsimp only [g, crossSimplex]
      rw [Equiv.apply_symm_apply]
      rfl
    funext i
    have hind := lift_sign_indep g (crossSimplexLift δ) hL i
    have hval : ∀ j : Fin (m + 2),
        signAt (crossSimplexLift δ (stdSimplex.vertex j))
          (canonicalSec (m + 2) (g (stdSimplex.vertex j))) = δ j := by
      intro j
      have hgj : g (stdSimplex.vertex j) =
          Quot.mk _ ⟨Pi.single j (1 : ℝ), dotProduct_single_one_self j⟩ := by
        dsimp only [g, crossSimplex]
        rw [Equiv.apply_symm_apply]
        change (Quot.mk _ (crossSimplexLift δ (stdSimplex.vertex j)) : ProjSpace (m + 2)) = _
        apply quot_mk_eq_iff.2
        rw [crossSimplexLift_vertex]
        by_cases h : δ j = 0
        · left; simp [h]
        · right; simp [h]
      rw [hgj, canonicalSec_basis]
      by_cases h : δ j = 0
      · have heq : crossSimplexLift δ (stdSimplex.vertex j) =
            ⟨Pi.single j (1 : ℝ), dotProduct_single_one_self j⟩ := by
          ext k
          rw [crossSimplexLift_vertex]
          simp [h]
        rw [heq, signAt_self, h]
      · have hne : crossSimplexLift δ (stdSimplex.vertex j) ≠
            ⟨Pi.single j (1 : ℝ), dotProduct_single_one_self j⟩ := by
          intro heq
          have hv := congrArg Subtype.val heq
          rw [crossSimplexLift_vertex, if_neg h] at hv
          have hvj := congrFun hv j
          simp at hvj
          linarith
        have hj1 : δ j = 1 := (show ∀ z : ZMod 2, z ≠ 0 → z = 1 by decide +kernel) _ h
        simp [signAt, hne, hj1]
    have hf_eq : (f.app (op ⦋m + 1⦌) (crossSimplex δ)).val i =
        signAt (liftSimplex g (stdSimplex.vertex i))
          (canonicalSec (m + 2) (g (stdSimplex.vertex i))) := rfl
    rw [hf_eq, ← hind, hval i, hval 0, hδ0, sub_zero]
  have heval_one : z ≫ (SSet.chainComplexMap f R).f (m + 1) ≫ c = 𝟙 R := by
    simp only [z, Preadditive.sum_comp, SSet.ι_chainComplexMap_f_assoc]
    have hterm : ∀ δ ∈ deltas,
        barModel.ιChainComplex (f.app (op ⦋m + 1⦌) (crossSimplex δ)) ≫ c =
          if δ = δ₀ then 𝟙 R else 0 := by
      intro δ hδ
      rw [hc_eval, hf_cross δ hδ]
      by_cases h : δ = δ₀
      · subst h
        have hc1 : cocycleVal δ₀ = 1 := by
          rw [cocycleVal_eq_one_iff]
          intro i
          simp only [δ₀, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
          intro heq
          have h10 : (1 : ZMod 2) = 0 := add_left_cancel (a := (i.val : ZMod 2)) (by
            simp at heq)
          exact one_ne_zero h10
        rw [if_pos hc1, if_pos rfl]
      · have hc0 : cocycleVal δ ≠ 1 := by
          intro hc1
          rw [cocycleVal_eq_one_iff] at hc1
          apply h
          funext i
          induction i using Fin.induction with
          | zero =>
            have h0 := (Finset.mem_filter.1 hδ).2
            simpa [δ₀] using h0
          | succ j ih =>
            have hsub : ∀ a b : ZMod 2, a ≠ b → a = b + 1 := by decide +kernel
            have hval : δ j.succ = δ j.castSucc + 1 := hsub _ _ (hc1 j)
            rw [hval, ih]
            simp [δ₀, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
        rw [if_neg hc0, if_neg h]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', if_pos hδ₀_mem]
  rw [heval_one] at hcomp_zero
  have hid : (𝟙 R : R ⟶ R).unop 1 = 1 := rfl
  have hz1 : (0 : R ⟶ R).unop 1 = 0 := rfl
  rw [hcomp_zero] at hid
  rw [hid] at hz1
  exact one_ne_zero hz1

end

end OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H2_R2_H4_R1_H2_R1_H3_R1_H1

theorem OMA.solution : OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H2_R2_H4_R1_H2_R1_H3_R1.H1 :=
  OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H2_R2_H4_R1_H2_R1_H3_R1_H1.main_proof
