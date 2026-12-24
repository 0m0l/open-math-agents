import OMAStatements.S_mo_263304
import Mathlib

open OMA.S_mo_263304

namespace OMA.P_mo_263304
open OMA.S_mo_263304

theorem hom_one {G H : FinGrp} (f : GrpHom G H) : f.toFun G.one = H.one := by
  have h := f.map_mul G.one G.one
  rw [G.one_mul] at h
  have h2 := congrArg (H.mul (H.inv (f.toFun G.one))) h
  rw [← H.mul_assoc, H.inv_mul, H.one_mul] at h2
  exact h2.symm

def hcomp {A B C : FinGrp} (g : GrpHom B C) (f : GrpHom A B) : GrpHom A C :=
  ⟨fun x => g.toFun (f.toFun x), fun a b => by
    show g.toFun (f.toFun (A.mul a b)) = C.mul (g.toFun (f.toFun a)) (g.toFun (f.toFun b))
    rw [f.map_mul, g.map_mul]⟩

@[simp] theorem hcomp_apply {A B C : FinGrp} (g : GrpHom B C) (f : GrpHom A B) (x : Fin A.order) :
    (hcomp g f).toFun x = g.toFun (f.toFun x) := rfl

def hid (A : FinGrp) : GrpHom A A := ⟨fun x => x, fun _ _ => rfl⟩

def isoRefl (A : FinGrp) : GrpIso A A := ⟨hid A, hid A, fun _ => rfl, fun _ => rfl⟩

def Car (G : FinGrp) : Type := Fin G.order

instance carGroup (G : FinGrp) : Group (Car G) where
  mul := G.mul
  mul_assoc := G.mul_assoc
  one := G.one
  one_mul := G.one_mul
  mul_one := G.mul_one
  inv := G.inv
  inv_mul_cancel := G.inv_mul

instance carFintype (G : FinGrp) : Fintype (Car G) := inferInstanceAs (Fintype (Fin G.order))

def toCar {G H : FinGrp} (f : GrpHom G H) : Car G →* Car H where
  toFun := f.toFun
  map_one' := hom_one f
  map_mul' := f.map_mul

noncomputable def ofGroup (α : Type) [Group α] [Finite α] : FinGrp where
  order := Nat.card α
  order_pos := Nat.card_pos
  one := Finite.equivFin α 1
  mul a b := Finite.equivFin α ((Finite.equivFin α).symm a * (Finite.equivFin α).symm b)
  inv a := Finite.equivFin α ((Finite.equivFin α).symm a)⁻¹
  mul_assoc a b c := by simp only [Equiv.symm_apply_apply, mul_assoc]
  one_mul a := by simp only [Equiv.symm_apply_apply, one_mul, Equiv.apply_symm_apply]
  mul_one a := by simp only [Equiv.symm_apply_apply, mul_one, Equiv.apply_symm_apply]
  inv_mul a := by simp only [Equiv.symm_apply_apply, inv_mul_cancel]
  mul_inv a := by simp only [Equiv.symm_apply_apply, mul_inv_cancel]

noncomputable def homFrom {α : Type} [Group α] [Finite α] {H : FinGrp} (φ : α →* Car H) :
    GrpHom (ofGroup α) H where
  toFun x := φ ((Finite.equivFin α).symm x)
  map_mul a b := by
    show φ ((Finite.equivFin α).symm (Finite.equivFin α ((Finite.equivFin α).symm a *
      (Finite.equivFin α).symm b))) = H.mul _ _
    rw [Equiv.symm_apply_apply]
    exact φ.map_mul _ _

noncomputable def homTo {α : Type} [Group α] [Finite α] {G : FinGrp} (ψ : Car G →* α) :
    GrpHom G (ofGroup α) where
  toFun g := Finite.equivFin α (ψ g)
  map_mul a b := by
    show Finite.equivFin α (ψ (G.mul a b)) = Finite.equivFin α ((Finite.equivFin α).symm
      (Finite.equivFin α (ψ a)) * (Finite.equivFin α).symm (Finite.equivFin α (ψ b)))
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact congrArg _ (ψ.map_mul a b)

theorem exists_sub (G : FinGrp) (K : Subgroup (Car G)) :
    ∃ (M : FinGrp) (j : GrpHom M G), (∀ x y, j.toFun x = j.toFun y → x = y) ∧
      ∀ g : Car G, (∃ m, j.toFun m = g) ↔ g ∈ K := by
  refine ⟨ofGroup K, homFrom K.subtype, fun x y h => (Finite.equivFin K).symm.injective
    (Subtype.ext h), fun g => ⟨fun ⟨m, hm⟩ => ?_, fun hg => ⟨Finite.equivFin K ⟨g, hg⟩, ?_⟩⟩⟩
  · rw [← hm]; exact ((Finite.equivFin K).symm m).2
  · exact congrArg Subtype.val ((Finite.equivFin K).symm_apply_apply ⟨g, hg⟩)

theorem exists_ses_quot (G : FinGrp) (H : Subgroup (Car G)) [H.Normal] :
    ∃ (N Q : FinGrp) (s : ShortExactSeq N G Q), ∀ g : Car G, (∃ n, s.i.toFun n = g) ↔ g ∈ H := by
  obtain ⟨M, j, hj, hjr⟩ := exists_sub G H
  refine ⟨M, ofGroup (Car G ⧸ H), ⟨j, homTo (QuotientGroup.mk' H), hj, ?_, ?_⟩, hjr⟩
  · intro q
    obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective H ((Finite.equivFin _).symm q)
    exact ⟨g, by
      show Finite.equivFin _ (QuotientGroup.mk' H g) = q
      rw [hg]; exact (Finite.equivFin _).apply_symm_apply q⟩
  · intro g
    show Finite.equivFin _ (QuotientGroup.mk' H g) = Finite.equivFin _ 1 ↔ _
    exact (Finite.equivFin _).apply_eq_iff_eq.trans
      ((QuotientGroup.eq_one_iff (N := H) g).trans (hjr g).symm)

theorem exists_lift {M N G : FinGrp} (i : GrpHom N G) (hi : ∀ x y, i.toFun x = i.toFun y → x = y)
    (u : GrpHom M G) (hu : ∀ m, ∃ n, i.toFun n = u.toFun m) :
    ∃ l : GrpHom M N, ∀ m, i.toFun (l.toFun m) = u.toFun m :=
  ⟨⟨fun m => Classical.choose (hu m), fun a b => hi _ _ (by
    show i.toFun (Classical.choose (hu (M.mul a b))) =
      i.toFun (N.mul (Classical.choose (hu a)) (Classical.choose (hu b)))
    rw [i.map_mul, Classical.choose_spec (hu (M.mul a b)), Classical.choose_spec (hu a),
      Classical.choose_spec (hu b), u.map_mul])⟩, fun m => Classical.choose_spec (hu m)⟩

theorem exists_desc {G Q X : FinGrp} (p : GrpHom G Q) (hp : ∀ q, ∃ g, p.toFun g = q)
    (u : GrpHom G X) (hu : ∀ a b, p.toFun a = p.toFun b → u.toFun a = u.toFun b) :
    ∃ f : GrpHom Q X, ∀ g, f.toFun (p.toFun g) = u.toFun g :=
  ⟨⟨fun q => u.toFun (Classical.choose (hp q)), fun a b => by
    show u.toFun (Classical.choose (hp (Q.mul a b))) =
      X.mul (u.toFun (Classical.choose (hp a))) (u.toFun (Classical.choose (hp b)))
    rw [← u.map_mul]
    apply hu
    rw [p.map_mul, Classical.choose_spec (hp (Q.mul a b)), Classical.choose_spec (hp a),
      Classical.choose_spec (hp b)]⟩,
   fun g => hu _ _ (Classical.choose_spec (hp _))⟩

theorem iso_of_bij {A B : FinGrp} (f : GrpHom A B) (hi : ∀ x y, f.toFun x = f.toFun y → x = y)
    (hs : ∀ y, ∃ x, f.toFun x = y) : Nonempty (GrpIso A B) := by
  obtain ⟨g, hg⟩ := exists_lift f hi (hid B) (fun y => hs y)
  exact ⟨⟨f, g, fun x => hi _ _ (hg _), hg⟩⟩

theorem order_eq_of_iso {A B : FinGrp} (e : GrpIso A B) : A.order = B.order := by
  have := Fintype.card_congr
    (⟨e.toHom.toFun, e.invHom.toFun, e.left_inv, e.right_inv⟩ : Fin A.order ≃ Fin B.order)
  simpa using this

theorem transport {N G : FinGrp} (e : GrpIso N G) (s : CompSeries N) :
    ∃ s' : CompSeries G, s'.factors = s.factors := by
  cases s with
  | trivial h => exact ⟨.trivial ((order_eq_of_iso e).symm.trans h), rfl⟩
  | step ses hQ rest =>
    refine ⟨.step ⟨hcomp e.toHom ses.i, hcomp ses.p e.invHom, ?_, ?_, ?_⟩ hQ rest, ?_⟩
    · intro x y h
      apply ses.i_inj
      have := congrArg e.invHom.toFun h
      simpa [hcomp_apply, e.left_inv] using this
    · intro q
      obtain ⟨g, hg⟩ := ses.p_surj q
      exact ⟨e.toHom.toFun g, by simp [hcomp_apply, e.left_inv, hg]⟩
    · intro g
      simp only [hcomp_apply]
      rw [ses.exact]
      constructor
      · rintro ⟨n, hn⟩; exact ⟨n, by rw [hn, e.right_inv]⟩
      · rintro ⟨n, hn⟩; exact ⟨n, by rw [← hn, e.left_inv]⟩
    · rfl

theorem mem_rng {N G : FinGrp} (i : GrpHom N G) (g : Car G) :
    g ∈ (toCar i).range ↔ ∃ n, i.toFun n = g := MonoidHom.mem_range

theorem extend {Q : FinGrp} (sQ : CompSeries Q) : ∀ {N G : FinGrp} (ses : ShortExactSeq N G Q)
    (sN : CompSeries N), ∃ s : CompSeries G, s.factors = sQ.factors ++ sN.factors := by
  induction sQ with
  | trivial h =>
    intro N G ses sN
    have hs : ∀ g, ∃ n, ses.i.toFun n = g := fun g => (ses.exact g).1 (by
      apply Fin.ext
      have := (ses.p.toFun g).isLt; have := Q.one.isLt; omega)
    obtain ⟨e⟩ := iso_of_bij ses.i ses.i_inj hs
    obtain ⟨s, hs'⟩ := transport e sN
    exact ⟨s, hs'⟩
  | @step N' Q S ses' hS rest ih =>
    intro N G ses sN
    obtain ⟨G', j, hj, hjr⟩ := exists_sub G ((toCar ses'.i).range.comap (toCar ses.p))
    have hK : ∀ g, (∃ x, j.toFun x = g) ↔ ∃ n', ses'.i.toFun n' = ses.p.toFun g := fun g => by
      exact (hjr g).trans Iff.rfl
    have s1 : ShortExactSeq G' G S := by
      refine ⟨j, hcomp ses'.p ses.p, hj, ?_, ?_⟩
      · intro s
        obtain ⟨q, hq⟩ := ses'.p_surj s
        obtain ⟨g, hg⟩ := ses.p_surj q
        exact ⟨g, by rw [hcomp_apply, hg, hq]⟩
      · intro g
        rw [hcomp_apply, ses'.exact, hK]
    obtain ⟨li, hli⟩ : ∃ li : GrpHom N G', ∀ n, j.toFun (li.toFun n) = ses.i.toFun n :=
      exists_lift j hj ses.i (fun n => (hK _).2 ⟨N'.one, by
        rw [hom_one, (ses.exact _).2 ⟨n, rfl⟩]⟩)
    obtain ⟨lp, hlp⟩ : ∃ lp : GrpHom G' N', ∀ x,
        ses'.i.toFun (lp.toFun x) = ses.p.toFun (j.toFun x) :=
      exists_lift ses'.i ses'.i_inj (hcomp ses.p j) (fun x => (hK _).1 ⟨x, rfl⟩)
    have s2 : ShortExactSeq N G' N' := by
      refine ⟨li, lp, ?_, ?_, ?_⟩
      · intro x y h
        have := congrArg j.toFun h
        rw [hli, hli] at this
        exact ses.i_inj _ _ this
      · intro n'
        obtain ⟨g, hg⟩ := ses.p_surj (ses'.i.toFun n')
        obtain ⟨x, hx⟩ := (hK g).2 ⟨n', hg.symm⟩
        exact ⟨x, ses'.i_inj _ _ (by rw [hlp, hx, hg])⟩
      · intro x
        constructor
        · intro h
          have h2 : ses.p.toFun (j.toFun x) = Q.one := by rw [← hlp, h, hom_one]
          obtain ⟨n, hn⟩ := (ses.exact _).1 h2
          exact ⟨n, hj _ _ (by rw [hli, hn])⟩
        · rintro ⟨n, rfl⟩
          apply ses'.i_inj
          rw [hlp, hli, (ses.exact _).2 ⟨n, rfl⟩, hom_one]
    obtain ⟨s', hs'⟩ := ih s2 sN
    exact ⟨.step s1 hS s', by simp only [CompSeries.factors, hs', List.cons_append]⟩

def ofNS {G : FinGrp} (T : NormalSubgroup G) : Subgroup (Car G) where
  carrier := {x | T.mem x = true}
  mul_mem' := fun ha hb => T.mem_mul _ _ ha hb
  one_mem' := T.mem_one
  inv_mem' := fun ha => T.mem_inv _ ha

theorem ofNS_normal {G : FinGrp} (T : NormalSubgroup G) : (ofNS T).Normal :=
  ⟨fun n hn g => T.mem_conj g n hn⟩

theorem simple_dich {Q : FinGrp} (hQ : IsSimple Q) (T : Subgroup (Car Q)) (hT : T.Normal) :
    (∀ x ∈ T, x = (1 : Car Q)) ∨ (∀ x, x ∈ T) := by
  classical
  let U : NormalSubgroup Q :=
    { mem := fun x => decide (x ∈ T)
      mem_one := decide_eq_true T.one_mem
      mem_mul := fun a b ha hb => decide_eq_true (T.mul_mem (of_decide_eq_true ha)
        (of_decide_eq_true hb))
      mem_inv := fun a ha => decide_eq_true (T.inv_mem (of_decide_eq_true ha))
      mem_conj := fun g a ha => decide_eq_true (hT.conj_mem a (of_decide_eq_true ha) g) }
  rcases hQ.2 U with h | h
  · left; intro x hx; exact h x (decide_eq_true hx)
  · right; intro x; exact of_decide_eq_true (h x)

def sesSelf (G : FinGrp) : ShortExactSeq (cyclicGrp 1 (by decide)) G G where
  i := trivInc G
  p := hid G
  i_inj x y _ := Fin.ext (by
    have hx := x.isLt; have hy := y.isLt
    change x.val < 1 at hx; change y.val < 1 at hy; omega)
  p_surj q := ⟨q, rfl⟩
  exact g := ⟨fun h => ⟨(cyclicGrp 1 (by decide)).one, h.symm⟩, fun ⟨_, h⟩ => h.symm⟩

theorem not_all_one {Q : FinGrp} (hQ : 1 < Q.order) : ∃ q : Fin Q.order, q ≠ Q.one := by
  by_contra h
  push Not at h
  have h0 := h ⟨0, Q.order_pos⟩
  have h1 := h ⟨1, hQ⟩
  rw [← h1] at h0
  exact absurd (Fin.mk.inj h0) (by decide)

theorem order_lt {N G Q : FinGrp} (s : ShortExactSeq N G Q) (hQ : 1 < Q.order) :
    N.order < G.order := by
  have hns : ¬ Function.Surjective s.i.toFun := by
    intro hsur
    obtain ⟨q, hq⟩ := not_all_one hQ
    obtain ⟨g, rfl⟩ := s.p_surj q
    exact hq ((s.exact g).2 (hsur g))
  simpa using Fintype.card_lt_of_injective_not_surjective s.i.toFun s.i_inj hns

theorem exists_series_aux : ∀ n (G : FinGrp), G.order = n → Nonempty (CompSeries G) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G hG
  by_cases h1 : G.order = 1
  · exact ⟨.trivial h1⟩
  by_cases hs : IsSimple G
  · exact ⟨.step (sesSelf G) hs (.trivial rfl)⟩
  have hgt : 1 < G.order := by have := G.order_pos; omega
  have hT : ∃ T : NormalSubgroup G,
      ¬ ((∀ x, T.mem x = true → x = G.one) ∨ (∀ x, T.mem x = true)) := by
    by_contra hc
    exact hs ⟨hgt, fun T => by_contra (fun h => hc ⟨T, h⟩)⟩
  obtain ⟨T, hT⟩ := hT
  rw [not_or] at hT
  obtain ⟨hT1, hT2⟩ := hT
  have hTn := ofNS_normal T
  obtain ⟨N, Q, s, hsr⟩ := exists_ses_quot G (ofNS T)
  have hN : N.order < G.order := by
    have hns : ¬ Function.Surjective s.i.toFun := fun hsur => hT2 (fun x => (hsr x).1 (hsur x))
    simpa using Fintype.card_lt_of_injective_not_surjective s.i.toFun s.i_inj hns
  have hQ : Q.order < G.order := by
    have hni : ¬ Function.Injective s.p.toFun := by
      intro hinj
      apply hT1
      intro x hx
      apply hinj
      rw [hom_one]
      exact (s.exact x).2 ((hsr x).2 hx)
    simpa using Fintype.card_lt_of_surjective_not_injective s.p.toFun s.p_surj hni
  obtain ⟨sN⟩ := ih _ (by omega) N rfl
  obtain ⟨sQ⟩ := ih _ (by omega) Q rfl
  obtain ⟨sG, _⟩ := extend sQ s sN
  exact ⟨sG⟩

theorem exists_series (G : FinGrp) : Nonempty (CompSeries G) := exists_series_aux _ G rfl

theorem ker_iff {N G Q : FinGrp} (ses : ShortExactSeq N G Q) (g : Car G) :
    toCar ses.p g = 1 ↔ g ∈ (toCar ses.i).range := by
  rw [mem_rng]; exact ses.exact g

theorem fiber {N G Q N' Q' : FinGrp} (s : ShortExactSeq N G Q) (s' : ShortExactSeq N' G Q')
    (hle : (toCar s.i).range ≤ (toCar s'.i).range) (a b : Car G)
    (h : s.p.toFun a = s.p.toFun b) : s'.p.toFun a = s'.p.toFun b := by
  have h' : toCar s.p a = toCar s.p b := h
  have h1 : toCar s.p (a⁻¹ * b) = 1 := by rw [map_mul, map_inv, h', inv_mul_cancel]
  have h2 := (ker_iff s' _).2 (hle ((ker_iff s _).1 h1))
  rw [map_mul, map_inv, inv_mul_eq_one] at h2
  exact h2

theorem dich {N1 N2 G Q1 Q2 : FinGrp} (s1 : ShortExactSeq N1 G Q1) (s2 : ShortExactSeq N2 G Q2)
    (h1 : IsSimple Q1) : (toCar s2.i).range ≤ (toCar s1.i).range ∨
      ∀ g : Car G, ∃ l ∈ (toCar s2.i).range, toCar s1.p l = toCar s1.p g := by
  have e2 : (toCar s2.p).ker = (toCar s2.i).range :=
    Subgroup.ext fun g => by rw [MonoidHom.mem_ker]; exact ker_iff s2 g
  have hn : ((toCar s2.i).range.map (toCar s1.p)).Normal := by
    rw [← e2]; exact (MonoidHom.normal_ker _).map _ (fun q => s1.p_surj q)
  rcases simple_dich h1 _ hn with h | h
  · left; intro k hk; rw [← ker_iff]; exact h _ (Subgroup.mem_map.2 ⟨k, hk, rfl⟩)
  · right; intro g; obtain ⟨l, hl, e⟩ := Subgroup.mem_map.1 (h (toCar s1.p g)); exact ⟨l, hl, e⟩

theorem surj_of_ne {N1 N2 G Q1 Q2 : FinGrp} (s1 : ShortExactSeq N1 G Q1)
    (s2 : ShortExactSeq N2 G Q2) (h1 : IsSimple Q1) (h2 : IsSimple Q2)
    (hK : (toCar s1.i).range ≠ (toCar s2.i).range) :
    ∀ g : Car G, ∃ l ∈ (toCar s2.i).range, toCar s1.p l = toCar s1.p g := by
  rcases dich s1 s2 h1 with h | h
  · exfalso
    rcases dich s2 s1 h2 with h' | h'
    · exact hK (le_antisymm h' h)
    · obtain ⟨q, hq⟩ := not_all_one h1.1
      obtain ⟨g, rfl⟩ : ∃ g : Car G, s1.p.toFun g = q := s1.p_surj q
      apply hq
      obtain ⟨k, hk, e⟩ := h' g
      have hk2 : k⁻¹ * g ∈ (toCar s2.i).range :=
        (ker_iff s2 _).1 (by rw [map_mul, map_inv, e, inv_mul_cancel])
      have hg : g ∈ (toCar s1.i).range := by
        have := (toCar s1.i).range.mul_mem hk (h hk2)
        rwa [mul_inv_cancel_left] at this
      exact (ker_iff s1 g).2 hg
  · exact h

theorem ses_inter {N1 N2 G Q1 Q2 M : FinGrp} (s1 : ShortExactSeq N1 G Q1)
    (s2 : ShortExactSeq N2 G Q2) (j : GrpHom M G) (hj : ∀ x y, j.toFun x = j.toFun y → x = y)
    (hjr : ∀ g, (∃ m, j.toFun m = g) ↔ g ∈ (toCar s1.i).range ∧ g ∈ (toCar s2.i).range)
    (hs : ∀ g : Car G, ∃ l ∈ (toCar s1.i).range, toCar s2.p l = toCar s2.p g) :
    Nonempty (ShortExactSeq M N1 Q2) := by
  obtain ⟨li, hli⟩ : ∃ li : GrpHom M N1, ∀ m, s1.i.toFun (li.toFun m) = j.toFun m :=
    exists_lift s1.i s1.i_inj j (fun m => (mem_rng s1.i _).1 ((hjr _).1 ⟨m, rfl⟩).1)
  refine ⟨⟨li, hcomp s2.p s1.i, ?_, ?_, ?_⟩⟩
  · intro x y h; apply hj; rw [← hli, ← hli, h]
  · intro q
    obtain ⟨g, rfl⟩ : ∃ g : Car G, s2.p.toFun g = q := s2.p_surj q
    obtain ⟨l, hl, e⟩ := hs g
    obtain ⟨n, rfl⟩ := (mem_rng s1.i l).1 hl
    exact ⟨n, e⟩
  · intro n
    rw [hcomp_apply]
    constructor
    · intro h
      have h2 : s1.i.toFun n ∈ (toCar s2.i).range := (ker_iff s2 _).1 h
      obtain ⟨m, hm⟩ := (hjr _).2 ⟨(mem_rng s1.i _).2 ⟨n, rfl⟩, h2⟩
      exact ⟨m, s1.i_inj _ _ (by rw [hli, hm])⟩
    · rintro ⟨m, rfl⟩
      rw [hli]
      exact (ker_iff s2 _).2 ((hjr _).1 ⟨m, rfl⟩).2

theorem jh_aux : ∀ n (G : FinGrp), G.order = n →
    ∀ s1 s2 : CompSeries G, IsoPerm s1.factors s2.factors := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G hG s1 s2
  cases s1 with
  | trivial h1 =>
    cases s2 with
    | trivial h2 => exact IsoPerm.nil
    | @step N _ Q ses hQ rest =>
      have := order_lt ses hQ.1; have := N.order_pos; omega
  | @step N1 _ Q1 ses1 hQ1 rest1 =>
    cases s2 with
    | trivial h2 =>
      have := order_lt ses1 hQ1.1; have := N1.order_pos; omega
    | @step N2 _ Q2 ses2 hQ2 rest2 =>
      have hN1 := order_lt ses1 hQ1.1
      have hN2 := order_lt ses2 hQ2.1
      show IsoPerm (⟨Q1, hQ1⟩ :: rest1.factors) (⟨Q2, hQ2⟩ :: rest2.factors)
      by_cases hK : (toCar ses1.i).range = (toCar ses2.i).range
      · obtain ⟨l, hl⟩ := exists_lift ses2.i ses2.i_inj ses1.i (fun m => (mem_rng ses2.i _).1
          (by rw [← hK]; exact (mem_rng ses1.i _).2 ⟨m, rfl⟩))
        have e1 : Nonempty (GrpIso N1 N2) := iso_of_bij l
          (fun x y h => ses1.i_inj _ _ (by rw [← hl, ← hl, h]))
          (fun y => by
            obtain ⟨m, hm⟩ := (mem_rng ses1.i _).1
              (by rw [hK]; exact (mem_rng ses2.i _).2 ⟨y, rfl⟩)
            exact ⟨m, ses2.i_inj _ _ (by rw [hl, hm])⟩)
        obtain ⟨f, hf⟩ := exists_desc ses1.p ses1.p_surj ses2.p
          (fun a b h => fiber ses1 ses2 hK.le a b h)
        have e2 : Nonempty (GrpIso Q1 Q2) := iso_of_bij f
          (fun x y h => by
            obtain ⟨a, rfl⟩ := ses1.p_surj x
            obtain ⟨b, rfl⟩ := ses1.p_surj y
            rw [hf, hf] at h
            exact fiber ses2 ses1 hK.ge a b h)
          (fun y => by
            obtain ⟨g, rfl⟩ := ses2.p_surj y
            exact ⟨ses1.p.toFun g, hf g⟩)
        obtain ⟨e1⟩ := e1
        obtain ⟨r1', hr1'⟩ := transport e1 rest1
        have := ih N2.order (by omega) N2 rfl r1' rest2
        rw [hr1'] at this
        exact IsoPerm.cons e2 this
      · have hs1 := surj_of_ne ses1 ses2 hQ1 hQ2 hK
        have hs2 := surj_of_ne ses2 ses1 hQ2 hQ1 (Ne.symm hK)
        obtain ⟨M, j, hj, hjr⟩ := exists_sub G ((toCar ses1.i).range ⊓ (toCar ses2.i).range)
        obtain ⟨sA⟩ := ses_inter ses1 ses2 j hj (fun (g : Car G) => (hjr g).trans Subgroup.mem_inf) hs2
        obtain ⟨sB⟩ := ses_inter ses2 ses1 j hj
          (fun (g : Car G) => (hjr g).trans (Subgroup.mem_inf.trans And.comm)) hs1
        obtain ⟨t⟩ := exists_series M
        have hA := ih N1.order (by omega) N1 rfl rest1 (.step sA hQ2 t)
        have hB := ih N2.order (by omega) N2 rfl (.step sB hQ1 t) rest2
        simp only [CompSeries.factors] at hA hB
        exact IsoPerm.trans (IsoPerm.cons ⟨isoRefl Q1⟩ hA)
          (IsoPerm.trans (IsoPerm.swap _ _ _) (IsoPerm.cons ⟨isoRefl Q2⟩ hB))

theorem jh (G : FinGrp) (s1 s2 : CompSeries G) : IsoPerm s1.factors s2.factors :=
  jh_aux _ G rfl s1 s2

end OMA.P_mo_263304

namespace OMA.P_mo_263304
open OMA.S_mo_263304

def fNeg (x : FreeSimpleK0) : FreeSimpleK0 :=
  Quot.lift (fun x' => Quot.mk FreeSimpleRel (.neg x')) (fun _ _ h => Quot.sound (.congr_neg h)) x

theorem fadd_mk (x y : ZExpr SimpleFinGrp) :
    freeSimpleAdd (Quot.mk _ x) (Quot.mk _ y) = Quot.mk _ (.add x y) := rfl

theorem fneg_mk (x : ZExpr SimpleFinGrp) : fNeg (Quot.mk _ x) = Quot.mk _ (.neg x) := rfl

theorem kadd_mk (x y : ZExpr FinGrp) : k0Add (Quot.mk _ x) (Quot.mk _ y) = Quot.mk _ (.add x y) :=
  rfl

theorem kneg_mk (x : ZExpr FinGrp) : k0Neg (Quot.mk _ x) = Quot.mk _ (.neg x) := rfl

def sumE : List SimpleFinGrp → ZExpr SimpleFinGrp
  | [] => .zero
  | a :: l => .add (.of a) (sumE l)

theorem isoPerm_sum {l1 l2 : List SimpleFinGrp} (h : IsoPerm l1 l2) :
    Quot.mk FreeSimpleRel (sumE l1) = Quot.mk FreeSimpleRel (sumE l2) := by
  induction h with
  | nil => rfl
  | @cons S1 S2 l1 l2 hiso _ ih =>
    show Quot.mk FreeSimpleRel (.add (.of S1) (sumE l1)) =
      Quot.mk FreeSimpleRel (.add (.of S2) (sumE l2))
    rw [← fadd_mk, ← fadd_mk, ih, Quot.sound (FreeSimpleRel.iso hiso)]
  | swap S1 S2 l =>
    show Quot.mk FreeSimpleRel (.add (.of S1) (.add (.of S2) (sumE l))) =
      Quot.mk FreeSimpleRel (.add (.of S2) (.add (.of S1) (sumE l)))
    rw [← Quot.sound (FreeSimpleRel.add_assoc (.of S1) (.of S2) (sumE l)),
      ← Quot.sound (FreeSimpleRel.add_assoc (.of S2) (.of S1) (sumE l))]
    exact Quot.sound (.congr_left _ (.add_comm _ _))
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem sum_append (l1 l2 : List SimpleFinGrp) :
    Quot.mk FreeSimpleRel (sumE (l1 ++ l2)) =
      Quot.mk FreeSimpleRel (.add (sumE l1) (sumE l2)) := by
  induction l1 with
  | nil => exact (Quot.sound (FreeSimpleRel.zero_add _)).symm
  | cons a l ih =>
    show Quot.mk FreeSimpleRel (.add (.of a) (sumE (l ++ l2))) =
      Quot.mk FreeSimpleRel (.add (.add (.of a) (sumE l)) (sumE l2))
    rw [← fadd_mk, ih, fadd_mk]
    exact (Quot.sound (FreeSimpleRel.add_assoc _ _ _)).symm

noncomputable def cs (G : FinGrp) : CompSeries G := Classical.choice (exists_series G)

noncomputable def phiE : ZExpr FinGrp → ZExpr SimpleFinGrp
  | .zero => .zero
  | .of G => sumE (cs G).factors
  | .add a b => .add (phiE a) (phiE b)
  | .neg a => .neg (phiE a)

theorem cs_iso {G H : FinGrp} (h : Nonempty (GrpIso G H)) :
    Quot.mk FreeSimpleRel (sumE (cs G).factors) = Quot.mk FreeSimpleRel (sumE (cs H).factors) := by
  obtain ⟨e⟩ := h
  obtain ⟨s', hs'⟩ := transport e (cs G)
  rw [← hs']
  exact isoPerm_sum (jh H s' (cs H))

theorem cs_ses {N G Q : FinGrp} (h : Nonempty (ShortExactSeq N G Q)) :
    Quot.mk FreeSimpleRel (sumE (cs G).factors) =
      Quot.mk FreeSimpleRel (.add (sumE (cs N).factors) (sumE (cs Q).factors)) := by
  obtain ⟨ses⟩ := h
  obtain ⟨s, hs⟩ := extend (cs Q) ses (cs N)
  rw [isoPerm_sum (jh G (cs G) s), hs, sum_append]
  exact Quot.sound (.add_comm _ _)

theorem phiE_resp {a b : ZExpr FinGrp} (h : K0Rel a b) :
    Quot.mk FreeSimpleRel (phiE a) = Quot.mk FreeSimpleRel (phiE b) := by
  induction h with
  | add_assoc a b c => exact Quot.sound (.add_assoc _ _ _)
  | add_comm a b => exact Quot.sound (.add_comm _ _)
  | zero_add a => exact Quot.sound (.zero_add _)
  | add_left_neg a => exact Quot.sound (.add_left_neg _)
  | @congr_left a b c _ ih =>
    show Quot.mk FreeSimpleRel (.add (phiE a) (phiE c)) = Quot.mk FreeSimpleRel (.add (phiE b) (phiE c))
    rw [← fadd_mk, ← fadd_mk, ih]
  | @congr_right a b c _ ih =>
    show Quot.mk FreeSimpleRel (.add (phiE a) (phiE b)) = Quot.mk FreeSimpleRel (.add (phiE a) (phiE c))
    rw [← fadd_mk, ← fadd_mk, ih]
  | @congr_neg a b _ ih =>
    show Quot.mk FreeSimpleRel (.neg (phiE a)) = Quot.mk FreeSimpleRel (.neg (phiE b))
    rw [← fneg_mk, ← fneg_mk, ih]
  | iso h => exact cs_iso h
  | ses h => exact cs_ses h

noncomputable def phi (x : K0FinGrp) : FreeSimpleK0 :=
  Quot.lift (fun a => Quot.mk FreeSimpleRel (phiE a)) (fun _ _ h => phiE_resp h) x

def psiE : ZExpr SimpleFinGrp → ZExpr FinGrp
  | .zero => .zero
  | .of S => .of S.1
  | .add a b => .add (psiE a) (psiE b)
  | .neg a => .neg (psiE a)

theorem psiE_resp {a b : ZExpr SimpleFinGrp} (h : FreeSimpleRel a b) : K0Rel (psiE a) (psiE b) := by
  induction h with
  | add_assoc a b c => exact .add_assoc _ _ _
  | add_comm a b => exact .add_comm _ _
  | zero_add a => exact .zero_add _
  | add_left_neg a => exact .add_left_neg _
  | congr_left c _ ih => exact .congr_left _ ih
  | congr_right a _ ih => exact .congr_right _ ih
  | congr_neg _ ih => exact .congr_neg ih
  | iso h => exact .iso h

def psi (x : FreeSimpleK0) : K0FinGrp :=
  Quot.lift (fun a => Quot.mk K0Rel (psiE a)) (fun _ _ h => Quot.sound (psiE_resp h)) x

def sesId (G : FinGrp) (h : G.order = 1) : ShortExactSeq G G G where
  i := hid G
  p := hid G
  i_inj _ _ e := e
  p_surj q := ⟨q, rfl⟩
  exact g := ⟨fun _ => ⟨g, rfl⟩, fun _ => Fin.ext (by
    have := g.isLt; have := G.one.isLt; show g.val = G.one.val; omega)⟩

theorem series_k0 {G : FinGrp} (s : CompSeries G) :
    Quot.mk K0Rel (psiE (sumE s.factors)) = Quot.mk K0Rel (.of G) := by
  induction s with
  | @trivial G h =>
    have hG : Quot.mk K0Rel (.of G) = Quot.mk K0Rel (.add (.of G) (.of G)) :=
      Quot.sound (.ses ⟨sesId G h⟩)
    show Quot.mk K0Rel .zero = Quot.mk K0Rel (.of G)
    calc Quot.mk K0Rel .zero = Quot.mk K0Rel (.add (.neg (.of G)) (.of G)) :=
          (Quot.sound (K0Rel.add_left_neg _)).symm
      _ = k0Add (Quot.mk K0Rel (.neg (.of G))) (Quot.mk K0Rel (.of G)) := rfl
      _ = k0Add (Quot.mk K0Rel (.neg (.of G))) (Quot.mk K0Rel (.add (.of G) (.of G))) :=
          congrArg (k0Add _) hG
      _ = Quot.mk K0Rel (.add (.neg (.of G)) (.add (.of G) (.of G))) := rfl
      _ = Quot.mk K0Rel (.add (.add (.neg (.of G)) (.of G)) (.of G)) :=
          (Quot.sound (K0Rel.add_assoc _ _ _)).symm
      _ = k0Add (Quot.mk K0Rel (.add (.neg (.of G)) (.of G))) (Quot.mk K0Rel (.of G)) := rfl
      _ = k0Add (Quot.mk K0Rel .zero) (Quot.mk K0Rel (.of G)) :=
          congrArg (fun z => k0Add z _) (Quot.sound (K0Rel.add_left_neg _))
      _ = Quot.mk K0Rel (.add .zero (.of G)) := rfl
      _ = Quot.mk K0Rel (.of G) := Quot.sound (K0Rel.zero_add _)
  | @step N G Q ses hQ rest ih =>
    show Quot.mk K0Rel (.add (.of Q) (psiE (sumE rest.factors))) = Quot.mk K0Rel (.of G)
    rw [← kadd_mk, ih, kadd_mk, Quot.sound (K0Rel.ses ⟨ses⟩)]
    exact Quot.sound (.add_comm _ _)

theorem simple_class (S : SimpleFinGrp) :
    Quot.mk FreeSimpleRel (sumE (cs S.1).factors) = Quot.mk FreeSimpleRel (.of S) := by
  rw [isoPerm_sum (jh S.1 (cs S.1) (.step (sesSelf S.1) S.2 (.trivial rfl)))]
  show Quot.mk FreeSimpleRel (.add (.of S) .zero) = _
  rw [Quot.sound (FreeSimpleRel.add_comm (.of S) .zero)]
  exact Quot.sound (.zero_add _)

theorem pillar2 : ∃ (phi : K0FinGrp → FreeSimpleK0) (psi : FreeSimpleK0 → K0FinGrp),
      (∀ x y, phi (k0Add x y) = freeSimpleAdd (phi x) (phi y)) ∧
      (∀ x y, psi (freeSimpleAdd x y) = k0Add (psi x) (psi y)) ∧
      (∀ x, psi (phi x) = x) ∧
      (∀ y, phi (psi y) = y) ∧
      (∀ S : SimpleFinGrp, phi (k0Class S.1) = freeSimpleClass S) := by
  refine ⟨phi, psi, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    induction x using Quot.ind
    induction y using Quot.ind
    rfl
  · intro x y
    induction x using Quot.ind
    induction y using Quot.ind
    rfl
  · intro x
    induction x using Quot.ind with
    | _ a =>
    show Quot.mk K0Rel (psiE (phiE a)) = Quot.mk K0Rel a
    induction a with
    | zero => rfl
    | of G => exact series_k0 (cs G)
    | add a b iha ihb =>
      show Quot.mk K0Rel (.add (psiE (phiE a)) (psiE (phiE b))) = Quot.mk K0Rel (.add a b)
      rw [← kadd_mk, ← kadd_mk, iha, ihb]
    | neg a iha =>
      show Quot.mk K0Rel (.neg (psiE (phiE a))) = Quot.mk K0Rel (.neg a)
      rw [← kneg_mk, ← kneg_mk, iha]
  · intro y
    induction y using Quot.ind with
    | _ a =>
    show Quot.mk FreeSimpleRel (phiE (psiE a)) = Quot.mk FreeSimpleRel a
    induction a with
    | zero => rfl
    | of S => exact simple_class S
    | add a b iha ihb =>
      show Quot.mk FreeSimpleRel (.add (phiE (psiE a)) (phiE (psiE b))) =
        Quot.mk FreeSimpleRel (.add a b)
      rw [← fadd_mk, ← fadd_mk, iha, ihb]
    | neg a iha =>
      show Quot.mk FreeSimpleRel (.neg (phiE (psiE a))) = Quot.mk FreeSimpleRel (.neg a)
      rw [← fneg_mk, ← fneg_mk, iha]
  · intro S
    exact simple_class S

/-! linear independence -/

def chiE (m : Nat) : ZExpr SimpleFinGrp → Int
  | .zero => 0
  | .of S => if S.1.order = m then 1 else 0
  | .add a b => chiE m a + chiE m b
  | .neg a => - chiE m a

theorem chiE_resp (m : Nat) {a b : ZExpr SimpleFinGrp} (h : FreeSimpleRel a b) :
    chiE m a = chiE m b := by
  induction h with
  | add_assoc => simp only [chiE]; ring
  | add_comm => simp only [chiE]; ring
  | zero_add => simp only [chiE]; ring
  | add_left_neg => simp only [chiE]; ring
  | congr_left c _ ih => simp only [chiE]; rw [ih]
  | congr_right a _ ih => simp only [chiE]; rw [ih]
  | congr_neg _ ih => simp only [chiE]; rw [ih]
  | iso h => obtain ⟨e⟩ := h; simp only [chiE, order_eq_of_iso e]

def chi (m : Nat) (x : FreeSimpleK0) : Int := Quot.lift (chiE m) (fun _ _ h => chiE_resp m h) x

noncomputable def fK (m : Nat) (x : K0FinGrp) : Int := chi m (phi x)

theorem fK_add (m : Nat) (x y : K0FinGrp) : fK m (k0Add x y) = fK m x + fK m y := by
  induction x using Quot.ind
  induction y using Quot.ind
  rfl

theorem fK_neg (m : Nat) (x : K0FinGrp) : fK m (k0Neg x) = - fK m x := by
  induction x using Quot.ind
  rfl

theorem fK_zero (m : Nat) : fK m k0Zero = 0 := rfl

theorem fK_nsmul (m : Nat) (k : Nat) (x : K0FinGrp) : fK m (k0NSmul k x) = k * fK m x := by
  induction k with
  | zero => simp [k0NSmul, fK_zero]
  | succ k ih =>
    rw [k0NSmul, fK_add, ih]
    push_cast; ring

theorem fK_zsmul (m : Nat) (a : Int) (x : K0FinGrp) : fK m (k0ZSmul a x) = a * fK m x := by
  cases a with
  | ofNat k => exact fK_nsmul m k x
  | negSucc k =>
    rw [k0ZSmul, fK_neg, fK_nsmul, Int.negSucc_eq]
    push_cast; ring

theorem simple_aux2 : ∀ f : Fin (cyclicGrp 2 (by decide)).order → Bool,
    f (cyclicGrp 2 (by decide)).one = true →
    (∀ a b, f a = true → f b = true → f ((cyclicGrp 2 (by decide)).mul a b) = true) →
    (∀ x, f x = true → x = (cyclicGrp 2 (by decide)).one) ∨ (∀ x, f x = true) := by
  decide

theorem simple_aux3 : ∀ f : Fin (cyclicGrp 3 (by decide)).order → Bool,
    f (cyclicGrp 3 (by decide)).one = true →
    (∀ a b, f a = true → f b = true → f ((cyclicGrp 3 (by decide)).mul a b) = true) →
    (∀ x, f x = true → x = (cyclicGrp 3 (by decide)).one) ∨ (∀ x, f x = true) := by
  decide

theorem simple2 : IsSimple (cyclicGrp 2 (by decide)) :=
  ⟨by decide, fun T => simple_aux2 T.mem T.mem_one T.mem_mul⟩

theorem simple3 : IsSimple (cyclicGrp 3 (by decide)) :=
  ⟨by decide, fun T => simple_aux3 T.mem T.mem_one T.mem_mul⟩

theorem fK_class (m : Nat) (S : SimpleFinGrp) :
    fK m (k0Class S.1) = if S.1.order = m then 1 else 0 := by
  show chi m (Quot.mk _ (sumE (cs S.1).factors)) = _
  rw [simple_class S]
  rfl

theorem lin_indep : ∀ a b : Int,
    k0Add (k0ZSmul a (k0Class (cyclicGrp 2 (by decide))))
      (k0ZSmul b (k0Class (cyclicGrp 3 (by decide)))) = k0Zero → a = 0 ∧ b = 0 := by
  intro a b h
  have h2 := congrArg (fK 2) h
  have h3 := congrArg (fK 3) h
  rw [fK_add, fK_zsmul, fK_zsmul, fK_zero] at h2 h3
  have e22 : fK 2 (k0Class (cyclicGrp 2 (by decide))) = 1 := by
    rw [fK_class 2 ⟨_, simple2⟩]; rfl
  have e23 : fK 2 (k0Class (cyclicGrp 3 (by decide))) = 0 := by
    rw [fK_class 2 ⟨_, simple3⟩]; rfl
  have e32 : fK 3 (k0Class (cyclicGrp 2 (by decide))) = 0 := by
    rw [fK_class 3 ⟨_, simple2⟩]; rfl
  have e33 : fK 3 (k0Class (cyclicGrp 3 (by decide))) = 1 := by
    rw [fK_class 3 ⟨_, simple3⟩]; rfl
  rw [e22, e23] at h2
  rw [e32, e33] at h3
  simp at h2 h3
  exact ⟨h2, h3⟩

/-! concrete short exact sequences -/

def sesZ6 : ShortExactSeq (cyclicGrp 2 (by decide)) (cyclicGrp 6 (by decide))
    (cyclicGrp 3 (by decide)) where
  i := ⟨fun x => ⟨3 * x.val, by have := x.isLt; change x.val < 2 at this; change 3 * x.val < 6; omega⟩,
    by decide⟩
  p := ⟨fun x => ⟨x.val % 3, by change x.val % 3 < 3; omega⟩, by decide⟩
  i_inj := by decide
  p_surj := by decide
  exact := by decide

def sesD6 : ShortExactSeq (cyclicGrp 3 (by decide)) (dihedralGrp 3 (by decide))
    (cyclicGrp 2 (by decide)) where
  i := ⟨fun x => ⟨x.val, by have := x.isLt; change x.val < 3 at this; change x.val < 6; omega⟩,
    by decide⟩
  p := ⟨fun x => ⟨if x.val < 3 then 0 else 1, by change (if x.val < 3 then 0 else 1) < 2; split <;> omega⟩,
    by decide⟩
  i_inj := by decide
  p_surj := by decide
  exact := by decide

theorem notNormal : ¬ ∃ N : NormalSubgroup (dihedralGrp 3 (by decide)),
      ∀ x : Fin (dihedralGrp 3 (by decide)).order,
        N.mem x = true ↔ x.val = 0 ∨ x.val = 3 := by
  rintro ⟨N, hN⟩
  have h3 := (hN ⟨3, by decide⟩).2 (Or.inr rfl)
  have := N.mem_conj ⟨1, by decide⟩ ⟨3, by decide⟩ h3
  exact absurd ((hN _).1 this) (by decide)

/-! pushout -/

def invHom (X : FinGrp) (t : Fin X.order) (ht : X.mul t t = X.one) :
    GrpHom (cyclicGrp 2 (by decide)) X where
  toFun x := if x.val = 0 then X.one else t
  map_mul a b := by
    have ha := a.isLt; have hb := b.isLt
    change a.val < 2 at ha; change b.val < 2 at hb
    show (if (a.val + b.val) % 2 = 0 then X.one else t) =
      X.mul (if a.val = 0 then X.one else t) (if b.val = 0 then X.one else t)
    rcases (by omega : a.val = 0 ∨ a.val = 1) with h1 | h1 <;>
      rcases (by omega : b.val = 0 ∨ b.val = 1) with h2 | h2 <;>
      simp [h1, h2, X.one_mul, X.mul_one, ht]

theorem dmul_rr (n : Nat) (hn : 0 < n) (a b : Fin (dihedralGrp n hn).order) (ha : a.val < n)
    (hb : b.val < n) : ((dihedralGrp n hn).mul a b).val = (a.val + b.val) % n := by
  simp [dihedralGrp, ha, hb]

theorem dmul_ss (n : Nat) (hn : 0 < n) (a b : Fin (dihedralGrp n hn).order) (ha : ¬ a.val < n)
    (hb : ¬ b.val < n) :
    ((dihedralGrp n hn).mul a b).val = ((a.val - n) + (n - (b.val - n))) % n := by
  simp [dihedralGrp, ha, hb]

theorem dinv_s (n : Nat) (hn : 0 < n) (a : Fin (dihedralGrp n hn).order) (ha : ¬ a.val < n) :
    (dihedralGrp n hn).inv a = a := by
  first | exact dif_neg ha | (simp [dihedralGrp, ha]; rfl)

theorem dsq (n : Nat) (hn : 0 < n) (a : Fin (dihedralGrp n hn).order) (ha : ¬ a.val < n) :
    (dihedralGrp n hn).mul a a = (dihedralGrp n hn).one := by
  have := (dihedralGrp n hn).mul_inv a
  rwa [dinv_s n hn a ha] at this

def pw (P : FinGrp) (g : Fin P.order) : Nat → Fin P.order
  | 0 => P.one
  | k + 1 => P.mul g (pw P g k)

theorem no_pushout : ¬ ∃ (P : FinGrp)
        (j1 : GrpHom (cyclicGrp 2 (by decide)) P)
        (j2 : GrpHom (cyclicGrp 2 (by decide)) P),
      IsFinGrpPushout (trivInc (cyclicGrp 2 (by decide))) (trivInc (cyclicGrp 2 (by decide)))
        P j1 j2 := by
  rintro ⟨P, j1, j2, -, hu⟩
  have hn : 0 < P.order + 2 := by omega
  let D := dihedralGrp (P.order + 2) hn
  let t1 : Fin D.order := ⟨P.order + 2, by show P.order + 2 < 2 * (P.order + 2); omega⟩
  let t2 : Fin D.order := ⟨P.order + 3, by show P.order + 3 < 2 * (P.order + 2); omega⟩
  have h1 : D.mul t1 t1 = D.one := dsq _ hn t1 (by show ¬ P.order + 2 < P.order + 2; omega)
  have h2 : D.mul t2 t2 = D.one := dsq _ hn t2 (by show ¬ P.order + 3 < P.order + 2; omega)
  obtain ⟨w, hw1, hw2, -⟩ := hu D (invHom D t1 h1) (invHom D t2 h2) (fun _ => rfl)
  let one2 : Fin (cyclicGrp 2 (by decide)).order := ⟨1, by decide⟩
  let g := P.mul (j2.toFun one2) (j1.toFun one2)
  have hg : (w.toFun g).val = 1 := by
    show (w.toFun (P.mul (j2.toFun one2) (j1.toFun one2))).val = 1
    rw [w.map_mul, hw1, hw2]
    show (D.mul t2 t1).val = 1
    rw [dmul_ss _ hn t2 t1 (by show ¬ P.order + 3 < P.order + 2; omega)
      (by show ¬ P.order + 2 < P.order + 2; omega)]
    show (P.order + 3 - (P.order + 2) + (P.order + 2 - (P.order + 2 - (P.order + 2)))) %
      (P.order + 2) = 1
    rw [show P.order + 3 - (P.order + 2) + (P.order + 2 - (P.order + 2 - (P.order + 2))) =
      1 + (P.order + 2) by omega, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)
  have hpw : ∀ k, (w.toFun (pw P g k)).val = k % (P.order + 2) := by
    intro k
    induction k with
    | zero => rw [pw, hom_one]; rfl
    | succ k ih =>
      rw [pw, w.map_mul]
      rw [dmul_rr _ hn _ _ (by rw [hg]; omega) (by rw [ih]; exact Nat.mod_lt _ hn), hg, ih]
      rw [Nat.add_mod_mod, Nat.add_comm]
  have hinj : Function.Injective (fun k : Fin (P.order + 2) => pw P g k.val) := by
    intro a b hab
    have := congrArg (fun x => (w.toFun x).val) hab
    simp only [hpw, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at this
    exact Fin.ext this
  have := Fintype.card_le_of_injective _ hinj
  simp at this

end OMA.P_mo_263304

open OMA.P_mo_263304 in
theorem OMA.solution : type_of% @OMA.S_mo_263304.main := by
  refine ⟨exists_series, jh, pillar2, ⟨?_, ?_, lin_indep⟩, no_pushout, notNormal⟩
  · exact Quot.sound (OMA.S_mo_263304.K0Rel.ses ⟨sesZ6⟩)
  · exact (Quot.sound (OMA.S_mo_263304.K0Rel.ses ⟨sesD6⟩)).trans
      (Quot.sound (OMA.S_mo_263304.K0Rel.add_comm _ _))
