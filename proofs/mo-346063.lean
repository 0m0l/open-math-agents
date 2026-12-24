import OMAStatements.S_mo_346063
import Mathlib

open OMA.S_mo_346063

namespace OMA.P_mo_346063

abbrev groupOf {A : Type} (z : A) (a : A → A → A) (n : A → A)
    (ha : ∀ x y t, a (a x y) t = a x (a y t)) (hz : ∀ x, a z x = x)
    (hc : ∀ x y, a x y = a y x) (hn : ∀ x, a x (n x) = z) : AddCommGroup A :=
  letI : Zero A := ⟨z⟩
  letI : Add A := ⟨a⟩
  letI : Neg A := ⟨n⟩
  { AddGroup.ofRightAxioms ha (fun x => (hc x z).trans (hz x)) hn with add_comm := hc }

abbrev kg {K : Type} (R : PosRingData K) :=
  groupOf R.zero R.add R.neg R.add_assoc R.zero_add R.add_comm R.add_neg

abbrev mg {K V : Type} {R : PosRingData K} (M : InnerModData R V) :=
  groupOf M.zero M.add M.neg M.add_assoc M.zero_add M.add_comm M.add_neg

def hom {A B : Type} [AddGroup A] [AddGroup B] (f : A → B)
    (hf : ∀ x y, f (x + y) = f x + f y) : A →+ B :=
  { toFun := f
    map_add' := hf
    map_zero' := by
      apply add_right_cancel (b := f 0)
      calc
        f 0 + f 0 = f (0 + 0) := (hf 0 0).symm
        _ = f 0 := congrArg f (zero_add 0)
        _ = 0 + f 0 := (zero_add _).symm }

lemma ipZero {K V : Type} {R : PosRingData K} (M : InnerModData R V) (y : V) :
    M.ip M.zero y = R.zero :=
  letI := kg R
  letI := mg M
  (hom (fun x => M.ip x y) (fun x t => M.ip_add_left x t y)).map_zero

section
variable {K U V W : Type} {R : PosRingData K}
  {A : InnerModData R U} {B : InnerModData R V} {E : InnerModData R W}
  (C : DolbeaultComplex A B E)

lemma energy (x y : V) : B.ip (laplacian C x) y =
    R.add (A.ip (C.d₀s x) (C.d₀s y)) (E.ip (C.d₁ x) (C.d₁ y)) := by
  rw [laplacian, B.ip_add_left, C.d₀_adj, B.ip_symm (C.d₁s _), ← C.d₁_adj, E.ip_symm]

lemma harm (x : V) : laplacian C x = B.zero ↔ C.d₁ x = E.zero ∧ C.d₀s x = A.zero := by
  constructor
  · intro h
    have he := energy C x x
    rw [h, ipZero] at he
    obtain ⟨a, b⟩ := R.nonneg_add_eq_zero _ _ (A.ip_nonneg _) (E.ip_nonneg _) he.symm
    exact ⟨E.ip_self_zero _ b, A.ip_self_zero _ a⟩
  · rintro ⟨a, b⟩
    let := mg A
    let := mg B
    let := mg E
    have h₀ : C.d₀ A.zero = B.zero := (hom C.d₀ C.d₀_add).map_zero
    have h₁ : C.d₁s E.zero = B.zero := (hom C.d₁s C.d₁s_add).map_zero
    rw [laplacian, a, b, h₀, h₁, B.zero_add]

lemma sameImage {K U V : Type} {R : PosRingData K} {A : InnerModData R U} {B : InnerModData R V}
    (f : U → V) (g : V → U) (fa : ∀ x y, f (A.add x y) = B.add (f x) (f y))
    (ga : ∀ x y, g (B.add x y) = A.add (g x) (g y))
    (adj : ∀ x y, B.ip (f x) y = A.ip x (g y))
    (x y : U) (h : g (f x) = g (f y)) : f x = f y := by
  let := mg A
  let := mg B
  let F := hom f fa
  let G := hom g ga
  change G (F x) = G (F y) at h
  apply sub_eq_zero.mp
  change F x - F y = 0
  rw [← map_sub]
  apply B.ip_self_zero
  change B.ip (f (x - y)) (F (x - y)) = R.zero
  rw [adj]
  change A.ip (x - y) (G (F (x - y))) = R.zero
  rw [map_sub, map_sub, h, sub_self, A.ip_symm]
  exact ipZero A _

lemma reverseAdj (x : W) (y : V) : B.ip (C.d₁s x) y = E.ip x (C.d₁ y) := by
  rw [B.ip_symm, ← C.d₁_adj, E.ip_symm]

lemma adjZero (x : W) : C.d₀s (C.d₁s x) = A.zero := by
  apply A.ip_self_zero
  rw [← C.d₀_adj, ← C.d₁_adj, C.dd_zero, ipZero]

lemma unique {h j : V} {a b : U} {p q : W}
    (hh : laplacian C h = B.zero) (hj : laplacian C j = B.zero)
    (e : B.add h (B.add (C.d₀ a) (C.d₁s p)) = B.add j (B.add (C.d₀ b) (C.d₁s q))) :
    h = j ∧ C.d₀ a = C.d₀ b ∧ C.d₁s p = C.d₁s q := by
  obtain ⟨hh₁, hh₀⟩ := (harm C h).mp hh
  obtain ⟨hj₁, hj₀⟩ := (harm C j).mp hj
  have ea := congrArg C.d₀s e
  simp only [C.d₀s_add, adjZero C, hh₀, hj₀, A.zero_add,
    show ∀ x, A.add x A.zero = x from fun x => (A.add_comm x _).trans (A.zero_add x)] at ea
  have ep := congrArg C.d₁ e
  simp only [C.d₁_add, C.dd_zero, hh₁, hj₁, E.zero_add] at ep
  have ha := sameImage C.d₀ C.d₀s C.d₀_add C.d₀s_add C.d₀_adj _ _ ea
  have hp := sameImage C.d₁s C.d₁ C.d₁s_add C.d₁_add (reverseAdj C) _ _ ep
  rw [ha, hp] at e
  let := mg B
  exact ⟨add_right_cancel e, ha, hp⟩

lemma closedRep {x h : V} {a : U} {p : W} (hx : C.d₁ x = E.zero)
    (hh : laplacian C h = B.zero) (e : x = B.add h (B.add (C.d₀ a) (C.d₁s p))) :
    B.add x (B.neg h) = C.d₀ a := by
  have ep := congrArg C.d₁ e
  simp only [C.d₁_add, C.dd_zero, ((harm C h).mp hh).1, hx, E.zero_add] at ep
  have hp : C.d₁s p = B.zero := B.ip_self_zero _ (by rw [reverseAdj C, ← ep, E.ip_symm, ipZero])
  let := mg B
  change x - h = C.d₀ a
  apply sub_eq_iff_eq_add.mpr
  rw [e, hp]
  show h + (C.d₀ a + 0) = C.d₀ a + h
  rw [add_zero, add_comm]

lemma cohUnique {x h j : V} (hh : laplacian C h = B.zero) (hj : laplacian C j = B.zero)
    (ha : CohomEq C x h) (hb : CohomEq C x j) : h = j := by
  obtain ⟨a, ha⟩ := ha
  obtain ⟨b, hb⟩ := hb
  let := mg B
  let := mg E
  have hz : C.d₁s E.zero = B.zero := (hom C.d₁s C.d₁s_add).map_zero
  change x - h = C.d₀ a at ha
  change x - j = C.d₀ b at hb
  exact (unique C (a := a) (b := b) (p := E.zero) (q := E.zero) hh hj (by
    rw [hz]
    change h + (C.d₀ a + 0) = j + (C.d₀ b + 0)
    rw [add_zero, add_zero, add_comm h, add_comm j, ← sub_eq_iff_eq_add.mp ha, ← sub_eq_iff_eq_add.mp hb])).1

end
end OMA.P_mo_346063

open OMA.P_mo_346063

theorem OMA.solution : type_of% @OMA.S_mo_346063.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K U V W R A B E C
    let := mg A
    let := mg B
    have reflC (x : V) : CohomEq C x x :=
      ⟨A.zero, (sub_self x).trans (hom C.d₀ C.d₀_add).map_zero.symm⟩
    refine ⟨?_, fun x => energy C x x, harm C, ?_, fun _ _ _ _ _ _ => unique C, ?_, ?_⟩
    · intro x y
      rw [energy, B.ip_symm x, energy, A.ip_symm (C.d₀s x), E.ip_symm (C.d₁ x)]
    · intro h a p hh
      obtain ⟨h₁, h₀⟩ := (harm C h).mp hh
      refine ⟨?_, ?_, ?_⟩
      · rw [B.ip_symm, C.d₀_adj, h₀, A.ip_symm, ipZero]
      · rw [← C.d₁_adj, h₁, ipZero]
      · rw [← C.d₁_adj, C.dd_zero, ipZero]
    · intro h j hh hj
      exact ⟨fun e => cohUnique C hh hj (reflC h) e, fun e => e ▸ reflC h⟩
    · intro decomp x hx
      obtain ⟨h, a, p, hh, e⟩ := decomp x
      have hc : CohomEq C x h := ⟨a, closedRep C hx hh e⟩
      exact ⟨h, hh, hc, fun j hj h' => cohUnique C hj hh h' hc⟩
  · intro K U V W U' V' W' R A B E A' B' E' C D S
    let := mg B
    let := mg B'
    have inter (x : V) : S.star1 (laplacian C x) = laplacian D (S.star1 x) := by
      rw [laplacian, S.star1_add, S.star1_d0, S.star1_d1s, S.star0_d0s, S.star2_d1,
        D.d₁s_smul, D.d₀_smul, ← B'.smul_mul, ← B'.smul_mul, S.ε₀_sq, S.ε₁_sq,
        B'.smul_one, B'.smul_one, laplacian, B'.add_comm]
    have inj : Function.Injective S.star1 := fun _ _ e => by
      simpa only [S.inv1_star1] using congrArg S.inv1 e
    have hz : S.star1 B.zero = B'.zero := (hom S.star1 S.star1_add).map_zero
    have equiv (x : V) : laplacian C x = B.zero ↔ laplacian D (S.star1 x) = B'.zero :=
      ⟨fun e => (inter x).symm.trans ((congrArg S.star1 e).trans hz),
       fun e => inj ((inter x).trans (e.trans hz.symm))⟩
    exact ⟨inter, equiv, fun y hy => ⟨S.inv1 y, (equiv _).mpr (by rwa [S.star1_inv1]),
      S.star1_inv1 y, fun z hz' => inj (hz'.trans (S.star1_inv1 y).symm)⟩⟩
  · intro K U V W R A B E C GD
    let := mg A
    let := mg B
    let := mg E
    let F := hom C.d₀ C.d₀_add
    let G := hom C.d₁s C.d₁s_add
    let H := hom GD.H GD.H_add
    have hz : laplacian C B.zero = B.zero :=
      (harm C _).mpr ⟨(hom C.d₁ C.d₁_add).map_zero, (hom C.d₀s C.d₀s_add).map_zero⟩
    have decomp (x : V) : x = H x + (F (C.d₀s (GD.G x)) + G (C.d₁ (GD.G x))) := GD.decomp x
    have compEq (x h : V) (a : U) (p : W) (hh : laplacian C h = B.zero)
        (ex : x = h + (F a + G p)) : H x = h :=
      (unique C (GD.lap_H x) hh ((decomp x).symm.trans ex)).1
    have fixH (x : V) (hx : laplacian C x = B.zero) : GD.H x = x :=
      compEq x x 0 0 hx (by simp only [map_zero, add_zero])
    have killF (a : U) : H (F a) = 0 :=
      compEq (F a) 0 a 0 hz (by simp only [map_zero, add_zero, zero_add])
    have killG (p : W) : H (G p) = 0 :=
      compEq (G p) 0 0 p hz (by simp only [map_zero, zero_add])
    have rep (x : V) (hx : C.d₁ x = E.zero) :
        x - H x = F (C.d₀s (GD.G x)) := closedRep C hx (GD.lap_H x) (decomp x)
    refine ⟨fun x => fixH _ (GD.lap_H x), fixH, killF, killG, ?_, ?_, ?_⟩
    · intro x
      change H (F _ + G _) = 0
      rw [map_add, killF, killG, add_zero]
    · exact fun x hx => ⟨_, rep x hx⟩
    · intro x y hx hy
      constructor
      · rintro ⟨a, ha⟩
        change x - y = F a at ha
        have e := congrArg H ha
        rw [map_sub, killF] at e
        exact sub_eq_zero.mp e
      · intro e
        change H x = H y at e
        refine ⟨C.d₀s (GD.G x) - C.d₀s (GD.G y), ?_⟩
        change x - y = F (_ - _)
        rw [map_sub, ← rep x hx, ← rep y hy, e]
        abel
  · intro K R hn
    let := kg R
    have l (x y : K) : laplacian (witnessComplex R) (x, y) = (x, R.zero) :=
      Prod.ext (add_zero x) (add_zero (0 : K))
    have d (x y : K) : laplacian (dualWitnessComplex R) (x, y) = (R.zero, y) :=
      Prod.ext (zero_add (0 : K)) (zero_add y)
    refine ⟨l, d, fun x y => ?_, l _ _, fun e => hn (congrArg Prod.snd e), ?_, rfl⟩
    · rw [l]
      exact (d y x).symm
    · rintro ⟨a, e⟩
      apply hn
      have he := congrArg Prod.snd e
      change R.one + -(0 : K) = 0 at he
      change R.one = (0 : K)
      simpa only [neg_zero, add_zero] using he
