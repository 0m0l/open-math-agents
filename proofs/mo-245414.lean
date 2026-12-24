import OMAStatements.S_mo_245414
import Mathlib

-- Problem: mo-245414
-- Upstream: https://mathoverflow.net/questions/245414
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_245414
namespace OMA.Aux_mo_245414

variable {G : Type} [Group G] {B P : SubgroupData G}

lemma cancelAct (h : G) (x : CosetSpace P) : lAct h (lAct h⁻¹ x) = x := by
  refine Quot.inductionOn x fun a => ?_
  change qCoset P (h * (h⁻¹ * a)) = qCoset P a
  simp

lemma stable {X : CosetSpace P → Prop} (s : BStable B P X)
    (g h b : G) (hb : B.mem b) (x : CosetSpace P) :
    X (lAct (h * g * b)⁻¹ (lAct h x)) ↔ X (lAct g⁻¹ x) := by
  have e : lAct (h * g * b)⁻¹ (lAct h x) = lAct b⁻¹ (lAct g⁻¹ x) := by
    refine Quot.inductionOn x fun a => ?_
    change qCoset P ((h * g * b)⁻¹ * (h * a)) = qCoset P (b⁻¹ * (g⁻¹ * a))
    simp [mul_assoc]
  rw [e]
  exact ⟨fun hx => by simpa only [cancelAct] using s b hb _ hx, s _ (B.inv_mem hb) _⟩

lemma locus {X Y Z : CosetSpace P → Prop}
    (s : BStable B P X) (t : BStable B P Y) (u : BStable B P Z)
    (a b c h i j k : G) (hi : B.mem i) (hj : B.mem j) (hk : B.mem k) :
    NonEmptyLocus X Y Z (h*a*i) (h*b*j) (h*c*k) ↔ NonEmptyLocus X Y Z a b c := by
  have e (x : CosetSpace P) :
      TripleInter X Y Z (h*a*i) (h*b*j) (h*c*k) (lAct h x) ↔ TripleInter X Y Z a b c x :=
    and_congr (stable s a h i hi x) (and_congr (stable t b h j hj x) (stable u c h k hk x))
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨_, (e (lAct h⁻¹ x)).mp (by rwa [cancelAct])⟩
  · rintro ⟨x, hx⟩
    exact ⟨_, (e x).mpr hx⟩

end OMA.Aux_mo_245414
open OMA.Aux_mo_245414

theorem OMA.solution : type_of% @OMA.S_mo_245414.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G inst B P X Y Z s t u a b c h i j k hi hj hk
    refine ⟨fun x => and_congr (stable s a h i hi x)
      (and_congr (stable t b h j hj x) (stable u c h k hk x)),
      locus s t u a b c h i j k hi hj hk, ?_⟩
    simpa using (locus s t u a b c a⁻¹ 1 1 1 B.one_mem B.one_mem B.one_mem).symm
  · intro G inst P X Y Z
    have e (a b c : G) : NonEmptyLocus X Y Z a b c ↔ IncidenceImage X Y Z a b c := by
      constructor
      · rintro ⟨⟨x⟩, hx, hy, hz⟩
        exact ⟨x, a⁻¹*x, b⁻¹*x, c⁻¹*x, hx, hy, hz, by simp, by simp, by simp⟩
      · rintro ⟨x, i, j, k, hx, hy, hz, rfl, rfl, rfl⟩
        refine ⟨qCoset P x, ?_⟩
        change X (qCoset P ((x*i⁻¹)⁻¹*x)) ∧ Y (qCoset P ((x*j⁻¹)⁻¹*x)) ∧
          Z (qCoset P ((x*k⁻¹)⁻¹*x))
        simp [mul_assoc, hx, hy, hz]
    refine ⟨e, ?_⟩
    rintro ⟨⟨i⟩, hi⟩ ⟨⟨j⟩, hj⟩ ⟨⟨k⟩, hk⟩
    exact ⟨_, _, _, (e _ _ _).mpr ⟨1, i, j, k, hi, hj, hk, rfl, rfl, rfl⟩⟩
  · rintro G W inst P D a b c i j k x ⟨⟨v, hv, sv⟩, ⟨w, hw, sw⟩, ⟨z, hz, sz⟩⟩
    exact ⟨v, w, z, hv, hw, hz, ⟨sv, sw, sz⟩, fun _ _ _ h =>
      ⟨D.cell_disjoint h.1 sv, D.cell_disjoint h.2.1 sw, D.cell_disjoint h.2.2 sz⟩⟩
  · intro K inst
    let A : GL3 K := ⟨id, id, fun _ => rfl, fun _ => rfl, rfl,
      fun _ _ => rfl, fun _ _ => rfl⟩
    let B : GL3 K := ⟨fun v => (v.1,v.2.2,v.2.1), fun v => (v.1,v.2.2,v.2.1),
      fun _ => rfl, fun _ => rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
    let C : GL3 K := ⟨fun v => (v.2.2,v.2.1,v.1), fun v => (v.2.2,v.2.1,v.1),
      fun _ => rfl, fun _ => rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
    let p : ProjPlane K := mkP2 ⟨(1,0,0), by simp⟩
    let q : ProjPlane K := mkP2 ⟨(0,1,0), by simp⟩
    refine ⟨⟨A, B, C, ?_⟩, ⟨A, B, A, p, ⟨rfl,rfl,rfl⟩, ?_⟩,
      ⟨A, A, A, p, q, ?_, ⟨rfl,rfl,rfl⟩, ⟨rfl,rfl,rfl⟩, ?_⟩⟩
    · rintro ⟨⟨⟨x,y,z⟩, hn⟩⟩ h
      change z = 0 ∧ y = 0 ∧ x = 0 at h
      exact hn (Prod.ext h.2.2 (Prod.ext h.2.1 h.1))
    · rintro ⟨⟨⟨x,y,z⟩, hn⟩⟩ h
      change z = 0 ∧ y = 0 ∧ z = 0 at h
      symm
      apply Quot.sound
      exact ⟨x, fun hx => hn (Prod.ext hx (Prod.ext h.2.1 h.1)),
        (mul_one x).symm, h.2.1.trans (mul_zero x).symm, h.1.trans (mul_zero x).symm⟩
    · intro he
      have h : schubertLine K (actP2Inv B p) := rfl
      rw [he] at h
      exact one_ne_zero (show (1 : K) = 0 from h)
    · rintro ⟨v⟩
      exact ⟨fun h => h.1, fun h => ⟨h,h,h⟩⟩
