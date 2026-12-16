import OMAStatements.S_mo_391421
import Mathlib
-- Credit: @pankajarm

namespace OMA.X209W8B

open OMA.S_mo_391421

universe u

theorem inv_inv' (G : LieGroupData.{u}) (g : G.Carrier) : G.inv (G.inv g) = g := by
  calc G.inv (G.inv g) = G.mul (G.inv (G.inv g)) G.one := (G.mul_one _).symm
    _ = G.mul (G.inv (G.inv g)) (G.mul (G.inv g) g) := by rw [G.mul_left_inv]
    _ = G.mul (G.mul (G.inv (G.inv g)) (G.inv g)) g := (G.mul_assoc _ _ _).symm
    _ = g := by rw [G.mul_left_inv, G.one_mul]

theorem neg_unique' (G : LieGroupData.{u}) (a b : G.Alg) (h : G.algAdd a b = G.algZero) :
    b = G.algNeg a := by
  calc b = G.algAdd b G.algZero := (G.algAdd_zero _).symm
    _ = G.algAdd b (G.algAdd a (G.algNeg a)) := by rw [G.algAdd_right_neg]
    _ = G.algAdd (G.algAdd b a) (G.algNeg a) := (G.algAdd_assoc _ _ _).symm
    _ = G.algNeg a := by rw [G.algAdd_comm b a, h, G.algZero_add]

theorem swap4 (G : LieGroupData.{u}) (a b c d : G.Alg) :
    G.algAdd (G.algAdd a b) (G.algAdd c d) = G.algAdd (G.algAdd a c) (G.algAdd b d) := by
  rw [G.algAdd_assoc, ← G.algAdd_assoc b c d, G.algAdd_comm b c, G.algAdd_assoc c b d,
    ← G.algAdd_assoc a c]

theorem neg_add' (G : LieGroupData.{u}) (a b : G.Alg) :
    G.algNeg (G.algAdd a b) = G.algAdd (G.algNeg a) (G.algNeg b) := by
  symm; apply neg_unique'
  rw [swap4, G.algAdd_right_neg, G.algAdd_right_neg, G.algAdd_zero]

theorem add_neg_cancel' (G : LieGroupData.{u}) (a b : G.Alg) :
    G.algAdd (G.algAdd a b) (G.algNeg b) = a := by
  rw [G.algAdd_assoc, G.algAdd_right_neg, G.algAdd_zero]

section
variable {G H : LieGroupData.{u}} (P : PrincipalBundle G) (EQ : EquivariantPrincipalBundle G H)
  (ωP : PrincipalConnection P) (ωQ : PrincipalConnection EQ.Q)

def rawForm (r : RawAssocTan P EQ) : H.Alg :=
  ωQ.form r.q (EQ.Q.space.tAdd r.vq (EQ.fundG r.q (ωP.form r.p r.vp)))

theorem rawForm_fundG (q : EQ.Q.space.Pt) (ξ : G.Alg) (v : EQ.Q.space.Tan q) :
    ωQ.form q (EQ.Q.space.tAdd v (EQ.fundG q ξ)) =
      H.algAdd (ωQ.form q v) (ωQ.form q (EQ.fundG q ξ)) := ωQ.form_add _ _ _

theorem rawForm_resp (hinv : IsGInvariantConnection EQ ωQ) (r s : RawAssocTan P EQ)
    (h : AssocTanRel P EQ r s) : rawForm P EQ ωP ωQ r = rawForm P EQ ωP ωQ s := by
  obtain ⟨p, q, vp, vq⟩ := r
  cases h with
  | diag g =>
    simp only [rawForm]
    rw [ωP.form_equiv, inv_inv', ← EQ.dActG_fundG, ωQ.form_add, ωQ.form_add, hinv, hinv]
  | orbit ξ =>
    simp only [rawForm]
    rw [ωP.form_add, ωP.form_neg, ωP.form_fund, EQ.fundG_add, EQ.fundG_neg, ωQ.form_add,
      ωQ.form_add, ωQ.form_add]
    simp only [ωQ.form_add, ωQ.form_neg]
    rw [swap4 H, H.algAdd_right_neg, H.algAdd_zero]

def tForm (hinv : IsGInvariantConnection EQ ωQ) : AssocTan P EQ → H.Alg :=
  Quot.lift (rawForm P EQ ωP ωQ) (rawForm_resp P EQ ωP ωQ hinv)

theorem fundG_zero_form (q : EQ.Q.space.Pt) :
    ωQ.form q (EQ.fundG q G.algZero) = H.algZero := by
  rw [EQ.fundG_zero, ωQ.form_zero]

def tConn (hinv : IsGInvariantConnection EQ ωQ) : AssocPrincipalConnection P EQ where
  form := tForm P EQ ωP ωQ hinv
  form_zero := by
    intro p q
    show ωQ.form q (EQ.Q.space.tAdd _ (EQ.fundG q (ωP.form p (P.space.tZero p)))) = _
    rw [ωP.form_zero, ωQ.form_add, fundG_zero_form, ωQ.form_zero, H.algAdd_zero]
  form_add := by
    intro p q vp₁ vp₂ vq₁ vq₂
    show ωQ.form q (EQ.Q.space.tAdd _ (EQ.fundG q (ωP.form p (P.space.tAdd vp₁ vp₂)))) =
      H.algAdd (ωQ.form q (EQ.Q.space.tAdd vq₁ (EQ.fundG q (ωP.form p vp₁))))
        (ωQ.form q (EQ.Q.space.tAdd vq₂ (EQ.fundG q (ωP.form p vp₂))))
    rw [ωP.form_add, EQ.fundG_add, ωQ.form_add, ωQ.form_add, ωQ.form_add, ωQ.form_add,
      ωQ.form_add, swap4]
  form_neg := by
    intro p q vp vq
    show ωQ.form q (EQ.Q.space.tAdd _ (EQ.fundG q (ωP.form p (P.space.tNeg vp)))) =
      H.algNeg (ωQ.form q (EQ.Q.space.tAdd vq (EQ.fundG q (ωP.form p vp))))
    rw [ωP.form_neg, EQ.fundG_neg, ωQ.form_add, ωQ.form_add, ωQ.form_neg, ωQ.form_neg,
      neg_add']
  form_equiv := by
    intro τ h
    induction τ using Quot.ind with
    | mk r =>
    obtain ⟨p, q, vp, vq⟩ := r
    show ωQ.form (EQ.Q.act q h)
        (EQ.Q.space.tAdd (EQ.Q.dAct h vq) (EQ.fundG (EQ.Q.act q h) (ωP.form p vp))) =
      H.Ad (H.inv h) (ωQ.form q (EQ.Q.space.tAdd vq (EQ.fundG q (ωP.form p vp))))
    rw [← EQ.dActH_fundG, ωQ.form_add, ωQ.form_add, ωQ.form_equiv, ωQ.form_equiv, H.ad_add]
  form_fund := by
    intro x ζ
    induction x using Quot.ind with
    | mk pq =>
    obtain ⟨p, q⟩ := pq
    show ωQ.form q (EQ.Q.space.tAdd _ (EQ.fundG q (ωP.form p (P.space.tZero p)))) = ζ
    rw [ωP.form_zero, ωQ.form_add, fundG_zero_form, ωQ.form_fund, H.algAdd_zero]

theorem conn_ext (ω₁ ω₂ : AssocPrincipalConnection P EQ) (h : ω₁.form = ω₂.form) :
    ω₁ = ω₂ := by
  cases ω₁; cases ω₂; cases h; rfl

end

theorem solve391421 :
    ∀ (G H : LieGroupData.{u}) (P : PrincipalBundle G)
      (EQ : EquivariantPrincipalBundle G H)
      (ωP : PrincipalConnection P) (ωQ : PrincipalConnection EQ.Q),
      IsGInvariantConnection EQ ωQ →
      (∀ x : AssocTotal P EQ, assocActH P EQ x H.one = x) ∧
      (∀ (x : AssocTotal P EQ) (h₁ h₂ : H.Carrier),
        assocActH P EQ (assocActH P EQ x h₁) h₂ = assocActH P EQ x (H.mul h₁ h₂)) ∧
      (∀ (x : AssocTotal P EQ) (h : H.Carrier),
        assocProj P EQ (assocActH P EQ x h) = assocProj P EQ x) ∧
      (∃ ω : AssocPrincipalConnection P EQ,
        (∀ p q vp vq, ωP.form p vp = G.algZero →
          ω.form (assocTanMk P EQ p q vp vq) = ωQ.form q vq) ∧
        (∀ ω' : AssocPrincipalConnection P EQ,
          (∀ p q vp vq, ωP.form p vp = G.algZero →
            ω'.form (assocTanMk P EQ p q vp vq) = ωQ.form q vq) →
          ω' = ω)) := by
  intro G H P EQ ωP ωQ hinv
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    induction x using Quot.ind with
    | mk pq =>
    show Quot.mk _ (pq.1, EQ.Q.act pq.2 H.one) = _
    rw [EQ.Q.act_one]
  · intro x h₁ h₂
    induction x using Quot.ind with
    | mk pq =>
    show Quot.mk _ (pq.1, EQ.Q.act (EQ.Q.act pq.2 h₁) h₂) = Quot.mk _ (pq.1, EQ.Q.act pq.2 _)
    rw [EQ.Q.act_mul]
  · intro x h
    induction x using Quot.ind with
    | mk pq =>
    show Quot.mk _ (pq.1, EQ.proj (EQ.Q.act pq.2 h)) = Quot.mk _ (pq.1, EQ.proj pq.2)
    rw [EQ.proj_actH]
  · refine ⟨tConn P EQ ωP ωQ hinv, ?_, ?_⟩
    · intro p q vp vq hp
      show ωQ.form q (EQ.Q.space.tAdd vq (EQ.fundG q (ωP.form p vp))) = _
      rw [hp, ωQ.form_add, fundG_zero_form, H.algAdd_zero]
    · intro ω' hω'
      apply conn_ext
      funext τ
      induction τ using Quot.ind with
      | mk r =>
      obtain ⟨p, q, vp, vq⟩ := r
      have hrel := Quot.sound (AssocTanRel.orbit (P := P) (EQ := EQ) ⟨p, q, vp, vq⟩
        (ωP.form p vp))
      show ω'.form (Quot.mk _ ⟨p, q, vp, vq⟩) =
        ωQ.form q (EQ.Q.space.tAdd vq (EQ.fundG q (ωP.form p vp)))
      rw [hrel]
      apply hω'
      rw [ωP.form_add, ωP.form_neg, ωP.form_fund, G.algAdd_right_neg]

end OMA.X209W8B

theorem OMA.solution : type_of% @OMA.S_mo_391421.main := @OMA.X209W8B.solve391421
