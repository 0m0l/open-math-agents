import OMAStatements.S_mo_335719
import Mathlib

-- Problem: mo-335719
-- Upstream: https://mathoverflow.net/questions/335719
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_335719
open OMA.S_mo_335719

lemma transport {H : FiniteLengthHeart} {M N : H.Obj} {l}
    (h : CompSeries H M l) (e : H.Iso M N) : CompSeries H N l := by
  cases h with
  | nil z => exact .nil (H.isZero_iso e z)
  | cons s a c => exact .cons s (H.ses_iso (H.iso_refl _) e (H.iso_refl _) a) c

lemma simple {D : PerverseDerived} {K S} (p : IsPervSubquot D K S) :
    IsSimple D.heart S := by
  obtain ⟨_, l, c, T, m, e⟩ := p
  have aux : ∀ {M l}, CompSeries D.heart M l → List.Mem T l → IsSimple D.heart T := by
    intro M l h
    induction h with
    | nil => intro a; cases a
    | cons s _ _ ih =>
      intro a
      cases a with
      | head => exact s
      | tail _ b => exact ih b
  have t := aux c m
  exact ⟨fun z => t.1 (D.heart.isZero_iso (D.heart.iso_symm e) z),
    fun A B h => t.2 A B (D.heart.ses_iso (D.heart.iso_refl _)
      (D.heart.iso_symm e) (D.heart.iso_refl _) h)⟩

variable {X Y : PerverseDerived} (R : OpenRestriction X Y)

lemma mapped {M l} (c : CompSeries X.heart M l) :
    ∃ r, CompSeries Y.heart (R.jStar M) r ∧
      (∀ S, List.Mem S l → ¬ Y.heart.IsZero (R.jStar S) → List.Mem (R.jStar S) r) ∧
      (∀ T, List.Mem T r → ∃ S, List.Mem S l ∧ ¬ R.SupportedOnComplement S ∧ R.jStar S = T) := by
  have zero := fun A z => (R.zero_iff_supp A).2 (R.supp_of_zero A z)
  induction c with
  | nil z =>
    refine ⟨[], .nil (zero _ z), ?_, ?_⟩ <;> intro _ m <;> cases m
  | @cons A M S l s a _ ih =>
    obtain ⟨r, cr, f, g⟩ := ih
    have back : ∀ T, List.Mem T r → ∃ B, List.Mem B (S :: l) ∧
        ¬ R.SupportedOnComplement B ∧ R.jStar B = T := by
      intro T m
      obtain ⟨B, b, n, e⟩ := g T m
      exact ⟨B, .tail _ b, n, e⟩
    by_cases z : Y.heart.IsZero (R.jStar S)
    · refine ⟨r, transport cr (Y.heart.ses_zero_right (R.exact a) z), ?_, back⟩
      intro B m n
      cases m with
      | head => exact (n z).elim
      | tail _ b => exact f _ b n
    · have ss : IsSimple Y.heart (R.jStar S) := by
        refine ⟨z, ?_⟩
        intro B C h
        obtain ⟨U, V, d, u, v⟩ := R.lift_ses S B C h
        exact (s.2 U V d).imp (fun w => Y.heart.isZero_iso u (zero _ w))
          (fun w => Y.heart.isZero_iso v (zero _ w))
      refine ⟨_ , .cons ss (R.exact a) cr, ?_, ?_⟩
      · intro B m n
        cases m with
        | head => exact .head _
        | tail _ b => exact .tail _ (f _ b n)
      · intro T m
        cases m with
        | head => exact ⟨S, .head _, fun h => z ((R.zero_iff_supp S).2 h), rfl⟩
        | tail _ b => exact back _ b

lemma forward {K S} (p : IsPervSubquot X K S) (n : ¬ R.SupportedOnComplement S) :
    IsPervSubquot Y (R.jStarD K) (R.jStar S) := by
  obtain ⟨k, l, c, T, m, e⟩ := p
  obtain ⟨r, d, f, _⟩ := mapped R c
  exact ⟨k, r, transport d (R.t_exact k K), _, f T m
    (fun z => n ((R.zero_iff_supp S).1 (Y.heart.isZero_iso (R.map_iso e) z))), R.map_iso e⟩

lemma backward {K T} (p : IsPervSubquot Y (R.jStarD K) T) :
    ∃ S, IsPervSubquot X K S ∧ ¬ R.SupportedOnComplement S ∧ Y.heart.Iso (R.jStar S) T := by
  obtain ⟨k, l, c, h⟩ := p
  obtain ⟨a, b⟩ := X.finiteLength.1 (X.pH k K)
  obtain ⟨r, d, _, g⟩ := mapped R b
  obtain ⟨U, m, e⟩ := (Y.finiteLength.2 _ l r c (transport d (R.t_exact k K)) T).1 h
  obtain ⟨S, s, n, rfl⟩ := g U m
  exact ⟨S, ⟨k, a, b, S, s, X.heart.iso_refl _⟩, n, e⟩

def restriction (F : FourierTransform X Y) : OpenRestriction X Y where
  SupportedOnComplement := X.heart.IsZero
  jStarD := F.F_D
  jStar := F.F
  t_exact := F.t_exact
  map_iso := F.F_iso
  exact := F.F_exact
  zero_iff_supp M := ⟨fun z => X.heart.isZero_iso (F.Finv_F M) (F.Finv_zero _ z), F.F_zero M⟩
  supp_of_zero _ := id
  lift_ses M A C h := ⟨_, _, X.heart.ses_iso (X.heart.iso_refl _) (F.Finv_F M)
    (X.heart.iso_refl _) (F.Finv_exact h), F.F_Finv A, F.F_Finv C⟩
  ic_unique A B _ _ _ _ e := X.heart.iso_trans (X.heart.iso_symm (F.Finv_F A))
    (X.heart.iso_trans (F.Finv_iso e) (F.Finv_F B))

end OMA.Aux_mo_335719

open OMA.Aux_mo_335719

theorem OMA.solution : type_of% @OMA.S_mo_335719.main := by
  constructor
  · intro X Y R K
    exact ⟨fun S _ => R.zero_iff_supp S, fun _ => forward R, fun _ => backward R,
      fun A B a b u v => ⟨R.ic_unique A B (simple a) (simple b) u v, R.map_iso⟩⟩
  · intro X Y F K
    let R := restriction F
    refine ⟨fun _ h => forward R h (simple h).1, ?_, ?_⟩
    · intro T h
      obtain ⟨S, s, _, e⟩ := backward R (K := K) h
      exact ⟨S, s, e⟩
    · intro A B a b
      exact ⟨R.ic_unique A B (simple a) (simple b) (simple a).1 (simple b).1, F.F_iso⟩
