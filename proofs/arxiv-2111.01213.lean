import OMAStatements.S_arxiv_2111_01213
import Mathlib

namespace OMA.P_arxiv_2111_01213

open OMA.S_arxiv_2111_01213

-- The point algebra consists of the relations invariant under positive affine maps.
private def pointAlgebra : Set (Rel ℚ) :=
  {R | ∀ x y s t : ℚ, 0 < s → ((x, y) ∈ R ↔ (s * x + t, s * y + t) ∈ R)}

private theorem point_finite : pointAlgebra.Finite := by
  classical
  let samples (R : pointAlgebra) : Prop × Prop × Prop :=
    ((0, 0) ∈ R.val, (0, 1) ∈ R.val, (1, 0) ∈ R.val)
  have hinj : Function.Injective samples := by
    intro R S h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg (fun x => x.2.1) h
    have h₃ := congrArg (fun x => x.2.2) h
    apply Subtype.ext
    ext p
    obtain ⟨a, b⟩ := p
    rcases lt_trichotomy a b with hab | rfl | hba
    · have hr := R.property 0 1 (b - a) a (sub_pos.mpr hab)
      have hs := S.property 0 1 (b - a) a (sub_pos.mpr hab)
      change ((0, 1) ∈ R.val) = ((0, 1) ∈ S.val) at h₂
      simp only [mul_zero, mul_one, zero_add, sub_add_cancel] at hr hs
      exact hr.symm.trans ((Iff.of_eq h₂).trans hs)
    · have hr := R.property 0 0 1 a zero_lt_one
      have hs := S.property 0 0 1 a zero_lt_one
      change ((0, 0) ∈ R.val) = ((0, 0) ∈ S.val) at h₁
      simp only [mul_zero, zero_add] at hr hs
      exact hr.symm.trans ((Iff.of_eq h₁).trans hs)
    · have hr := R.property 1 0 (a - b) b (sub_pos.mpr hba)
      have hs := S.property 1 0 (a - b) b (sub_pos.mpr hba)
      change ((1, 0) ∈ R.val) = ((1, 0) ∈ S.val) at h₃
      simp only [mul_zero, mul_one, zero_add, sub_add_cancel] at hr hs
      exact hr.symm.trans ((Iff.of_eq h₃).trans hs)
  letI := Finite.of_injective samples hinj
  exact Set.toFinite _

private theorem point_closed (sig : Set Op) : OMA.S_arxiv_2111_01213.Closed sig pointAlgebra := by
  intro op _ R hR S hS x y s t hs
  cases op with
  | empty => rfl
  | full => rfl
  | neg => exact (hR x y s t hs).not
  | join => exact or_congr (hR x y s t hs) (hS x y s t hs)
  | meet => exact and_congr (hR x y s t hs) (hS x y s t hs)
  | identity =>
    change x = y ↔ s * x + t = s * y + t
    exact ⟨fun h => by rw [h], fun h => mul_left_cancel₀ hs.ne' (add_right_cancel h)⟩
  | converse => exact hR y x s t hs
  | comp =>
    constructor
    · rintro ⟨z, hx, hy⟩
      exact ⟨s * z + t, (hR x z s t hs).mp hx, (hS z y s t hs).mp hy⟩
    · rintro ⟨z, hx, hy⟩
      let w := (z - t) / s
      have hw : s * w + t = z := by
        dsimp [w]
        field_simp <;> ring
      exact ⟨w, (hR x w s t hs).mpr (hw.symm ▸ hx),
        (hS w y s t hs).mpr (hw.symm ▸ hy)⟩

private theorem no_serial {α : Type} [Finite α] (r : α → α → Prop)
    (ht : ∀ a b c, r a b → r b c → r a c) (hi : ∀ a, ¬ r a a)
    (s : Set α) (hne : s.Nonempty) (hs : ∀ x ∈ s, ∃ y ∈ s, r y x) : False := by
  letI : IsTrans α r := ⟨ht⟩
  letI : Std.Irrefl r := ⟨hi⟩
  obtain ⟨x, hx, hminimal⟩ := (Finite.wellFounded_of_trans_of_irrefl r).has_min s hne
  obtain ⟨y, hy, hrel⟩ := hs x hx
  exact hminimal y hy hrel

private theorem apply_comp_iff {α : Type} (A B : Rel α) (x z : α) :
    (x, z) ∈ applyOp .comp A B ↔ ∃ y, (x, y) ∈ A ∧ (y, z) ∈ B := Iff.rfl

private theorem comp_trans {α : Type} (R : Rel α) (h : applyOp .comp R R = R)
    {a b c : α} (hab : (a, b) ∈ R) (hbc : (b, c) ∈ R) : (a, c) ∈ R := by
  rw [← h]
  exact ⟨b, hab, hbc⟩

private theorem no_finite_images {α : Type} [Finite α] (U L G : Rel α)
    (hne : U.Nonempty) (hUU : applyOp .comp U U = U)
    (hLL : applyOp .comp L L = L) (hGG : applyOp .comp G G = G)
    (hLG : applyOp .comp L G = U) (hGL : applyOp .comp G L = U)
    (hneg : G = Lᶜ) : False := by
  have hloops : ({x : α | (x, x) ∈ U} : Set α).Nonempty := by
    by_contra hn
    let s : Set α := {x | ∃ z, (x, z) ∈ U}
    refine no_serial (fun a b => (b, a) ∈ U)
      (fun _ _ _ ha hb => comp_trans U hUU hb ha)
      (fun x hx => hn ⟨x, hx⟩) s ?_ ?_
    · obtain ⟨⟨x, z⟩, hp⟩ := hne
      exact ⟨x, z, hp⟩
    · rintro x ⟨z, hz⟩
      rw [← hUU] at hz
      obtain ⟨y, hxy, hyz⟩ := (apply_comp_iff U U x z).mp hz
      exact ⟨y, ⟨z, hyz⟩, hxy⟩
  refine no_serial (fun a b => (b, a) ∈ L ∧ (a, b) ∈ G)
    (fun _ _ _ ha hb => ⟨comp_trans L hLL hb.1 ha.1, comp_trans G hGG ha.2 hb.2⟩)
    (fun x hx => by
      have hG := hx.2
      rw [hneg] at hG
      exact hG hx.1)
    {x | (x, x) ∈ U} hloops ?_
  intro x hx
  change (x, x) ∈ U at hx
  rw [← hLG] at hx
  obtain ⟨y, hxy, hyx⟩ := (apply_comp_iff L G x x).mp hx
  have hy : (y, y) ∈ U := by
    rw [← hGL]
    exact ⟨x, hyx, hxy⟩
  exact ⟨y, hy, hxy, hyx⟩

private theorem finite_rep_fails (sig : Set Op) (hNeg : Op.neg ∈ sig) (hComp : Op.comp ∈ sig) :
    ¬ HasFiniteRepresentation sig pointAlgebra (point_closed sig) := by
  classical
  rintro ⟨n, f, hf⟩
  let U : pointAlgebra := ⟨Set.univ, fun _ _ _ _ _ => Iff.rfl⟩
  let Z : pointAlgebra := ⟨∅, fun _ _ _ _ _ => Iff.rfl⟩
  let L : pointAlgebra := ⟨{p | p.1 ≤ p.2}, fun x y s t hs => by
    change x ≤ y ↔ s * x + t ≤ s * y + t
    rw [add_le_add_iff_right, mul_le_mul_iff_right₀ hs]⟩
  let G : pointAlgebra := ⟨L.valᶜ, point_closed sig .neg hNeg _ L.property _ L.property⟩
  have transport (a b c : pointAlgebra) (h : applyOp .comp a.val b.val = c.val) :
      applyOp .comp (f a) (f b) = f c :=
    (hf .comp hComp a b).symm.trans (congrArg f (Subtype.ext h))
  have hUZ : applyOp .comp (f U) (f Z) = f Z := transport U Z Z (by
    ext p; simp [applyOp, U, Z])
  have hne : (f U).Nonempty := by
    by_contra hn
    have hz : ¬ (f Z).Nonempty := by
      rintro ⟨⟨x, z⟩, hp⟩
      rw [← hUZ] at hp
      obtain ⟨y, hxy, _⟩ := (apply_comp_iff (f U) (f Z) x z).mp hp
      exact hn ⟨(x, y), hxy⟩
    have he : f U = f Z := (Set.not_nonempty_iff_eq_empty.mp hn).trans
      (Set.not_nonempty_iff_eq_empty.mp hz).symm
    have hc : (0, 0) ∈ U.val := Set.mem_univ _
    exact (Set.notMem_empty _) ((f.injective he) ▸ hc)
  refine no_finite_images (f U) (f L) (f G) hne (transport U U U ?_)
    (transport L L L ?_) (transport G G G ?_) (transport L G U ?_)
    (transport G L U ?_) ?_
  · ext p; obtain ⟨x, y⟩ := p
    change (∃ _ : ℚ, True ∧ True) ↔ True
    simp
  · ext p; obtain ⟨x, y⟩ := p
    change (∃ z : ℚ, x ≤ z ∧ z ≤ y) ↔ x ≤ y
    exact ⟨fun ⟨_, hz, hw⟩ => hz.trans hw, fun h => ⟨x, le_rfl, h⟩⟩
  · ext p; obtain ⟨x, y⟩ := p
    change (∃ z : ℚ, ¬ x ≤ z ∧ ¬ z ≤ y) ↔ ¬ x ≤ y
    simp only [not_le]
    exact ⟨fun ⟨_, hz, hw⟩ => hw.trans hz, fun h =>
      let ⟨z, hz, hw⟩ := exists_between h
      ⟨z, hw, hz⟩⟩
  · ext p; obtain ⟨x, y⟩ := p
    change (∃ z : ℚ, x ≤ z ∧ ¬ z ≤ y) ↔ True
    exact ⟨fun _ => trivial, fun _ => ⟨max x y + 1, by
      linarith [le_max_left x y], by linarith [le_max_right x y]⟩⟩
  · ext p; obtain ⟨x, y⟩ := p
    change (∃ z : ℚ, ¬ x ≤ z ∧ z ≤ y) ↔ True
    exact ⟨fun _ => trivial, fun _ => ⟨min x y - 1, by
      linarith [min_le_left x y], by linarith [min_le_right x y]⟩⟩
  · exact hf .neg hNeg L L

private theorem result : ∀ sig : Set Op, Op.neg ∈ sig → Op.comp ∈ sig →
    ∃ (α : Type) (A : Set (Rel α)), A.Finite ∧ A.Nonempty ∧
      ∃ closed : OMA.S_arxiv_2111_01213.Closed sig A, ¬ HasFiniteRepresentation sig A closed := by
  intro sig hNeg hComp
  exact ⟨ℚ, pointAlgebra, point_finite, ⟨Set.univ, fun _ _ _ _ _ => Iff.rfl⟩,
    point_closed sig, finite_rep_fails sig hNeg hComp⟩

end OMA.P_arxiv_2111_01213

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_01213.main := by
  exact OMA.P_arxiv_2111_01213.result
