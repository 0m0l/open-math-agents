import OMAStatements.S_mo_374486
import Mathlib

open OMA.S_mo_374486

lemma OMAaux_tr {K V E : Type} [Field K] {s t : E → V} {B : Set E} (w z : E → K) (g : V → K)
    (hg : ∀ v, g v ≠ 0) (hz : ∀ e, z e = g (t e) * w e / g (s e)) (hw : ∀ e ∈ B, w e ≠ 0)
    {u v : V} (q : Walk s t B u v) : transport z q = g v * transport w q / g u := by
  induction q with
  | nil => simp [transport, hg]
  | fwd e he p ih =>
    have h1 := hg (s e)
    simp only [transport]
    rw [ih, hz]
    field_simp [hg]
  | rev e he p ih =>
    have h1 := hg (s e)
    have h2 := hg (t e)
    have h3 := hw e he
    simp only [transport]
    rw [ih, hz]
    field_simp [hg]

lemma OMAaux_pw {K V E : Type} [Field K] {s t : E → V} (w z : E → K) (g : V → K)
    (hg : ∀ v, g v ≠ 0) (hz : ∀ e, z e = g (t e) * w e / g (s e))
    {u v : V} (q : Path s t u v) : pathWeight z q = g v * pathWeight w q / g u := by
  induction q with
  | nil => simp [pathWeight, hg]
  | snoc e p ih =>
    have h1 := hg (s e)
    simp only [pathWeight]
    rw [ih, hz]
    field_simp [hg]

theorem OMA.solution : type_of% @OMA.S_mo_374486.main := by
  intro K V E _ s t A B R w hw
  obtain ⟨h1, h2, h3⟩ := hw
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨⟨a, ha⟩, hf⟩
    classical
    refine ⟨⟨a, ha⟩, fun v => ?_⟩
    have := hf (fun x => decide (Nonempty (Walk s t B a x))) (fun e he => by
      apply decide_eq_decide.mpr
      exact ⟨fun ⟨q⟩ => ⟨Walk.fwd e he q⟩, fun ⟨q⟩ => ⟨Walk.rev e he q⟩⟩) a ha v v.2
    have ha' : Nonempty (Walk s t B a a) := ⟨Walk.nil a⟩
    exact of_decide_eq_true (this.symm.trans (decide_eq_true ha'))
  · rintro ⟨r, hr⟩
    refine ⟨⟨r.1, r.2⟩, fun f hf u hu v hv => ?_⟩
    have key : ∀ {a b : V} (q : Walk s t B a b), f a = f b := by
      intro a b q
      induction q with
      | nil => rfl
      | fwd e he p ih => exact ih.trans (hf e he)
      | rev e he p ih => exact ih.trans (hf e he).symm
    obtain ⟨qu⟩ := hr ⟨u, hu⟩
    obtain ⟨qv⟩ := hr ⟨v, hv⟩
    exact (key qu).symm.trans (key qv)
  · intro r p hp
    classical
    have hwB : ∀ e ∈ B, w e ≠ 0 := fun e he => (h1 e).2 he
    have hT : ∀ {a b : V} (q : Walk s t B a b), transport w q ≠ 0 := by
      intro a b q
      induction q with
      | nil => simp [transport]
      | fwd e he p ih =>
        simp only [transport]
        exact mul_ne_zero ih (hwB e he)
      | rev e he p ih =>
        simp only [transport]
        exact mul_ne_zero ih (inv_ne_zero (hwB e he))
    obtain ⟨g, hg, gA⟩ : ∃ g : V → K, (∀ v, g v ≠ 0) ∧
        ∀ v : A, g v = (transport w (p v))⁻¹ := by
      refine ⟨fun v => if h : v ∈ A then (transport w (p ⟨v, h⟩))⁻¹ else 1, ?_, ?_⟩
      · intro v
        dsimp only
        split
        · exact inv_ne_zero (hT _)
        · exact one_ne_zero
      · intro v
        simp only [dif_pos v.2, Subtype.coe_eta]
    have gr : g r = 1 := by
      rw [gA, hp]
      simp [transport]
    obtain ⟨z, hz⟩ : ∃ z : E → K, ∀ e, z e = g (t e) * w e / g (s e) :=
      ⟨fun e => g (t e) * w e / g (s e), fun _ => rfl⟩
    have hz0 : ∀ e, z e ≠ 0 ↔ w e ≠ 0 := by
      intro e
      simp [hz, hg]
    refine ⟨z, ⟨⟨?_, h2, ?_⟩, ⟨g, hg, hz⟩, ?_⟩, ?_⟩
    · intro e
      rw [hz0]
      exact h1 e
    · intro u hu v x hx
      have : x.sum (fun q c => c * pathWeight z q)
          = (g v / g u) * x.sum (fun q c => c * pathWeight w q) := by
        rw [Finsupp.mul_sum]
        apply Finsupp.sum_congr
        intro q _
        rw [OMAaux_pw w z g hg hz]
        ring
      rw [this, h3 u hu v x hx, mul_zero]
    · intro v
      rw [OMAaux_tr w z g hg hz hwB, gr, gA, div_one, inv_mul_cancel₀ (hT _)]
    · rintro z' ⟨_, ⟨h, hh, hz'⟩, hn⟩
      have hv : ∀ v : A, h v = h r * g v := by
        intro v
        have e1 := hn v
        rw [OMAaux_tr w z' h hh hz' hwB, div_eq_one_iff_eq (hh _)] at e1
        rw [gA, ← e1, mul_inv_cancel_right₀ (hT _)]
      funext e
      by_cases he : e ∈ B
      · have a : h (s e) = h r * g (s e) := hv ⟨s e, (h2 e he).1⟩
        have b : h (t e) = h r * g (t e) := hv ⟨t e, (h2 e he).2⟩
        rw [hz', hz, a, b]
        have := hh r
        have := hg (s e)
        field_simp
      · have : w e = 0 := by
          by_contra c
          exact he ((h1 e).1 c)
        rw [hz', hz, this]
        simp
