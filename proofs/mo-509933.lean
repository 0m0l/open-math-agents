import OMAStatements.S_mo_509933
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Ring.Action.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card

open OMA.S_mo_509933

theorem OMA.solution : type_of% @OMA.S_mo_509933.main := by
  intro k G A _ _ _ _ _ _ _ _ c hc
  dsimp only
  have hc' : (Fintype.card G : k) * c = 1 := mul_comm c _ ▸ hc
  have hsmul_sum_k : ∀ (r : k) (s : Finset G) (f : G → A),
      r • (∑ g ∈ s, f g) = ∑ g ∈ s, r • f g := by
    intro r s f
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s has ih => rw [Finset.sum_cons, smul_add, ih, Finset.sum_cons]
  have hsmul_sum_G : ∀ (h : G) (s : Finset G) (f : G → A),
      h • (∑ g ∈ s, f g) = ∑ g ∈ s, h • f g := by
    intro h s f
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s has ih => rw [Finset.sum_cons, smul_add, ih, Finset.sum_cons]
  have hcard_smul : ∀ a : A, ∑ _g : G, c • a = a := by
    intro a
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k, smul_smul, hc', one_smul]
  have hmul_const : ∀ (a b : A), (∀ g : G, g • b = b) →
      skewMul (fun _ : G => c • a) (fun _ : G => c • b) = fun _ : G => c • (a * b) := by
    intro a b hb
    funext x
    unfold skewMul
    have hterm : ∀ g : G, (c • a) * (g • (c • b)) = c • (c • (a * b)) := by
      intro g
      rw [smul_comm g c b, hb g, smul_mul_smul_comm, smul_smul]
    simp_rw [hterm]
    exact hcard_smul (c • (a * b))
  have hee : skewMul (reynoldsElem (G := G) (A := A) c) (reynoldsElem c) = reynoldsElem c := by
    unfold reynoldsElem
    have h := hmul_const (1 : A) (1 : A) (fun g => smul_one g)
    simpa only [mul_one] using h
  have hcorner_right : ∀ x : G → A, skewMul x (reynoldsElem c) = fun _ => c • (∑ g : G, x g) := by
    intro x
    funext y
    unfold skewMul reynoldsElem
    have hterm : ∀ g : G, x g * (g • (c • (1 : A))) = c • x g := by
      intro g
      rw [smul_comm g c (1 : A), smul_one, mul_smul_comm, mul_one]
    simp_rw [hterm]
    exact (hsmul_sum_k c Finset.univ x).symm
  have hcorner_left : ∀ (y : A),
      skewMul (reynoldsElem (G := G) c) (fun _ : G => y) = fun _ => c • (∑ g : G, g • y) := by
    intro y
    funext x
    unfold skewMul reynoldsElem
    have hterm : ∀ g : G, (c • (1 : A)) * (g • y) = c • (g • y) := by
      intro g
      rw [smul_mul_assoc, one_mul]
    simp_rw [hterm]
    exact (hsmul_sum_k c Finset.univ (fun g => g • y)).symm
  refine ⟨hee, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    constructor
    · funext x
      unfold skewMul skewEmbed reynoldsElem
      rw [Finset.sum_eq_single (1 : G)]
      · simp [smul_comm, smul_one]
      · intro g _ hne; simp [hne]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · funext x
      unfold skewMul skewEmbed reynoldsElem
      rw [Finset.sum_eq_single x]
      · simp [ha x]
      · intro g _ hne
        have hinv : g⁻¹ * x ≠ 1 := fun h => hne (inv_mul_eq_one.mp h)
        simp [hinv]
      · intro h; exact False.elim (h (Finset.mem_univ _))
  · intro a ha
    refine ⟨?_, ?_⟩
    · unfold reynoldsElem
      have h := hmul_const (1 : A) a ha
      simpa only [one_mul] using h
    · unfold reynoldsElem
      have h := hmul_const a (1 : A) (fun g => smul_one g)
      simpa only [mul_one] using h
  · rintro x ⟨hl, hr⟩ h
    have hx_const : x = fun _ => c • (∑ g : G, x g) := hr.symm.trans (hcorner_right x)
    have hsum_inv : ∀ y : A, h • (∑ g : G, g • y) = ∑ g : G, g • y := by
      intro y
      rw [hsmul_sum_G]
      refine Finset.sum_equiv (Equiv.mulLeft h) (by simp) ?_
      intro g _
      simp [mul_smul]
    have hval : c • (∑ g : G, x g) = c • (∑ g : G, g • (c • (∑ g' : G, x g'))) := by
      have h1 : skewMul (reynoldsElem (G := G) c) x =
          fun _ => c • (∑ g : G, g • (c • (∑ g' : G, x g'))) := by
        conv_lhs => rw [hx_const]
        exact hcorner_left _
      have h2 := congrFun (hl.symm.trans h1) (1 : G)
      have h3 := congrFun hx_const (1 : G)
      exact h3.symm.trans h2
    have hx_eq : ∑ g : G, x g = (Fintype.card G : k) • (c • (∑ g : G, x g)) := by
      rw [smul_smul, hc', one_smul]
    rw [hx_eq, hval, smul_comm h (Fintype.card G : k), smul_comm h c, hsum_inv]
  · intro a _
    exact hcard_smul a
  · rintro x ⟨_, hr⟩
    exact (hcorner_right x).symm.trans hr
  · funext _; simp
  · rfl
  · intro a b; funext _; simp [smul_add]
  · intro r a; funext _; exact smul_comm c r a
  · intro a _ b hb
    exact hmul_const a b hb
