import OMAStatements.S_mo_315734
import Mathlib

-- Problem: mo-315734
-- Upstream: https://mathoverflow.net/questions/315734
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_315734
namespace OMA.Aux_mo_315734

noncomputable def valC (x : OMA.S_mo_315734.GaussianInt) : ℂ :=
  x.re + x.im * Complex.I

lemma faithful : Function.Injective valC := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp [valC] at hr hi
  subst c d
  rfl

lemma mulC (x y : OMA.S_mo_315734.GaussianInt) :
    valC (gmul x y) = valC x * valC y := by
  apply Complex.ext <;> simp [valC, gmul]

lemma listC (l : List OMA.S_mo_315734.GaussianInt) :
    valC (gsum l) = (l.map valC).sum := by
  induction l with
  | nil => simp [gsum, valC, gzero]
  | cons x xs ih =>
    rw [gsum, List.map_cons, List.sum_cons, ← ih]
    simp [valC, gadd]
    ring

lemma enumC (n : ℕ) (f : (Fin n → Bool) → ℂ) :
    ((allF2 n).map f).sum = ∑ x, f x := by
  induction n with
  | zero =>
    rw [Fintype.sum_unique, allF2, List.map_singleton, List.sum_singleton]
    exact congrArg f (Subsingleton.elim _ _)
  | succ n ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Bool)) f,
      Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [allF2, List.map_append, List.sum_append, List.map_map, ih]
    exact add_comm _ _

lemma formula {n : ℕ} (Q : PinMinusQuadForm n) :
    valC (gaussSum Q) = ∑ x, valC (powI (Q.q x)) := by
  unfold OMA.S_mo_315734.gaussSum
  rw [listC, List.map_map, enumC]
  rfl

lemma mult {n m : ℕ} (Q : PinMinusQuadForm n) (R : PinMinusQuadForm m) :
    gaussSum (quadDirectSum Q R) = gmul (gaussSum Q) (gaussSum R) := by
  have phase : ∀ a b, powI (z4Add a b) = gmul (powI a) (powI b) := by decide
  apply faithful
  rw [mulC, formula, formula, formula, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  let e := (Fin.appendEquiv (α := Bool) n m).symm
  exact Fintype.sum_equiv e _ _ fun x => by
    change valC (powI (z4Add (Q.q (e x).1) (R.q (e x).2))) = _
    rw [phase, mulC]

end OMA.Aux_mo_315734

theorem OMA.solution : type_of% @OMA.S_mo_315734.main := by
  refine ⟨⟨OMA.Aux_mo_315734.mult, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩,
    ⟨?_, ⟨1, 0, rfl, rfl, rfl⟩, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · refine ⟨fun _ => true, ?_, rfl⟩
    intro x
    simp [rp2Plus]
  · refine ⟨fun _ => true, ?_, rfl⟩
    intro x
    simp [kleinPlus, quadDirectSum, rp2Plus, projLeft, projRight]
  · refine ⟨fun _ => false, ?_, fun _ => rfl, rfl⟩
    intro x
    simp [torusArf1, Bool.and_comm]
  · decide
  · unfold abkCharTrivialOn
    decide
  · intro G g p
    obtain ⟨a, ha⟩ := p.surjective 1
    refine ⟨a, g.one, ?_, ha, ?_⟩
    · rw [g.mul_one, g.mul_right_inv]
      exact (g.one_mul _).symm.trans (g.mul_right_inv _ ) |>.symm
    · have h := p.map_mul g.one g.one
      rw [g.one_mul] at h
      exact (show ∀ x, x = z2Group.mul x x → x = 0 by decide) _ h
  · intro H h2 he k
    constructor
    · intro h
      have hh := h _ h2
      unfold abkCharTrivialOn at hh
      dsimp at hh
      omega
    · intro hk m hm
      obtain ⟨a, ha⟩ := hk
      obtain ⟨b, hb⟩ := he m hm
      exact ⟨a*b, by rw [ha, hb]; ring⟩
  all_goals (unfold abkCharTrivialOn; decide)
