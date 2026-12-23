import OMAStatements.S_mo_514849
import Mathlib.GroupTheory.SpecificGroups.Dihedral

open OMA.S_mo_514849 DihedralGroup

namespace Counter
universe u

abbrev V := ULift.{u} Bool
abbrev G : SimpleGraph V := ⊥
abbrev v : V := ⟨false⟩
abbrev a : V := ⟨true⟩
def ord (x : V) : ℕ := if x.down then 1 else 0
abbrev zeroOrd : V → ℕ := fun _ => 0

lemma pair (x y z : V) (hy : y ≠ x) (hz : z ≠ x) : y = z := by
  rcases x with ⟨_ | _⟩ <;> rcases y with ⟨_ | _⟩ <;>
    rcases z with ⟨_ | _⟩ <;> simp_all

lemma inner (o : V → ℕ) (p : PartialIndex G) (f : MulAut (GraphProduct G o))
    (hf : IsPartialConjugation G o p f) :
    f = MulAut.conj (graphGenerator G o p.1) := by
  classical
  suffices h : f.toMonoidHom = (MulAut.conj (graphGenerator G o p.1)).toMonoidHom from
    DFunLike.ext _ _ (fun x => DFunLike.congr_fun h x)
  apply PresentedGroup.ext
  intro x
  change f (graphGenerator G o x) = _
  rw [hf x]
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  split
  · rfl
  · rename_i hn
    have he : x = p.1 := by
      by_contra hx
      obtain ⟨z, hz⟩ := p.2.nonempty_supp
      exact hn ⟨z, hz, pair p.1 z x z.property.1 hx⟩
    subst x
    simp [graphGenerator, mul_assoc]

def rotations : Subgroup (DihedralGroup 3) where
  carrier := Set.range r
  one_mem' := ⟨0, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
    exact ⟨i + j, rfl⟩
  inv_mem' := by
    rintro _ ⟨i, rfl⟩
    exact ⟨-i, rfl⟩

instance : rotations.Normal where
  conj_mem := by
    rintro _ ⟨i, rfl⟩ (j | j)
    · exact ⟨_, by rw [r_mul_r, inv_r, r_mul_r]⟩
    · exact ⟨_, by rw [sr_mul_r, inv_sr, sr_mul_sr]⟩

lemma central (d : DihedralGroup 3) (hd : d * r 1 = r 1 * d) : d ∈ rotations := by
  cases d with
  | r i => exact ⟨i, rfl⟩
  | sr i =>
    rw [sr_mul_r, r_mul_sr, sr.injEq, sub_eq_add_neg] at hd
    exact absurd (add_left_cancel hd) (by decide)

def valD (x : V) : DihedralGroup 3 := if x.down then r 1 else sr 0

def evalD : GraphProduct G zeroOrd →* DihedralGroup 3 :=
  PresentedGroup.toGroup (f := valD) (by
    rintro w (⟨x, y, h, _⟩ | ⟨x, h, _⟩)
    · exact False.elim h
    · exact False.elim (Nat.lt_irrefl 0 h))

lemma eval_gen (x : V) : evalD (graphGenerator G zeroOrd x) = valD x := by
  apply PresentedGroup.toGroup.of

lemma killed : graphGenerator G.{u} ord a = 1 := by
  apply PresentedGroup.one_of_mem
  exact Or.inr ⟨a, Nat.zero_lt_one, (pow_one _).symm⟩

end Counter

open Counter

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_514849.main) := by
  intro h
  obtain ⟨A, C, hA, hC, hk⟩ := h V G ord
  let p : PartialIndex G :=
    ⟨v, SimpleGraph.connectedComponentMk _ ⟨a, by simp [outsideStar, G, a, v]⟩⟩
  have hc : C p = 1 := by
    suffices he : (C p).toMonoidHom =
        (1 : MulAut (GraphProduct G ord)).toMonoidHom from
      DFunLike.ext _ _ (fun x => DFunLike.congr_fun he x)
    apply PresentedGroup.ext
    intro x
    change C p (graphGenerator G ord x) = graphGenerator G ord x
    rw [inner ord p _ (hC p), MulAut.conj_apply]
    change graphGenerator G ord v * _ * (graphGenerator G ord v)⁻¹ = _
    rcases x with ⟨_ | _⟩
    · change graphGenerator G ord v * graphGenerator G ord v *
        (graphGenerator G ord v)⁻¹ = graphGenerator G ord v
      simp [mul_assoc]
    · change graphGenerator G ord v * graphGenerator G ord a *
        (graphGenerator G ord v)⁻¹ = graphGenerator G ord a
      rw [killed, mul_one, mul_inv_cancel]
  have hw : FreeGroup.of p ∈ (FreeGroup.lift C).ker := by
    rw [MonoidHom.mem_ker, FreeGroup.lift_apply_of, hc]
  rw [hk] at hw
  let L := FreeGroup.lift (fun q : PartialIndex G => graphGenerator G zeroOrd q.1)
  have hL : FreeGroup.lift A = MulAut.conj.comp L := by
    apply FreeGroup.ext_hom
    intro q
    simp only [MonoidHom.comp_apply, L, FreeGroup.lift_apply_of]
    exact inner zeroOrd q _ (hA q)
  let N := rotations.comap (evalD.comp L)
  have hn : FreeGroup.of p ∈ N := by
    refine Subgroup.normalClosure_le_normal (N := N) ?_ hw
    rintro w (hw' | ⟨q, hq, rfl⟩)
    · rw [SetLike.mem_coe, MonoidHom.mem_ker, hL, MonoidHom.comp_apply] at hw'
      apply central
      change evalD (L w) * r 1 = r 1 * evalD (L w)
      have he := DFunLike.congr_fun hw' (graphGenerator G zeroOrd a)
      rw [MulAut.conj_apply, MulAut.one_apply, mul_inv_eq_iff_eq_mul] at he
      have hd := congrArg evalD he
      rw [map_mul, map_mul, eval_gen] at hd
      exact hd
    · change evalD (L (FreeGroup.of q ^ ord q.1)) ∈ rotations
      rw [map_pow, map_pow]
      apply Subgroup.pow_mem
      simp only [L, FreeGroup.lift_apply_of, eval_gen]
      have ht : q.1.down = true := by
        by_contra ht
        simp [ord, ht] at hq
      exact ⟨1, by simp [valD, ht]⟩
  change evalD (L (FreeGroup.of p)) ∈ rotations at hn
  simp only [L, FreeGroup.lift_apply_of, eval_gen] at hn
  change sr (0 : ZMod 3) ∈ Set.range (@r 3) at hn
  obtain ⟨i, hi⟩ := hn
  cases hi
