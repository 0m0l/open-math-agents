import OMAStatements.S_mo_306693
import Mathlib

-- Problem: mo-306693
-- Upstream: https://mathoverflow.net/questions/306693
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open CategoryTheory

namespace OMAaux

abbrev QZ : Type := ℚ ⧸ (AddSubgroup.zmultiples (1 : ℚ))

def pr : ℚ →+ QZ := QuotientAddGroup.mk' _

lemma pr_eq (a b : ℚ) : pr a = pr b ↔ ∃ z : ℤ, b = a + z := by
  unfold pr
  rw [QuotientAddGroup.mk'_eq_mk']
  constructor
  · rintro ⟨w, hw, h⟩
    obtain ⟨z, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hw
    exact ⟨z, by rw [← h]; simp⟩
  · rintro ⟨z, h⟩
    exact ⟨z, AddSubgroup.mem_zmultiples_iff.2 ⟨z, by simp⟩, h.symm⟩

def W (c : ℕ → Bool) (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range n, if c k then ((k+1).factorial : ℤ) else 0

lemma stab (c : ℕ → Bool) (q : ℚ) (n : ℕ)
    (h : ∀ k ≥ n, ∃ z : ℤ, q * ((k+1).factorial : ℚ) = z) (m : ℕ) (hm : n ≤ m) :
    pr (q * W c m) = pr (q * W c n) := by
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [← ih]
    symm
    rw [pr_eq]
    obtain ⟨z, hz⟩ := h m hm
    unfold W
    rw [Finset.sum_range_succ]
    by_cases hc : c m = true
    · exact ⟨z, by rw [← hz]; simp [hc]; ring⟩
    · exact ⟨0, by simp [hc]⟩

lemma denint (q : ℚ) (k : ℕ) (hk : k ≥ q.den) :
    ∃ z : ℤ, q * ((k+1).factorial : ℚ) = z := by
  obtain ⟨d, hd⟩ := Nat.dvd_factorial q.pos (show q.den ≤ k+1 by omega)
  refine ⟨q.num * d, ?_⟩
  rw [hd]
  push_cast
  rw [← mul_assoc, Rat.mul_den_eq_num]

def phi (c : ℕ → Bool) : ℚ →+ QZ where
  toFun q := pr (q * W c q.den)
  map_zero' := by simp
  map_add' a b := by
    have h1 := stab c a _ (denint a) (a.den + b.den + (a+b).den) (by omega)
    have h2 := stab c b _ (denint b) (a.den + b.den + (a+b).den) (by omega)
    have h3 := stab c (a+b) _ (denint (a+b)) (a.den + b.den + (a+b).den) (by omega)
    rw [← h1, ← h2, ← h3, add_mul, map_add]

lemma phi_eq (c : ℕ → Bool) (q : ℚ) (n : ℕ)
    (h : ∀ k ≥ n, ∃ z : ℤ, q * ((k+1).factorial : ℚ) = z) :
    phi c q = pr (q * W c n) := by
  change pr (q * W c q.den) = _
  rw [← stab c q n h (max n q.den) (le_max_left _ _),
    ← stab c q _ (denint q) (max n q.den) (le_max_right _ _)]

lemma phi_inj : Function.Injective phi := by
  intro c c' h
  by_contra hne
  have hex : ∃ k, c k ≠ c' k := Function.ne_iff.1 hne
  classical
  obtain ⟨k, hk, hmin⟩ : ∃ k, c k ≠ c' k ∧ ∀ j < k, c j = c' j :=
    ⟨Nat.find hex, Nat.find_spec hex, fun j hj => not_not.1 (Nat.find_min hex hj)⟩
  have hW : W c k = W c' k := by
    unfold W
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hmin j (Finset.mem_range.1 hj)]
  have hi : ∀ j ≥ k+1, ∃ z : ℤ, (1 / ((k+2).factorial : ℚ)) * ((j+1).factorial : ℚ) = z := by
    intro j hj
    obtain ⟨d, hd⟩ := Nat.factorial_dvd_factorial (show k+2 ≤ j+1 by omega)
    refine ⟨d, ?_⟩
    have : ((k+2).factorial : ℚ) ≠ 0 := by positivity
    rw [hd]; push_cast; field_simp
  have h1 := DFunLike.congr_fun h (1 / ((k+2).factorial : ℚ))
  rw [phi_eq c _ _ hi, phi_eq c' _ _ hi, pr_eq] at h1
  obtain ⟨z, hz⟩ := h1
  have e1 : W c (k+1) = W c k + if c k then ((k+1).factorial : ℤ) else 0 := by
    unfold W; rw [Finset.sum_range_succ]
  have e2 : W c' (k+1) = W c' k + if c' k then ((k+1).factorial : ℤ) else 0 := by
    unfold W; rw [Finset.sum_range_succ]
  have hf : ((k+2).factorial : ℚ) = (k+2) * ((k+1).factorial : ℚ) := by
    rw [Nat.factorial_succ (k+1)]; push_cast; ring
  have hp : ((k+1).factorial : ℚ) ≠ 0 := by positivity
  have hp2 : (k+2 : ℚ) ≠ 0 := by positivity
  rw [e1, e2, hW, hf] at hz
  have hz2 : ((W c' k + if c' k then ((k+1).factorial : ℤ) else 0 : ℤ) : ℚ)
      = ((W c' k + if c k then ((k+1).factorial : ℤ) else 0 : ℤ) : ℚ)
        + z * ((k+2) * ((k+1).factorial : ℚ)) := by
    generalize ((W c' k + if c' k then ((k+1).factorial : ℤ) else 0 : ℤ) : ℚ) = A at *
    generalize ((W c' k + if c k then ((k+1).factorial : ℤ) else 0 : ℤ) : ℚ) = B at *
    field_simp at hz
    linarith
  have key : ∃ z : ℤ, (1 : ℚ) = (k+2) * z := by
    rcases hc : c k with _ | _ <;> rcases hc' : c' k with _ | _
    · simp [hc, hc'] at hk
    · refine ⟨z, ?_⟩
      simp [hc, hc'] at hz2
      apply mul_left_cancel₀ hp
      linarith
    · refine ⟨-z, ?_⟩
      simp [hc, hc'] at hz2
      apply mul_left_cancel₀ hp
      push_cast
      linarith
    · simp [hc, hc'] at hk
  obtain ⟨y, hy⟩ := key
  have hy' : (1 : ℤ) = (k+2) * y := by exact_mod_cast hy
  have := Int.le_of_dvd one_pos ⟨y, hy'⟩
  omega

def fL : ℤ →ₗ[ℤ] ℚ where
  toFun n := (n : ℚ)
  map_add' := by simp
  map_smul' := by simp

def lin {B : Type} [AddCommGroup B] (g : ℚ →+ B) : ℚ →ₗ[ℤ] B where
  toFun := g
  map_add' := g.map_add
  map_smul' n x := map_zsmul g n x

def S : ShortComplex (ModuleCat.{0} ℤ) :=
  ShortComplex.mk (ModuleCat.ofHom fL) (ModuleCat.ofHom (lin pr)) (by
    ext
    change pr ((1 : ℤ) : ℚ) = 0
    rw [← map_zero pr, pr_eq]
    exact ⟨-1, by simp⟩)

lemma hS : S.ShortExact := by
  have hm : Mono S.f :=
    (ModuleCat.mono_iff_injective _).2 (fun a b h => Int.cast_injective (α := ℚ) h)
  have he : Epi S.g := (ModuleCat.epi_iff_surjective _).2
    (QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1 : ℚ)))
  refine ShortComplex.ShortExact.mk ?_
  rw [ShortComplex.moduleCat_exact_iff]
  intro x hx
  have hx' : pr 0 = pr x := by rw [map_zero]; exact hx.symm
  obtain ⟨z, hz⟩ := (pr_eq _ _).1 hx'
  exact ⟨z, by rw [hz, zero_add]; rfl⟩

def ph (c : ℕ → Bool) : ModuleCat.of ℤ ℚ ⟶ S.X₃ := ModuleCat.ofHom (lin (phi c))

noncomputable def F (c : ℕ → Bool) : Abelian.Ext (ModuleCat.of ℤ ℚ) (ModuleCat.of ℤ ℤ) 1 :=
  (Abelian.Ext.mk₀ (ph c)).comp hS.extClass (zero_add 1)

lemma F_eq (c c' : ℕ → Bool) (h : F c = F c') :
    ∃ r : ℚ, ∀ q : ℚ, phi c q = phi c' q + pr (q * r) := by
  have h0 : (Abelian.Ext.mk₀ (ph c) - Abelian.Ext.mk₀ (ph c')).comp hS.extClass
      (zero_add 1) = 0 := by
    rw [sub_eq_add_neg, Abelian.Ext.add_comp, Abelian.Ext.neg_comp, ← sub_eq_add_neg, sub_eq_zero]
    exact h
  obtain ⟨x, hx⟩ := Abelian.Ext.covariant_sequence_exact₃ _ hS _ (zero_add 1) h0
  obtain ⟨g, rfl⟩ := (Abelian.Ext.mk₀_bijective _ _).2 x
  rw [Abelian.Ext.mk₀_comp_mk₀, eq_sub_iff_add_eq, ← Abelian.Ext.mk₀_add] at hx
  have hx := (Abelian.Ext.mk₀_bijective _ _).1 hx
  let g' : ℚ →+ ℚ := (g.hom : ℚ →ₗ[ℤ] ℚ).toAddMonoidHom
  refine ⟨g' 1, fun q => ?_⟩
  have h2 : pr (g' q) + phi c' q = phi c q := congrArg (fun t => t.hom q) hx
  have h3 : g' q = q * g' 1 := by
    have := map_rat_smul g' q (1 : ℚ)
    simpa using this
  rw [← h2, h3, add_comm]

lemma unc : ¬ Countable (Abelian.Ext (ModuleCat.of ℤ ℚ) (ModuleCat.of ℤ ℤ) 1) := by
  intro hE
  have hfib : ∀ e, {c | F c = e}.Countable := by
    intro e
    rcases Set.eq_empty_or_nonempty {c | F c = e} with h | ⟨c0, h0⟩
    · rw [h]; exact Set.countable_empty
    · refine Set.Countable.mono
        (s₂ := ⋃ r : ℚ, {c | ∀ q : ℚ, phi c q = phi c0 q + pr (q * r)}) ?_ ?_
      · intro c hc
        exact Set.mem_iUnion.2 (F_eq c c0 (Eq.trans hc (Eq.symm h0)))
      · refine Set.countable_iUnion fun r => Set.Subsingleton.countable ?_
        intro a ha b hb
        exact phi_inj (DFunLike.ext _ _ fun q => (ha q).trans (hb q).symm)
  have hu : (Set.univ : Set (ℕ → Bool)).Countable := by
    refine (Set.countable_iUnion hfib).mono fun c _ => Set.mem_iUnion.2 ⟨F c, rfl⟩
  have : Countable (ℕ → Bool) := Set.countable_univ_iff.1 hu
  obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n, hn⟩ := hf (fun n => !(f n n))
  have := congrFun hn n
  simp at this

lemma fgc (A : Type) [AddCommGroup A] (h : AddGroup.FG A) : Countable A := by
  have : Module.Finite ℤ A := Module.Finite.iff_addGroup_fg.2 h
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' ℤ A
  exact hf.countable

lemma qfg : ¬ AddGroup.FG ℚ := by
  intro h
  have : Module.Finite ℤ ℚ := Module.Finite.iff_addGroup_fg.2 h
  have h2 : IsIntegral ℤ (1/2 : ℚ) := IsIntegral.of_finite ℤ _
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 h2
  have h3 : (y : ℚ) = 1/2 := by simpa using hy
  have h4 : (2 * y : ℚ) = 1 := by rw [h3]; norm_num
  have h5 : 2 * y = 1 := by exact_mod_cast h4
  omega

end OMAaux

theorem OMA.solution : type_of% @OMA.S_mo_306693.main := by
  refine ⟨OMAaux.unc, fun A _ ι hι => ?_, OMAaux.qfg⟩
  have h : ¬ Countable A := fun _ => OMAaux.unc hι.countable
  exact ⟨h, fun hf => h (OMAaux.fgc A hf)⟩
