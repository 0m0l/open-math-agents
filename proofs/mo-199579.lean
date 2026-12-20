import OMAStatements.S_mo_199579

open OMA.S_mo_199579
open Set
open scoped BigOperators

namespace OMA.P_mo_199579

lemma liftedCells_eq_profile {n d : ℕ} (p : Fin n → Heights d) (w : Heights n) :
    liftedCells p w = supportProfile (LinearMap.range (evaluate p)) w := by
  ext S
  constructor
  · rintro ⟨a, ha, hS⟩
    exact ⟨evaluate p a, ⟨a, rfl⟩, ha, hS⟩
  · rintro ⟨_, ⟨a, rfl⟩, ha, hS⟩
    exact ⟨a, ha, hS⟩

lemma profile_add {n : ℕ} (L : Submodule ℝ (Heights n)) (u x : Heights n) (hx : x ∈ L) :
    supportProfile L (u + x) = supportProfile L u := by
  ext S
  constructor
  · rintro ⟨a, ha, hle, heq⟩
    refine ⟨a - x, L.sub_mem ha hx, ?_, ?_⟩
    · intro i
      exact sub_le_iff_le_add.mpr (hle i)
    · intro i
      exact (sub_eq_iff_eq_add).trans (heq i)
  · rintro ⟨a, ha, hle, heq⟩
    refine ⟨a + x, L.add_mem ha hx, ?_, ?_⟩
    · intro i
      exact add_le_add_left (hle i) (x i)
    · intro i
      exact (add_left_inj (a := x i)).trans (heq i)

lemma profile_smul {n : ℕ} (L : Submodule ℝ (Heights n)) (u : Heights n)
    {t : ℝ} (ht : 0 < t) :
    supportProfile L (t • u) = supportProfile L u := by
  ext S
  constructor
  · rintro ⟨a, ha, hle, heq⟩
    let b : Heights n := t⁻¹ • a
    have hb (i : Fin n) : t * b i = a i := by
      change t * (t⁻¹ * a i) = a i
      rw [← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
    refine ⟨b, L.smul_mem _ ha, ?_, ?_⟩
    · intro i
      have h : a i ≤ t * u i := hle i
      rw [← hb i] at h
      exact (mul_le_mul_iff_of_pos_left ht).mp h
    · intro i
      have h : a i = t * u i ↔ i ∈ S := heq i
      rw [← hb i] at h
      exact ⟨fun e => h.mp (congrArg (t * ·) e), fun hi => mul_left_cancel₀ ht.ne' (h.mpr hi)⟩
  · rintro ⟨a, ha, hle, heq⟩
    refine ⟨t • a, L.smul_mem t ha, ?_, ?_⟩
    · intro i
      exact (mul_le_mul_iff_of_pos_left ht).mpr (hle i)
    · intro i
      exact ⟨fun e => (heq i).mp (mul_left_cancel₀ ht.ne' e),
        fun hi => congrArg (t * ·) ((heq i).mpr hi)⟩

lemma profile_zero_class {n : ℕ} (L : Submodule ℝ (Heights n)) :
    {v | supportProfile L v = supportProfile L 0} = (L : Set (Heights n)) := by
  ext x
  constructor
  · intro hx
    have h : (univ : Set (Fin n)) ∈ supportProfile L 0 :=
      ⟨0, L.zero_mem, fun _ => le_rfl, fun _ => iff_of_true rfl (mem_univ _)⟩
    rw [← hx] at h
    obtain ⟨a, ha, _, heq⟩ := h
    have e : a = x := funext fun i => (heq i).mpr (mem_univ i)
    exact e ▸ ha
  · intro hx
    simpa using profile_add L 0 x hx

lemma intersection_profile_cones {n : ℕ} (L : Submodule ℝ (Heights n)) :
    (L : Set (Heights n)) =
      ⋂₀ range (fun w => closure {v | supportProfile L v = supportProfile L w}) := by
  ext x
  constructor
  · intro hx
    apply mem_sInter.mpr
    rintro C ⟨u, rfl⟩
    let f : ℝ → Heights n := fun t => t • u + x
    have hcont : Continuous f := by unfold f; fun_prop
    have hzero : (0 : ℝ) ∈ closure (Ioi 0) := by rw [closure_Ioi]; exact le_rfl (a := (0 : ℝ))
    have hlim : x ∈ closure (f '' Ioi 0) := by
      have h := image_closure_subset_closure_image hcont (mem_image_of_mem f hzero)
      simpa [f] using h
    refine closure_mono ?_ hlim
    rintro _ ⟨t, ht, rfl⟩
    exact (profile_add L (t • u) x hx).trans (profile_smul L u ht)
  · intro hx
    have h := mem_sInter.mp hx _ (mem_range_self (0 : Heights n))
    simpa only [profile_zero_class, L.closed_of_finiteDimensional.closure_eq] using h

lemma realize_submodule {n d : ℕ} (L : Submodule ℝ (Heights n))
    (hdim : Module.finrank ℝ L = d) :
    ∃ p : Fin n → Heights d, Function.Injective (evaluate p) ∧
      LinearMap.range (evaluate p) = L := by
  let b := Module.finBasisOfFinrankEq ℝ L hdim
  let p : Fin n → Heights d := fun i j => (b j).val i
  have he (a : Heights d) :
      evaluate p a = (b.equivFun.symm a : L).val := by
    have hb := b.sum_equivFun (b.equivFun.symm a)
    rw [LinearEquiv.apply_symm_apply] at hb
    funext i
    have hi := congrArg (fun l : L => l.val i) hb
    change (∑ j, a j * (b j).val i) = _
    simpa using hi
  refine ⟨p, ?_, ?_⟩
  · intro a c h
    apply b.equivFun.symm.injective
    apply Subtype.ext
    simpa only [← he] using h
  · ext a
    constructor
    · rintro ⟨c, rfl⟩
      rw [he]
      exact (b.equivFun.symm c).property
    · intro ha
      exact ⟨b.equivFun ⟨a, ha⟩, by simp [he]⟩

end OMA.P_mo_199579

open OMA.P_mo_199579

theorem OMA.solution : type_of% @OMA.S_mo_199579.main := by
  intro n d hn hd F hF
  constructor
  · rintro ⟨p, ⟨hinj, ⟨a, ha⟩, hvert⟩, rfl⟩
    let L := LinearMap.range (evaluate p)
    have hp (w : Heights n) : liftedCells p w = supportProfile L w :=
      liftedCells_eq_profile p w
    have hfan : secondaryFan p =
        range (fun w => closure {v | supportProfile L v = supportProfile L w}) := by
      simp only [secondaryFan, hp]
    refine ⟨L, hfan ▸ intersection_profile_cones L, ?_, ?_, ?_, hfan⟩
    · simpa [L] using LinearMap.finrank_range_of_inj hinj
    · exact ⟨a, funext ha⟩
    · intro i
      obtain ⟨c, hc⟩ := hvert i
      exact ⟨evaluate p c, ⟨c, rfl⟩, hc⟩
  · rintro ⟨L, hL, hr, hone, hvert, hfan⟩
    obtain ⟨p, hinj, hp⟩ := realize_submodule L hr
    have hprofile (w : Heights n) : liftedCells p w = supportProfile L w := by
      rw [liftedCells_eq_profile, hp]
    refine ⟨p, ⟨hinj, ?_, ?_⟩, ?_⟩
    · rw [← hp] at hone
      obtain ⟨a, ha⟩ := hone
      exact ⟨a, fun i => congrFun ha i⟩
    · intro i
      obtain ⟨a, ha, hlt⟩ := hvert i
      rw [← hp] at ha
      obtain ⟨c, rfl⟩ := ha
      exact ⟨c, hlt⟩
    · simpa only [secondaryFan, hprofile] using hfan
