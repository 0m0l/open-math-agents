import OMAStatements.S_mo_44530
import Mathlib

namespace OMA.P_mo_44530

open OMA.S_mo_44530
open Classical

variable {d : ℕ}

private noncomputable def letters (test : DeckPerm d → Prop) (c : Multiset ℕ) : Finset (DeckPerm d) :=
  Finset.univ.filter fun g => g.cycleType = c ∧ test g

private noncomputable def paths (test : DeckPerm d → Prop) :
    Passport → DeckPerm d → Finset (Finset (Fin d)) → Finset (List (DeckPerm d))
  | [], u, rem => if u = 1 ∧ rem = ∅ then {[]} else ∅
  | c :: cs, u, rem => (letters test c).biUnion fun g =>
      (paths test cs (u*g) (rem.filter (preserves g))).image (List.cons g)

private lemma cuts_cons (rem : Finset (Finset (Fin d))) (g : DeckPerm d) (w : List (DeckPerm d)) :
    killsCuts (rem.filter (preserves g)) w ↔ killsCuts rem (g :: w) := by
  simp only [killsCuts, Finset.mem_filter, List.forall_mem_cons]
  grind

private lemma paths_spec (test : DeckPerm d → Prop) (p : Passport)
    (u : DeckPerm d) (rem : Finset (Finset (Fin d))) (w : List (DeckPerm d)) :
    w ∈ paths test p u rem ↔ w.map Equiv.Perm.cycleType = p ∧
      u * w.prod = 1 ∧ killsCuts rem w ∧ ∀ g ∈ w, test g := by
  induction p generalizing u rem w with
  | nil =>
    cases w with
    | nil =>
      rw [paths]
      split <;> simp_all [killsCuts, Finset.eq_empty_iff_forall_notMem]
    | cons g w => simp [paths, apply_ite (fun s => g :: w ∈ s)]
  | cons c cs ih =>
    cases w with
    | nil => simp [paths]
    | cons g w =>
      simp only [paths, Finset.mem_biUnion, Finset.mem_image, List.cons.injEq]
      constructor
      · rintro ⟨b,hb,v,hv,rfl,rfl⟩
        have ⟨hc,ht⟩ := (Finset.mem_filter.mp hb).2
        obtain ⟨hp,hm,hk,hw⟩ := (ih _ _ _).mp hv
        exact ⟨by simp [hc,hp], by simpa [mul_assoc] using hm,
          (cuts_cons _ _ _).mp hk, List.forall_mem_cons.mpr ⟨ht,hw⟩⟩
      · rintro ⟨hp,hm,hk,hw⟩
        obtain ⟨hc,hp⟩ := List.cons.inj hp
        obtain ⟨ht,hw⟩ := List.forall_mem_cons.mp hw
        refine ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc,ht⟩,w,?_,rfl,rfl⟩
        exact (ih _ _ _).mpr ⟨hp,by simpa [mul_assoc] using hm,(cuts_cons _ _ _).mpr hk,hw⟩

private lemma paths_count (z : DeckPerm d) (p : Passport) (u : DeckPerm d)
    (rem : Finset (Finset (Fin d))) :
    (paths (Commute z) p u rem).card = transfer z p u rem := by
  induction p generalizing u rem with
  | nil => by_cases h : u = 1 ∧ rem = ∅ <;> simp [paths,transfer,h]
  | cons c cs ih =>
    classical
    rw [paths, Finset.card_biUnion]
    · unfold transfer
      apply Finset.sum_congr (by ext a; simp [letters])
      intro g _
      rw [Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2), ih]
    · intro a ha b hb hab
      refine Finset.disjoint_left.mpr ?_
      intro x hx hy
      obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨w,_,hw⟩ := Finset.mem_image.mp hy
      exact hab (List.cons.inj hw).1.symm

private lemma transitive_iff_cuts (w : List (DeckPerm d)) :
    transitiveMonodromy w ↔ killsCuts (cuts d) w := by
  classical
  let H : Subgroup (DeckPerm d) := Subgroup.closure {g | g ∈ w}
  constructor
  · intro trans s hs hstable
    obtain ⟨⟨x,hx⟩,y,hy⟩ := (Finset.mem_filter.mp hs).2
    obtain ⟨g,hg,hxy⟩ := trans x y
    have invariance : preserves g s := by
      refine Subgroup.closure_induction (p := fun h _ => preserves h s) ?_ ?_ ?_ ?_ hg
      · exact fun h hh => hstable h hh
      · intro i
        simp
      · intro h k _ _ ih ik i
        exact (ik i).trans (ih (k i))
      · intro h _ ih i
        simpa using (ih (h⁻¹ i)).symm
    exact hy (hxy ▸ (invariance x).mp hx)
  · intro noCut x y
    by_contra hnot
    let orbit : Finset (Fin d) :=
      Finset.univ.filter fun i => ∃ h ∈ H, h x = i
    have mem_orbit (i : Fin d) : i ∈ orbit ↔ ∃ h ∈ H, h x = i := by simp [orbit]
    have hx : x ∈ orbit := (mem_orbit x).mpr ⟨1,H.one_mem,rfl⟩
    have hy : y ∉ orbit := fun h => hnot ((mem_orbit y).mp h)
    apply noCut orbit (Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨x,hx⟩,y,hy⟩)
    intro g hg i
    have hg' : g ∈ H := Subgroup.subset_closure hg
    rw [mem_orbit, mem_orbit]
    constructor
    · rintro ⟨h,hh,rfl⟩
      exact ⟨g*h,H.mul_mem hg' hh,rfl⟩
    · rintro ⟨h,hh,he⟩
      exact ⟨g⁻¹*h,H.mul_mem (H.inv_mem hg') hh,by simp [Equiv.Perm.mul_apply,he]⟩

private lemma admissible_relabel (p : Passport) (z : DeckPerm d) {w : List (DeckPerm d)}
    (hw : admissible p w) : admissible p (relabel z w) := by
  obtain ⟨hp,hm,ht⟩ := hw
  have hk := (transitive_iff_cuts _).mp ht
  refine ⟨?_, ?_, ?_⟩
  · simpa [relabel, List.map_map, Function.comp_def, MulAut.conj_apply,
      Equiv.Perm.cycleType_conj] using hp
  · simp [relabel, ← map_list_prod, hm]
  · apply (transitive_iff_cuts _).mpr
    intro s hs hstable
    let t : Finset (Fin d) := Finset.univ.filter fun i => z i ∈ s
    have ht (i : Fin d) : i ∈ t ↔ z i ∈ s := by simp [t]
    obtain ⟨⟨i,hi⟩,j,hj⟩ := (Finset.mem_filter.mp hs).2
    apply hk t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨z.symm i, by simpa [ht] using hi⟩,
      ⟨z.symm j, by simpa [ht] using hj⟩⟩)
    intro g hg x
    have hv := hstable (MulAut.conj z g) (List.mem_map.mpr ⟨g,hg,rfl⟩) (z x)
    simpa [ht,MulAut.conj_apply] using hv

private abbrev Covers (d : ℕ) (p : Passport) :=
  {w : List (DeckPerm d) // admissible p w}

private noncomputable instance (p : Passport) : Fintype (Covers d p) :=
  Fintype.subtype (paths (fun _ : DeckPerm d => True) p 1 (cuts d)) fun w => by
    simp [paths_spec, admissible, transitive_iff_cuts]

private instance (p : Passport) : MulAction (DeckPerm d) (Covers d p) where
  smul z w := ⟨relabel z w.val, admissible_relabel p z w.property⟩
  one_smul w := by
    apply Subtype.ext
    change relabel 1 w.val = w.val
    simp [relabel]
  mul_smul z z' w := by
    apply Subtype.ext
    change relabel (z*z') w.val = relabel z (relabel z' w.val)
    simp [relabel,List.map_map,Function.comp_def,MulAut.conj_apply,mul_assoc]

private lemma relabel_fixed (z : DeckPerm d) (w : List (DeckPerm d)) :
    relabel z w = w ↔ ∀ g ∈ w, Commute z g := by
  induction w with
  | nil => simp [relabel]
  | cons g w ih =>
    change MulAut.conj z g :: relabel z w = g :: w ↔ _
    rw [List.cons.injEq, ih, List.forall_mem_cons]
    simp [MulAut.conj_apply, mul_inv_eq_iff_eq_mul, Commute, SemiconjBy]

private noncomputable def fixedEquiv (z : DeckPerm d) (p : Passport) :
    MulAction.fixedBy (Covers d p) z ≃ ↥(paths (Commute z) p 1 (cuts d)) where
  toFun w := ⟨w.val.val, by
    obtain ⟨hp,hm,hk⟩ := w.val.property
    exact (paths_spec _ _ _ _ _).mpr ⟨hp,by simpa using hm,(transitive_iff_cuts _).mp hk,
      (relabel_fixed z _).mp (congrArg Subtype.val w.property)⟩⟩
  invFun w := ⟨⟨w.val, by
    obtain ⟨hp,hm,hk,_⟩ := (paths_spec _ _ _ _ _).mp w.property
    exact ⟨hp,by simpa using hm,(transitive_iff_cuts _).mpr hk⟩⟩, by
    apply Subtype.ext
    exact (relabel_fixed z _).mpr ((paths_spec _ _ _ _ _).mp w.property).2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma one_orbit (p : Passport) :
    uniqueCover d p ↔ Fintype.card (MulAction.orbitRel.Quotient (DeckPerm d) (Covers d p)) = 1 := by
  classical
  rw [Fintype.card_eq_one_iff]
  constructor
  · rintro ⟨w,hw,h⟩
    let base : Covers d p := ⟨w,hw⟩
    refine ⟨⟦base⟧, ?_⟩
    intro x
    induction x using Quotient.inductionOn with
    | _ v =>
      obtain ⟨z,hz⟩ := h v.val v.property
      exact Quotient.sound ⟨z, Subtype.ext hz⟩
  · rintro ⟨x,hx⟩
    induction x using Quotient.inductionOn with
    | _ w =>
      refine ⟨w.val,w.property,?_⟩
      intro v hv
      obtain ⟨z,hz⟩ := Quotient.exact (hx (⟦(⟨v,hv⟩ : Covers d p)⟧))
      exact ⟨z,congrArg Subtype.val hz⟩

end OMA.P_mo_44530

open OMA.P_mo_44530 OMA.S_mo_44530 in
theorem OMA.solution : type_of% @OMA.S_mo_44530.main := by
  intro d p
  classical
  have h := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (DeckPerm d) (Covers d p)
  have step (z : DeckPerm d) :
      Fintype.card (MulAction.fixedBy (Covers d p) z) = transfer z p 1 (cuts d) := by
    rw [Fintype.card_congr (fixedEquiv z p), Fintype.card_coe, paths_count]
  simp only [step, Fintype.card_perm, Fintype.card_fin] at h
  rw [one_orbit, h]
  have hd := Nat.factorial_pos d
  constructor
  · intro he
    simp [he]
  · intro he
    exact Nat.eq_of_mul_eq_mul_right hd (by simpa using he)
