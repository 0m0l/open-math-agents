import OMAStatements.S_mo_239524
import Mathlib
open OMA.S_mo_239524 Set Filter Topology
private theorem allD (R : Relations) {ι : Type} [Finite ι] {P : (Option ι → ℝ) → Prop} (h : R.D {v | P v}) : R.D {v | ∀ r, P (Option.elim' r v)} := by
  convert R.neg (R.ex (R.neg h)) using 1
  ext v
  simp [Set.mem_setOf_eq]
private theorem impD (R : Relations) {ι : Type} [Finite ι] {P Q : (ι → ℝ) → Prop} (a : R.D {v | P v}) (b : R.D {v | Q v}) : R.D {v | P v → Q v} := by
  convert R.neg (R.conj a (R.neg b)) using 1
  ext v
  simp [Set.mem_setOf_eq]
theorem OMA.solution : type_of% @OMA.S_mo_239524.main := by
  intro R d hd F f hG hr hc hu
  refine ⟨hu.continuous (Eventually.of_forall hc).frequently, ?_⟩
  let S : Set (Option (Fin d) → ℝ) := {v | ∀ a b T : ℝ, a < v none → v none < b → ∃ t : ℝ, T < t ∧ ∃ z : ℝ, a < z ∧ z < b ∧ ∃ h, F t ⟨v ∘ some,h⟩ = z}
  have eqS : graph f = S := by
    ext v
    constructor
    · rintro ⟨h,e⟩ a b T ha hb
      let x : Cube d := ⟨v ∘ some,h⟩
      have lim := hu.tendsto_at x
      have he : f x = v none := e
      rw [← he] at ha hb
      have ev := lim.eventually (Ioo_mem_nhds ha hb)
      obtain ⟨t,ht,hz⟩ := ((eventually_gt_atTop T).and ev).exists
      exact ⟨t,ht,F t x,hz.1,hz.2,h,rfl⟩
    · intro H
      obtain ⟨_,_,_,_,_,h,_⟩ := H (v none - 1) (v none + 1) 0 (by linarith) (by linarith)
      let x : Cube d := ⟨v ∘ some,h⟩
      refine ⟨h,?_⟩
      change f x = v none
      have lim := tendsto_order.mp (hu.tendsto_at x)
      rcases lt_trichotomy (f x) (v none) with hl | he | hg
      · obtain ⟨c,hc1,hc2⟩ := exists_between hl
        obtain ⟨T,hT⟩ := eventually_atTop.mp (lim.2 c hc1)
        obtain ⟨t,ht,z,hz,_,_,e⟩ := H c (v none+1) T hc2 (by linarith)
        have hh := hT t ht.le
        change F t x = z at e
        linarith
      · exact he
      · obtain ⟨c,hc1,hc2⟩ := exists_between hg
        obtain ⟨T,hT⟩ := eventually_atTop.mp (lim.1 c hc2)
        obtain ⟨t,ht,z,_,hz,_,e⟩ := H (v none-1) c T (by linarith) hc1
        have hh := hT t ht.le
        change F t x = z at e
        linarith
  rw [eqS]
  exact allD R (allD R (allD R (impD R (R.ltRel (some (some none)) (some (some (some none)))) (impD R (R.ltRel (some (some (some none))) (some none)) (R.ex (R.conj (R.ltRel (some none) none) (R.ex (R.conj (R.ltRel (some (some (some (some none)))) none) (R.conj (R.ltRel none (some (some (some none)))) (R.pull (fun | none => some none | some none => none | some (some i) => some (some (some (some (some (some i)))))) hG))))))))))
