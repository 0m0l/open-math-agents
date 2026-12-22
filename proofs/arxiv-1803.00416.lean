import OMAStatements.S_arxiv_1803_00416
import Mathlib

open OMA.S_arxiv_1803_00416

private lemma gc {V : Type} {G : SimpleGraph V} {u v : V} (h : G.Adj u v) : Commute (generator G u) (generator G v) := by
  have hh := PresentedGroup.one_of_mem (rels := relations G) ⟨u,v,h,rfl⟩
  simp only [map_mul, map_inv, mul_inv_eq_one] at hh
  exact hh

private lemma liftExists {V T : Type} (G : SimpleGraph V) [Group T] (k : V → T) (hk : ∀ u v, G.Adj u v → Commute (k u) (k v)) : ∃ F : ArtinGroup G →* T, ∀ v, F (generator G v) = k v := by
  have h : ∀ r ∈ relations G, FreeGroup.lift k r = 1 := by
    rintro _ ⟨u,v,hu,rfl⟩
    simp only [map_mul,map_inv,FreeGroup.lift_apply_of,mul_inv_eq_one]
    exact hk u v hu
  exact ⟨PresentedGroup.toGroup h, fun _ => PresentedGroup.toGroup.of h⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_00416.main := by
  intro V W G H f
  classical
  obtain ⟨F,hF⟩ := liftExists G (fun v => generator H (f v)) (fun _ _ h => gc (f.map_rel_iff.mpr h))
  let k (w : W) : ArtinGroup G := if h : ∃ v, f v = w then generator G h.choose else 1
  have hk (v : V) : k (f v) = generator G v := by
    dsimp [k]
    rw [dif_pos (show ∃ x, f x = f v from ⟨v,rfl⟩)]
    congr 1
    apply f.injective
    grind
  obtain ⟨R,hR⟩ := liftExists H k (by
    intro u v huv
    by_cases hu : ∃ x, f x = u
    · obtain ⟨x,rfl⟩ := hu
      rw [hk]
      by_cases hv : ∃ y, f y = v
      · obtain ⟨y,rfl⟩ := hv
        rw [hk]
        exact gc (f.map_rel_iff.mp huv)
      · simp [k,hv]
    · simp [k,hu])
  have hr : R.comp F = MonoidHom.id _ := by
    apply PresentedGroup.ext
    intro v
    change R (F (generator G v)) = generator G v
    rw [hF,hR,hk]
  have inj : Function.Injective F := (show Function.LeftInverse R F from fun x => DFunLike.congr_fun hr x).injective
  let m (a : ExtensionVertex G) : ExtensionVertex H := ⟨F a.val, by
    obtain ⟨v,g,h⟩ := a.property
    exact ⟨f v,F g,by rw [h,map_mul,map_mul,map_inv,hF]⟩⟩
  have im : Function.Injective m := fun a b h => Subtype.ext (inj (congrArg Subtype.val h))
  refine ⟨{ toFun := m, inj' := im, map_rel_iff' := ?_ }⟩
  intro a b
  change (m a ≠ m b ∧ F a.val * F b.val = F b.val * F a.val) ↔ (a ≠ b ∧ a.val * b.val = b.val * a.val)
  rw [← map_mul, ← map_mul, inj.eq_iff, im.ne_iff]
