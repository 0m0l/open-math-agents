import OMAStatements.S_mo_467570
import Mathlib
open CategoryTheory
theorem OMA.solution : type_of% @OMA.S_mo_467570.main := by
  intro A B aA aB i G gG q hq x y p₀ hg he hf sx sy hx hy mx my
  have ker (t : i.obj x ⟶ i.obj y) : (∃ p : x ⟶ y, i.map p = t) ↔ q t = 1 := by
    constructor
    · rintro ⟨p,rfl⟩; exact hg p
    · intro ht
      obtain ⟨s,hs⟩ := he (t ≫ i.map (inv p₀)) (by rw [hq,hg,ht,one_mul])
      exact ⟨s ≫ p₀, by simp [hs]⟩
  refine ⟨ker, ?_⟩
  have qid : q (𝟙 (i.obj x)) = 1 := by simpa using hg (𝟙 x)
  have qi (g : G) : q (inv (sx g)) = g⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    simpa [hx,qid] using (hq (sx g) (inv (sx g))).symm
  have ex (g : G) (p : x ⟶ y) := (ker (inv (sx g) ≫ i.map p ≫ sy g)).2 (by simp [hq,qi,hg,hy])
  choose act ha using ex
  have ex1 : sx 1 = 𝟙 _ := by
    have h := mx 1 1
    simpa using congrArg (fun f => inv (sx 1) ≫ f) h.symm
  have ey1 : sy 1 = 𝟙 _ := by
    have h := my 1 1
    simpa using congrArg (fun f => inv (sy 1) ≫ f) h.symm
  refine ⟨act, ?_, ?_, ha⟩
  · intro p; apply i.map_injective; simp [ha,ex1,ey1]
  · intro g h p; apply i.map_injective; simp [ha,mx,my,Category.assoc]
