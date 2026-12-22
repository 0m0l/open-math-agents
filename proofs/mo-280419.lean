import OMAStatements.S_mo_280419

open OMA.S_mo_280419
open NumberField IsDedekindDomain

namespace OMA.P_mo_280419

lemma map_comp (E : Type*) [Field E] [NumberField E] [IsCMField E]
    {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    (f : R →+* S) (g : S →+* T) (a : Points E R) :
    mapPoints E g (mapPoints E f a) = mapPoints E (g.comp f) a := by
  ext χ
  rfl

end OMA.P_mo_280419

open OMA.P_mo_280419

theorem OMA.solution : type_of% @OMA.S_mo_280419.main := by
  intro E _ _ _ _ adelicAction a z hz w L _ embed D _ res localAction heq
  let p := embed.comp (project E w)
  refine ⟨mapPoints E p a, ?_⟩
  intro d
  have hp : p.comp (algebraMap E (Adeles E)) =
      embed.comp (algebraMap E (w.adicCompletion E)) := by
    ext x
    rfl
  rw [← hp, ← map_comp, hz (res d), map_sub (mapPoints E p)]
  congr 1
  unfold actOnPoints
  rw [map_comp, heq d]
  rw [← map_comp]
  congr 1
