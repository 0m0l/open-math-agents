import OMAStatements.S_mo_454259
import Mathlib

open OMA.S_mo_454259

theorem OMA.solution : type_of% @OMA.S_mo_454259.main := by
  intro k G V _ _ _ _ _
  refine ⟨⟨fun D => ⟨⟨fun g => D.tr g, LinearMap.ext D.unit_tr⟩, fun g h => LinearMap.ext (D.cocycle g h)⟩, fun r => ⟨fun g => LinearMap.GeneralLinearGroup.generalLinearEquiv k V (r.asGroupHom g), fun v => by simp, fun g h v => by simp⟩, fun D => ?_, fun r => MonoidHom.ext fun g => rfl⟩, fun _ _ _ => rfl, fun W _ _ D f => ⟨fun h => ⟨f.codRestrict _ fun w g => h g w, rfl, fun y hy => LinearMap.ext fun w => Subtype.ext (DFunLike.congr_fun hy w)⟩, by rintro ⟨l, hl, -⟩ g w; exact DFunLike.congr_fun hl w ▸ (l w).2 g⟩⟩
  cases D
  dsimp only
  congr
  funext g
  ext
  rfl
