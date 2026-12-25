import OMAStatements.S_mo_99877

/-!
Source: https://mathoverflow.net/questions/99877
Credit: @Kay0k1

Hyperelliptic involution obstruction in an integral coordinate: assuming paired Abel images sum to a fixed class, the extreme points determine the reflection and the entire projected set is symmetric. No realization theorem.
-/

open OMA.S_mo_99877

theorem OMA.solution : type_of% @OMA.S_mo_99877.main := by
  intro C x i k e L H b
  have hk : k = x L + x H := by linarith [(b (i L)).2, (b (i H)).1, e L, e H]
  refine ⟨hk, fun z => ?_⟩
  constructor <;> rintro ⟨P,hP⟩ <;> exact ⟨i P, by linarith [e P]⟩
