import OMAStatements.S_mo_143998
import Mathlib

open CategoryTheory CategoryTheory.Limits OMA.S_mo_143998

theorem OMA.solution : type_of% @OMA.S_mo_143998.main := by
  intro C _ D _ _ _ F hE hF X Y i hi
  obtain ⟨E, j, ⟨hjm, hjess⟩, hjinj⟩ := hE Y
  have hij : InjectiveEnvelope (i ≫ j) := by
    refine ⟨⟨?_, fun Z f hf => hjess Z f (hi.2 _ _ (by simpa using hf))⟩, hjinj⟩
    haveI := hi.1; haveI := hjm; infer_instance
  have hFij := hF _ hij
  rw [F.map_comp] at hFij
  obtain ⟨⟨hm, hess⟩, -⟩ := hFij
  obtain ⟨⟨hFjm, -⟩, -⟩ := hF j ⟨⟨hjm, hjess⟩, hjinj⟩
  refine ⟨mono_of_mono _ (F.map j), fun Z f hf => ?_⟩
  haveI := hFjm
  haveI : Mono (pushout.inr (F.map j) f) := Abelian.mono_pushout_of_mono_f _ _
  have h1 : Mono ((F.map i ≫ F.map j) ≫ pushout.inl (F.map j) f) := by
    rw [Category.assoc, pushout.condition, ← Category.assoc]; infer_instance
  haveI := hess _ _ h1
  have h2 : Mono (f ≫ pushout.inr (F.map j) f) := by rw [← pushout.condition]; infer_instance
  exact mono_of_mono f (pushout.inr (F.map j) f)
