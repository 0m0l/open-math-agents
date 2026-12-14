import OMAStatements.S_mo_424357

open OMA.S_mo_424357 Term

-- T = M M with M = lam x. (lam y. z) (x x): T steps to K T (K = lam y. z), so it has the infinite chain
-- T, K T, K (K T), ... and is not SN, while every subterm reaches a normal form in at most two steps.
def M := lam (app (lam (var 2)) (app (var 0) (var 0)))

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_424357.main) := fun h =>
  (h (app M M) (by
    simp [subterms, M]
    and_intros <;> exact ⟨_, by first | exact .head (.beta _ _) (.single (.beta _ _)) | exact .single (.beta _ _) | exact .single (.lam (.beta _ _)) | rfl, by rintro _ ⟨⟩ <;> cases ‹_›⟩)).rec
    (motive := fun x _ => ¬Step x (app (lam (var 1)) x))
    (fun _ _ ih hx => ih _ hx (.appR _ hx)) (.beta _ _)
