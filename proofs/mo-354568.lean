import OMAStatements.S_mo_354568
open OMA.S_mo_354568
open MvPolynomial

-- Partial evaluations use Option.bind with Sum.getLeft?/getRight? instead of explicit matches; one combined evaluation lemma.
theorem OMA.solution : type_of% @OMA.S_mo_354568.main := by
  intro k ι κ _ _ U V
  refine Set.ext fun _ => forall_congr' fun p => imp_congr_left ⟨fun hp w hw => ?_, fun hp _ ⟨t, ht, u, hu, e⟩ => hp _ ⟨_, ⟨_, fun _ h => h _ ⟨t, ht, _, hu.1, rfl⟩, _, fun _ h => h _ ⟨1, one_ne_zero, _, hu.2, rfl⟩, rfl⟩, by subst e; ext (_ | _ | _) <;> simp [segreProjection, segre]⟩⟩
  obtain ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩ := hw
  have E (x : Option ι → k) (y : Option κ → k) : eval y (eval₂ C (fun i => C (x (i.bind Sum.getLeft?)) * X (i.bind Sum.getRight?)) p) = eval (segreProjection (segre x y)) p ∧ eval x (eval₂ C (fun i => X (i.bind Sum.getLeft?) * C (y (i.bind Sum.getRight?))) p) = eval (segreProjection (segre x y)) p := by
    constructor <;> (rw [eval_eval₂]; congr 1; ext; simp; ext (_|_|_) <;> simp [segreProjection, segre])
  rw [← (E x y).2]
  exact hx _ fun _ ⟨t, ht, u, hu, e⟩ => by
    rw [(E _ _).2, ← (E _ _).1]
    exact hy _ fun _ ⟨s, hs, v, hv, e'⟩ => by
      rw [(E _ _).1, e, e']
      exact hp _ ⟨t*s, mul_ne_zero ht hs, Sum.elim u v, ⟨hu,hv⟩, by ext (_|_|_) <;> simp [segreProjection, segre] <;> ring⟩
