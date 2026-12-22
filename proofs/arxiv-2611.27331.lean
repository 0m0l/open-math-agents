import OMAStatements.S_arxiv_2611_27331
import Mathlib

theorem OMA.word_comm {E V : Type*} [AddCommGroup V] [Module ℂ V]
    (B : E → V →ₗ[ℂ] V) (f : V →ₗ[ℂ] V)
    (h : ∀ e, f.comp (B e) = (B e).comp f) (w : List E) (v : V) :
    f (OMA.S_arxiv_2611_27331.wordAction (fun e => B e) w v)
      = OMA.S_arxiv_2611_27331.wordAction (fun e => B e) w (f v) := by
  induction w with
  | nil => rfl
  | cons e w ih =>
    show f (B e (OMA.S_arxiv_2611_27331.wordAction (fun e => B e) w v))
      = B e (OMA.S_arxiv_2611_27331.wordAction (fun e => B e) w (f v))
    rw [← ih]
    exact LinearMap.congr_fun (h e) _

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_27331.main := by
  intro E W V _ _ _ _ B A Adual hspan
  refine ⟨?_, ?_⟩
  · intro g hA hB _
    have key : g.toLinearMap = LinearMap.id := by
      refine LinearMap.ext_on_range hspan ?_
      rintro ⟨w, u⟩
      show g.toLinearMap (OMA.S_arxiv_2611_27331.wordAction (fun e => B e) w (A u))
        = OMA.S_arxiv_2611_27331.wordAction (fun e => B e) w (A u)
      rw [OMA.word_comm B g.toLinearMap hB w (A u)]
      congr 1
      exact LinearMap.congr_fun hA u
    ext x
    exact LinearMap.congr_fun key x
  · intro z hA hB _
    refine LinearMap.ext_on_range hspan ?_
    rintro ⟨w, u⟩
    show z (OMA.S_arxiv_2611_27331.wordAction (fun e => B e) w (A u)) = 0
    rw [OMA.word_comm B z hB w (A u)]
    have h0 : z (A u) = 0 := LinearMap.congr_fun hA u
    rw [h0]
    have := OMA.word_comm B 0 (by intro e; ext; simp) w 0
    simpa using this.symm
