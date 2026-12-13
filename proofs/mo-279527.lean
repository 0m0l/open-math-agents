import OMAStatements.S_mo_279527
import Mathlib

/-!
# Dividing coins into four almost-lightest piles (MathOverflow 279527)

Proves `OMA.S_mo_279527.main` by `Nat.le_induction` from `n = 4`:
- Base `n = 4`: assign coin `i` to pile `i` (`f = id`), giving `pileWeight b - w b = 0 ≤ w a`.
- Inductive step `k → k + 1`: assign the new coin `Fin.last k` to a pile `b₀`
  minimizing `pileWeight (w ∘ castSucc) f`, preserving the invariant for every `(a, b)`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_279527.main := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    intro w hw
    refine ⟨id, fun a b => ⟨b, rfl, ?_⟩⟩
    have hpb : OMA.S_mo_279527.pileWeight w id b = w b := by
      unfold OMA.S_mo_279527.pileWeight
      rw [Finset.sum_eq_single b]
      · simp
      · intro x _ hne; simp [hne]
      · intro h; exact False.elim (h (Finset.mem_univ b))
    have hpa : OMA.S_mo_279527.pileWeight w id a = w a := by
      unfold OMA.S_mo_279527.pileWeight
      rw [Finset.sum_eq_single a]
      · simp
      · intro x _ hne; simp [hne]
      · intro h; exact False.elim (h (Finset.mem_univ a))
    rw [hpb, hpa, sub_self]
    exact hw a
  | @succ k hk ih =>
    intro w hw
    let w' : Fin k → ℝ := fun i => w i.castSucc
    have hw' : ∀ i, 0 ≤ w' i := fun i => hw i.castSucc
    obtain ⟨f, hf⟩ := ih w' hw'
    obtain ⟨b₀, _, hb₀_min⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin 4))
      (fun b => OMA.S_mo_279527.pileWeight w' f b) Finset.univ_nonempty
    let f' : Fin (k + 1) → Fin 4 := Fin.snoc f b₀
    have hsnoc_cast : ∀ i : Fin k, f' i.castSucc = f i := fun i => by simp [f']
    have hsnoc_last : f' (Fin.last k) = b₀ := by simp [f']
    have hpile_eq : ∀ b : Fin 4,
        OMA.S_mo_279527.pileWeight w f' b =
          OMA.S_mo_279527.pileWeight w' f b + if b₀ = b then w (Fin.last k) else 0 := by
      intro b
      unfold OMA.S_mo_279527.pileWeight
      rw [Fin.sum_univ_castSucc]
      simp only [hsnoc_cast, hsnoc_last]
      rfl
    have hpile_ge : ∀ a : Fin 4,
        OMA.S_mo_279527.pileWeight w' f a ≤ OMA.S_mo_279527.pileWeight w f' a := by
      intro a
      rw [hpile_eq a]
      split_ifs
      · linarith [hw (Fin.last k)]
      · linarith
    refine ⟨f', fun a b => ?_⟩
    by_cases hbb₀ : b = b₀
    · subst hbb₀
      refine ⟨Fin.last k, hsnoc_last, ?_⟩
      rw [hpile_eq b]
      simp only [↓reduceIte, add_sub_cancel_right]
      exact le_trans (hb₀_min a (Finset.mem_univ a)) (hpile_ge a)
    · obtain ⟨c, hcb, hle⟩ := hf a b
      refine ⟨c.castSucc, by rw [hsnoc_cast]; exact hcb, ?_⟩
      rw [hpile_eq b, if_neg (Ne.symm hbb₀), add_zero]
      have hwc : w c.castSucc = w' c := rfl
      rw [hwc]
      exact le_trans hle (hpile_ge a)
