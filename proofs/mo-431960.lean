import OMAStatements.S_mo_431960
import Mathlib

/-!
Take `g` the projection `r + m ε ↦ r` and `f` the map `r + m ε ↦ r + 2 m` (an algebra map since
`4 = 0`). Every prime ideal of `ZMod 4` contains `2` (as `2 * 2 = 0`), so `f` and `g` agree modulo
every prime. If `h ∘ g = f` then evaluating at `ε` gives `0 = 2` in `ZMod 4`, which is false.
-/

theorem OMA.solution : type_of% @OMA.S_mo_431960.main := by
  have h4 : (4 : ZMod 4) = 0 := by decide
  obtain ⟨f, hf⟩ : ∃ f : TrivSqZeroExt (ZMod 4) (ZMod 4) →ₐ[ZMod 4] ZMod 4,
      ∀ x, f x = x.fst + 2 * x.snd :=
    ⟨{ toFun := fun x => x.fst + 2 * x.snd
       map_one' := by
        show (1 : TrivSqZeroExt (ZMod 4) (ZMod 4)).fst
          + 2 * (1 : TrivSqZeroExt (ZMod 4) (ZMod 4)).snd = 1
        rw [TrivSqZeroExt.fst_one, TrivSqZeroExt.snd_one, mul_zero, add_zero]
       map_mul' := by
        intro x y
        show (x * y).fst + 2 * (x * y).snd = (x.fst + 2 * x.snd) * (y.fst + 2 * y.snd)
        rw [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, smul_eq_mul, op_smul_eq_mul]
        linear_combination (-(x.snd * y.snd)) * h4
       map_zero' := by
        show (0 : TrivSqZeroExt (ZMod 4) (ZMod 4)).fst
          + 2 * (0 : TrivSqZeroExt (ZMod 4) (ZMod 4)).snd = 0
        rw [TrivSqZeroExt.fst_zero, TrivSqZeroExt.snd_zero, mul_zero, add_zero]
       map_add' := by
        intro x y
        show (x + y).fst + 2 * (x + y).snd = (x.fst + 2 * x.snd) + (y.fst + 2 * y.snd)
        rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add]
        ring
       commutes' := by
        intro r
        show r + 2 * 0 = r
        rw [mul_zero, add_zero] }, fun x => rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : TrivSqZeroExt (ZMod 4) (ZMod 4) →ₐ[ZMod 4] ZMod 4,
      ∀ x, g x = x.fst :=
    ⟨TrivSqZeroExt.fstHom (ZMod 4) (ZMod 4) (ZMod 4), fun x => rfl⟩
  refine ⟨f, g, ?_, ?_, ?_, ?_⟩
  · intro a
    refine ⟨TrivSqZeroExt.inl a, ?_⟩
    rw [hf, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, mul_zero, add_zero]
  · intro a
    refine ⟨TrivSqZeroExt.inl a, ?_⟩
    rw [hg, TrivSqZeroExt.fst_inl]
  · intro p hp
    have h2 : (2 : ZMod 4) ∈ p := by
      have h22 : (2 : ZMod 4) * 2 ∈ p := by
        have h : (2 : ZMod 4) * 2 = 0 := by decide
        rw [h]
        exact p.zero_mem
      exact (hp.mem_or_mem h22).elim id id
    apply RingHom.ext
    intro x
    show Ideal.Quotient.mk p (f x) = Ideal.Quotient.mk p (g x)
    rw [Ideal.Quotient.eq, hf, hg]
    have e : x.fst + 2 * x.snd - x.fst = x.snd * 2 := by ring
    rw [e]
    exact p.mul_mem_left _ h2
  · rintro ⟨h, hh⟩
    have h1 : h (g (TrivSqZeroExt.inr (1 : ZMod 4) : TrivSqZeroExt (ZMod 4) (ZMod 4)))
        = f (TrivSqZeroExt.inr (1 : ZMod 4) : TrivSqZeroExt (ZMod 4) (ZMod 4)) :=
      DFunLike.congr_fun hh _
    rw [hg, hf, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr, map_zero] at h1
    exact absurd h1 (by decide)
