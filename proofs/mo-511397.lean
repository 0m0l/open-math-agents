import OMAStatements.S_mo_511397
import Mathlib

-- Problem: mo-511397
-- Upstream: https://mathoverflow.net/questions/511397
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_511397

theorem OMA.solution : type_of% @OMA.S_mo_511397.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro F G W _ _ _ _ K _ σ w lam
    let f : CInd K σ := {
      toFun := fun g => if h : g ∈ K then σ.act ⟨g, h⟩ w else 0
      equivariant := by
        intro k g
        by_cases h : g ∈ K
        · rw [dif_pos (K.mul_mem k.property h), dif_pos h]
          exact σ.act_mul k ⟨g, h⟩ w
        · have hn : (k : G) * g ∉ K := fun hm =>
            h (by simpa using K.mul_mem (K.inv_mem k.property) hm)
          rw [dif_neg hn, dif_neg h, map_zero]
      finSuppModK := by
        refine ⟨[1], fun g hg => ⟨1, by simp, ?_⟩⟩
        simp only [inv_one, mul_one]
        by_contra hn
        exact hg (dif_neg hn)
    }
    let L : CInd K σ → F := fun u => lam (u.toFun 1)
    have off (g : G) (hg : g ∉ K) : L (cIndAct g f) = 0 := by
      simp [L, cIndAct, f, hg]
    have onK (k : K) : L (cIndAct (k : G) f) = lam (σ.act k w) := by
      simp [L, cIndAct, f, k.property]
    refine ⟨f, L, ⟨?_, ?_⟩, off, onK, ?_, ?_⟩
    · intro a b c h
      simp only [L, h 1, map_add]
    · intro r a b h
      simp only [L, h 1, map_smul, smul_eq_mul]
    · intro h
      simpa only [Subgroup.coe_one, σ.act_one] using
        (show L (cIndAct ((1 : K) : G) f) ≠ 0 by rw [onK, σ.act_one]; exact h)
    · intro a b g hg
      apply off
      intro hm
      apply hg
      have ha := K.mul_mem hm (K.inv_mem b.property)
      simp only [mul_inv_cancel_right] at ha
      simpa using K.mul_mem (K.inv_mem a.property) ha
  · intro F G W _ _ _ _ K σ f t lam
    obtain ⟨S, hS⟩ := f.finSuppModK
    refine ⟨S, fun g hg => hS (t * g) ?_⟩
    intro hz
    exact hg (by simp [cIndAct, hz])
  · intro F G V _ _ _ _ K π v ℓ h
    have tr (a b g : G) (hn : a * g * b ∉ K) :
        ℓ (π.act a (π.act g (π.act b v))) = 0 := by
      simpa only [matrixCoeff, π.act_mul] using h _ hn
    refine ⟨tr, ?_⟩
    intro vs ls g
    have row (a : G) (ha : ∀ q ∈ vs, a * g * q.2 ∉ K) :
        ℓ (π.act a (π.act g (linCombVec π v vs))) = 0 := by
      induction vs with
      | nil => simp [linCombVec]
      | cons q qs ih =>
        rcases q with ⟨c, b⟩
        have hb := tr a b g (ha (c, b) (by simp))
        have ht := ih (fun q hq => ha q (List.mem_cons_of_mem _ hq))
        simp [linCombVec, hb, ht]
    induction ls with
    | nil => simp [matrixCoeff, linCombDual]
    | cons p ps ih =>
      intro hp
      rcases p with ⟨d, a⟩
      have hr := row a (hp (d, a) (by simp))
      have ht := ih (fun p hq => hp p (List.mem_cons_of_mem _ hq))
      unfold matrixCoeff at ht ⊢
      simp [linCombDual, hr, ht]
  · intro F G V _ _ _ _ K π v ℓ h hn
    refine ⟨?_, fun u x => ℓ (π.act x u), ?_, h, ?_⟩
    · intro g hg he
      exact hn (by simpa only [matrixCoeff, he] using h g hg)
    · intro g x u
      exact congrArg ℓ (π.act_mul x g u).symm
    · simpa only [π.act_one] using hn
