import OMAStatements.S_mo_326826
import Mathlib.Tactic

open OMA.S_mo_326826

theorem W18L_inv (b : Bool) (d : ℕ) {n : ℕ} (v : Fin n → ℚ) :
    signTwist b d (signTwist b d v) = v := by
  unfold signTwist
  split_ifs with h
  · funext i; simp
  · rfl

theorem W18L_even (b : Bool) (k : ℕ) {n : ℕ} (v : Fin n → ℚ) : signTwist b (2 * k) v = v := by
  unfold signTwist
  rw [if_neg]
  simp

theorem OMA.solution : type_of% @OMA.S_mo_326826.main := by
  refine ⟨?_, by decide, ?_, ?_, ?_⟩
  · intro Obj Hom idM prodObj prodHom dim H G kunneth hHid hGid hinj hHk hGk hEven hT M N f i x
    obtain ⟨T, m, hm⟩ := hT
    have hEv : ∀ {M N : Obj} (f : Hom M N) (d : ℕ), d % 2 = 0 →
        ∀ x : Fin (dim N d) → ℚ, G f d x = H f d x := by
      intro M N f d hd x
      obtain ⟨k, rfl⟩ : ∃ k, d = 2 * k := ⟨d / 2, by omega⟩
      exact hEven f k x
    rcases Nat.even_or_odd i with hi | hi
    · exact hEv f i (Nat.even_iff.mp hi) x
    · have hd : (i + (2 * m + 1)) % 2 = 0 := by rcases hi with ⟨k, rfl⟩; omega
      let y0 : Fin (dim T (2 * m + 1)) → ℚ := fun _ => 1
      have e := hEv (prodHom f (idM T)) (i + (2 * m + 1)) hd
        (kunneth N T i (2 * m + 1) (pureTensor x y0))
      rw [hGk, hHk, hGid, hHid] at e
      have e2 := hinj _ _ _ _ _ _ e
      funext j
      have := congrFun (congrFun e2 j) ⟨0, hm⟩
      simpa [pureTensor, y0] using this
  · intro b
    refine ⟨?_, ?_⟩
    · cases b <;> simp [signTwist]
    · intro p q x y
      rcases p with _ | _ | _ | p <;> rcases q with _ | _ | _ | q <;> cases b <;> funext i <;>
        simp [signTwist, torusCup]
  · intro Obj Hom idM comp dim H ε hHid hHcomp
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · intro M i x; rw [hHid, W18L_inv]
    · intro M N P g f i x; rw [hHcomp, W18L_inv]
    · intro M N f k x; rw [W18L_even, W18L_even]
  · intro h
    have := congrFun h ⟨0, by decide⟩
    norm_num [signTwist, e1Torus] at this
