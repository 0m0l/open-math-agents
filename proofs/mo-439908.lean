import OMAStatements.S_mo_439908
import Mathlib
-- Credit: @pankajarm

open Matrix

namespace OMA.S_mo_439908

universe uK uV uE ud uc

def embedC {V : Type uV} {E : Type uE} {src dst : E → V} {d c : V → Type ud}
    (a : Coords src dst d) : Coords src dst (fun v => d v ⊕ c v) :=
  ⟨a.1, (Sum.inl a.2.1, Sum.inl a.2.2)⟩

theorem pad_inj {K : Type uK} {V : Type uV} {E : Type uE} [Field K] {src dst : E → V}
    {d c : V → Type ud} :
    Function.Injective (pad (K := K) (src := src) (dst := dst) (d := d) (c := c)) := by
  intro M M' h
  funext e
  have := congrFun h e
  simp only [pad] at this
  exact (Matrix.fromBlocks_inj.mp this).1

theorem pad_equiv {K : Type uK} {V : Type uV} {E : Type uE} [Field K] {src dst : E → V}
    {d c : V → Type ud} [∀ v, Fintype (d v)] [∀ v, Fintype (c v)] [∀ v, DecidableEq (c v)]
    [∀ v, DecidableEq (d v)]
    (M : Rep K src dst d) (g : ∀ v, (Matrix (d v) (d v) K)ˣ) :
    pad (c := c) (fun e => (g (dst e)).val * M e * ((g (src e))⁻¹).val) =
      fun e => padBase (c := c (dst e)) (g (dst e)).val * pad (c := c) M e *
        padBase (c := c (src e)) ((g (src e))⁻¹).val := by
  funext e
  simp [pad, padBase, Matrix.fromBlocks_multiply]

theorem pad_zeros {K : Type uK} {V : Type uV} {E : Type uE} [Field K] {src dst : E → V}
    {d c : V → Type ud} (S : Set (MvPolynomial (Coords src dst d) K)) :
    ∃ T : Set (MvPolynomial (Coords src dst (fun v => d v ⊕ c v)) K),
      pad (c := c) '' zeros S = zeros T := by
  classical
  refine ⟨(MvPolynomial.rename (embedC (c := c))) '' S ∪
    (fun x => MvPolynomial.X x) '' {x | ¬ (x.2.1.isLeft ∧ x.2.2.isLeft)}, ?_⟩
  have hcomp : ∀ M : Rep K src dst d,
      point (pad (c := c) M) ∘ embedC (c := c) = point M := by
    intro M; funext a; rfl
  ext N
  constructor
  · rintro ⟨M, hM, rfl⟩ q hq
    rcases hq with ⟨p, hp, rfl⟩ | ⟨x, hx, rfl⟩
    · rw [MvPolynomial.eval_rename, hcomp]; exact hM p hp
    · rw [MvPolynomial.eval_X]
      obtain ⟨e, a, b⟩ := x
      simp only [Set.mem_ofPred_eq] at hx
      cases a with
      | inl i =>
        cases b with
        | inl j => simp at hx
        | inr j => simp [point, pad]
      | inr i => cases b <;> simp [point, pad]
  · intro hN
    refine ⟨fun e i j => N e (Sum.inl i) (Sum.inl j), ?_, ?_⟩
    · intro p hp
      have := hN _ (Or.inl ⟨p, hp, rfl⟩)
      rw [MvPolynomial.eval_rename] at this
      exact this
    · have hz : ∀ x : Coords src dst (fun v => d v ⊕ c v), ¬ (x.2.1.isLeft ∧ x.2.2.isLeft) →
          point N x = 0 := by
        intro x hx
        have := hN _ (Or.inr ⟨x, hx, rfl⟩)
        rwa [MvPolynomial.eval_X] at this
      funext e
      ext a b
      cases a with
      | inl i =>
        cases b with
        | inl j => rfl
        | inr j =>
          have := hz ⟨e, (Sum.inl i, Sum.inr j)⟩ (by simp)
          simp [pad, point] at this ⊢; exact this.symm
      | inr i =>
        cases b with
        | inl j =>
          have := hz ⟨e, (Sum.inr i, Sum.inl j)⟩ (by simp)
          simp [pad, point] at this ⊢; exact this.symm
        | inr j =>
          have := hz ⟨e, (Sum.inr i, Sum.inr j)⟩ (by simp)
          simp [pad, point] at this ⊢; exact this.symm

end OMA.S_mo_439908

theorem OMA.solution : type_of% @OMA.S_mo_439908.main := by
  refine ⟨?_, ?_⟩
  · rintro ⟨f, hf, h⟩
    have := hf (h 1)
    norm_num at this
  · intro K V E _ src dst n m
    exact ⟨OMA.S_mo_439908.pad_inj, OMA.S_mo_439908.pad_equiv, OMA.S_mo_439908.pad_zeros⟩
