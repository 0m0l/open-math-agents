import OMAStatements.S_mo_488582
import Mathlib

namespace OMA.W488582
open OMA.S_mo_488582 Finset

lemma fib (p n : ℕ) [Fact p.Prime] (b : Gn p n) :
    #{v : Gn p (n+1) | redG p n v = b} = p := by
  have hs : Function.Surjective (redG p n) := ZMod.castHom_surjective _
  have heq : ∀ b' : Gn p n, #{v : Gn p (n+1) | redG p n v = b'} = #{v : Gn p (n+1) | redG p n v = b} :=
    fun b' => AddMonoidHom.card_fiber_eq_of_mem_range (redG p n).toAddMonoidHom (hs b') (hs b)
  have htot := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset (Gn p (n+1))))
    (t := (univ : Finset (Gn p n))) (f := redG p n) (fun _ _ => mem_coe.2 (mem_univ _))
  simp only [heq, sum_const, card_univ, ZMod.card, smul_eq_mul] at htot
  have hp : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
  have h2 : p ^ n * p = p ^ n * #{v : Gn p (n+1) | redG p n v = b} := by
    rw [← htot, pow_succ]
  exact (Nat.eq_of_mul_eq_mul_left hp h2).symm

lemma cor_single (p : ℕ) [Fact p.Prime] {X Y : Type} [Fintype X] [DecidableEq Y] (π : X → Y) (y : Y) (r : ℤ_[p]) :
    cor p π (AddMonoidAlgebra.single y r) = r • ∑ x ∈ Finset.univ.filter (fun x => π x = y), AddMonoidAlgebra.single x (1 : ℤ_[p]) := by
  simp [cor]

lemma proj_single (p : ℕ) [Fact p.Prime] {X Y : Type} (f : X → Y) (x : X) (r : ℤ_[p]) :
    proj p f (AddMonoidAlgebra.single x r) = AddMonoidAlgebra.single (f x) r := by
  simp [proj, AddMonoidAlgebra.mapDomainLinearMap]

lemma key (p : ℕ) [Fact p.Prime] (n : ℕ) (a : An p n) :
    ∑ z ∈ (univ : Finset (An p (n+1))).filter (fun z => redA p n z = a),
        AddMonoidAlgebra.single (res p (n+1) z) (1 : ℤ_[p]) =
      (p : ℤ_[p]) • ∑ u ∈ (univ : Finset (Gn p (n+1))).filter (fun u => redG p n u = a.1),
        AddMonoidAlgebra.single u (1 : ℤ_[p]) := by
  have hf : (univ : Finset (An p (n+1))).filter (fun z => redA p n z = a) =
      (univ.filter (fun u : Gn p (n+1) => redG p n u = a.1)) ×ˢ
        (univ.filter (fun v : Gn p (n+1) => redG p n v = a.2)) := by
    rw [← Finset.filter_product, ← Finset.univ_product_univ]
    congr 1
    ext z
    simp [redA, Prod.ext_iff]
  rw [hf, Finset.sum_product, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  simp only [res, AddMonoidHom.coe_fst, sum_const, fib, Nat.cast_smul_eq_nsmul]

end OMA.W488582

theorem OMA.solution : type_of% @OMA.S_mo_488582.main := by
  intro p _ n x
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, smul_add, hf, hg]
  | single a r =>
    rw [OMA.W488582.cor_single, map_smul, map_sum]
    simp only [OMA.W488582.proj_single]
    rw [OMA.W488582.key, OMA.W488582.cor_single, smul_comm]
    rfl
