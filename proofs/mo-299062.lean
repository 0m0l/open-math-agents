import OMAStatements.S_mo_299062
import Mathlib

-- Problem: mo-299062
-- Upstream: https://mathoverflow.net/questions/299062
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


open OMA.S_mo_299062
namespace OMA.Aux_mo_299062
variable {k : Type} [CommRing k]

lemma transfer (p f : k) (hf : ∀ a, f * a = 0 → a = 0)
    (h : IsFlatQuot p f) : IsNZDModPi p f := by
  rintro g ⟨q, eq⟩
  obtain ⟨t, rfl⟩ := h q ⟨g, eq.symm⟩
  exact ⟨t, sub_eq_zero.mp (hf (g - p * t) (by rw [mul_sub, eq]; ring))⟩

lemma sums (i : ℕ) (f : ℕ → k) : finSumR i f = ∑ j ∈ Finset.range i, f j := by
  induction i with
  | zero => simp [finSumR]
  | succ i ih => rw [finSumR, ih, Finset.sum_range_succ]

lemma flipSum (i : ℕ) (f g : ℕ → k) :
    finSumR i (fun j => f j * g (i - 1 - j)) =
    finSumR i (fun j => g j * f (i - 1 - j)) := by
  rw [sums, sums, ← Finset.sum_range_reflect (fun j => g j * f (i - 1 - j))]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [Finset.mem_range] at hj
  rw [show i - 1 - (i - 1 - j) = j by omega, mul_comm]

omit [CommRing k] in
lemma extN {f g : NodeFiber k} (c : f.const = g.const)
    (x : ∀ i, f.xCoeff i = g.xCoeff i) (y : ∀ i, f.yCoeff i = g.yCoeff i) : f = g := by
  cases f
  cases g
  simp only [NodeFiber.mk.injEq]
  exact ⟨c, funext x, funext y⟩

lemma laws (f g h : NodeFiber k) :
    nfMul f g = nfMul g f ∧ nfMul nfOne f = f ∧
    nfMul f (nfAdd g h) = nfAdd (nfMul f g) (nfMul f h) ∧
    nfMul (nfX (k := k)) nfY = nfZero := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply extN
    · exact mul_comm _ _
    all_goals intro i; simp only [nfMul]; rw [flipSum]; ring
  · apply extN <;> simp [nfMul, nfOne, sums]
  · apply extN <;> simp [nfMul, nfAdd, sums, mul_add, Finset.sum_add_distrib] <;> intros <;> ring
  · apply extN <;> simp [nfMul, nfX, nfY, nfZero, sums]

lemma killX (b : k) : nfMul (linSection 0 b) nfX = nfZero := by
  apply extN <;> simp [nfMul, linSection, nfX, nfZero, sums]

lemma killY (a : k) : nfMul (linSection a 0) nfY = nfZero := by
  apply extN <;> simp [nfMul, linSection, nfY, nfZero, sums]

lemma regular {K : Type} [Field K] (a b : K) :
    (∀ g : NodeFiber K, nfMul (linSection a b) g = nfZero → g = nfZero) ↔
      (a ≠ 0 ∧ b ≠ 0) := by
  constructor
  · intro h
    constructor
    · rintro rfl
      simpa [nfX, nfZero] using congrArg (fun g => g.xCoeff 0) (h nfX (killX b))
    · rintro rfl
      simpa [nfY, nfZero] using congrArg (fun g => g.yCoeff 0) (h nfY (killY a))
  · rintro ⟨ha,hb⟩ g hg
    apply extN
    · simpa [nfMul, linSection, nfZero, sums, ha] using congrArg (fun f => f.xCoeff 0) hg
    · intro i
      simpa [nfMul, linSection, nfZero, sums, ite_mul, ha] using
        congrArg (fun f => f.xCoeff (i+1)) hg
    · intro i
      simpa [nfMul, linSection, nfZero, sums, ite_mul, hb] using
        congrArg (fun f => f.yCoeff (i+1)) hg

lemma dot {n : ℕ} (u v : Fin n → k) : finDot u v = ∑ i, u i * v i := by
  induction n with
  | zero => simp [finDot]
  | succ n ih => rw [finDot, ih, Fin.sum_univ_castSucc]

lemma avoid {K : Type} [Field K] [Infinite K] {n : ℕ} (ls : List (Fin n → K))
    (h : ∀ l ∈ ls, ∃ v, finDot l v ≠ 0) :
    ∃ w, ∀ l ∈ ls, finDot l w ≠ 0 := by
  classical
  induction ls with
  | nil => exact ⟨0, by simp⟩
  | cons a ls ih =>
    obtain ⟨v,hv⟩ := h a (by simp)
    obtain ⟨w,hw⟩ := ih (fun l hl => h l (List.mem_cons_of_mem _ hl))
    let bad := (a :: ls).toFinset.image (fun l => -finDot l v / finDot l w)
    obtain ⟨t,ht⟩ := bad.finite_toSet.exists_notMem
    refine ⟨fun i => v i + t * w i, ?_⟩
    intro l hl hz
    have e : finDot l v + t * finDot l w = 0 := by
      simpa only [dot, mul_add, mul_left_comm (l _) t, Finset.sum_add_distrib,
        Finset.mul_sum] using hz
    by_cases z : finDot l w = 0
    · rcases List.mem_cons.mp hl with rfl | hm
      · exact hv (by simpa [z] using e)
      · exact hw l hm z
    apply ht
    exact Finset.mem_image.mpr ⟨l, List.mem_toFinset.mpr hl,
      ((eq_div_iff z).mpr (by linear_combination e)).symm⟩

end OMA.Aux_mo_299062
open OMA.Aux_mo_299062

theorem OMA.solution : type_of% @OMA.S_mo_299062.main := by
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro A inst p f hp hf
    exact ⟨transfer p f hf, transfer f p hp⟩
  · intro k inst f g h
    exact laws f g h
  · intro k inst a b
    exact regular a b
  · intro k inst
    refine ⟨⟨nfY, ?_, killY 1⟩, (regular 1 1).mpr ⟨one_ne_zero, one_ne_zero⟩⟩
    intro e
    simpa [nfY, nfZero] using congrArg (fun g => g.yCoeff 0) e
  · rintro k inst n c ⟨i,hi⟩
    obtain ⟨j,hj⟩ := exists_ne i
    refine ⟨fun r => (if r = j then c i else 0) - (if r = i then c j else 0),
      ⟨j, by simp [hj, hi]⟩, ?_⟩
    simp [dot, mul_sub, mul_ite, Finset.sum_sub_distrib, mul_comm]
  · intro k inst dec seq inj n ls h
    let : Infinite k := Infinite.of_injective seq inj
    exact avoid ls h
