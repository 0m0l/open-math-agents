import OMAStatements.S_mo_131272
import Mathlib

open OMA.S_mo_131272

namespace CentralizerProof

variable {K : Type} [CommRing K]

lemma assoc2 (A B C : Fin 2 → Fin 2 → K) :
    mat2Mul (mat2Mul A B) C = mat2Mul A (mat2Mul B C) := by
  funext i j
  unfold mat2Mul
  ring

lemma one2 (A : Fin 2 → Fin 2 → K) : mat2Mul mat2One A = A := by
  funext i j
  fin_cases i <;> simp [mat2Mul, mat2One, mat2, Fin.ext_iff]

lemma square2 (d : K) (g h : Fin 2 → Fin 2 → K)
    (gh : mat2Mul g h = mat2One) (hg : mat2Mul h g = mat2One) :
    let T := mat2Mul (mat2Mul g (ellipticS d)) h
    mat2Mul T T 0 0 = d := by
  dsimp only
  rw [assoc2, ← assoc2 h, ← assoc2 h, hg, one2, assoc2 g]
  have e := congrFun (congrFun gh 0) 0
  simp [mat2Mul, mat2One, mat2] at e
  simp [mat2Mul, ellipticS, mat2]
  linear_combination d * e

lemma diagonal (M : Fin 4 → Fin 4 → K) (d : Fin 4 → K) :
    commutes4 M (diag4 d) ↔ ∀ i j, (d i - d j) * M i j = 0 := by
  have l (i j) : mat4Mul M (diag4 d) i j = M i j * d j := by
    fin_cases j <;> simp [mat4Mul, diag4, Fin.ext_iff]
  have r (i j) : mat4Mul (diag4 d) M i j = d i * M i j := by
    fin_cases i <;> simp [mat4Mul, diag4, Fin.ext_iff]
  simp only [commutes4, funext_iff, l, r, sub_mul, sub_eq_zero]
  constructor
  · intro H i j
    rw [← H i j, mul_comm]
  · intro H i j
    rw [H i j, mul_comm]

end CentralizerProof

open CentralizerProof

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_131272.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n f g h w v
    refine ⟨rfl, rfl, rfl, fun hw hv => ⟨?_, hw⟩⟩
    funext x
    have e : v (w (g (v x))) = g (v x) := congrFun hv _
    simp only [permConj, permComp, e]
  · intro K inst _ _ d hn
    constructor
    · intro a b a' b'
      constructor <;> funext i j <;> fin_cases i <;> fin_cases j <;>
        simp [mat2Mul, ellipticTorusElem, ellipticS, mat2] <;> ring
    · intro g h gh hg ht
      apply hn (mat2Mul (mat2Mul g (ellipticS d)) h 0 0)
      have e := square2 d g h gh hg
      change mat2Mul (mat2Mul g (ellipticS d)) h ⟨1, Nat.one_lt_two⟩ 0 = 0 at ht
      dsimp only at e
      rw [mat2Mul, ht, mul_zero, add_zero] at e
      exact e
  · have inv : permComp s4_swapBlocks s4_swapBlocks = permId 4 := by
      funext i
      fin_cases i <;> rfl
    have n1 : permConj s4_swapBlocks s4_swapBlocks s4_s1 ≠ s4_s1 := by
      intro h
      exact absurd (congrFun h 0) (by decide)
    have n3 : permConj s4_swapBlocks s4_swapBlocks s4_s3 ≠ s4_s3 := by
      intro h
      exact absurd (congrFun h 0) (by decide)
    refine ⟨⟨rfl, rfl, fun _ h => h⟩, ⟨inv, inv, ?_⟩, ?_, fun _ h => ⟨h, rfl⟩,
      ?_, fun h => n1 h.2, fun h => n3 h.2⟩
    · rintro x (rfl | rfl | rfl | rfl)
      · exact Or.inl inv
      · right; right; left; funext i; fin_cases i <;> rfl
      · right; left; funext i; fin_cases i <;> rfl
      · right; right; right; funext i; fin_cases i <;> rfl
    · rintro (h | h | h | h) <;> exact absurd (congrFun h 0) (by decide)
    · intro x
      constructor
      · rintro ⟨(rfl | rfl | rfl | rfl), h⟩
        · exact Or.inl rfl
        · exact (n1 h).elim
        · exact (n3 h).elim
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, inv⟩
        · refine ⟨Or.inr (Or.inr (Or.inr rfl)), ?_⟩
          funext i
          fin_cases i <;> rfl
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro K inst a b c hab hac hbc ds dt
      refine ⟨?_, ?_, ?_⟩
      · intro M h
        rw [diagonal] at h ⊢
        intro i j
        specialize h i j
        have hba (x : K) (e : (b - a) * x = 0) : x = 0 := by
          apply hab
          linear_combination -e
        dsimp only [ds, dt] at h ⊢
        split_ifs at h ⊢ <;> first | assumption | rw [sub_self, zero_mul] | rw [hab _ h, mul_zero] | rw [hba _ h, mul_zero]
      · rw [diagonal]
        intro i j
        dsimp only [dt, witnessE12]
        split_ifs <;> try simp
        all_goals exfalso; omega
      · rw [diagonal]
        intro h
        have e := h 1 2
        simp [ds, witnessE12, sub_eq_zero, hbc] at e
    · intro h
      exact absurd (h 0 rfl) (by unfold rootSetJ23; decide)
    · funext i
      fin_cases i <;> rfl
    · funext i
      fin_cases i <;> rfl
    · rintro x (rfl | rfl)
      · refine ⟨rfl, permId 4, ?_, ?_⟩ <;> funext i <;> fin_cases i <;> rfl
      · refine ⟨rfl, s4_s3, ?_, ?_⟩ <;> funext i <;> fin_cases i <;> rfl
