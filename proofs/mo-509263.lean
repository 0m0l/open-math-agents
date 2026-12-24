import OMAStatements.S_mo_509263
import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

open OMA.S_mo_509263

namespace JetProof

private abbrev ringOf (R : CommRingData) : CommRing R.Carrier :=
  letI : Add R.Carrier := ⟨R.add⟩
  letI : Mul R.Carrier := ⟨R.mul⟩
  letI : Neg R.Carrier := ⟨R.neg⟩
  letI : Zero R.Carrier := ⟨R.zero⟩
  letI : One R.Carrier := ⟨R.one⟩
  CommRing.ofMinimalAxioms R.add_assoc R.zero_add R.add_left_neg
    R.mul_assoc R.mul_comm R.one_mul R.left_distrib

private lemma jet (R : CommRingData) {I : Type} (K : KillingJetData R I) (i j k : I) :
    R.add (K.T i j k) (K.T i j k) = R.add (K.C k j i) (K.C k j i) := by
  let _ := ringOf R
  have hc (a b c : I) : K.C a b c = K.T a b c + K.T b c a := by
    have hr : K.T a b c + -K.T b a c = K.C a b c := K.ricci_comm a b c
    have hs : K.T b a c + K.T b c a = 0 := K.killing_skew b a c
    linear_combination -hr - hs
  have hb : K.C i j k + K.C j k i + K.C k i j = 0 := K.bianchi1 i j k
  have hs : K.C j k i + K.C k j i = 0 := K.curv_skew j k i
  change K.T i j k + K.T i j k = K.C k j i + K.C k j i
  linear_combination hb - 2 * hs - hc i j k + hc j k i - hc k i j

private lemma count (m : ℕ) :
    2 * (upperPairsAux m).length + m = m * m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [upperPairsAux, List.length_append, List.length_map, List.length_range]
    simp only [Nat.succ_eq_add_one, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega

private lemma bounds (m : ℕ) (p : ℕ × ℕ) (hp : p ∈ upperPairsAux m) :
    p.1 < p.2 ∧ p.2 < m := by
  induction m with
  | zero => simp [upperPairsAux] at hp
  | succ m ih =>
    rw [upperPairsAux, List.mem_append] at hp
    rcases hp with h | h
    · exact ⟨(ih h).1, Nat.lt_succ_of_lt (ih h).2⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
      exact ⟨List.mem_range.mp hi, Nat.lt_succ_self m⟩

private lemma sum_eq {n : ℕ} (f : Fin n → ℤ) (m : ℕ) (hm : m ≤ n) :
    intSumAux f m hm = ∑ i : Fin m, f (Fin.castLE hm i) := by
  induction m with
  | zero => simp [intSumAux]
  | succ m ih =>
    rw [intSumAux, ih, Fin.sum_univ_castSucc]
    rfl

private lemma periodic {m : ℕ} (K : AffineKilling m) :
    IsTorusPeriodic K ↔ ∀ i j, K.rot i j = 0 := by
  constructor
  · intro h i j
    have e := h (fun _ => 0) (fun k => if k = j then 1 else 0) i
    simpa [evalAffineKilling, sum_eq, mul_ite] using e
  · intro h x v i
    simp [evalAffineKilling, h]

end JetProof

open JetProof

theorem OMA.solution : type_of% @OMA.S_mo_509263.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m
    have h := count m
    have hs : (upperPairsAux m).length = skewDim m := by
      unfold skewDim
      rw [Nat.mul_sub, Nat.mul_one]
      omega
    refine ⟨hs, bounds m, ?_⟩
    rw [← hs]
    unfold maxSymDim
    rw [Nat.mul_add, Nat.mul_one]
    have hm : 2 ≤ m → m * 2 ≤ m * m := Nat.mul_le_mul_left m
    omega
  · intro R I K i j k
    have h := jet R K i j k
    exact ⟨h, fun cancel => cancel _ _ h⟩
  · intro R I g hg k₀ i j k l
    let _ := ringOf R
    have ha (a b : R.Carrier) : R.add a b = a + b := rfl
    have hm (a b : R.Carrier) : R.mul a b = a * b := rfl
    have hn (a : R.Carrier) : R.neg a = -a := rfl
    have hz : R.zero = 0 := rfl
    simp only [constCurvRiem, ha, hm, hn, hz]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · ring
    · ring
    · rw [hg k i, hg l j, hg k j, hg l i]
      ring
    · rw [hg k j, hg l k, hg l j]
      ring
    · rw [hg j i]
  · intro m
    refine ⟨periodic, ?_⟩
    intro hm
    let K : AffineKilling m :=
      { trans := fun _ => 0
        rot := fun i j => (i.val : ℤ) - j.val
        rot_skew := by intros; ring }
    refine ⟨K, fun h => ?_⟩
    have e := (periodic K).mp h ⟨0, by omega⟩ ⟨1, hm⟩
    simp [K] at e
