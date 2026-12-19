import OMAStatements.S_mo_204066
import Mathlib

namespace OMA_mo_204066

open OMA.S_mo_204066

inductive Gen
  | Apos | Aneg | Bpos | Bneg
  deriving DecidableEq

def Gen.isInv : Gen → Gen → Bool
  | .Apos, .Aneg => true
  | .Aneg, .Apos => true
  | .Bpos, .Bneg => true
  | .Bneg, .Bpos => true
  | _, _ => false

def Reduced : List Gen → Prop
  | [] => True
  | [_] => True
  | g₁ :: g₂ :: rest => g₁.isInv g₂ = false ∧ Reduced (g₂ :: rest)

def evalMod (p : ℕ) : Gen → Matrix.SpecialLinearGroup (Fin 2) (ZMod p)
  | .Apos => genA p
  | .Aneg => (genA p)⁻¹
  | .Bpos => genB p
  | .Bneg => (genB p)⁻¹

def evalWordMod (p : ℕ) : List Gen → Matrix.SpecialLinearGroup (Fin 2) (ZMod p)
  | [] => 1
  | g :: gs => evalMod p g * evalWordMod p gs

def evalZ : Gen → Matrix (Fin 2) (Fin 2) ℤ
  | .Apos => !![1, 2; 0, 1]
  | .Aneg => !![1, -2; 0, 1]
  | .Bpos => !![1, 0; 2, 1]
  | .Bneg => !![1, 0; -2, 1]

def evalWordZ : List Gen → Matrix (Fin 2) (Fin 2) ℤ
  | [] => 1
  | g :: gs => evalZ g * evalWordZ gs

lemma evalMod_mul_inv (p : ℕ) {g₁ g₂ : Gen} (h : g₁.isInv g₂ = true) :
    evalMod p g₁ * evalMod p g₂ = 1 := by
  cases g₁ <;> cases g₂ <;> simp [Gen.isInv] at h <;> simp [evalMod]

lemma evalZ_map (p : ℕ) (g : Gen) :
    (evalZ g).map (Int.cast : ℤ → ZMod p) = ((evalMod p g : Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
  cases g
  · ext i j; fin_cases i <;> fin_cases j <;> simp [evalZ, evalMod, genA]
  · have hinv : (genA p)⁻¹ = ⟨!![1, -2; 0, 1], by simp [Matrix.det_fin_two_of]⟩ := by
      apply inv_eq_of_mul_eq_one_right
      apply Subtype.ext
      change (genA p : Matrix (Fin 2) (Fin 2) (ZMod p)) * !![1, -2; 0, 1] = 1
      ext i j; fin_cases i <;> fin_cases j <;> simp [genA, Matrix.mul_apply]
    rw [evalMod, hinv]
    ext i j; fin_cases i <;> fin_cases j <;> simp [evalZ]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [evalZ, evalMod, genB]
  · have hinv : (genB p)⁻¹ = ⟨!![1, 0; -2, 1], by simp [Matrix.det_fin_two_of]⟩ := by
      apply inv_eq_of_mul_eq_one_right
      apply Subtype.ext
      change (genB p : Matrix (Fin 2) (Fin 2) (ZMod p)) * !![1, 0; -2, 1] = 1
      ext i j; fin_cases i <;> fin_cases j <;> simp [genB, Matrix.mul_apply]
    rw [evalMod, hinv]
    ext i j; fin_cases i <;> fin_cases j <;> simp [evalZ]

lemma evalWordZ_map (p : ℕ) (l : List Gen) :
    (evalWordZ l).map (Int.cast : ℤ → ZMod p) =
      ((evalWordMod p l : Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
  induction l with
  | nil =>
    ext i j; fin_cases i <;> fin_cases j <;> simp [evalWordZ, evalWordMod]
  | cons g gs ih =>
    simp only [evalWordZ, evalWordMod, Matrix.SpecialLinearGroup.coe_mul]
    rw [← evalZ_map p g, ← ih]
    ext i j
    simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma gens_inv_mem {p : ℕ} {x : Matrix.SpecialLinearGroup (Fin 2) (ZMod p)} (hx : x ∈ gens p) :
    x⁻¹ ∈ gens p := by
  rcases hx with rfl | rfl | rfl | rfl <;> simp [gens]

lemma adj_exists_gen {p : ℕ} {u v : Matrix.SpecialLinearGroup (Fin 2) (ZMod p)}
    (h : (SimpleGraph.mulCayley (gens p)).Adj u v) :
    ∃ g : Gen, evalMod p g = u⁻¹ * v := by
  rw [SimpleGraph.mulCayley_adj] at h
  have hmem : u⁻¹ * v ∈ gens p := by
    rcases h.2 with h1 | h2
    · exact h1
    · have := gens_inv_mem h2
      simpa [mul_inv_rev] using this
  rcases hmem with h1 | h2 | h3 | h4
  · exact ⟨.Apos, h1.symm⟩
  · exact ⟨.Aneg, h2.symm⟩
  · exact ⟨.Bpos, h3.symm⟩
  · exact ⟨.Bneg, h4.symm⟩

noncomputable def walkToWord {p : ℕ} :
    ∀ {u v : Matrix.SpecialLinearGroup (Fin 2) (ZMod p)},
      (SimpleGraph.mulCayley (gens p)).Walk u v → List Gen
  | _, _, .nil => []
  | _, _, .cons h rest => (adj_exists_gen h).choose :: walkToWord rest

lemma walkToWord_length {p : ℕ} {u v : Matrix.SpecialLinearGroup (Fin 2) (ZMod p)}
    (w : (SimpleGraph.mulCayley (gens p)).Walk u v) :
    (walkToWord w).length = w.length := by
  induction w with
  | nil => rfl
  | cons h rest ih => simp [walkToWord, ih]

lemma walkToWord_eval {p : ℕ} {u v : Matrix.SpecialLinearGroup (Fin 2) (ZMod p)}
    (w : (SimpleGraph.mulCayley (gens p)).Walk u v) :
    evalWordMod p (walkToWord w) = u⁻¹ * v := by
  induction w with
  | nil => simp [walkToWord, evalWordMod]
  | cons h rest ih =>
    simp only [walkToWord, evalWordMod, ih]
    rw [(adj_exists_gen h).choose_spec]
    group

lemma walkToWord_reduced {p : ℕ} {u v : Matrix.SpecialLinearGroup (Fin 2) (ZMod p)}
    (w : (SimpleGraph.mulCayley (gens p)).Walk u v) (hnd : w.edges.Nodup) :
    Reduced (walkToWord w) := by
  induction w with
  | nil => trivial
  | @cons a b d h1 rest ih =>
    cases rest with
    | nil => trivial
    | @cons _ c _ h2 rest2 =>
      simp only [walkToWord, Reduced]
      refine ⟨?_, ih (List.Nodup.of_cons hnd)⟩
      by_contra hinv
      have htrue : (adj_exists_gen h1).choose.isInv (adj_exists_gen h2).choose = true := by
        cases h : (adj_exists_gen h1).choose.isInv (adj_exists_gen h2).choose <;> simp_all
      have hmul := evalMod_mul_inv p htrue
      rw [(adj_exists_gen h1).choose_spec, (adj_exists_gen h2).choose_spec] at hmul
      have hsame : a = c := inv_mul_eq_one.mp (by simpa [mul_assoc] using hmul)
      have hne := (List.nodup_cons.mp hnd).1
      subst hsame
      exact hne (by simp [SimpleGraph.Walk.darts_cons, SimpleGraph.Dart.edge, Sym2.eq_swap])

inductive Block
  | Apos (n : ℕ) | Aneg (n : ℕ) | Bpos (n : ℕ) | Bneg (n : ℕ)

def Block.isA : Block → Bool
  | .Apos _ | .Aneg _ => true
  | .Bpos _ | .Bneg _ => false

def Block.toGen : Block → Gen
  | .Apos _ => .Apos
  | .Aneg _ => .Aneg
  | .Bpos _ => .Bpos
  | .Bneg _ => .Bneg

def Gen.toBlock : Gen → Block
  | .Apos => .Apos 0
  | .Aneg => .Aneg 0
  | .Bpos => .Bpos 0
  | .Bneg => .Bneg 0

def pushGen (g : Gen) : List Block → List Block
  | .Apos n :: bs => match g with | .Apos => .Apos (n + 1) :: bs | _ => g.toBlock :: .Apos n :: bs
  | .Aneg n :: bs => match g with | .Aneg => .Aneg (n + 1) :: bs | _ => g.toBlock :: .Aneg n :: bs
  | .Bpos n :: bs => match g with | .Bpos => .Bpos (n + 1) :: bs | _ => g.toBlock :: .Bpos n :: bs
  | .Bneg n :: bs => match g with | .Bneg => .Bneg (n + 1) :: bs | _ => g.toBlock :: .Bneg n :: bs
  | [] => [g.toBlock]

def compress : List Gen → List Block
  | [] => []
  | g :: gs => pushGen g (compress gs)

def Alternating : List Block → Prop
  | [] => True
  | [_] => True
  | b₁ :: b₂ :: bs => b₁.isA ≠ b₂.isA ∧ Alternating (b₂ :: bs)

def evalBlockZ : Block → Matrix (Fin 2) (Fin 2) ℤ
  | .Apos n => !![1, 2 * ((n : ℤ) + 1); 0, 1]
  | .Aneg n => !![1, -2 * ((n : ℤ) + 1); 0, 1]
  | .Bpos n => !![1, 0; 2 * ((n : ℤ) + 1), 1]
  | .Bneg n => !![1, 0; -2 * ((n : ℤ) + 1), 1]

def evalBlocksZ : List Block → Matrix (Fin 2) (Fin 2) ℤ
  | [] => 1
  | b :: bs => evalBlockZ b * evalBlocksZ bs

lemma evalBlockZ_toBlock (g : Gen) : evalBlockZ g.toBlock = evalZ g := by
  cases g <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [Gen.toBlock, evalBlockZ, evalZ]

lemma evalBlocksZ_pushGen (g : Gen) (bs : List Block) :
    evalBlocksZ (pushGen g bs) = evalZ g * evalBlocksZ bs := by
  cases bs with
  | nil => simp [pushGen, evalBlocksZ, evalBlockZ_toBlock]
  | cons b rest =>
    cases b with
    | Apos n =>
      cases g
      · simp only [pushGen, evalBlocksZ, ← Matrix.mul_assoc]
        congr 1; ext i j; fin_cases i <;> fin_cases j <;> (simp [evalBlockZ, evalZ, Matrix.mul_apply]; try ring)
      · simp [pushGen, evalBlocksZ, evalBlockZ_toBlock]
      · simp [pushGen, evalBlocksZ, evalBlockZ_toBlock]
      · simp [pushGen, evalBlocksZ, evalBlockZ_toBlock]
    | Aneg n =>
      cases g
      · simp [pushGen, evalBlocksZ, evalBlockZ_toBlock]
      · simp only [pushGen, evalBlocksZ, ← Matrix.mul_assoc]
        congr 1; ext i j; fin_cases i <;> fin_cases j <;> (simp [evalBlockZ, evalZ, Matrix.mul_apply]; try ring)
      · simp [pushGen, evalBlocksZ, evalBlockZ_toBlock]
      · simp [pushGen, evalBlocksZ, evalBlockZ_toBlock]
    | Bpos n =>
      cases g
      · simp [pushGen, evalBlocksZ, evalBlockZ_toBlock]
      · simp [pushGen, evalBlocksZ, evalBlockZ_toBlock]
      · simp only [pushGen, evalBlocksZ, ← Matrix.mul_assoc]
        congr 1; ext i j; fin_cases i <;> fin_cases j <;> (simp [evalBlockZ, evalZ, Matrix.mul_apply]; try ring)
      · simp [pushGen, evalBlocksZ, evalBlockZ_toBlock]
    | Bneg n =>
      cases g
      · simp [pushGen, evalBlocksZ, evalBlockZ_toBlock]
      · simp [pushGen, evalBlocksZ, evalBlockZ_toBlock]
      · simp [pushGen, evalBlocksZ, evalBlockZ_toBlock]
      · simp only [pushGen, evalBlocksZ, ← Matrix.mul_assoc]
        congr 1; ext i j; fin_cases i <;> fin_cases j <;> (simp [evalBlockZ, evalZ, Matrix.mul_apply]; try ring)

lemma evalBlocksZ_compress (l : List Gen) : evalBlocksZ (compress l) = evalWordZ l := by
  induction l with
  | nil => rfl
  | cons g gs ih => simp [compress, evalBlocksZ_pushGen, evalWordZ, ih]

lemma compress_spec (g : Gen) (gs : List Gen) (hred : Reduced (g :: gs)) :
    ∃ b bs, compress (g :: gs) = b :: bs ∧ b.toGen = g ∧ Alternating (b :: bs) := by
  induction gs generalizing g with
  | nil =>
    exact ⟨g.toBlock, [], rfl, by cases g <;> rfl, trivial⟩
  | cons g₂ rest ih =>
    rcases hred with ⟨hinv, hred'⟩
    rcases ih g₂ hred' with ⟨b, bs, hcomp, hgen, halt⟩
    rw [compress, hcomp]
    cases g <;> cases b <;> simp only [Block.toGen] at hgen <;> subst hgen <;>
      simp [Gen.isInv] at hinv <;> simp only [pushGen, Gen.toBlock]
    all_goals
      refine ⟨_, _, rfl, by rfl, ?_⟩
      first
        | exact ⟨by simp [Block.isA], halt⟩
        | (cases bs with | nil => trivial | cons b₂ bs₂ => exact halt)

def actM (M : Matrix (Fin 2) (Fin 2) ℤ) (v : ℤ × ℤ) : ℤ × ℤ :=
  (M 0 0 * v.1 + M 0 1 * v.2, M 1 0 * v.1 + M 1 1 * v.2)

lemma actM_mul (M N : Matrix (Fin 2) (Fin 2) ℤ) (v : ℤ × ℤ) :
    actM (M * N) v = actM M (actM N v) := by
  simp only [actM, Matrix.mul_apply, Fin.sum_univ_two]
  ext <;> ring

lemma actM_one (v : ℤ × ℤ) : actM 1 v = v := by
  simp [actM]

lemma actM_block_A (b : Block) (hA : b.isA = true) (v : ℤ × ℤ) (hv : |v.1| < |v.2|) :
    let w := actM (evalBlockZ b) v
    |w.2| < |w.1| ∧ |v.2| < |w.1| := by
  cases b with
  | Apos n =>
    have hw : actM (evalBlockZ (.Apos n)) v = (v.1 + 2 * ((n : ℤ) + 1) * v.2, v.2) := by
      simp [actM, evalBlockZ]
    dsimp only
    rw [hw]
    have h1 : 2 * |v.2| ≤ |2 * ((n : ℤ) + 1) * v.2| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ 2),
        abs_of_nonneg (by positivity : (0 : ℤ) ≤ (n : ℤ) + 1)]
      nlinarith [abs_nonneg v.2]
    have h2 : |2 * ((n : ℤ) + 1) * v.2| - |v.1| ≤ |v.1 + 2 * ((n : ℤ) + 1) * v.2| := by
      have := abs_sub_abs_le_abs_sub (2 * ((n : ℤ) + 1) * v.2) (-v.1)
      simpa [add_comm, sub_neg_eq_add, abs_neg] using this
    exact ⟨by linarith, by linarith⟩
  | Aneg n =>
    have hw : actM (evalBlockZ (.Aneg n)) v = (v.1 + -2 * ((n : ℤ) + 1) * v.2, v.2) := by
      simp [actM, evalBlockZ]
    dsimp only
    rw [hw]
    have h1 : 2 * |v.2| ≤ |(-2 * ((n : ℤ) + 1)) * v.2| := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by positivity : (0 : ℤ) ≤ 2),
        abs_of_nonneg (by positivity : (0 : ℤ) ≤ (n : ℤ) + 1)]
      nlinarith [abs_nonneg v.2]
    have h2 : |(-2 * ((n : ℤ) + 1)) * v.2| - |v.1| ≤ |v.1 + -2 * ((n : ℤ) + 1) * v.2| := by
      have := abs_sub_abs_le_abs_sub ((-2 * ((n : ℤ) + 1)) * v.2) (-v.1)
      simpa [add_comm, sub_neg_eq_add, abs_neg] using this
    exact ⟨by linarith, by linarith⟩
  | Bpos _ => simp [Block.isA] at hA
  | Bneg _ => simp [Block.isA] at hA

lemma actM_block_B (b : Block) (hB : b.isA = false) (v : ℤ × ℤ) (hv : |v.2| < |v.1|) :
    let w := actM (evalBlockZ b) v
    |w.1| < |w.2| ∧ |v.1| < |w.2| := by
  cases b with
  | Apos _ => simp [Block.isA] at hB
  | Aneg _ => simp [Block.isA] at hB
  | Bpos n =>
    have hw : actM (evalBlockZ (.Bpos n)) v = (v.1, 2 * ((n : ℤ) + 1) * v.1 + v.2) := by
      simp [actM, evalBlockZ]
    dsimp only
    rw [hw]
    have h1 : 2 * |v.1| ≤ |2 * ((n : ℤ) + 1) * v.1| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ 2),
        abs_of_nonneg (by positivity : (0 : ℤ) ≤ (n : ℤ) + 1)]
      nlinarith [abs_nonneg v.1]
    have h2 : |2 * ((n : ℤ) + 1) * v.1| - |v.2| ≤ |2 * ((n : ℤ) + 1) * v.1 + v.2| := by
      have := abs_sub_abs_le_abs_sub (2 * ((n : ℤ) + 1) * v.1) (-v.2)
      simpa [sub_neg_eq_add, abs_neg] using this
    exact ⟨by linarith, by linarith⟩
  | Bneg n =>
    have hw : actM (evalBlockZ (.Bneg n)) v = (v.1, -2 * ((n : ℤ) + 1) * v.1 + v.2) := by
      simp [actM, evalBlockZ]
    dsimp only
    rw [hw]
    have h1 : 2 * |v.1| ≤ |(-2 * ((n : ℤ) + 1)) * v.1| := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by positivity : (0 : ℤ) ≤ 2),
        abs_of_nonneg (by positivity : (0 : ℤ) ≤ (n : ℤ) + 1)]
      nlinarith [abs_nonneg v.1]
    have h2 : |(-2 * ((n : ℤ) + 1)) * v.1| - |v.2| ≤ |-2 * ((n : ℤ) + 1) * v.1 + v.2| := by
      have := abs_sub_abs_le_abs_sub ((-2 * ((n : ℤ) + 1)) * v.1) (-v.2)
      simpa [sub_neg_eq_add, abs_neg] using this
    exact ⟨by linarith, by linarith⟩

lemma ping_pong (b : Block) (bs : List Block) (halt : Alternating (b :: bs)) (v : ℤ × ℤ)
    (hv : if ((b :: bs).getLast (by simp)).isA then |v.1| < |v.2| else |v.2| < |v.1|) :
    let w := actM (evalBlocksZ (b :: bs)) v
    (if b.isA then |w.2| < |w.1| ∧ max |v.1| |v.2| < |w.1|
     else |w.1| < |w.2| ∧ max |v.1| |v.2| < |w.2|) := by
  induction bs generalizing b with
  | nil =>
    simp only [List.getLast_singleton] at hv
    simp only [evalBlocksZ, mul_one]
    cases hb : b.isA
    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hv ⊢
      have ⟨h1, h2⟩ := actM_block_B b hb v hv
      exact ⟨h1, max_lt h2 (lt_trans hv h2)⟩
    · simp only [hb, ↓reduceIte] at hv ⊢
      have ⟨h1, h2⟩ := actM_block_A b hb v hv
      exact ⟨h1, max_lt (lt_trans hv h2) h2⟩
  | cons b₂ rest ih =>
    rcases halt with ⟨hne, halt'⟩
    have hv' : if ((b₂ :: rest).getLast (by simp)).isA then |v.1| < |v.2| else |v.2| < |v.1| := by
      simpa [List.getLast_cons (List.cons_ne_nil b₂ rest)] using hv
    have hih := ih b₂ halt' hv'
    dsimp only
    rw [show evalBlocksZ (b :: b₂ :: rest) = evalBlockZ b * evalBlocksZ (b₂ :: rest) from rfl,
      actM_mul]
    cases hb : b.isA <;> cases hb₂ : b₂.isA
    · exfalso; exact hne (hb.trans hb₂.symm)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      simp only [hb₂, ↓reduceIte] at hih
      have ⟨h1, h2⟩ := actM_block_B b hb _ hih.1
      exact ⟨h1, lt_trans hih.2 h2⟩
    · simp only [↓reduceIte]
      simp only [hb₂, Bool.false_eq_true, ↓reduceIte] at hih
      have ⟨h1, h2⟩ := actM_block_A b hb _ hih.1
      exact ⟨h1, lt_trans hih.2 h2⟩
    · exfalso; exact hne (hb.trans hb₂.symm)

lemma evalWordZ_ne_one {l : List Gen} (hne : l ≠ []) (hred : Reduced l) :
    evalWordZ l ≠ 1 := by
  cases l with
  | nil => exact absurd rfl hne
  | cons g gs =>
    rcases compress_spec g gs hred with ⟨b, bs, hcomp, _, halt⟩
    rw [← evalBlocksZ_compress, hcomp]
    intro heq
    cases hlast : ((b :: bs).getLast (by simp)).isA
    · have hpp := ping_pong b bs halt (1, 0) (by simp [hlast])
      rw [heq, actM_one] at hpp
      cases hb : b.isA <;> simp [hb] at hpp
    · have hpp := ping_pong b bs halt (0, 1) (by simp [hlast])
      rw [heq, actM_one] at hpp
      cases hb : b.isA <;> simp [hb] at hpp

lemma evalWordZ_entry_bound (l : List Gen) :
    ∀ i j : Fin 2, |(evalWordZ l) i j| ≤ (3 : ℤ) ^ l.length := by
  induction l with
  | nil =>
    intro i j; fin_cases i <;> fin_cases j <;> simp [evalWordZ]
  | cons g gs ih =>
    intro i j
    simp only [evalWordZ, List.length_cons, pow_succ']
    have h0 := ih 0 j
    have h1 := ih 1 j
    have h3 : (0 : ℤ) ≤ 3 ^ gs.length := by positivity
    cases g <;> fin_cases i
    · have hm : (evalZ .Apos * evalWordZ gs) 0 j = evalWordZ gs 0 j + 2 * evalWordZ gs 1 j := by
        simp [evalZ, Matrix.mul_apply, Fin.sum_univ_two]
      change |(evalZ .Apos * evalWordZ gs) 0 j| ≤ _
      rw [hm]
      have := abs_add_le (evalWordZ gs 0 j) (2 * evalWordZ gs 1 j)
      rw [abs_mul] at this; norm_num at this; linarith
    · have hm : (evalZ .Apos * evalWordZ gs) 1 j = evalWordZ gs 1 j := by
        simp [evalZ, Matrix.mul_apply, Fin.sum_univ_two]
      change |(evalZ .Apos * evalWordZ gs) 1 j| ≤ _
      rw [hm]; linarith
    · have hm : (evalZ .Aneg * evalWordZ gs) 0 j = evalWordZ gs 0 j + -2 * evalWordZ gs 1 j := by
        simp [evalZ, Matrix.mul_apply, Fin.sum_univ_two]
      change |(evalZ .Aneg * evalWordZ gs) 0 j| ≤ _
      rw [hm]
      have := abs_add_le (evalWordZ gs 0 j) (-2 * evalWordZ gs 1 j)
      rw [abs_mul, abs_neg, abs_of_nonneg (by decide : (0 : ℤ) ≤ 2)] at this; linarith
    · have hm : (evalZ .Aneg * evalWordZ gs) 1 j = evalWordZ gs 1 j := by
        simp [evalZ, Matrix.mul_apply, Fin.sum_univ_two]
      change |(evalZ .Aneg * evalWordZ gs) 1 j| ≤ _
      rw [hm]; linarith
    · have hm : (evalZ .Bpos * evalWordZ gs) 0 j = evalWordZ gs 0 j := by
        simp [evalZ, Matrix.mul_apply, Fin.sum_univ_two]
      change |(evalZ .Bpos * evalWordZ gs) 0 j| ≤ _
      rw [hm]; linarith
    · have hm : (evalZ .Bpos * evalWordZ gs) 1 j = 2 * evalWordZ gs 0 j + evalWordZ gs 1 j := by
        simp [evalZ, Matrix.mul_apply, Fin.sum_univ_two]
      change |(evalZ .Bpos * evalWordZ gs) 1 j| ≤ _
      rw [hm]
      have := abs_add_le (2 * evalWordZ gs 0 j) (evalWordZ gs 1 j)
      rw [abs_mul] at this; norm_num at this; linarith
    · have hm : (evalZ .Bneg * evalWordZ gs) 0 j = evalWordZ gs 0 j := by
        simp [evalZ, Matrix.mul_apply, Fin.sum_univ_two]
      change |(evalZ .Bneg * evalWordZ gs) 0 j| ≤ _
      rw [hm]; linarith
    · have hm : (evalZ .Bneg * evalWordZ gs) 1 j = -2 * evalWordZ gs 0 j + evalWordZ gs 1 j := by
        simp [evalZ, Matrix.mul_apply, Fin.sum_univ_two]
      change |(evalZ .Bneg * evalWordZ gs) 1 j| ≤ _
      rw [hm]
      have := abs_add_le (-2 * evalWordZ gs 0 j) (evalWordZ gs 1 j)
      rw [abs_mul, abs_neg, abs_of_nonneg (by decide : (0 : ℤ) ≤ 2)] at this; linarith

lemma three_pow_add_one_le_four_pow {n : ℕ} (hn : 1 ≤ n) :
    (3 : ℤ) ^ n + 1 ≤ 4 ^ n := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => norm_num
    | succ m =>
      have hk := ih (by omega)
      have h4 : (0 : ℤ) ≤ 4 ^ (m + 1) := by positivity
      calc (3 : ℤ) ^ (m + 1 + 1) + 1
          = 3 * 3 ^ (m + 1) + 1 := by ring
        _ ≤ 3 * (3 ^ (m + 1) + 1) := by linarith
        _ ≤ 3 * 4 ^ (m + 1) := by linarith
        _ ≤ 4 * 4 ^ (m + 1) := by linarith
        _ = 4 ^ (m + 1 + 1) := by ring

lemma card_sl2_le (p : ℕ) [NeZero p] :
    Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) ≤ p ^ 4 := by
  have hinj : Function.Injective
      (fun g : Matrix.SpecialLinearGroup (Fin 2) (ZMod p) => (g : Matrix (Fin 2) (Fin 2) (ZMod p))) :=
    Subtype.val_injective
  calc Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod p))
      ≤ Nat.card (Matrix (Fin 2) (Fin 2) (ZMod p)) := Nat.card_le_card_of_injective _ hinj
    _ = p ^ 4 := by
        rw [Nat.card_eq_fintype_card]
        change Fintype.card (Fin 2 → Fin 2 → ZMod p) = p ^ 4
        simp [ZMod.card]
        ring

end OMA_mo_204066

open OMA.S_mo_204066 OMA_mo_204066

theorem OMA.solution : type_of% @OMA.S_mo_204066.main := by
  have hlog4_pos : (0 : ℝ) < Real.log 4 := Real.log_pos (by norm_num)
  have h4log4_pos : 0 < 4 * Real.log 4 := by linarith
  refine ⟨(4 * Real.log 4)⁻¹, inv_pos.mpr h4log4_pos, ?_⟩
  · intro p hp v w hcyc
    have : Fact p.Prime := ⟨hp⟩
    have hlen3 : 3 ≤ w.length := hcyc.isCircuit.three_le_length
    let l := walkToWord w
    have hl_len : l.length = w.length := walkToWord_length w
    have hl_ne : l ≠ [] := by
      intro h; simp [h] at hl_len; omega
    have hl_red : Reduced l := walkToWord_reduced w hcyc.isCircuit.isTrail.edges_nodup
    have hl_eval : evalWordMod p l = 1 := by
      rw [walkToWord_eval, inv_mul_cancel]
    have hne1 : evalWordZ l ≠ 1 := evalWordZ_ne_one hl_ne hl_red
    have hex : ∃ i j : Fin 2, (evalWordZ l) i j ≠ (1 : Matrix (Fin 2) (Fin 2) ℤ) i j := by
      by_contra hall
      push Not at hall
      exact hne1 (Matrix.ext hall)
    rcases hex with ⟨i, j, hij⟩
    have hmod : (((evalWordZ l) i j : ℤ) : ZMod p) = (((1 : Matrix (Fin 2) (Fin 2) ℤ) i j : ℤ) : ZMod p) := by
      have hm := evalWordZ_map p l
      rw [hl_eval] at hm
      have hentry := congrFun (congrFun hm i) j
      simp only [Matrix.map_apply, Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply] at hentry ⊢
      split_ifs at hentry ⊢ <;> simpa using hentry
    have hdvd : (p : ℤ) ∣ (evalWordZ l) i j - (1 : Matrix (Fin 2) (Fin 2) ℤ) i j := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      exact sub_eq_zero.mpr hmod
    have hsub_ne : (evalWordZ l) i j - (1 : Matrix (Fin 2) (Fin 2) ℤ) i j ≠ 0 :=
      sub_ne_zero.mpr hij
    have hp_le_abs : (p : ℤ) ≤ |(evalWordZ l) i j - (1 : Matrix (Fin 2) (Fin 2) ℤ) i j| := by
      have hdvd' : (p : ℤ) ∣ |(evalWordZ l) i j - (1 : Matrix (Fin 2) (Fin 2) ℤ) i j| := by
        rcases le_or_gt 0 ((evalWordZ l) i j - (1 : Matrix (Fin 2) (Fin 2) ℤ) i j) with h | h
        · rwa [abs_of_nonneg h]
        · rw [abs_of_neg h]; exact dvd_neg.mpr hdvd
      exact Int.le_of_dvd (abs_pos.mpr hsub_ne) hdvd'
    have hone_bound : |(1 : Matrix (Fin 2) (Fin 2) ℤ) i j| ≤ 1 := by
      fin_cases i <;> fin_cases j <;> simp
    have hp_le_3 : (p : ℤ) ≤ (3 : ℤ) ^ w.length + 1 := by
      have htri : |(evalWordZ l) i j - (1 : Matrix (Fin 2) (Fin 2) ℤ) i j| ≤
          |(evalWordZ l) i j| + |(1 : Matrix (Fin 2) (Fin 2) ℤ) i j| := by
        simpa using abs_sub_le ((evalWordZ l) i j) 0 ((1 : Matrix (Fin 2) (Fin 2) ℤ) i j)
      have hb := evalWordZ_entry_bound l i j
      rw [hl_len] at hb
      linarith
    have hp_le_4 : (p : ℝ) ≤ (4 : ℝ) ^ w.length := by
      have h4z : (p : ℤ) ≤ (4 : ℤ) ^ w.length :=
        le_trans hp_le_3 (three_pow_add_one_le_four_pow (by omega))
      exact_mod_cast h4z
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have hlog_p : Real.log (p : ℝ) ≤ (w.length : ℝ) * Real.log 4 := by
      calc Real.log (p : ℝ)
          ≤ Real.log ((4 : ℝ) ^ w.length) := Real.log_le_log hp_pos hp_le_4
        _ = (w.length : ℝ) * Real.log 4 := Real.log_pow 4 w.length
    have hcard_pos : (0 : ℝ) < (Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) : ℝ) := by
      have hpos : 0 < Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) := by
        rw [Nat.card_eq_fintype_card]
        exact Fintype.card_pos_iff.mpr ⟨1⟩
      exact_mod_cast hpos
    have hcard_le : (Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) : ℝ) ≤ (p : ℝ) ^ 4 := by
      exact_mod_cast card_sl2_le p
    have hlog_card : Real.log (Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) : ℝ) ≤
        4 * Real.log 4 * (w.length : ℝ) := by
      calc Real.log (Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) : ℝ)
          ≤ Real.log ((p : ℝ) ^ 4) := Real.log_le_log hcard_pos hcard_le
        _ = 4 * Real.log (p : ℝ) := by rw [Real.log_pow]; norm_num
        _ ≤ 4 * ((w.length : ℝ) * Real.log 4) := by linarith
        _ = 4 * Real.log 4 * (w.length : ℝ) := by ring
    rw [inv_mul_le_iff₀ h4log4_pos]
    exact hlog_card
