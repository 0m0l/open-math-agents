import OMAStatements.S_mo_453654
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/- Crux. No uniform bound on the operators is assumed. First force
boundedness of the copied vectors by a single diagonal reindexing.
Greedy signs then give square-root growth in the source while the
difference of just two fixed operators gives linear growth in the target. -/

open OMA.S_mo_453654 CategoryTheory
noncomputable section
namespace Copies
universe u v w
variable {𝕜 : Type w} [RCLike 𝕜] {E F : Type v} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 E] [InnerProductSpace 𝕜 F]

lemma bound {x : ℕ → E} (h : Reindex (𝕜 := 𝕜) x) :
    ∃ C : ℝ, ∀ n, ‖x n‖ ≤ C := by
  by_contra! h'
  choose r hr using fun n : ℕ => h' (n * ‖x n‖)
  obtain ⟨T,hT⟩ := h r
  obtain ⟨n,hn⟩ := exists_nat_gt ‖T‖
  exact (hr n).not_ge (by
    rw [← hT]
    exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_right hn.le (norm_nonneg _)))

def walk (x : ℕ → E) : ℕ → E
  | 0 => 0
  | n+1 => if ‖walk x n + x n‖ ^ 2 ≤ ‖walk x n‖ ^ 2 + ‖x n‖ ^ 2
             then walk x n + x n else walk x n - x n

lemma small (𝕜 : Type w) [RCLike 𝕜] [InnerProductSpace 𝕜 E]
    (x : ℕ → E) (C : ℝ) (hc : ∀ n, ‖x n‖ ≤ C) (n : ℕ) :
    ‖walk x n‖ ^ 2 ≤ (n:ℝ) * C^2 := by
  induction n with
  | zero => simp [walk]
  | succ n ih =>
    have hp := parallelogram_law_with_norm 𝕜 (walk x n) (x n)
    have h := pow_le_pow_left₀ (norm_nonneg _) (hc n) 2
    rw [walk,Nat.cast_succ]
    split <;> linarith

lemma collapse (x : ℕ → E) (a b : F) (hr : Reindex (𝕜 := 𝕜) x)
    (ht : ChooseTwo (𝕜 := 𝕜) x a b) : a = b := by
  obtain ⟨C,hC⟩ := bound hr
  let s : ℕ → Bool := fun n => decide (‖walk x n + x n‖^2 ≤ ‖walk x n‖^2 + ‖x n‖^2)
  obtain ⟨P,hP⟩ := ht s
  obtain ⟨Q,hQ⟩ := ht (fun n => !(s n))
  let T := P-Q
  have H (n : ℕ) : T (walk x n) = n • (a-b) := by
    induction n with
    | zero => simp [walk]
    | succ n ih =>
      rw [walk,add_smul,one_smul]
      split
      · next h =>
        rw [map_add,ih]
        have e : s n = true := decide_eq_true h
        simp [T,hP,hQ,e]
      · next h =>
        rw [map_sub,ih]
        have e : s n = false := decide_eq_false h
        have h' : T (x n) = b-a := by simp [T,hP,hQ,e]
        rw [h',sub_eq_add_neg _ (b-a),neg_sub]
  by_contra h
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  obtain ⟨n,hn⟩ := exists_nat_gt (‖T‖^2*C^2 / ‖a-b‖^2)
  have hn' : 0 < (n:ℝ) := lt_of_le_of_lt (by positivity) hn
  have B := (pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm (walk x n)) 2)
  rw [H,← Nat.cast_smul_eq_nsmul 𝕜,norm_smul,RCLike.norm_natCast,mul_pow,mul_pow] at B
  have B' := B.trans (mul_le_mul_of_nonneg_left (small 𝕜 x C hC n) (sq_nonneg ‖T‖))
  have L := mul_lt_mul_of_pos_left ((div_lt_iff₀ (by positivity : 0 < ‖a-b‖^2)).mp hn) hn'
  linarith

def inc (X : TopCat.{u}) (n : ℕ) : X ⟶ TopCat.of (ℕ × X) :=
  TopCat.ofHom ⟨fun x => (n,x),continuous_const.prodMk continuous_id⟩

def paste {X Y : TopCat.{u}} (p : ℕ → (X ⟶ Y)) : TopCat.of (ℕ × X) ⟶ Y :=
  TopCat.ofHom ⟨fun z => p z.1 z.2,continuous_prod_of_discrete_left.mpr
    (fun n => (p n).hom.continuous)⟩

lemma restrict {X Y : TopCat.{u}} (p : ℕ → (X ⟶ Y)) (n : ℕ) :
    inc X n ≫ paste p = p n := by
  rfl

end Copies

theorem OMA.solution : type_of% @OMA.S_mo_453654.main := by
  constructor
  · intro 𝕜 _ E F _ _ _ _
    exact Copies.collapse
  · intro 𝕜 _ H _ _ D h X Y f g
    apply ContinuousLinearMap.ext
    intro z
    let x := fun n => D (Copies.inc X n) z
    apply Copies.collapse (𝕜 := 𝕜) x
    · intro r
      refine ⟨D (Copies.paste (fun n => Copies.inc X (r n))),?_⟩
      intro n
      change ((D _).comp (D (Copies.inc X n))) z = _
      rw [← h,Copies.restrict]
    · intro s
      refine ⟨D (Copies.paste (fun n => if s n then f else g)),?_⟩
      intro n
      change ((D _).comp (D (Copies.inc X n))) z = _
      rw [← h,Copies.restrict]
      split <;> rfl
