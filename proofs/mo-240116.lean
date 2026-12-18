import OMAStatements.S_mo_240116
import Mathlib

namespace W297C

def adjN (u v : ℕ) : Bool :=
  if u / 25 = v / 25 then
    (u / 5 % 5 == v / 5 % 5) &&
      (if u / 25 = 0 then ((v % 5 + 5 - u % 5) % 5 == 1 || (v % 5 + 5 - u % 5) % 5 == 4)
       else ((v % 5 + 5 - u % 5) % 5 == 2 || (v % 5 + 5 - u % 5) % 5 == 3))
  else if u / 25 = 0 then v % 5 == (u / 5 % 5 * (v / 5 % 5) + u % 5) % 5
  else u % 5 == (v / 5 % 5 * (u / 5 % 5) + v % 5) % 5

def rhs (u v : ℕ) : ℕ := if u = v then 7 else if adjN u v then 0 else 1

set_option maxRecDepth 100000 in
theorem cnt : ∀ u v : Fin 50,
    (∑ w : Fin 50, (if adjN u w then 1 else 0) * (if adjN w v then 1 else 0) : ℕ) = rhs u v := by
  decide


set_option maxRecDepth 100000 in
theorem rows : ∀ u : Fin 50, (∑ w : Fin 50, (if adjN u w then 1 else 0) : ℕ) = 7 := by
  decide

set_option maxRecDepth 100000 in
theorem cols : ∀ u : Fin 50, (∑ w : Fin 50, (if adjN w u then 1 else 0) : ℕ) = 7 := by
  decide

theorem symmN : ∀ a b : Fin 50, adjN a b = true → adjN b a = true := by decide

theorem irrN : ∀ a : Fin 50, adjN a a = false := by decide

def HS : SimpleGraph (Fin 50) where
  Adj u v := adjN u v = true
  symm := ⟨fun u v h => symmN u v h⟩
  loopless := ⟨fun u h => by simp [irrN u] at h⟩

theorem tri : ∀ a b c : Fin 50, adjN a b = true → adjN a c = true → adjN b c = true → False := by
  intro a b c hab hac hbc
  have hne : (a : ℕ) ≠ b := by
    intro e
    have : a = b := Fin.ext e
    subst this; simp [irrN] at hab
  have h := cnt a b
  rw [show rhs a b = 0 by simp [rhs, hne, hab]] at h
  have hle := Finset.single_le_sum (f := fun w : Fin 50 =>
    (if adjN a w then 1 else 0) * (if adjN w b then 1 else 0))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
  simp only [hac, symmN b c hbc, if_true, mul_one] at hle
  omega

open Matrix

lemma bound {V : Type} [Fintype V] (G : SimpleGraph V) :
    BddAbove (OMA.S_mo_240116.feasibleValues G) := by
  refine ⟨(Fintype.card V : ℝ), ?_⟩
  rintro r ⟨X, hX, htr, _, rfl⟩
  have hij : ∀ i j, X i j ≤ (X i i + X j j) / 2 := by
    intro i j
    classical
    have h := (posSemidef_iff_dotProduct_mulVec.mp hX).2 (Pi.single i 1 - Pi.single j 1)
    have hs : X j i = X i j := by
      have := hX.1.apply i j
      simpa using this
    simp only [star_trivial, mulVec_sub, mulVec_single, sub_dotProduct, dotProduct_sub,
      single_dotProduct, one_mul] at h
    simp only [MulOpposite.op_one, one_smul, Matrix.col_apply] at h
    linarith
  calc (∑ i, ∑ j, X i j) ≤ ∑ i, ∑ j, (X i i + X j j) / 2 :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hij i j))
    _ = (Fintype.card V : ℝ) * X.trace := by
        simp only [Matrix.trace, Matrix.diag, add_div, Finset.sum_add_distrib,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
        simp only [← Finset.sum_div]
        ring
    _ = Fintype.card V := by rw [htr, mul_one]

noncomputable def A : Matrix (Fin 50) (Fin 50) ℝ := fun u v => if adjN u v then 1 else 0
def J : Matrix (Fin 50) (Fin 50) ℝ := fun _ _ => 1

lemma rowR (u : Fin 50) : ∑ w, A u w = 7 := by
  have := congrArg (fun n : ℕ => (n : ℝ)) (rows u)
  simpa [Nat.cast_sum, Nat.cast_ite, A] using this

lemma colR (u : Fin 50) : ∑ w, A w u = 7 := by
  have := congrArg (fun n : ℕ => (n : ℝ)) (cols u)
  simpa [Nat.cast_sum, Nat.cast_ite, A] using this

lemma hAA : A * A = (6 : ℝ) • (1 : Matrix (Fin 50) (Fin 50) ℝ) - A + J := by
  ext u v
  have := congrArg (fun n : ℕ => (n : ℝ)) (cnt u v)
  simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] at this
  rw [mul_apply]
  simp only [A] at this ⊢
  rw [this]
  simp only [rhs, J, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, one_apply, smul_eq_mul]
  by_cases h : u = v
  · subst h; simp [irrN, A]; norm_num
  · have h' : (u : ℕ) ≠ v := fun e => h (Fin.ext e)
    by_cases h2 : adjN u v = true
    · simp [h, h', h2, A]
    · simp [h, h', h2, A]

lemma hAJ : A * J = (7 : ℝ) • J := by
  ext u v
  simp [mul_apply, J, rowR]

lemma hJA : J * A = (7 : ℝ) • J := by
  ext u v
  simp [mul_apply, J, colR]

lemma hJJ : J * J = (50 : ℝ) • J := by
  ext u v
  simp [mul_apply, J]

lemma Asymm : Aᴴ = A := by
  ext u v
  simp only [conjTranspose_apply, star_trivial, A]
  by_cases h : adjN v u = true
  · simp [h, symmN v u h]
  · have : ¬ adjN u v = true := fun h' => h (symmN u v h')
    simp [h, this]

lemma Jsymm : Jᴴ = J := by
  ext u v; simp [J]

lemma psd : ((3 : ℝ) • (1 : Matrix (Fin 50) (Fin 50) ℝ) + A).PosSemidef := by
  set N : Matrix (Fin 50) (Fin 50) ℝ := (3 : ℝ) • 1 + A - (1 / 5 : ℝ) • J with hN
  have hNs : Nᴴ = N := by
    have At : Aᵀ = A := by rw [← conjTranspose_eq_transpose_of_trivial]; exact Asymm
    have Jt : Jᵀ = J := by rw [← conjTranspose_eq_transpose_of_trivial]; exact Jsymm
    simp [hN, At, Jt]
  have hJ : J = (Matrix.of (fun (_ : Fin 1) (_ : Fin 50) => (1 : ℝ)))ᴴ *
      Matrix.of (fun (_ : Fin 1) (_ : Fin 50) => (1 : ℝ)) := by
    ext u v; simp [J, mul_apply]
  have key : (3 : ℝ) • (1 : Matrix (Fin 50) (Fin 50) ℝ) + A =
      (1 / 5 : ℝ) • (Nᴴ * N) + (1 / 5 : ℝ) • J := by
    rw [hNs, hN]
    simp only [sub_mul, mul_sub, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul,
      mul_one, hAA, hAJ, hJA, hJJ, smul_smul, smul_sub, smul_add]
    module
  rw [key]
  refine (PosSemidef.smul (posSemidef_conjTranspose_mul_self N) (by norm_num)).add
    (PosSemidef.smul ?_ (by norm_num))
  rw [hJ]; exact posSemidef_conjTranspose_mul_self _

end W297C

open W297C Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_240116.main := by
  refine ⟨Fin 50, inferInstance, HS, by norm_num, ?_, ?_⟩
  · intro s hs
    rw [SimpleGraph.is3Clique_iff] at hs
    obtain ⟨a, b, c, hab, hac, hbc, -⟩ := hs
    exact tri a b c hab hac hbc
  · have hmem : (10 / 3 : ℝ) ∈ OMA.S_mo_240116.feasibleValues HSᶜ := by
      refine ⟨(1 / 150 : ℝ) • ((3 : ℝ) • (1 : Matrix (Fin 50) (Fin 50) ℝ) + A),
        psd.smul (by norm_num), ?_, ?_, ?_⟩
      · rw [trace_smul, trace_add, trace_smul, trace_one]
        have : A.trace = 0 := by simp [Matrix.trace, A, irrN]
        rw [this]; simp; norm_num
      · intro i j hij
        rw [SimpleGraph.compl_adj] at hij
        obtain ⟨hne, hna⟩ := hij
        have : ¬ adjN i j = true := hna
        simp [A, one_apply, hne, this]
      · simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, ← Finset.mul_sum, Finset.sum_add_distrib,
          rowR, one_apply]
        simp
        norm_num
    unfold OMA.S_mo_240116.lovaszTheta
    have := le_csSup (bound HSᶜ) hmem
    linarith
