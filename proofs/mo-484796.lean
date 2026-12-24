import OMAStatements.S_mo_484796

open OMA.S_mo_484796
open Matrix

namespace OMA.P_mo_484796

variable {d : ℕ}
abbrev M (d : ℕ) := Matrix (Fin d) (Fin d) ℝ
abbrev T (A D : M d) := Matrix.trace (A * D)

lemma badd (A D C : M d) : matBracket (A+D) C = matBracket A C + matBracket D C := by
  simp only [matBracket, Matrix.add_mul, Matrix.mul_add]
  abel

lemma badd' (A D C : M d) : matBracket A (D+C) = matBracket A D + matBracket A C := by
  simp only [matBracket, Matrix.add_mul, Matrix.mul_add]
  abel

lemma bsmul (r : ℝ) (A D : M d) : matBracket (r • A) D = r • matBracket A D := by
  simp [matBracket, Matrix.smul_mul, Matrix.mul_smul, smul_sub]

lemma bsmul' (r : ℝ) (A D : M d) : matBracket A (r • D) = r • matBracket A D := by
  simp [matBracket, Matrix.smul_mul, Matrix.mul_smul, smul_sub]

lemma bself (A : M d) : matBracket A A = 0 := sub_self _
lemma bswap (A D : M d) : matBracket A D = -matBracket D A := by
  simp [matBracket]

lemma tcomm (A D : M d) : T A D = T D A := Matrix.trace_mul_comm _ _
lemma tadd (A D C : M d) : T (A+D) C = T A C + T D C := by
  simp [T, Matrix.add_mul, Matrix.trace_add]
lemma tsmul (r : ℝ) (A D : M d) : T (r • A) D = r * T A D := by
  simp [T, Matrix.smul_mul, Matrix.trace_smul]
lemma tbr (A D C : M d) : T (matBracket A D) C = T A (matBracket D C) := by
  simp only [T, matBracket, matBracket, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub]
  rw [Matrix.mul_assoc, Matrix.trace_mul_cycle D A C, Matrix.trace_mul_comm (C*D) A]
lemma tzero (A D : M d) : T (matBracket A D) D = 0 := by
  rw [tbr, bself]
  simp [T]
lemma tnorm (A : M d) : 0 ≤ T A.transpose A := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.posSemidef_conjTranspose_mul_self A).trace_nonneg
lemma tnormzero (A : M d) : T A.transpose A = 0 ↔ A = 0 := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.trace_conjTranspose_mul_self_eq_zero_iff (A := A))
lemma btrans (A D : M d) : (matBracket A D).transpose = matBracket D.transpose A.transpose := by
  simp [matBracket, Matrix.transpose_mul, Matrix.transpose_sub]
lemma btrace (A D : M d) : Matrix.trace (matBracket A D) = 0 := by
  simp [matBracket, Matrix.trace_sub, Matrix.trace_mul_comm A D]
lemma skew {X Y : M d} (hx : isInP X) (hy : isInP Y) :
    (matBracket X Y).transpose = -matBracket X Y := by
  rw [btrans, hx.1, hy.1, bswap]
lemma curvature {X Y : M d} (hx : isInP X) (hy : isInP Y) :
    T (matBracket (matBracket X Y) X) Y = -T (matBracket X Y).transpose (matBracket X Y) := by
  rw [tbr, skew hx hy]
  simp [T, Matrix.neg_mul]

lemma equations {X Y : M d} (hx : isInP X) (hy : isInP Y)
    (hxx : T X X = 1) (hyy : T Y Y = 1) (hxy : T X Y = 0) :
    let k := T (matBracket X Y).transpose (matBracket X Y)
    isLieTriple2D X Y ↔ matBracket (matBracket X Y) X = (-k) • Y ∧ matBracket (matBracket X Y) Y = k • X := by
  dsimp
  have hyx : T Y X = 0 := by rw [tcomm, hxy]
  have h1 := curvature hx hy
  have h2 : T (matBracket (matBracket X Y) Y) X = T (matBracket X Y).transpose (matBracket X Y) := by
    rw [tbr, bswap Y X]
    simp only [T, Matrix.mul_neg, Matrix.trace_neg]
    rw [skew hx hy]
    simp [Matrix.neg_mul]
  constructor
  · rintro ⟨hX, hY⟩
    obtain ⟨a,b,hab⟩ := Submodule.mem_span_pair.mp hX
    obtain ⟨c,e,hce⟩ := Submodule.mem_span_pair.mp hY
    have ha := tzero (matBracket X Y) X
    have he := tzero (matBracket X Y) Y
    rw [← hab, tadd, tsmul, tsmul, hxx, hyx] at ha
    rw [← hce, tadd, tsmul, tsmul, hxy, hyy] at he
    rw [← hab, tadd, tsmul, tsmul, hxy, hyy] at h1
    rw [← hce, tadd, tsmul, tsmul, hxx, hyx] at h2
    have ha' : a = 0 := by linarith
    have hb' : b = -T (matBracket X Y).transpose (matBracket X Y) := by linarith
    have hc' : c = T (matBracket X Y).transpose (matBracket X Y) := by linarith
    have he' : e = 0 := by linarith
    exact ⟨by rw [← hab, ha', hb']; simp, by rw [← hce, hc', he']; simp⟩
  · rintro ⟨h1,h2⟩
    exact ⟨Submodule.mem_span_pair.mpr ⟨0, -T (matBracket X Y).transpose (matBracket X Y), by simp [h1]⟩,
      Submodule.mem_span_pair.mpr ⟨T (matBracket X Y).transpose (matBracket X Y), 0, by simp [h2]⟩⟩

lemma constructTriple {X Y : M d} (hx : isInP X) (hy : isInP Y)
    {k : ℝ} (hk : 0 < k) (hX : matBracket (matBracket X Y) X = (-k) • Y)
    (hY : matBracket (matBracket X Y) Y = k • X) :
    ∃ H E F : M d, isCartanSl2Triple H E F ∧
      X ∈ Submodule.span ℝ ({H,E+F} : Set (M d)) ∧
      Y ∈ Submodule.span ℝ ({H,E+F} : Set (M d)) := by
  let t := Real.sqrt k
  have ht : t ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hk)
  have htk : t^2 = k := Real.sq_sqrt hk.le
  have hXC : matBracket X (matBracket X Y) = k • Y := by rw [bswap, hX]; module
  have hYC : matBracket Y (matBracket X Y) = (-k) • X := by rw [bswap, hY]; module
  refine ⟨(2/t) • X, (1/t) • Y + (1/t^2) • matBracket X Y,
    (1/t) • Y + (-1/t^2) • matBracket X Y, ⟨?_,?_,?_,?_,?_⟩, ?_, ?_⟩
  · simp only [badd', bsmul, bsmul', hXC]
    match_scalars <;> (try rw [← htk]) <;> field_simp <;> ring
  · simp only [badd', bsmul, bsmul', hXC]
    match_scalars <;> (try rw [← htk]) <;> field_simp <;> ring
  · simp only [badd, badd', bsmul, bsmul', bself, smul_zero, hYC, hY]
    match_scalars <;> (try rw [← htk]) <;> field_simp <;> ring
  · simp [Matrix.transpose_smul, hx.1]
  · simp only [Matrix.transpose_add, Matrix.transpose_smul, hy.1, skew hx hy]
    module
  · apply Submodule.mem_span_pair.mpr
    refine ⟨t/2,0,?_⟩
    match_scalars <;> field_simp <;> ring
  · apply Submodule.mem_span_pair.mpr
    refine ⟨0,t/2,?_⟩
    match_scalars <;> field_simp <;> ring

lemma tripleClosure {X Y H E F : M d} (h : isCartanSl2Triple H E F)
    (hx : X ∈ Submodule.span ℝ ({H,E+F} : Set (M d)))
    (hy : Y ∈ Submodule.span ℝ ({H,E+F} : Set (M d))) :
    isLieTriple2D X Y := by
  obtain ⟨he,hf,hef,_,_⟩ := h
  let S := E+F
  have hT : matBracket H S = (2:ℝ) • E + (-2:ℝ) • F := by
    simp [S, badd', he, hf]
  have hTH : matBracket (matBracket H S) H = (-4:ℝ) • S := by
    rw [hT, badd, bsmul, bsmul, bswap E H, bswap F H, he, hf]
    dsimp [S]
    module
  have hTS : matBracket (matBracket H S) S = (4:ℝ) • H := by
    rw [hT]
    simp only [S, badd, badd', bsmul, bself, smul_zero, bswap F E, hef]
    module
  obtain ⟨a,b,hab⟩ := Submodule.mem_span_pair.mp hx
  obtain ⟨c,e,hce⟩ := Submodule.mem_span_pair.mp hy
  change a • H + b • S = X at hab
  change c • H + e • S = Y at hce
  have hc : matBracket X Y = (a*e-b*c) • matBracket H S := by
    rw [← hab, ← hce]
    simp only [badd, badd', bsmul, bsmul', bself, smul_zero, bswap S H]
    module
  constructor <;> apply Submodule.mem_span_pair.mpr
  · refine ⟨4*(b*e+a*c), -4*(b*b+a*a), ?_⟩
    rw [hc, ← hab, ← hce]
    simp only [bsmul, badd', bsmul', hTH, hTS]
    module
  · refine ⟨4*(e*e+c*c), -4*(e*b+c*a), ?_⟩
    rw [hc, ← hab, ← hce]
    simp only [bsmul, badd', bsmul', hTH, hTS]
    module

end OMA.P_mo_484796

open OMA.P_mo_484796

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_484796.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro d X Y Z hx hy hz
    refine ⟨skew hx hy, ⟨?_, btrace _ _⟩, curvature hx hy, ?_, ?_⟩
    · rw [btrans, hz.1, skew hx hy]
      simp [matBracket, Matrix.mul_neg, Matrix.neg_mul]
      noncomm_ring
    · change T (matBracket (matBracket X Y) X) Y ≤ 0
      rw [curvature hx hy]; exact neg_nonpos.mpr (tnorm _)
    · change T (matBracket (matBracket X Y) X) Y = 0 ↔ matBracket X Y = 0
      rw [curvature hx hy, neg_eq_zero]; exact tnormzero _
  · intro d X Y hx hy hxx hyy hxy hn
    dsimp
    have hk : 0 < T (matBracket X Y).transpose (matBracket X Y) :=
      lt_of_le_of_ne (tnorm _) (Ne.symm (mt (tnormzero _).mp hn))
    have hEq := equations hx hy hxx hyy hxy
    refine ⟨hk,hEq,?_⟩
    constructor
    · intro h
      obtain ⟨hX,hY⟩ := hEq.mp h
      exact constructTriple hx hy hk hX hY
    · rintro ⟨H,E,F,h,hX,hY⟩
      exact tripleClosure h hX hY
  · let H : M 2 := !![1,0;0,-1]
    let E : M 2 := !![0,1;0,0]
    let F : M 2 := !![0,0;1,0]
    have ht : isCartanSl2Triple H E F := by
      refine ⟨?_,?_,?_,?_,?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
        norm_num [H,E,F,matBracket,Matrix.mul_apply,dotProduct,Matrix.vecMul,Fin.sum_univ_succ]
    refine ⟨H,E,F,ht,?_⟩
    intro X hx
    apply Submodule.mem_span_pair.mpr
    have hs := congr_fun (congr_fun hx.1 (1 : Fin 2)) (0 : Fin 2)
    have htr := hx.2
    simp [Matrix.trace, Fin.sum_univ_succ] at htr
    refine ⟨X 0 0, X 0 1, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [H,E,F] at * <;> linarith
  · let X : M 3 := !![1,0,0;0,0,0;0,0,-1]
    let Y : M 3 := !![0,1,1;1,0,0;1,0,0]
    have hx : isInP X := by
      refine ⟨?_,?_⟩
      · ext i j; fin_cases i <;> fin_cases j <;> norm_num [X]
      · norm_num [X, Matrix.trace, Fin.sum_univ_succ]
    have hy : isInP Y := by
      refine ⟨?_,?_⟩
      · ext i j; fin_cases i <;> fin_cases j <;> norm_num [Y]
      · norm_num [Y, Matrix.trace, Fin.sum_univ_succ]
    refine ⟨X,Y,hx,hy,?_,?_⟩
    · intro h
      have h0 := congr_fun (congr_fun h (0 : Fin 3)) (1 : Fin 3)
      norm_num [X,Y,matBracket,Matrix.mul_apply,dotProduct,Matrix.vecMul,Fin.sum_univ_succ] at h0
    · intro h
      obtain ⟨a,b,hab⟩ := Submodule.mem_span_pair.mp h.1
      have h1 := congr_fun (congr_fun hab (0 : Fin 3)) (1 : Fin 3)
      have h2 := congr_fun (congr_fun hab (0 : Fin 3)) (⟨2,by decide⟩ : Fin 3)
      norm_num [X,Y,matBracket,Matrix.mul_apply,dotProduct,Matrix.vecMul,Fin.sum_univ_succ] at h1 h2
      linarith
  · let G : M 3 := !![1,0,0;0,0,0;0,0,-1]
    let H : M 3 := !![2,0,0;0,0,0;0,0,-2]
    let E : M 3 := !![0,Real.sqrt 2,0;0,0,Real.sqrt 2;0,0,0]
    let F : M 3 := !![0,0,0;Real.sqrt 2,0,0;0,Real.sqrt 2,0]
    let U : M 3 := !![0,0,1;0,0,0;0,0,0]
    let V : M 3 := !![0,0,0;0,0,0;1,0,0]
    have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    refine ⟨G,H,E,F,G,U,V,⟨?_,?_⟩,?_,?_,?_,?_,?_,?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> norm_num [G]
    · norm_num [G, Matrix.trace, Fin.sum_univ_succ]
    · intro h
      have h0 := congr_fun (congr_fun h (0 : Fin 3)) (0 : Fin 3)
      norm_num [G] at h0
    · refine ⟨?_,?_,?_,?_,?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
        norm_num [H,E,F,matBracket,Matrix.mul_apply,dotProduct,Matrix.vecMul,Fin.sum_univ_succ,hs] <;> ring
    · refine ⟨?_,?_,?_,?_,?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
        norm_num [G,U,V,matBracket,Matrix.mul_apply,dotProduct,Matrix.vecMul,Fin.sum_univ_succ]
    · apply Submodule.mem_span_pair.mpr
      refine ⟨1/2,0,?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [G,H]
    · exact Submodule.mem_span_pair.mpr ⟨1,0,by simp⟩
    · intro heq
      have hm : E+F ∈ Submodule.span ℝ ({H,E+F} : Set (M 3)) :=
        Submodule.mem_span_pair.mpr ⟨0,1,by simp⟩
      rw [heq] at hm
      obtain ⟨a,b,hab⟩ := Submodule.mem_span_pair.mp hm
      have h0 := congr_fun (congr_fun hab (0 : Fin 3)) (1 : Fin 3)
      norm_num [G,U,V,E,F] at h0
      nlinarith [Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 2)]
