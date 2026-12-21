import OMAStatements.S_mo_391436
import Mathlib
open Real
open Finset
open Matrix OMA.S_mo_391436
lemma roweq {n} (b k g : M n) (hk : k * k.transpose = 1) (hg : g = b*k) (i : Fin n) : ∑ j, g i j ^ 2 = ∑ j, b i j ^ 2 := by
 have e : g*g.transpose = b*b.transpose := by rw [hg, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc k, hk, Matrix.one_mul]
 simpa [Matrix.mul_apply, pow_two] using congrArg (fun x : M n => x i i) e
lemma embL {n} (g : M n) (i j : Fin n) : embed g i.castSucc j.castSucc = g i j := by simp [embed]
lemma embR {n} (g : M n) (i : Fin n) : embed g i.castSucc (Fin.last n) = 0 := by simp [embed]
lemma embBL {n} (g : M n) (i : Fin n) : embed g (Fin.last n) i.castSucc = 0 := by simp [embed]
lemma embBR {n} (g : M n) : embed g (Fin.last n) (Fin.last n) = 1 := by simp [embed]
theorem OMA.solution : type_of% @OMA.S_mo_391436.main := by
 intro n hn w v ⟨u,hu⟩ hw hv s t inc
 let p : Fin n := ⟨n-1, by omega⟩
 let h (i : Fin n) : ℝ := t + ((p.1 : ℝ) - i.1) * (|s| + 1)
 let g := u * diagonal (fun i => exp (h i))
 have mem : g ∈ siegel w s := by
  refine ⟨u,hu,h,?_,1,by simp,by simp [g]⟩
  intro i j hij
  have e : (j.1 : ℝ) = i.1 + 1 := mod_cast hij
  dsimp [h]; rw [e]; linarith [le_abs_self s]
 obtain ⟨a,ha,f,hf,k,hk,hg⟩ := inc ⟨g,mem,rfl⟩
 have lastrow (j : Fin (n+1)) : a (Fin.last n) j = if j = Fin.last n then 1 else 0 := by
  split_ifs with e
  · subst j; exact (hv a ha).2 _
  · exact (hv a ha).1 _ _ (lt_of_le_of_ne (Fin.le_last _) e)
 have srcrow (j : Fin n) : g p j = if j = p then exp t else 0 := by
  simp only [g, mul_diagonal]; split_ifs with e
  · subst j; simp [h,(hw u hu).2]
  · rw [(hw u hu).1 _ _ (by apply lt_of_le_of_ne _ e; change j.1 ≤ n-1; omega), zero_mul]
 have E := roweq _ _ _ hk hg (Fin.last n)
 rw [Fin.sum_univ_castSucc] at E
 simp [embBR,embBL,mul_diagonal,lastrow] at E
 have F := roweq _ _ _ hk hg p.castSucc
 rw [Fin.sum_univ_castSucc] at F
 simp [embL,embR,srcrow,mul_diagonal] at F
 have le := single_le_sum (f := fun j => (a p.castSucc j * exp (f j))^2) (fun j _ => sq_nonneg _) (mem_univ p.castSucc)
 simp only [(hv a ha).2, one_mul] at le
 rw [← F] at le
 have ef : exp (f (Fin.last n)) = 1 := by nlinarith [exp_pos (f (Fin.last n))]
 have z : f (Fin.last n) = 0 := exp_injective (by simpa using ef)
 have hh := hf p.castSucc (Fin.last n) (by change n = n-1+1; omega)
 rw [z,sub_zero] at hh
 nlinarith [exp_lt_exp.2 hh, exp_pos t, exp_pos (f p.castSucc)]
