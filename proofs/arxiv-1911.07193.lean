import OMAStatements.S_arxiv_1911_07193
import Mathlib

-- Example ex:prinA2 of arXiv:1911.07193: compute the five mutations one at a time. The exchange
-- matrix alternates between B and -B; each coefficient step is integer arithmetic on exponent
-- vectors, and each cluster step is one exchange relation, checked by field_simp and ring.

namespace OMA.Proof_arxiv_1911_07193

open OMA.S_arxiv_1911_07193

section

variable {K : Type} [Field K] (x1 x2 y1 y2 : K)

lemma s1 (hx2 : x2 ≠ 0) :
    seed x1 x2 y1 y2 1 =
      (![x1, (x1 * y2 + 1) / x2], ![![1, 0], ![0, -1]], !![0, -1; 1, 0]) := by
  show mutate y1 y2 (if 0 % 2 = 0 then 1 else 0) (seed x1 x2 y1 y2 0) = _
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext j
    fin_cases j <;> simp [seed, mutate, mutX, mon, oplus1, Fin.prod_univ_two] <;> field_simp <;> ring
  · funext j i
    fin_cases j <;> fin_cases i <;> simp [seed, mutate, mutY, oplus1]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [seed, mutate, mutB]

lemma s2 (hx1 : x1 ≠ 0) (hx2 : x2 ≠ 0) (hy2 : y2 ≠ 0) (h1 : x1 * y2 + 1 ≠ 0) :
    seed x1 x2 y1 y2 2 =
      (![(x1 * y1 * y2 + y1 + x2) / (x1 * x2), (x1 * y2 + 1) / x2], ![![-1, 0], ![0, -1]],
        !![0, 1; -1, 0]) := by
  show mutate y1 y2 (if 1 % 2 = 0 then 1 else 0) (seed x1 x2 y1 y2 1) = _
  rw [s1 x1 x2 y1 y2 hx2]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext j
    have h1' : 1 + y2 * x1 ≠ 0 := by rwa [show 1 + y2 * x1 = x1 * y2 + 1 by ring]
    fin_cases j <;> simp [mutate, mutX, mon, oplus1, Fin.prod_univ_two]
    all_goals (try field_simp)
    all_goals (try ring_nf)
    all_goals (try field_simp)
    all_goals (try ring)
  · funext j i
    fin_cases j <;> fin_cases i <;> simp [mutate, mutY, oplus1]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [mutate, mutB]

lemma s3 (hx1 : x1 ≠ 0) (hx2 : x2 ≠ 0) (hy1 : y1 ≠ 0) (hy2 : y2 ≠ 0) (h1 : x1 * y2 + 1 ≠ 0)
    (h3 : x1 * y1 * y2 + y1 + x2 ≠ 0) :
    seed x1 x2 y1 y2 3 =
      (![(x1 * y1 * y2 + y1 + x2) / (x1 * x2), (y1 + x2) / x1], ![![-1, -1], ![0, 1]],
        !![0, -1; 1, 0]) := by
  show mutate y1 y2 (if 2 % 2 = 0 then 1 else 0) (seed x1 x2 y1 y2 2) = _
  rw [s2 x1 x2 y1 y2 hx1 hx2 hy2 h1]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext j
    have h1' : 1 + y2 * x1 ≠ 0 := by rwa [show 1 + y2 * x1 = x1 * y2 + 1 by ring]
    have h3' : y1 + y1 * y2 * x1 + x2 ≠ 0 := by
      rwa [show y1 + y1 * y2 * x1 + x2 = x1 * y1 * y2 + y1 + x2 by ring]
    fin_cases j <;> simp [mutate, mutX, mon, oplus1, Fin.prod_univ_two]
    all_goals (try field_simp)
    all_goals (try ring_nf)
    all_goals (try field_simp)
    all_goals (try ring)
  · funext j i
    fin_cases j <;> fin_cases i <;> simp [mutate, mutY, oplus1]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [mutate, mutB]

lemma s4 (hx1 : x1 ≠ 0) (hx2 : x2 ≠ 0) (hy1 : y1 ≠ 0) (hy2 : y2 ≠ 0) (h1 : x1 * y2 + 1 ≠ 0)
    (h2 : y1 + x2 ≠ 0) (h3 : x1 * y1 * y2 + y1 + x2 ≠ 0) :
    seed x1 x2 y1 y2 4 =
      (![x2, (y1 + x2) / x1], ![![1, 1], ![-1, 0]], !![0, 1; -1, 0]) := by
  show mutate y1 y2 (if 3 % 2 = 0 then 1 else 0) (seed x1 x2 y1 y2 3) = _
  rw [s3 x1 x2 y1 y2 hx1 hx2 hy1 hy2 h1 h3]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext j
    have h1' : 1 + y2 * x1 ≠ 0 := by rwa [show 1 + y2 * x1 = x1 * y2 + 1 by ring]
    have h3' : y1 + y1 * y2 * x1 + x2 ≠ 0 := by
      rwa [show y1 + y1 * y2 * x1 + x2 = x1 * y1 * y2 + y1 + x2 by ring]
    fin_cases j <;> simp [mutate, mutX, mon, oplus1, Fin.prod_univ_two]
    all_goals (try field_simp)
    all_goals (try ring_nf)
    all_goals (try field_simp)
    all_goals (try ring)
    all_goals (rw [← add_mul, ← add_mul,
      show y1 * y2 * x1 + y1 + x2 = y1 + y1 * y2 * x1 + x2 by ring]; exact mul_inv_cancel₀ h3')
  · funext j i
    fin_cases j <;> fin_cases i <;> simp [mutate, mutY, oplus1]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [mutate, mutB]

lemma s5 (hx1 : x1 ≠ 0) (hx2 : x2 ≠ 0) (hy1 : y1 ≠ 0) (hy2 : y2 ≠ 0) (h1 : x1 * y2 + 1 ≠ 0)
    (h2 : y1 + x2 ≠ 0) (h3 : x1 * y1 * y2 + y1 + x2 ≠ 0) :
    seed x1 x2 y1 y2 5 =
      (![x2, x1], ![![0, 1], ![1, 0]], !![0, -1; 1, 0]) := by
  show mutate y1 y2 (if 4 % 2 = 0 then 1 else 0) (seed x1 x2 y1 y2 4) = _
  rw [s4 x1 x2 y1 y2 hx1 hx2 hy1 hy2 h1 h2 h3]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext j
    have h1' : 1 + y2 * x1 ≠ 0 := by rwa [show 1 + y2 * x1 = x1 * y2 + 1 by ring]
    have h3' : y1 + y1 * y2 * x1 + x2 ≠ 0 := by
      rwa [show y1 + y1 * y2 * x1 + x2 = x1 * y1 * y2 + y1 + x2 by ring]
    fin_cases j <;> simp [mutate, mutX, mon, oplus1, Fin.prod_univ_two]
    all_goals (try field_simp)
    all_goals (try ring_nf)
    all_goals (try field_simp)
    all_goals (try ring)
  · funext j i
    fin_cases j <;> fin_cases i <;> simp [mutate, mutY, oplus1]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [mutate, mutB]

end

theorem main_proof : ∀ (K : Type) [Field K] (x1 x2 y1 y2 : K),
    x1 ≠ 0 → x2 ≠ 0 → y1 ≠ 0 → y2 ≠ 0 → x1 * y2 + 1 ≠ 0 → y1 + x2 ≠ 0 →
    x1 * y1 * y2 + y1 + x2 ≠ 0 →
    ((seed x1 x2 y1 y2 1).2.1 = ![![1, 0], ![0, -1]] ∧
      (seed x1 x2 y1 y2 1).1 = ![x1, (x1 * y2 + 1) / x2]) ∧
    ((seed x1 x2 y1 y2 2).2.1 = ![![-1, 0], ![0, -1]] ∧
      (seed x1 x2 y1 y2 2).1 =
        ![(x1 * y1 * y2 + y1 + x2) / (x1 * x2), (x1 * y2 + 1) / x2]) ∧
    ((seed x1 x2 y1 y2 3).2.1 = ![![-1, -1], ![0, 1]] ∧
      (seed x1 x2 y1 y2 3).1 =
        ![(x1 * y1 * y2 + y1 + x2) / (x1 * x2), (y1 + x2) / x1]) ∧
    ((seed x1 x2 y1 y2 4).2.1 = ![![1, 1], ![-1, 0]] ∧
      (seed x1 x2 y1 y2 4).1 = ![x2, (y1 + x2) / x1]) ∧
    ((seed x1 x2 y1 y2 5).2.1 = ![![0, 1], ![1, 0]] ∧
      (seed x1 x2 y1 y2 5).1 = ![x2, x1]) := by
  intro K _ x1 x2 y1 y2 hx1 hx2 hy1 hy2 h1 h2 h3
  rw [s1 x1 x2 y1 y2 hx2, s2 x1 x2 y1 y2 hx1 hx2 hy2 h1, s3 x1 x2 y1 y2 hx1 hx2 hy1 hy2 h1 h3,
    s4 x1 x2 y1 y2 hx1 hx2 hy1 hy2 h1 h2 h3, s5 x1 x2 y1 y2 hx1 hx2 hy1 hy2 h1 h2 h3]
  exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

end OMA.Proof_arxiv_1911_07193

open OMA.Proof_arxiv_1911_07193 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1911_07193.main := main_proof
