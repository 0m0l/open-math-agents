import OMAReductions.R_arxiv_2210_00027_R1_H2_R1_H3_R1
import Mathlib

open OMA.S_arxiv_2210_00027 Finset Filter
open scoped ComplexConjugate Topology

private noncomputable def dup (u : ℤ → ℂ) (j : ℤ × Bool) (r : ℕ × Bool) :=
  if j.2 && r.2 then -(u j.1)^r.1 else (u j.1)^r.1

private noncomputable def coeff (a : ℤ →₀ ℝ) (j : ℤ × Bool) :=
  if j.2 then -a j.1 else a j.1

private def ord (r : ℕ × Bool) := 2*r.1 + r.2.toNat

private theorem dup_ortho (N : ℕ) (u : ℤ → ℂ) (S : Finset ℤ)
    (hu : ∀ j ∈ S, ∀ k ∈ S, (∑ r ∈ range N, (u j * conj (u k)) ^ r) =
      if j = k then (N:ℂ) else 0) :
    ∀ j ∈ S ×ˢ (univ : Finset Bool), ∀ k ∈ S ×ˢ (univ : Finset Bool),
      (∑ r ∈ range N ×ˢ (univ : Finset Bool), dup u j r * conj (dup u k r)) =
        if j = k then ((2*N:ℕ):ℂ) else 0 := by
  rintro ⟨j,b⟩ hj ⟨k,c⟩ hk
  have h := hu j (mem_product.mp hj).1 k (mem_product.mp hk).1
  simp only [mul_pow] at h
  simp only [sum_product,Fintype.sum_bool]
  cases b <;> cases c <;>
    simp [dup,sum_add_distrib,h] <;> split_ifs <;> ring

private theorem cross_sum (N : ℕ) (f : ℕ × Bool → ℕ × Bool → ℂ)
    (h : ∀ i j b, f (i,b) (j,b) = 0) :
    (∑ r ∈ range N ×ˢ (univ : Finset Bool), ∑ s ∈ range N ×ˢ (univ : Finset Bool), f r s) =
      ∑ i ∈ range N, ∑ j ∈ range N, (f (i,true) (j,false) + f (j,false) (i,true)) := by
  simp only [sum_product,Fintype.sum_bool]
  simp [h,sum_add_distrib]
  rw [sum_comm]

private noncomputable def block (a : ℤ →₀ ℝ) (u : ℤ → ℂ) (r s : ℕ × Bool) :=
  ∑ j ∈ a.support ×ˢ (univ : Finset Bool), (coeff a j:ℂ) * conj (dup u j r) * dup u j s

private theorem vanish (a : ℤ →₀ ℝ) (u : ℤ → ℂ) (r s : ℕ) (b : Bool) :
    block a u (r,b) (s,b) = 0 := by
  cases b <;> simp [block,sum_product,coeff,dup]

private noncomputable def skew (a : ℤ →₀ ℝ) (u : ℤ → ℂ) (r s : ℕ × Bool) :=
  (if ord s < ord r then -Complex.I else if ord r < ord s then Complex.I else 0) * block a u r s

private theorem skew_symm (a : ℤ →₀ ℝ) (u : ℤ → ℂ) (r s : ℕ × Bool) :
    skew a u s r = conj (skew a u r s) := by
  have hb : block a u s r = conj (block a u r s) := by
    unfold block
    rw [map_sum]
    apply sum_congr rfl
    intro j _
    rw [map_mul,map_mul,Complex.conj_ofReal,starRingEnd_self_apply]
    ring
  unfold skew
  rw [map_mul,hb]
  split_ifs <;> first | omega | simp

private theorem skew_entry (a : ℤ →₀ ℝ) (u : ℤ → ℂ) (v : ℂ) (r s : ℕ) :
    skew a u (r,true) (s,false) * v^r * conj (v^s) =
    -2 * Complex.I * ∑ j ∈ a.support, (a j:ℂ) *
      ((if s ≤ r then (1:ℂ) else -1) * (v * conj (u j))^r * (conj (v * conj (u j)))^s) := by
  unfold skew block
  rw [sum_product,mul_sum,sum_mul,sum_mul,mul_sum]
  apply sum_congr rfl
  intro j _
  simp [coeff,dup,ord,mul_pow]
  split_ifs <;> first | omega | ring

private noncomputable def kernel (z : ℂ) (r s : ℕ) :=
  (if s ≤ r then (1:ℂ) else -1) * z^r * (conj z)^s

private theorem fold_dilation (N : ℕ) (a : ℤ →₀ ℝ) (u v : ℤ → ℂ) (n : ℤ) (b : Bool) :
    let I := range N ×ˢ (univ : Finset Bool)
    ((∑ r ∈ I, ∑ s ∈ I, skew a u r s * dup v (n,b) r * conj (dup v (n,b) s)) /
        (((2*N:ℕ):ℂ))^2).re =
      (if b then (-1:ℝ) else 1) * (∑ j ∈ a.support, a j *
        ((∑ r ∈ range N, ∑ s ∈ range N, kernel (v n * conj (u j)) r s) / (N:ℂ)^2).im) := by
  intro I
  let f (r s : ℕ × Bool) := skew a u r s * dup v (n,b) r * conj (dup v (n,b) s)
  let t : ℝ := if b then -1 else 1
  let g (j : ℤ) (r s : ℕ) := (a j:ℂ) * kernel (v n * conj (u j)) r s
  have hh (r s) : f s r = conj (f r s) := by
    unfold f
    rw [skew_symm,map_mul,map_mul,starRingEnd_self_apply]
    ring
  have h (r s) : (f (r,true) (s,false) + f (s,false) (r,true)).re =
      4 * t * (∑ j ∈ a.support, (g j r s).im) := by
    have hu : f (r,true) (s,false) = t * (-2 * Complex.I * ∑ j ∈ a.support, g j r s) := by
      unfold g kernel
      rw [← skew_entry]
      cases b <;> simp [f,t,dup]
    rw [hh (r,true),hu,Complex.add_re,Complex.conj_re,← Complex.im_sum]
    norm_num [Complex.mul_re,Complex.mul_im]
    ring
  have z (i j b) : f (i,b) (j,b) = 0 := by simp [f,skew,vanish]
  change ((∑ r ∈ I, ∑ s ∈ I, f r s) / _).re = _
  rw [cross_sum N f z,← Complex.ofReal_natCast,← Complex.ofReal_pow,Complex.div_ofReal_re]
  simp_rw [Complex.re_sum,h,← mul_sum]
  have swap : (∑ i ∈ range N, ∑ k ∈ range N, ∑ j ∈ a.support, (g j i k).im) =
      ∑ j ∈ a.support, ∑ i ∈ range N, ∑ k ∈ range N, (g j i k).im := by
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
  rw [swap]
  simp only [g,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,← mul_sum,← Complex.ofReal_natCast,
    ← Complex.ofReal_pow,Complex.div_ofReal_im,Complex.im_sum]
  push_cast
  rw [mul_div_assoc,sum_div]
  unfold t
  rw [mul_sum,mul_sum]
  apply sum_congr rfl
  intro j _
  ring

theorem OMA.solution : OMA.R_arxiv_2210_00027_R1_H2_R1_H3_R1.H1 := by
  intro p hp N hN a T u v hu hv
  let I := range N ×ˢ (univ : Finset Bool)
  refine ⟨I,2*N,ord,a.support ×ˢ univ,T ×ˢ univ,coeff a,dup u,dup v,by positivity,
    dup_ortho N u _ hu,dup_ortho N v _ hv,?_,?_,?_⟩
  · rintro ⟨i,b⟩ _ ⟨j,c⟩ _ h
    have e : b = c := by cases b <;> cases c <;> simp [ord] at h ⊢ <;> omega
    subst c
    exact vanish a u i j b
  · rw [sum_product,Finsupp.sum,mul_sum]
    apply sum_congr rfl
    intro j _
    simp [coeff,two_mul]
  · change (∑ n ∈ T ×ˢ univ, |((∑ r ∈ I, ∑ s ∈ I, skew a u r s * dup v n r *
        conj (dup v n s)) / (((2*N:ℕ):ℂ))^2).re| ^ p) = _
    rw [sum_product,mul_sum]
    apply sum_congr rfl
    intro n _
    rw [Fintype.sum_bool,fold_dilation,fold_dilation]
    simp [two_mul,kernel]
