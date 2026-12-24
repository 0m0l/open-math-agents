import OMAReductions.R_arxiv_2609_27836_R1
import Mathlib

-- Agent: codex
-- Model: gpt-6.2-astra

-- Credit: @mjkang-estrella; local identifiers shortened for size.
namespace OMA.R_arxiv_2609_27836_R1_H1_R1
open OMA.S_arxiv_2609_27836
def H1 :Prop :=
  ∀ m :ℕ,2 ≤ m → ∀ a ∈ normalizedRatios m,1 / (1080 * (m :ℝ)) ≤ a
def H2 :Prop :=
  ∀ m :ℕ,2 ≤ m → ∀ ε :ℝ,0 < ε → ∃ a ∈ normalizedRatios m,a < upperBound (m - 2) + ε
theorem main :H1 → H2 → OMA.R_arxiv_2609_27836_R1.H1 := by
  intro h1 h2 m hm
  have hne :(normalizedRatios m).Nonempty := by
    obtain ⟨a,ha,-⟩ := h2 m hm 1 one_pos
    exact ⟨a,ha⟩
  have hbdd :BddBelow (normalizedRatios m) :=
    ⟨1 / (1080 * (m :ℝ)),fun a ha => h1 m hm a ha⟩
  refine ⟨sInf (normalizedRatios m),isGLB_csInf hne hbdd,
    le_csInf hne (fun a ha => h1 m hm a ha),?_⟩
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨a,ha,hlt⟩ := h2 m hm ε hε
  exact lt_of_le_of_lt (csInf_le hbdd ha) hlt
end OMA.R_arxiv_2609_27836_R1_H1_R1
-- Credit: @mjkang-estrella; local identifiers shortened for size.
open OMA.S_arxiv_2609_27836
open scoped BigOperators
namespace OMA.S_arxiv_2609_27836.TB
variable {m :ℕ}
def dir2 (P :StateKernel m) (π :Fin m → ℝ) (f :Fin m → ℝ) :ℝ :=
  ∑ i,∑ j,π i * P i j * (f i - f j) ^ 2
theorem rk_stationary {P :StateKernel m} {π :Fin m → ℝ} (hP :ReversibleKernel P π)
    (j :Fin m) : ∑ i,π i * P i j = π j := by
  obtain ⟨-,-,-,hrow,hdb,-⟩ := hP
  calc ∑ i,π i * P i j = ∑ i,π j * P j i := Finset.sum_congr rfl (fun i _ => hdb i j)
    _ = π j * ∑ i,P j i := by rw [Finset.mul_sum]
    _ = π j := by rw [hrow j,mul_one]
theorem variance_nonneg' {α :Type*} [Fintype α] {p :α → ℝ} (hp : ∀ i,0 ≤ p i)
    (f :α → ℝ) :0 ≤ variance p f := by
  simp only [variance]
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (hp i) (sq_nonneg _))
theorem sum_sq_sub_expand {α :Type*} [Fintype α] (p f :α → ℝ) (c :ℝ) :
    ∑ i,p i * (f i - c) ^ 2 =
      ∑ i,p i * f i ^ 2 - 2 * c * ∑ i,p i * f i + c ^ 2 * ∑ i,p i := by
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)
theorem qZ142 {α :Type*} [Fintype α] {p :α → ℝ} (hp1 : ∑ i,p i = 1)
    (f :α → ℝ) :variance p f = ∑ i,p i * f i ^ 2 - (∑ i,p i * f i) ^ 2 := by
  simp only [variance]
  rw [sum_sq_sub_expand,hp1]
  ring
theorem variance_le_sum_sq_sub {α :Type*} [Fintype α] {p :α → ℝ} (hp1 : ∑ i,p i = 1)
    (f :α → ℝ) (c :ℝ) :variance p f ≤ ∑ i,p i * (f i - c) ^ 2 := by
  rw [qZ142 hp1,sum_sq_sub_expand,hp1]
  nlinarith [sq_nonneg (∑ i,p i * f i - c)]
theorem dir2_nonneg {P :StateKernel m} {π :Fin m → ℝ} (hπ : ∀ i,0 ≤ π i)
    (hP0 : ∀ i j,0 ≤ P i j) (f :Fin m → ℝ) :0 ≤ dir2 P π f :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (hπ i) (hP0 i j)) (sq_nonneg _)
theorem dir2_edge_le {P :StateKernel m} {π :Fin m → ℝ} (hπ : ∀ i,0 ≤ π i)
    (hP0 : ∀ i j,0 ≤ P i j) (f :Fin m → ℝ) (a b :Fin m) :
    π a * P a b * (f a - f b) ^ 2 ≤ dir2 P π f := by
  have hnn : ∀ a b,0 ≤ π a * P a b * (f a - f b) ^ 2 := fun a b =>
    mul_nonneg (mul_nonneg (hπ a) (hP0 a b)) (sq_nonneg _)
  calc π a * P a b * (f a - f b) ^ 2 ≤ ∑ b,π a * P a b * (f a - f b) ^ 2 :=
        Finset.single_le_sum (fun b _ => hnn a b) (Finset.mem_univ b)
    _ ≤ dir2 P π f :=
        Finset.single_le_sum (f := fun a => ∑ b,π a * P a b * (f a - f b) ^ 2)
          (fun a _ => Finset.sum_nonneg fun b _ => hnn a b) (Finset.mem_univ a)
theorem path_bound {P :StateKernel m} {π :Fin m → ℝ} (hπ : ∀ i,0 < π i)
    (hP0 : ∀ i j,0 ≤ P i j) :
    ∀ (k :ℕ) (i j :Fin m),0 < (P ^ k) i j → ∃ C :ℝ,0 ≤ C ∧ ∀ f :Fin m → ℝ,
      (f i - f j) ^ 2 ≤ C * dir2 P π f := by
  intro k
  induction k with
  | zero =>
    intro i j h
    have hij :i = j := by
      by_contra hij
      simp [Matrix.one_apply_ne hij] at h
    subst hij
    exact ⟨0,le_refl _,fun f => by simp⟩
  | succ k ih =>
    intro i j h
    rw [pow_succ,Matrix.mul_apply] at h
    obtain ⟨l,-,hl⟩ := Finset.exists_lt_of_sum_lt
      (show ∑ _l :Fin m,(0 :ℝ) < ∑ l,(P ^ k) i l * P l j by simpa using h)
    have hPlj :0 < P l j := by
      rcases (hP0 l j).lt_or_eq with h' | h'
      · exact h'
      · rw [← h',mul_zero] at hl; exact absurd hl (lt_irrefl 0)
    have hk :0 < (P ^ k) i l := pos_of_mul_pos_left hl hPlj.le
    obtain ⟨C,hC0,hC⟩ := ih i l hk
    have hw :0 < π l * P l j := mul_pos (hπ l) hPlj
    refine ⟨2 * C + 2 / (π l * P l j),by positivity,fun f => ?_⟩
    have h1 := hC f
    have hedge := dir2_edge_le (fun i => (hπ i).le) hP0 f l j
    have h2 :(f l - f j) ^ 2 ≤ dir2 P π f / (π l * P l j) := by
      rw [le_div_iff₀ hw]; linarith
    calc (f i - f j) ^ 2 ≤ 2 * (f i - f l) ^ 2 + 2 * (f l - f j) ^ 2 := by
          nlinarith [sq_nonneg (f i - 2 * f l + f j)]
      _ ≤ 2 * (C * dir2 P π f) + 2 * (dir2 P π f / (π l * P l j)) := by linarith
      _ = (2 * C + 2 / (π l * P l j)) * dir2 P π f := by ring
theorem variance_le_K_dir2 {P :StateKernel m} {π :Fin m → ℝ} (hP :ReversibleKernel P π)
    (hm :1 ≤ m) : ∃ K :ℝ,0 < K ∧ ∀ f :Fin m → ℝ,variance π f ≤ K * dir2 P π f := by
  obtain ⟨hπ,hπ1,hP0,-,-,hirr⟩ := hP
  set j0 :Fin m := ⟨0,by omega⟩
  have hC : ∀ i,∃ C :ℝ,0 ≤ C ∧ ∀ f :Fin m → ℝ,(f i - f j0) ^ 2 ≤ C * dir2 P π f := by
    intro i
    obtain ⟨k,hk⟩ := hirr i j0
    exact path_bound hπ hP0 k i j0 hk
  choose C hC0 hCf using hC
  have hCs :0 ≤ ∑ i,C i := Finset.sum_nonneg fun i _ => hC0 i
  refine ⟨∑ i,C i + 1,by linarith,fun f => ?_⟩
  have hD := dir2_nonneg (fun i => (hπ i).le) hP0 f
  have hπle : ∀ i,π i ≤ 1 := fun i => by
    rw [← hπ1]; exact Finset.single_le_sum (fun j _ => (hπ j).le) (Finset.mem_univ i)
  calc variance π f ≤ ∑ i,π i * (f i - f j0) ^ 2 := variance_le_sum_sq_sub hπ1 f (f j0)
    _ ≤ ∑ i,π i * (C i * dir2 P π f) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hCf i f) (hπ i).le
    _ ≤ ∑ i,C i * dir2 P π f := Finset.sum_le_sum fun i _ => by
        have := mul_nonneg (hC0 i) hD
        nlinarith [hπle i]
    _ = (∑ i,C i) * dir2 P π f := by rw [Finset.sum_mul]
    _ ≤ (∑ i,C i + 1) * dir2 P π f := by nlinarith
theorem sum_pi_P_left {P :StateKernel m} {π :Fin m → ℝ} (hP :ReversibleKernel P π)
    (g :Fin m → ℝ) : ∑ i,∑ j,π i * P i j * g i = ∑ i,π i * g i := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_mul,← Finset.mul_sum,hP.2.2.2.1 i,mul_one]
theorem sum_pi_P_right {P :StateKernel m} {π :Fin m → ℝ} (hP :ReversibleKernel P π)
    (g :Fin m → ℝ) : ∑ i,∑ j,π i * P i j * g j = ∑ i,π i * g i := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul,rk_stationary hP j]
theorem dir2_le_four_variance {P :StateKernel m} {π :Fin m → ℝ} (hP :ReversibleKernel P π)
    (f :Fin m → ℝ) :dir2 P π f ≤ 4 * variance π f := by
  have hL := sum_pi_P_left hP (fun i => (f i - ∑ k,π k * f k) ^ 2)
  have hR := sum_pi_P_right hP (fun i => (f i - ∑ k,π k * f k) ^ 2)
  have hvar :variance π f = ∑ i,π i * (f i - ∑ k,π k * f k) ^ 2 := rfl
  calc dir2 P π f ≤ ∑ i,∑ j,(2 * (π i * P i j * (f i - ∑ k,π k * f k) ^ 2) +
        2 * (π i * P i j * (f j - ∑ k,π k * f k) ^ 2)) := by
        unfold dir2
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        have h0 :0 ≤ π i * P i j := mul_nonneg (hP.1 i).le (hP.2.2.1 i j)
        nlinarith [mul_nonneg h0 (sq_nonneg (f i + f j - 2 * ∑ k,π k * f k))]
    _ = 2 * ∑ i,∑ j,π i * P i j * (f i - ∑ k,π k * f k) ^ 2 +
          2 * ∑ i,∑ j,π i * P i j * (f j - ∑ k,π k * f k) ^ 2 := by
        simp only [Finset.sum_add_distrib,Finset.mul_sum]
    _ = 4 * variance π f := by
        rw [hL,hR,hvar]; ring
theorem half_dir2_eq {P :StateKernel m} {π :Fin m → ℝ} (hP :ReversibleKernel P π)
    (f :Fin m → ℝ) :
    (1 / 2) * dir2 P π f = ∑ i,π i * f i ^ 2 - ∑ i,π i * f i * ∑ j,P i j * f j := by
  have hst := rk_stationary hP
  obtain ⟨-,-,-,hrow,-,-⟩ := hP
  have e1 :dir2 P π f = ∑ i,∑ j,π i * P i j * f i ^ 2 + ∑ i,∑ j,π i * P i j * f j ^ 2
      - 2 * ∑ i,∑ j,π i * P i j * (f i * f j) := by
    unfold dir2
    rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have e2 : ∑ i,∑ j,π i * P i j * f i ^ 2 = ∑ i,π i * f i ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul,← Finset.mul_sum,hrow i,mul_one]
  have e3 : ∑ i,∑ j,π i * P i j * f j ^ 2 = ∑ i,π i * f i ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul,hst j]
  have e4 : ∑ i,∑ j,π i * P i j * (f i * f j) = ∑ i,π i * f i * ∑ j,P i j * f j := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e1,e2,e3,e4]
  ring
theorem baseGap_set_bddBelow {P :StateKernel m} {π :Fin m → ℝ} (hP :ReversibleKernel P π) :
    BddBelow {a :ℝ | ∃ f :Fin m → ℝ,0 < variance π f ∧
      a = (∑ i,∑ j,π i * P i j * (f i - f j) ^ 2) / (2 * variance π f)} := by
  refine ⟨0,?_⟩
  rintro a ⟨f,hv,rfl⟩
  exact div_nonneg (dir2_nonneg (fun i => (hP.1 i).le) hP.2.2.1 f) (by linarith)
theorem base_poincare {P :StateKernel m} {π :Fin m → ℝ} (hP :ReversibleKernel P π)
    (f :Fin m → ℝ) :
    baseGap P π * variance π f ≤ (1 / 2) * ∑ i,∑ j,π i * P i j * (f i - f j) ^ 2 := by
  have hv0 := variance_nonneg' (fun i => (hP.1 i).le) f
  have hD := dir2_nonneg (fun i => (hP.1 i).le) hP.2.2.1 f
  rcases hv0.lt_or_eq with hv | hv
  · have hle :baseGap P π ≤ (∑ i,∑ j,π i * P i j * (f i - f j) ^ 2) / (2 * variance π f) :=
      csInf_le (baseGap_set_bddBelow hP) ⟨f,hv,rfl⟩
    calc baseGap P π * variance π f
        ≤ (∑ i,∑ j,π i * P i j * (f i - f j) ^ 2) / (2 * variance π f) * variance π f :=
          mul_le_mul_of_nonneg_right hle hv.le
      _ = (1 / 2) * ∑ i,∑ j,π i * P i j * (f i - f j) ^ 2 := by
          field_simp
  · rw [← hv,mul_zero]
    exact mul_nonneg (by norm_num) hD
theorem exists_pos_variance {P :StateKernel m} {π :Fin m → ℝ} (hP :ReversibleKernel P π)
    (hm :2 ≤ m) : ∃ f :Fin m → ℝ,0 < variance π f := by
  set i0 :Fin m := ⟨0,by omega⟩
  set i1 :Fin m := ⟨1,by omega⟩
  have h01 :i1 ≠ i0 := by simp [i0,i1,Fin.ext_iff]
  refine ⟨fun i => if i = i0 then 1 else 0,?_⟩
  have hmean : ∑ i,π i * (if i = i0 then (1 :ℝ) else 0) = π i0 := by simp
  simp only [variance,hmean]
  have hnn : ∀ i ∈ Finset.univ,
      0 ≤ π i * ((if i = i0 then (1 :ℝ) else 0) - π i0) ^ 2 :=
    fun i _ => mul_nonneg (hP.1 i).le (sq_nonneg _)
  have hle := Finset.single_le_sum hnn (Finset.mem_univ i1)
  have hpos :0 < π i1 * ((if i1 = i0 then (1 :ℝ) else 0) - π i0) ^ 2 := by
    rw [if_neg h01,zero_sub,neg_sq]
    exact mul_pos (hP.1 i1) (pow_pos (hP.1 i0) 2)
  linarith
theorem gap_pos {P :StateKernel m} {π :Fin m → ℝ} (hP :ReversibleKernel P π)
    (hm :2 ≤ m) :0 < baseGap P π := by
  obtain ⟨K,hK,hKf⟩ := variance_le_K_dir2 hP (by omega)
  obtain ⟨f0,hf0⟩ := exists_pos_variance hP hm
  have hne :({a :ℝ | ∃ f :Fin m → ℝ,0 < variance π f ∧
      a = (∑ i,∑ j,π i * P i j * (f i - f j) ^ 2) / (2 * variance π f)}).Nonempty :=
    ⟨_,f0,hf0,rfl⟩
  have hlow :1 / (2 * K) ≤ baseGap P π := by
    refine le_csInf hne ?_
    rintro a ⟨f,hv,rfl⟩
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := hKf f
    have :variance π f ≤ K * (∑ i,∑ j,π i * P i j * (f i - f j) ^ 2) := this
    nlinarith
  exact lt_of_lt_of_le (by positivity) hlow
theorem gap_le_two {P :StateKernel m} {π :Fin m → ℝ} (hP :ReversibleKernel P π)
    (hm :2 ≤ m) :baseGap P π ≤ 2 := by
  obtain ⟨f0,hf0⟩ := exists_pos_variance hP hm
  have hle :baseGap P π ≤ (∑ i,∑ j,π i * P i j * (f0 i - f0 j) ^ 2) / (2 * variance π f0) :=
    csInf_le (baseGap_set_bddBelow hP) ⟨f0,hf0,rfl⟩
  have h4 := dir2_le_four_variance hP f0
  have :(∑ i,∑ j,π i * P i j * (f0 i - f0 j) ^ 2) / (2 * variance π f0) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have :dir2 P π f0 = ∑ i,∑ j,π i * P i j * (f0 i - f0 j) ^ 2 := rfl
    linarith
  linarith
end OMA.S_arxiv_2609_27836.TB
namespace OMA.S_arxiv_2609_27836
theorem baseGap_pos {m :ℕ} (hm :2 ≤ m) {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) :0 < baseGap P π :=
  TB.gap_pos hP hm
theorem baseGap_le_two {m :ℕ} (hm :2 ≤ m) {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) :baseGap P π ≤ 2 :=
  TB.gap_le_two hP hm
end OMA.S_arxiv_2609_27836
namespace OMA.S_arxiv_2609_27836.TB
section TwoBlock
theorem sym_eigen {n :Type*} [Fintype n] [DecidableEq n] (A :Matrix n n ℝ)
    (hsym : ∀ i j,A j i = A i j) :
    ∃ (U :n → n → ℝ) (ev :n → ℝ),
      (∀ l l',∑ i,U i l * U i l' = if l = l' then 1 else 0) ∧
      (∀ i j,∑ l,U i l * U j l = if i = j then 1 else 0) ∧
      (∀ l i,∑ j,A i j * U j l = ev l * U i l) := by
  have hA :A.IsHermitian := Matrix.IsHermitian.ext fun i j => by simp [hsym i j]
  refine ⟨fun i j => (hA.eigenvectorUnitary :Matrix n n ℝ) i j,hA.eigenvalues,?_,?_,?_⟩
  · intro l l'
    have h := Matrix.mem_unitaryGroup_iff'.1 hA.eigenvectorUnitary.2
    have := congrFun (congrFun h l) l'
    simpa [Matrix.mul_apply,Matrix.star_apply,Matrix.one_apply] using this
  · intro i j
    have h := Matrix.mem_unitaryGroup_iff.1 hA.eigenvectorUnitary.2
    have := congrFun (congrFun h i) j
    simpa [Matrix.mul_apply,Matrix.star_apply,Matrix.one_apply] using this
  · intro l i
    have := congrFun (hA.mulVec_eigenvectorBasis l) i
    simpa [Matrix.mulVec,dotProduct] using this
theorem P_eigen {m :ℕ} {P :StateKernel m} {π :Fin m → ℝ} (hP :ReversibleKernel P π) :
    ∃ (φ :Fin m → Fin m → ℝ) (ev :Fin m → ℝ),
      (∀ l l',∑ i,π i * φ l i * φ l' i = if l = l' then 1 else 0) ∧
      (∀ (g :Fin m → ℝ) (i :Fin m),g i = ∑ l,(∑ j,π j * g j * φ l j) * φ l i) ∧
      (∀ l i,∑ j,P i j * φ l j = ev l * φ l i) := by
  obtain ⟨hπ,-,-,-,hdb,-⟩ := hP
  obtain ⟨s,hs⟩ : ∃ s :Fin m → ℝ,s = fun i => Real.sqrt (π i) := ⟨_,rfl⟩
  have hs0 : ∀ i,0 < s i := fun i => by rw [hs]; exact Real.sqrt_pos.2 (hπ i)
  have hss : ∀ i,s i * s i = π i := fun i => by rw [hs]; exact Real.mul_self_sqrt (hπ i).le
  obtain ⟨U,ev,hU1,hU2,hU3⟩ := sym_eigen (fun i j => s i * P i j / s j) (by
    intro i j
    show s j * P j i / s i = s i * P i j / s j
    rw [div_eq_div_iff (hs0 i).ne' (hs0 j).ne']
    have := hdb i j
    rw [← hss i,← hss j] at this
    linarith)
  refine ⟨fun l i => U i l / s i,ev,?_,?_,?_⟩
  · intro l l'
    rw [← hU1 l l']
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsi := (hs0 i).ne'
    rw [← hss i]
    simp only [div_eq_mul_inv]
    rw [show s i * s i * (U i l * (s i)⁻¹) * (U i l' * (s i)⁻¹) =
        (s i * (s i)⁻¹) * (s i * (s i)⁻¹) * (U i l * U i l') by ring,mul_inv_cancel₀ hsi,
      one_mul,one_mul]
  · intro g i
    have hsi := (hs0 i).ne'
    have e1 : ∀ l,(∑ j,π j * g j * (U j l / s j)) * (U i l / s i) =
        ∑ j,(s j * g j * (s i)⁻¹) * (U j l * U i l) := by
      intro l
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hsj := (hs0 j).ne'
      rw [← hss j]
      simp only [div_eq_mul_inv]
      rw [show s j * s j * g j * (U j l * (s j)⁻¹) * (U i l * (s i)⁻¹) =
          (s j * (s j)⁻¹) * (s j * g j * (s i)⁻¹ * (U j l * U i l)) by ring,
        mul_inv_cancel₀ hsj,one_mul]
    show g i = ∑ l,(∑ j,π j * g j * (U j l / s j)) * (U i l / s i)
    rw [Finset.sum_congr rfl fun l _ => e1 l,Finset.sum_comm]
    simp only [← Finset.mul_sum,hU2,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',
      Finset.mem_univ,if_true]
    rw [mul_comm (s i),mul_assoc,mul_inv_cancel₀ hsi,mul_one]
  · intro l i
    have hsi := (hs0 i).ne'
    have h := hU3 l i
    have e : ∑ j,s i * P i j / s j * U j l = s i * ∑ j,P i j * (U j l / s j) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    show ∑ j,P i j * (U j l / s j) = ev l * (U i l / s i)
    rw [e] at h
    generalize ∑ j,P i j * (U j l / s j) = X at h ⊢
    rw [eq_comm,← mul_div_assoc,div_eq_iff hsi]
    linarith
theorem ed_pow {m :ℕ} {P :StateKernel m} (φ :Fin m → Fin m → ℝ) (ev :Fin m → ℝ)
    (heig : ∀ l i,∑ j,P i j * φ l j = ev l * φ l i) :
    ∀ (j :ℕ) (l x :Fin m),∑ y,(P ^ j) x y * φ l y = ev l ^ j * φ l x := by
  intro j
  induction j with
  | zero => intro l x; simp [Matrix.one_apply]
  | succ j ih =>
    intro l x
    have e : ∑ y,(P ^ (j + 1)) x y * φ l y = ∑ z,P x z * ∑ y,(P ^ j) z y * φ l y := by
      simp only [pow_succ',Matrix.mul_apply,Finset.sum_mul,Finset.mul_sum]
      exact Finset.sum_comm.trans
        (Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => by ring)
    rw [e]
    simp only [ih]
    have e2 : ∑ z,P x z * (ev l ^ j * φ l z) = ev l ^ j * ∑ z,P x z * φ l z := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ => by ring
    rw [e2,heig l x,pow_succ]; ring
theorem ed_synP {m :ℕ} {P :StateKernel m} (φ :Fin m → Fin m → ℝ) (ev :Fin m → ℝ)
    (heig : ∀ l i,∑ j,P i j * φ l j = ev l * φ l i) (j :ℕ) (e :Fin m → ℝ) (x :Fin m) :
    ∑ y,(P ^ j) x y * ∑ l,e l * φ l y = ∑ l,e l * ev l ^ j * φ l x := by
  simp only [Finset.mul_sum]
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun l _ => ?_)
  calc ∑ y,(P ^ j) x y * (e l * φ l y) = e l * ∑ y,(P ^ j) x y * φ l y := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
    _ = e l * ev l ^ j * φ l x := by rw [ed_pow φ ev heig j l x]; ring
theorem ed_ip {m :ℕ} (π :Fin m → ℝ) (φ :Fin m → Fin m → ℝ) (f d :Fin m → ℝ) :
    ∑ x,π x * (f x * ∑ l,d l * φ l x) = ∑ l,d l * ∑ x,π x * f x * φ l x := by
  simp only [Finset.mul_sum]
  exact Finset.sum_comm.trans
    (Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun x _ => by ring)
theorem ed_mean {m :ℕ} (π :Fin m → ℝ) (φ :Fin m → Fin m → ℝ) (d :Fin m → ℝ) :
    ∑ x,π x * ∑ l,d l * φ l x = ∑ l,d l * ∑ x,π x * φ l x := by
  simp only [Finset.mul_sum]
  exact Finset.sum_comm.trans
    (Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun x _ => by ring)
theorem ed_coef {m :ℕ} (π :Fin m → ℝ) (φ :Fin m → Fin m → ℝ)
    (horth : ∀ l l',∑ i,π i * φ l i * φ l' i = if l = l' then 1 else 0)
    (d :Fin m → ℝ) (l :Fin m) : ∑ x,π x * (∑ l',d l' * φ l' x) * φ l x = d l := by
  simp only [Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  have h : ∀ l',∑ x,π x * (d l' * φ l' x) * φ l x = d l' * (if l' = l then 1 else 0) := by
    intro l'
    rw [← horth l' l,Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  simp only [h,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
theorem ed_norm {m :ℕ} (π :Fin m → ℝ) (φ :Fin m → Fin m → ℝ)
    (horth : ∀ l l',∑ i,π i * φ l i * φ l' i = if l = l' then 1 else 0) (d :Fin m → ℝ) :
    ∑ x,π x * ((∑ l,d l * φ l x) * ∑ l,d l * φ l x) = ∑ l,d l * d l := by
  rw [ed_ip π φ (fun x => ∑ l,d l * φ l x) d]
  exact Finset.sum_congr rfl fun l _ => by rw [ed_coef π φ horth d l]
theorem ed_qf {m :ℕ} {P :StateKernel m} (π :Fin m → ℝ) (φ :Fin m → Fin m → ℝ)
    (ev :Fin m → ℝ)
    (horth : ∀ l l',∑ i,π i * φ l i * φ l' i = if l = l' then 1 else 0)
    (heig : ∀ l i,∑ j,P i j * φ l j = ev l * φ l i) (j :ℕ) (d e :Fin m → ℝ) :
    ∑ x,π x * ((∑ l,d l * φ l x) * ∑ y,(P ^ j) x y * ∑ l,e l * φ l y) =
      ∑ l,ev l ^ j * d l * e l := by
  simp only [ed_synP φ ev heig j e]
  rw [ed_ip π φ (fun x => ∑ l,d l * φ l x) (fun l => e l * ev l ^ j)]
  exact Finset.sum_congr rfl fun l _ => by rw [ed_coef π φ horth d l]; ring
theorem ed_mean_eig {m :ℕ} {P :StateKernel m} {π :Fin m → ℝ} (hP :ReversibleKernel P π)
    (φ :Fin m → Fin m → ℝ) (ev :Fin m → ℝ)
    (heig : ∀ l i,∑ j,P i j * φ l j = ev l * φ l i) (l :Fin m) (hl :ev l ≠ 1) :
    ∑ x,π x * φ l x = 0 := by
  have e :ev l * ∑ x,π x * φ l x = ∑ x,π x * φ l x := by
    calc ev l * ∑ x,π x * φ l x = ∑ x,π x * ∑ y,P x y * φ l y := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by rw [heig l x]; ring
      _ = ∑ y,(∑ x,π x * P x y) * φ l y := by
          simp only [Finset.mul_sum,Finset.sum_mul]
          exact Finset.sum_comm.trans
            (Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring)
      _ = ∑ y,π y * φ l y := by simp only [rk_stationary hP]
  have h2 :(ev l - 1) * ∑ x,π x * φ l x = 0 := by linarith
  rcases mul_eq_zero.1 h2 with h' | h'
  · exact absurd (by linarith :ev l = 1) hl
  · exact h'
theorem poincare_qf {m :ℕ} {P :StateKernel m} {π :Fin m → ℝ} (hP :ReversibleKernel P π)
    (g :Fin m → ℝ) :
    ∑ x,π x * (g x * ∑ y,P x y * g y) ≤
      (1 - baseGap P π) * ∑ x,π x * (g x * g x) + baseGap P π * (∑ x,π x * g x) ^ 2 := by
  have h1 := base_poincare hP g
  have h2 :(1 / 2) * ∑ i,∑ j,π i * P i j * (g i - g j) ^ 2 =
      ∑ i,π i * g i ^ 2 - ∑ i,π i * g i * ∑ j,P i j * g j := half_dir2_eq hP g
  have h3 := qZ142 hP.2.1 g
  have e1 : ∑ x,π x * (g x * ∑ y,P x y * g y) = ∑ i,π i * g i * ∑ j,P i j * g j :=
    Finset.sum_congr rfl fun x _ => by ring
  have e2 : ∑ x,π x * (g x * g x) = ∑ i,π i * g i ^ 2 :=
    Finset.sum_congr rfl fun x _ => by ring
  rw [e1,e2]
  rw [h3] at h1
  linarith
theorem two_block_rho {m :ℕ} {P :StateKernel m} {π :Fin m → ℝ} (hP :ReversibleKernel P π)
    (ρ :ℝ) (hρ1 :ρ < 1)
    (hpo : ∀ g :Fin m → ℝ,∑ x,π x * (g x * ∑ y,P x y * g y) ≤
      ρ * ∑ x,π x * (g x * g x) + (1 - ρ) * (∑ x,π x * g x) ^ 2)
    (k :ℕ) (h :Fin m → ℝ) (hmean : ∑ x,π x * h x = 0) (W :ℝ) (hW :0 ≤ W)
    (hcs : ∀ g :Fin m → ℝ,(∑ x,π x * (h x * g x)) ^ 2 ≤
      W / 2 * (∑ x,π x * (g x * g x) + ∑ x,π x * (g x * ∑ y,(P ^ k) x y * g y))) :
    ∑ x,π x * (h x * ∑ y,P x y * h y) ≤ max ρ 0 * (1 + max ρ 0 ^ k) / 2 * W := by
  obtain ⟨φ,ev,horth,hcomp,heig⟩ := P_eigen hP
  obtain ⟨c,hc⟩ : ∃ c :Fin m → ℝ,c = fun l => ∑ j,π j * h j * φ l j := ⟨_,rfl⟩
  have hh : ∀ x,h x = ∑ l,c l * φ l x := fun x => by rw [hc]; exact hcomp h x
  obtain ⟨r,hr⟩ : ∃ r :ℝ,r = max ρ 0 := ⟨_,rfl⟩
  rw [← hr]
  have hr0 :0 ≤ r := hr ▸ le_max_right _ _
  have hρr :ρ ≤ r := hr ▸ le_max_left _ _
  have hvan : ∀ l,ρ < ev l → c l = 0 := by
    obtain ⟨d,hd⟩ : ∃ d :Fin m → ℝ,d = fun l => if ρ < ev l then c l else 0 := ⟨_,rfl⟩
    have hdm : ∀ l,d l * ∑ x,π x * φ l x = c l * ∑ x,π x * φ l x := by
      intro l
      rw [hd]; dsimp only
      by_cases hl :ρ < ev l
      · rw [if_pos hl]
      · rw [if_neg hl,ed_mean_eig hP φ ev heig l (by intro h1; rw [h1] at hl; exact hl hρ1)]
        simp
    have hmy : ∑ x,π x * ∑ l,d l * φ l x = 0 := by
      rw [ed_mean π φ d,Finset.sum_congr rfl fun l _ => hdm l,← ed_mean π φ c,← hmean]
      exact Finset.sum_congr rfl fun x _ => by rw [hh x]
    have hpy := hpo (fun x => ∑ l,d l * φ l x)
    rw [hmy] at hpy
    have hq1 := ed_qf π φ ev horth heig 1 d d
    simp only [pow_one] at hq1
    rw [hq1,ed_norm π φ horth d] at hpy
    have hnn : ∀ l,0 ≤ (ev l - ρ) * (d l * d l) := by
      intro l; rw [hd]; dsimp only
      by_cases hl :ρ < ev l
      · rw [if_pos hl]; exact mul_nonneg (by linarith) (mul_self_nonneg _)
      · rw [if_neg hl]; simp
    have hsum : ∑ l,(ev l - ρ) * (d l * d l) = 0 := by
      apply le_antisymm _ (Finset.sum_nonneg fun l _ => hnn l)
      have e : ∑ l,(ev l - ρ) * (d l * d l) = ∑ l,ev l * d l * d l - ρ * ∑ l,d l * d l := by
        rw [Finset.mul_sum,← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun l _ => by ring
      rw [e]; linarith
    intro l hl
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => hnn l)).1 hsum l (Finset.mem_univ l)
    rw [hd] at h0; dsimp only at h0
    rw [if_pos hl] at h0
    rcases mul_eq_zero.1 h0 with h' | h'
    · linarith
    · exact mul_self_eq_zero.1 h'
  obtain ⟨e,he⟩ : ∃ e :Fin m → ℝ,e = fun l => if 0 ≤ ev l then c l else 0 := ⟨_,rfl⟩
  have ha0 :0 ≤ ∑ l,e l * e l := Finset.sum_nonneg fun l _ => mul_self_nonneg _
  have hhe : ∑ x,π x * (h x * ∑ l,e l * φ l x) = ∑ l,e l * e l := by
    rw [ed_ip π φ h e]
    refine Finset.sum_congr rfl fun l _ => ?_
    have : ∑ x,π x * h x * φ l x = c l := by rw [hc]
    rw [this,he]
    by_cases hl :0 ≤ ev l <;> simp [hl]
  have hee := ed_norm π φ horth e
  have hePk : ∑ x,π x * ((∑ l,e l * φ l x) * ∑ y,(P ^ k) x y * ∑ l,e l * φ l y) ≤
      r ^ k * ∑ l,e l * e l := by
    rw [ed_qf π φ ev horth heig k e e,Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [he]; dsimp only
    by_cases hl :0 ≤ ev l
    · rw [if_pos hl]
      by_cases hl2 :ρ < ev l
      · rw [hvan l hl2]; simp
      · push Not at hl2
        have hpk :ev l ^ k ≤ r ^ k := pow_le_pow_left₀ hl (hl2.trans hρr) k
        have := mul_le_mul_of_nonneg_right hpk (mul_self_nonneg (c l))
        linarith
    · rw [if_neg hl]; simp
  have hcsu := hcs (fun x => ∑ l,e l * φ l x)
  rw [hhe,hee] at hcsu
  have hK0 :0 ≤ W / 2 * (1 + r ^ k) := by
    have := pow_nonneg hr0 k
    exact mul_nonneg (by linarith) (by linarith)
  have ha_le : ∑ l,e l * e l ≤ W / 2 * (1 + r ^ k) := by
    have h1 :(∑ l,e l * e l) * (∑ l,e l * e l) ≤
        W / 2 * (1 + r ^ k) * ∑ l,e l * e l := by
      have := mul_le_mul_of_nonneg_left hePk (by linarith :(0 :ℝ) ≤ W / 2)
      nlinarith
    rcases eq_or_lt_of_le ha0 with h0 | hpos
    · rw [← h0]; exact hK0
    · exact le_of_mul_le_mul_right h1 hpos
  have hPh : ∑ x,π x * (h x * ∑ y,P x y * h y) = ∑ l,ev l * c l * c l := by
    have := ed_qf π φ ev horth heig 1 c c
    simp only [pow_one] at this
    simp only [hh]; exact this
  rw [hPh]
  have hle : ∑ l,ev l * c l * c l ≤ r * ∑ l,e l * e l := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [he]; dsimp only
    by_cases hl :0 ≤ ev l
    · rw [if_pos hl]
      by_cases hl2 :ρ < ev l
      · rw [hvan l hl2]; simp
      · push Not at hl2
        have := mul_le_mul_of_nonneg_right (hl2.trans hρr) (mul_self_nonneg (c l))
        linarith
    · rw [if_neg hl]; push Not at hl
      nlinarith [mul_self_nonneg (c l)]
  calc ∑ l,ev l * c l * c l ≤ r * ∑ l,e l * e l := hle
    _ ≤ r * (W / 2 * (1 + r ^ k)) := mul_le_mul_of_nonneg_left ha_le hr0
    _ = r * (1 + r ^ k) / 2 * W := by ring
theorem bernoulli_le {γ :ℝ} (h1 :γ ≤ 1) :
    ∀ n :ℕ,(1 - γ) ^ n * (1 + n * γ) ≤ 1 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have hp :0 ≤ (1 - γ) ^ n := pow_nonneg (by linarith) n
    push_cast
    have e :(1 - γ) ^ (n + 1) * (1 + ((n :ℝ) + 1) * γ) =
        (1 - γ) ^ n * (1 + n * γ) - (1 - γ) ^ n * (((n :ℝ) + 1) * γ ^ 2) := by ring
    have :0 ≤ (1 - γ) ^ n * (((n :ℝ) + 1) * γ ^ 2) := mul_nonneg hp (by positivity)
    linarith
theorem gap_coeff {γ :ℝ} (hγ0 :0 ≤ γ) (hγ1 :γ ≤ 1) (k :ℕ) :
    (1 - γ) * (1 + (1 - γ) ^ k) / 2 ≤ 1 - min 1 (((k :ℝ) + 1) * γ) / 4 := by
  have hb := bernoulli_le hγ1 (k + 1)
  push_cast at hb
  have hq0 :0 ≤ (1 - γ) ^ (k + 1) := pow_nonneg (by linarith) _
  have e :(1 - γ) * (1 + (1 - γ) ^ k) = (1 - γ) + (1 - γ) ^ (k + 1) := by
    rw [pow_succ]; ring
  rw [e]
  have ht0 :0 ≤ ((k :ℝ) + 1) * γ := by positivity
  generalize (1 - γ) ^ (k + 1) = q at hb hq0 ⊢
  generalize ((k :ℝ) + 1) * γ = t at hb ht0 ⊢
  rcases le_total t 1 with h | h
  · rw [min_eq_right h]
    nlinarith [mul_nonneg ht0 (sub_nonneg.2 h),mul_nonneg hγ0 ht0]
  · rw [min_eq_left h]
    nlinarith [mul_nonneg hq0 (sub_nonneg.2 h)]
theorem two_block_gap {m :ℕ} (hm :2 ≤ m) {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (k :ℕ) (h :Fin m → ℝ) (hmean : ∑ x,π x * h x = 0)
    (W :ℝ) (hW :0 ≤ W)
    (hcs : ∀ g :Fin m → ℝ,(∑ x,π x * (h x * g x)) ^ 2 ≤
      W / 2 * (∑ x,π x * (g x * g x) + ∑ x,π x * (g x * ∑ y,(P ^ k) x y * g y))) :
    ∑ x,π x * (h x * ∑ y,P x y * h y) ≤
      (1 - min 1 (((k :ℝ) + 1) * baseGap P π) / 4) * W := by
  have hγ := gap_pos hP hm
  have hpo : ∀ g :Fin m → ℝ,∑ x,π x * (g x * ∑ y,P x y * g y) ≤
      (1 - baseGap P π) * ∑ x,π x * (g x * g x) +
        (1 - (1 - baseGap P π)) * (∑ x,π x * g x) ^ 2 := by
    intro g; rw [sub_sub_cancel]; exact poincare_qf hP g
  have h1 := two_block_rho hP (1 - baseGap P π) (by linarith) hpo k h hmean W hW hcs
  refine h1.trans ?_
  by_cases hγ1 :baseGap P π ≤ 1
  · rw [max_eq_left (by linarith :(0 :ℝ) ≤ 1 - baseGap P π)]
    exact mul_le_mul_of_nonneg_right (gap_coeff hγ.le hγ1 k) hW
  · push Not at hγ1
    rw [max_eq_right (by linarith :1 - baseGap P π ≤ 0)]
    have :(0 :ℝ) ≤ 1 - min 1 (((k :ℝ) + 1) * baseGap P π) / 4 := by
      have := min_le_left (1 :ℝ) (((k :ℝ) + 1) * baseGap P π); linarith
    simp only [zero_mul,zero_div]
    exact mul_nonneg this hW
theorem wcs {Ω :Type*} [Fintype Ω] (μ :Ω → ℝ) (hμ : ∀ ω,0 ≤ μ ω) (a b :Ω → ℝ) :
    (∑ ω,μ ω * (a ω * b ω)) ^ 2 ≤ (∑ ω,μ ω * a ω ^ 2) * ∑ ω,μ ω * b ω ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun ω => Real.sqrt (μ ω) * a ω) (fun ω => Real.sqrt (μ ω) * b ω)
  have hs : ∀ ω,Real.sqrt (μ ω) ^ 2 = μ ω := fun ω => Real.sq_sqrt (hμ ω)
  have e1 : ∀ ω,Real.sqrt (μ ω) * a ω * (Real.sqrt (μ ω) * b ω) = μ ω * (a ω * b ω) :=
    fun ω => by
      calc Real.sqrt (μ ω) * a ω * (Real.sqrt (μ ω) * b ω) =
          Real.sqrt (μ ω) ^ 2 * (a ω * b ω) := by ring
        _ = μ ω * (a ω * b ω) := by rw [hs ω]
  have e2 : ∀ (ω :Ω) (u :Ω → ℝ),(Real.sqrt (μ ω) * u ω) ^ 2 = μ ω * u ω ^ 2 :=
    fun ω u => by
      calc (Real.sqrt (μ ω) * u ω) ^ 2 = Real.sqrt (μ ω) ^ 2 * u ω ^ 2 := by ring
        _ = μ ω * u ω ^ 2 := by rw [hs ω]
  simp only [e1,e2] at h
  exact h
theorem pow_row_one {m :ℕ} {P :StateKernel m} {π :Fin m → ℝ} (hP :ReversibleKernel P π) :
    ∀ (k :ℕ) (x :Fin m),∑ y,(P ^ k) x y = 1 := by
  intro k
  induction k with
  | zero => intro x; simp [Matrix.one_apply]
  | succ k ih =>
    intro x
    simp only [pow_succ,Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,hP.2.2.2.1,mul_one]
    exact ih x
theorem pow_stat {m :ℕ} {P :StateKernel m} {π :Fin m → ℝ} (hP :ReversibleKernel P π) :
    ∀ (k :ℕ) (y :Fin m),∑ x,π x * (P ^ k) x y = π y := by
  intro k
  induction k with
  | zero => intro y; simp [Matrix.one_apply]
  | succ k ih =>
    intro y
    simp only [pow_succ,Matrix.mul_apply,Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [← mul_assoc,← Finset.sum_mul,ih]
    exact rk_stationary hP y
theorem two_block {m :ℕ} (hm :2 ≤ m) {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) {Ω :Type*} [Fintype Ω] (μ :Ω → ℝ) (hμ : ∀ ω,0 ≤ μ ω)
    (H0 :Ω → ℝ) (X0 Xe :Ω → Fin m) (k :ℕ) (h :Fin m → ℝ)
    (hmean : ∑ ω,μ ω * H0 ω = 0)
    (hstart : ∀ u :Fin m → ℝ,∑ ω,μ ω * (H0 ω * u (X0 ω)) = ∑ x,π x * (h x * u x))
    (hend : ∀ u :Fin m → ℝ,∑ ω,μ ω * (H0 ω * u (Xe ω)) = ∑ x,π x * (h x * u x))
    (hpair : ∀ f g :Fin m → ℝ,∑ ω,μ ω * (f (X0 ω) * g (Xe ω)) =
      ∑ x,π x * (f x * ∑ y,(P ^ k) x y * g y)) :
    ∑ x,π x * (h x * ∑ y,P x y * h y) ≤
      (1 - min 1 (((k :ℝ) + 1) * baseGap P π) / 4) * ∑ ω,μ ω * H0 ω ^ 2 := by
  have hrow := pow_row_one hP k
  have hstat := pow_stat hP k
  have hmh : ∑ x,π x * h x = 0 := by
    have := hstart (fun _ => 1)
    simp only [mul_one] at this
    rw [← this]; exact hmean
  refine two_block_gap hm hP k h hmh _
    (Finset.sum_nonneg fun ω _ => mul_nonneg (hμ ω) (sq_nonneg _)) ?_
  intro g
  have e1 :2 * ∑ x,π x * (h x * g x) =
      ∑ ω,μ ω * (H0 ω * (g (X0 ω) + g (Xe ω))) := by
    rw [two_mul]
    nth_rewrite 1 [← hstart g]
    rw [← hend g,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ω _ => by ring
  have a1 : ∑ ω,μ ω * (g (X0 ω) * g (X0 ω)) = ∑ x,π x * (g x * g x) := by
    have := hpair (fun x => g x * g x) (fun _ => 1)
    simp only [mul_one,hrow] at this
    exact this
  have a2 : ∑ ω,μ ω * (g (Xe ω) * g (Xe ω)) = ∑ x,π x * (g x * g x) := by
    have := hpair (fun _ => 1) (fun y => g y * g y)
    simp only [one_mul] at this
    rw [this]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← hstat y,Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => by ring
  have a3 := hpair g g
  have e2 : ∑ ω,μ ω * (g (X0 ω) + g (Xe ω)) ^ 2 =
      2 * ∑ x,π x * (g x * g x) + 2 * ∑ x,π x * (g x * ∑ y,(P ^ k) x y * g y) := by
    rw [show ∑ ω,μ ω * (g (X0 ω) + g (Xe ω)) ^ 2 =
        ∑ ω,μ ω * (g (X0 ω) * g (X0 ω)) + 2 * ∑ ω,μ ω * (g (X0 ω) * g (Xe ω)) +
          ∑ ω,μ ω * (g (Xe ω) * g (Xe ω)) by
      rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun ω _ => by ring]
    rw [a1,a2,a3]; ring
  have hcs := wcs μ hμ H0 (fun ω => g (X0 ω) + g (Xe ω))
  rw [← e1,e2] at hcs
  nlinarith [hcs]
theorem two_block_energy {m :ℕ} (hm :2 ≤ m) {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) {Ω :Type*} [Fintype Ω] (μ :Ω → ℝ) (hμ : ∀ ω,0 ≤ μ ω)
    (H0 :Ω → ℝ) (X0 Xe :Ω → Fin m) (k :ℕ) (h :Fin m → ℝ)
    (hmean : ∑ ω,μ ω * H0 ω = 0)
    (hstart : ∀ u :Fin m → ℝ,∑ ω,μ ω * (H0 ω * u (X0 ω)) = ∑ x,π x * (h x * u x))
    (hend : ∀ u :Fin m → ℝ,∑ ω,μ ω * (H0 ω * u (Xe ω)) = ∑ x,π x * (h x * u x))
    (hpair : ∀ f g :Fin m → ℝ,∑ ω,μ ω * (f (X0 ω) * g (Xe ω)) =
      ∑ x,π x * (f x * ∑ y,(P ^ k) x y * g y)) :
    min 1 (((k :ℝ) + 1) * baseGap P π) / 4 * ∑ ω,μ ω * H0 ω ^ 2 ≤
      ∑ ω,μ ω * H0 ω ^ 2 - ∑ x,π x * (h x * ∑ y,P x y * h y) := by
  have := two_block hm hP μ hμ H0 X0 Xe k h hmean hstart hend hpair
  linarith
theorem short_window_scalar {n m :ℕ} (hn :1 ≤ n) (hm :1 ≤ m) {γ V D1 :ℝ} (hγ :0 < γ)
    (hnγ :(n :ℝ) * γ ≤ m) (hV :0 ≤ V)
    (h :min 1 ((n :ℝ) * γ) / 4 * V ≤ (n :ℝ) ^ 2 * D1) :γ * V ≤ 4 * m * n * D1 := by
  have hn' :(1 :ℝ) ≤ n := by exact_mod_cast hn
  have hm' :(1 :ℝ) ≤ m := by exact_mod_cast hm
  have hnpos :(0 :ℝ) < n := by linarith
  have hD :0 ≤ D1 := by
    have h0 :0 ≤ min 1 ((n :ℝ) * γ) / 4 * V :=
      mul_nonneg (div_nonneg (le_min zero_le_one (by positivity)) (by norm_num)) hV
    have h2 :0 ≤ (n :ℝ) ^ 2 * D1 := h0.trans h
    by_contra hneg
    push Not at hneg
    have :(n :ℝ) ^ 2 * D1 < 0 := mul_neg_of_pos_of_neg (by positivity) hneg
    linarith
  rcases le_total ((n :ℝ) * γ) 1 with h1 | h1
  · rw [min_eq_right h1] at h
    have h3 :γ * V ≤ 4 * n * D1 := by nlinarith
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hm') hnpos.le) hD]
  · rw [min_eq_left h1] at h
    nlinarith [mul_le_mul_of_nonneg_left h hγ.le,
      mul_nonneg (sub_nonneg.2 hnγ) (mul_nonneg hnpos.le hD)]
end TwoBlock
end OMA.S_arxiv_2609_27836.TB
namespace OMA.S_arxiv_2609_27836.TB
section Green
def qZ119 {m :ℕ} (P :StateKernel m) (K :Fin m → Prop) [DecidablePred K] :StateKernel m :=
  fun x z => if K x ∨ K z then 0 else P x z
def qZ260 {m :ℕ} (P :StateKernel m) (v :Fin m) :StateKernel m :=
  qZ119 P (fun x => x = v)
theorem qZ210 {m :ℕ} (P :StateKernel m) (v x y :Fin m) :
    qZ260 P v x y = if x = v ∨ y = v then 0 else P x y := rfl
theorem killedSet_nonneg {m :ℕ} {P :StateKernel m} (hP0 : ∀ i j,0 ≤ P i j)
    (K :Fin m → Prop) [DecidablePred K] (x z :Fin m) :0 ≤ qZ119 P K x z := by
  unfold qZ119; split_ifs
  · exact le_refl 0
  · exact hP0 x z
theorem killedSet_le {m :ℕ} {P :StateKernel m} (hP0 : ∀ i j,0 ≤ P i j)
    (K :Fin m → Prop) [DecidablePred K] (x z :Fin m) :qZ119 P K x z ≤ P x z := by
  unfold qZ119; split_ifs
  · exact hP0 x z
  · exact le_refl _
theorem reach_closed {m :ℕ} {P :StateKernel m} (hP0 : ∀ i j,0 ≤ P i j)
    (S :Fin m → Prop) (hS : ∀ x z,S x → 0 < P x z → S z) :
    ∀ (k :ℕ) (i j :Fin m),S i → 0 < (P ^ k) i j → S j := by
  intro k
  induction k with
  | zero =>
    intro i j hi h
    have hij :i = j := by
      by_contra hij
      simp [Matrix.one_apply_ne hij] at h
    exact hij ▸ hi
  | succ k ih =>
    intro i j hi h
    rw [pow_succ,Matrix.mul_apply] at h
    obtain ⟨l,-,hl⟩ := Finset.exists_lt_of_sum_lt
      (show ∑ _l :Fin m,(0 :ℝ) < ∑ l,(P ^ k) i l * P l j by simpa using h)
    have hPlj :0 < P l j := by
      rcases (hP0 l j).lt_or_eq with h' | h'
      · exact h'
      · rw [← h',mul_zero] at hl; exact absurd hl (lt_irrefl 0)
    have hk :0 < (P ^ k) i l := pos_of_mul_pos_left hl hPlj.le
    exact hS l j (ih i l hi hk) hPlj
theorem min_principle {m :ℕ} {P :StateKernel m} {π :Fin m → ℝ} (hP :ReversibleKernel P π)
    (K :Fin m → Prop) [DecidablePred K] (v :Fin m) (hv :K v) (g :Fin m → ℝ)
    (hg : ∀ x,∑ z,qZ119 P K x z * g z ≤ g x) : ∀ x,0 ≤ g x := by
  obtain ⟨-,-,hP0,hrow,-,hirr⟩ := hP
  have hK0 : ∀ x,K x → 0 ≤ g x := by
    intro x hx
    have h := hg x
    have : ∑ z,qZ119 P K x z * g z = 0 :=
      Finset.sum_eq_zero fun z _ => by simp [qZ119,hx]
    linarith
  by_contra hneg
  push Not at hneg
  obtain ⟨x1,hx1⟩ := hneg
  obtain ⟨x0,-,hx0⟩ := Finset.exists_min_image Finset.univ g ⟨x1,Finset.mem_univ x1⟩
  set c := g x0 with hc
  have hcneg :c < 0 := lt_of_le_of_lt (hx0 x1 (Finset.mem_univ _)) hx1
  have hge : ∀ z,c ≤ g z := fun z => hx0 z (Finset.mem_univ z)
  have hclosed : ∀ x z,g x = c → 0 < P x z → g z = c := by
    intro x z hx hPxz
    have hxK : ¬ K x := fun h => by have := hK0 x h; linarith
    set A := ∑ z',qZ119 P K x z' * (g z' - c) with hA
    set s := ∑ z',qZ119 P K x z' with hs
    have hA0 : ∀ z',0 ≤ qZ119 P K x z' * (g z' - c) :=
      fun z' => mul_nonneg (killedSet_nonneg hP0 K x z') (by linarith [hge z'])
    have hAnn :0 ≤ A := Finset.sum_nonneg fun z' _ => hA0 z'
    have hsplit : ∑ z',qZ119 P K x z' * g z' = A + c * s := by
      rw [hA,hs,Finset.mul_sum,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun z' _ => by ring
    have hs1 :s ≤ 1 := by
      rw [hs,← hrow x]
      exact Finset.sum_le_sum fun z' _ => killedSet_le hP0 K x z'
    have hgx := hg x
    rw [hsplit,hx] at hgx
    have hA_eq :A = 0 := by nlinarith
    have hs_eq :1 ≤ s := by nlinarith
    have hzK : ¬ K z := by
      intro hzK
      have :s ≤ 1 - P x z := by
        have h1 : ∀ z',qZ119 P K x z' ≤ (if z' = z then 0 else P x z') := by
          intro z'
          by_cases hz' :z' = z
          · subst hz'; simp [qZ119,hzK]
          · rw [if_neg hz']; exact killedSet_le hP0 K x z'
        have h2 : ∑ z',(if z' = z then 0 else P x z') = 1 - P x z := by
          have e : ∑ z',P x z' = ∑ z',(if z' = z then P x z' else 0) +
              ∑ z',(if z' = z then 0 else P x z') := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun z' _ => by split_ifs <;> simp
          rw [hrow x,Finset.sum_ite_eq'] at e
          simp only [Finset.mem_univ,if_true] at e
          linarith
        calc s ≤ ∑ z',(if z' = z then 0 else P x z') := Finset.sum_le_sum fun z' _ => h1 z'
          _ = 1 - P x z := h2
      linarith
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun z' _ => hA0 z')).1 hA_eq z
      (Finset.mem_univ z)
    have hQ :qZ119 P K x z = P x z := by simp [qZ119,hxK,hzK]
    rw [hQ] at hterm
    rcases mul_eq_zero.1 hterm with h | h
    · exact absurd h hPxz.ne'
    · linarith
  obtain ⟨k,hk⟩ := hirr x0 v
  have hv' :g v = c := reach_closed hP0 (fun x => g x = c) hclosed k x0 v rfl hk
  have := hK0 v hv
  linarith
theorem killed_ker {m :ℕ} {P :StateKernel m} {π :Fin m → ℝ} (hP :ReversibleKernel P π)
    (v :Fin m) (g :Fin m → ℝ) (h : ∀ x,g x = ∑ z,qZ260 P v x z * g z) :g = 0 := by
  have h1 := min_principle hP (fun x => x = v) v rfl g (fun x => (h x).symm.le)
  have h2 := min_principle hP (fun x => x = v) v rfl (fun x => -g x) (fun x => by
    have := h x
    simp only [mul_neg,Finset.sum_neg_distrib]
    unfold qZ260 at this
    linarith)
  funext x
  have := h1 x
  have := h2 x
  simp only [Pi.zero_apply]
  linarith
theorem killed_det_ne {m :ℕ} {P :StateKernel m} {π :Fin m → ℝ} (hP :ReversibleKernel P π)
    (v :Fin m) :(1 - qZ260 P v).det ≠ 0 := by
  intro hdet
  obtain ⟨g,hg0,hg⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  apply hg0
  apply killed_ker hP v g
  intro x
  have := congrFun hg x
  simp only [Matrix.mulVec,dotProduct,Pi.zero_apply,Matrix.sub_apply,Matrix.one_apply,
    sub_mul,Finset.sum_sub_distrib,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,
    Finset.mem_univ,if_true] at this
  linarith
noncomputable def greenAt {m :ℕ} (P :StateKernel m) (v :Fin m) :StateKernel m :=
  (1 - qZ260 P v)⁻¹
theorem green_eq {m :ℕ} {P :StateKernel m} {π :Fin m → ℝ} (hP :ReversibleKernel P π)
    (v x y :Fin m) :
    greenAt P v x y = (if x = y then 1 else 0) + ∑ z,qZ260 P v x z * greenAt P v z y := by
  have h := Matrix.mul_nonsing_inv (1 - qZ260 P v) (isUnit_iff_ne_zero.2 (killed_det_ne hP v))
  have hxy := congrFun (congrFun h x) y
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.sub_apply,Matrix.mul_apply,Matrix.one_apply] at hxy
  unfold greenAt
  linarith
theorem green_row_v {m :ℕ} {P :StateKernel m} {π :Fin m → ℝ} (hP :ReversibleKernel P π)
    (v y :Fin m) (hy :y ≠ v) :greenAt P v v y = 0 := by
  have := green_eq hP v v y
  rw [if_neg (Ne.symm hy)] at this
  have h0 : ∑ z,qZ260 P v v z * greenAt P v z y = 0 :=
    Finset.sum_eq_zero fun z _ => by simp [qZ210]
  linarith
theorem green_diag_le {m :ℕ} (hm :2 ≤ m) {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (v y :Fin m) (hy :y ≠ v) :
    greenAt P v y y ≤ (1 + π y / π v) / baseGap P π := by
  have hγ := gap_pos hP hm
  have hπ := hP.1
  set g :Fin m → ℝ := fun x => greenAt P v x y with hgdef
  have hgv :g v = 0 := green_row_v hP v y hy
  have hIP : ∀ x,x ≠ v → g x - ∑ z,P x z * g z = if x = y then 1 else 0 := by
    intro x hxv
    have e := green_eq hP v x y
    have : ∑ z,qZ260 P v x z * greenAt P v z y = ∑ z,P x z * g z := by
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hzv :z = v
      · subst hzv; simp only [qZ210,or_true,if_true,zero_mul,hgdef]
        rw [show greenAt P z z y = g z from rfl,hgv,mul_zero]
      · simp [qZ210,hxv,hzv,hgdef]
    simp only [hgdef]
    linarith
  have hE : ∑ i,π i * g i ^ 2 - ∑ i,π i * g i * ∑ j,P i j * g j = π y * g y := by
    have : ∀ i,π i * g i ^ 2 - π i * g i * ∑ j,P i j * g j =
        π i * g i * (if i = y then 1 else 0) := by
      intro i
      by_cases hiv :i = v
      · subst hiv; rw [hgv]; ring
      · rw [← hIP i hiv]; ring
    rw [← Finset.sum_sub_distrib,Finset.sum_congr rfl fun i _ => this i]
    simp
  have hpoin := base_poincare hP g
  have hhalf := half_dir2_eq hP g
  have hD :(1 / 2) * ∑ i,∑ j,π i * P i j * (g i - g j) ^ 2 = π y * g y := by
    rw [← hE]; exact hhalf
  set S := ∑ i,π i * g i with hS
  have hvar :π y * (g y - S) ^ 2 + π v * S ^ 2 ≤ variance π g := by
    have h2 : ∑ i ∈ ({y,v} :Finset (Fin m)),π i * (g i - S) ^ 2 ≤
        ∑ i,π i * (g i - S) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun i _ _ => mul_nonneg (hπ i).le (sq_nonneg _))
    rw [Finset.sum_pair hy,hgv] at h2
    have :variance π g = ∑ i,π i * (g i - S) ^ 2 := rfl
    nlinarith
  set p := π y
  set q := π v
  set G0 := g y
  set γ := baseGap P π
  have hp := hπ y
  have hq := hπ v
  have hkey :p * q * G0 ^ 2 ≤ (p + q) * (p * (G0 - S) ^ 2 + q * S ^ 2) := by
    nlinarith [sq_nonneg (p * (G0 - S) - q * S)]
  have hγvar :γ * variance π g ≤ p * G0 := by linarith
  have hq' :0 < q := hq
  rw [le_div_iff₀ hγ]
  show G0 * γ ≤ 1 + p / q
  have h4 :1 + p / q = (p + q) / q := by rw [add_div,div_self hq'.ne',add_comm]
  rw [h4,le_div_iff₀ hq']
  by_cases hG :G0 ≤ 0
  · have := mul_nonneg (mul_nonneg (neg_nonneg.2 hG) hγ.le) hq'.le
    nlinarith
  · push Not at hG
    have h1 :γ * (p * q * G0 ^ 2) ≤ (p + q) * (p * G0) := by
      calc γ * (p * q * G0 ^ 2) ≤ γ * ((p + q) * (p * (G0 - S) ^ 2 + q * S ^ 2)) :=
            mul_le_mul_of_nonneg_left hkey hγ.le
        _ ≤ γ * ((p + q) * variance π g) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvar (by positivity)) hγ.le
        _ = (p + q) * (γ * variance π g) := by ring
        _ ≤ (p + q) * (p * G0) := mul_le_mul_of_nonneg_left hγvar (by positivity)
    have h2 :γ * q * G0 ≤ p + q := by
      have hpG :0 < p * G0 := mul_pos hp hG
      nlinarith
    linarith
theorem tau_sum_eq {m :ℕ} {P :StateKernel m} {π :Fin m → ℝ} (hP :ReversibleKernel P π)
    (v :Fin m) :
    ∑ y,(1 + π y / π v) / baseGap P π - (1 + π v / π v) / baseGap P π =
      ((m :ℝ) - 2 + 1 / π v) / baseGap P π := by
  rw [← Finset.sum_div,Finset.sum_add_distrib,← Finset.sum_div,hP.2.1,div_self (hP.1 v).ne']
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  ring
end Green
section Neumann
end Neumann
section Killed
end Killed
section Sub
abbrev subKernel {m :ℕ} (P :StateKernel m) (v :Fin m) :
    Matrix {z :Fin m // z ≠ v} {z :Fin m // z ≠ v} ℝ :=
  fun x y => P x.val y.val
theorem sum_sub_eq' {m :ℕ} (v :Fin m) (f :Fin m → ℝ) :
    ∑ z :{z :Fin m // z ≠ v},f z.val = ∑ z,f z - f v := by
  rw [← Finset.sum_subtype (p := fun z => z ≠ v) (Finset.univ.erase v) (fun z => by simp) f,
    Finset.sum_erase_eq_sub (Finset.mem_univ v)]
theorem sub_green_eq {m :ℕ} {P :StateKernel m} {π :Fin m → ℝ} (hP :ReversibleKernel P π)
    (v :Fin m) (x y :{z :Fin m // z ≠ v}) :
    greenAt P v x.val y.val = (if x = y then 1 else 0) +
      ∑ z,subKernel P v x z * greenAt P v z.val y.val := by
  have h1 : ∑ z,subKernel P v x z * greenAt P v z.val y.val =
      ∑ z,qZ260 P v x.val z * greenAt P v z y.val := by
    have e : ∀ z :{z :Fin m // z ≠ v},subKernel P v x z * greenAt P v z.val y.val =
        qZ260 P v x.val z.val * greenAt P v z.val y.val := fun z => by
      rw [qZ210,if_neg (not_or.2 ⟨x.2,z.2⟩)]
    rw [Finset.sum_congr rfl fun z _ => e z,
      sum_sub_eq' v (fun z => qZ260 P v x.val z * greenAt P v z y.val),
      qZ210 P v x.val v,if_pos (Or.inr rfl),zero_mul,sub_zero]
  rw [h1,green_eq hP v x.val y.val]
  congr 1
  by_cases hxy :x = y
  · rw [if_pos hxy,if_pos (congrArg Subtype.val hxy)]
  · rw [if_neg hxy,if_neg (fun h => hxy (Subtype.ext h))]
noncomputable abbrev subGreen {m :ℕ} (P :StateKernel m) (v :Fin m) :
    Matrix {z :Fin m // z ≠ v} {z :Fin m // z ≠ v} ℝ :=
  fun x y => greenAt P v x.val y.val
theorem sub_inv_eq {m :ℕ} {P :StateKernel m} {π :Fin m → ℝ} (hP :ReversibleKernel P π)
    (v :Fin m) :(1 - subKernel P v)⁻¹ = subGreen P v := by
  apply Matrix.inv_eq_right_inv
  ext x y
  rw [Matrix.mul_apply]
  simp only [Matrix.sub_apply,Matrix.one_apply,sub_mul,Finset.sum_sub_distrib,ite_mul,
    one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  have := sub_green_eq hP v x y
  linarith
theorem diag_bound_sum {m :ℕ} {P :StateKernel m} {π :Fin m → ℝ} (hP :ReversibleKernel P π)
    (v :Fin m) :
    ∑ y :{z :Fin m // z ≠ v},(1 + π y.val / π v) / baseGap P π =
      ((m :ℝ) - 2 + 1 / π v) / baseGap P π := by
  rw [sum_sub_eq' v (fun y => (1 + π y / π v) / baseGap P π)]
  exact tau_sum_eq hP v
end Sub
end OMA.S_arxiv_2609_27836.TB
namespace OMA.S_arxiv_2609_27836
theorem killedGreen_trace_bound {m :ℕ} (hm :2 ≤ m)
    {P :StateKernel m} {π :Fin m → ℝ} (hP :ReversibleKernel P π) (v :Fin m) :
    let Q :Matrix {x :Fin m // x ≠ v} {x :Fin m // x ≠ v} ℝ :=
      fun x y => P x.val y.val
    Matrix.trace ((1 - Q)⁻¹) ≤ ((π v)⁻¹ + (m :ℝ) - 2) / baseGap P π := by
  intro Q
  show Matrix.trace ((1 - TB.subKernel P v)⁻¹) ≤ _
  rw [TB.sub_inv_eq hP v]
  show ∑ x :{x :Fin m // x ≠ v},TB.greenAt P v x.val x.val ≤ _
  calc ∑ x :{x :Fin m // x ≠ v},TB.greenAt P v x.val x.val ≤
        ∑ x :{x :Fin m // x ≠ v},(1 + π x.val / π v) / baseGap P π :=
        Finset.sum_le_sum fun x _ => TB.green_diag_le hm hP v x.val x.2
    _ = ((m :ℝ) - 2 + 1 / π v) / baseGap P π := TB.diag_bound_sum hP v
    _ = ((π v)⁻¹ + (m :ℝ) - 2) / baseGap P π := by rw [one_div]; ring
end OMA.S_arxiv_2609_27836
namespace OMA.S_arxiv_2609_27836.TB
theorem telescope_sq_le (a :ℕ → ℝ) (s :Finset ℕ) (k :ℕ) (hk :s.card ≤ k)
    (D :ℝ) (hD : ∑ j ∈ s,(a (j + 1) - a j) ^ 2 ≤ D) :
    (∑ j ∈ s,(a (j + 1) - a j)) ^ 2 ≤ (k :ℝ) * D := by
  have hD0 :0 ≤ ∑ j ∈ s,(a (j + 1) - a j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc (∑ j ∈ s,(a (j + 1) - a j)) ^ 2 ≤ (s.card :ℝ) * ∑ j ∈ s,(a (j + 1) - a j) ^ 2 :=
        sq_sum_le_card_mul_sum_sq
    _ ≤ (k :ℝ) * D := by
        apply mul_le_mul (by exact_mod_cast hk) hD hD0 (by positivity)
theorem affine_bridge_sharp (a :ℕ → ℝ) (c :ℝ) (r :ℕ) :
    ∑ t ∈ Finset.Icc 1 r,(a t - c) ^ 2 ≤
      (r :ℝ) * ((r :ℝ) + 1) * ∑ t ∈ Finset.range (r + 1),(a (t + 1) - a t) ^ 2 +
        r * ((a 0 - c) ^ 2 + (a (r + 1) - c) ^ 2) := by
  set D := ∑ t ∈ Finset.range (r + 1),(a (t + 1) - a t) ^ 2 with hDdef
  have key : ∀ t ∈ Finset.Icc 1 r,(a t - c) ^ 2 ≤
      ((t :ℝ) * D + ((r :ℝ) + 1 - t) * D) + ((a 0 - c) ^ 2 + (a (r + 1) - c) ^ 2) := by
    intro t ht
    obtain ⟨-,htr⟩ := Finset.mem_Icc.1 ht
    have hleft :(a t - a 0) ^ 2 ≤ (t :ℝ) * D := by
      rw [← Finset.sum_range_sub a t]
      refine telescope_sq_le a _ t (by simp) D ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
        (fun _ _ _ => sq_nonneg _)
    have hright :(a t - a (r + 1)) ^ 2 ≤ ((r :ℝ) + 1 - t) * D := by
      have e :a (r + 1) - a t = ∑ j ∈ Finset.Ico t (r + 1),(a (j + 1) - a j) := by
        rw [Finset.sum_Ico_eq_sub _ (by omega),Finset.sum_range_sub,Finset.sum_range_sub]
        ring
      have hsq :(a t - a (r + 1)) ^ 2 = (a (r + 1) - a t) ^ 2 := by ring
      rw [hsq,e]
      have hcast :((r :ℝ) + 1 - t) = ((r + 1 - t :ℕ) :ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hcast]
      refine telescope_sq_le a _ (r + 1 - t) (by simp) D ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun j hj => by simp only [Finset.mem_Ico] at hj; simp only [Finset.mem_range]; omega)
        (fun _ _ _ => sq_nonneg _)
    nlinarith [sq_nonneg (a t - 2 * a 0 + c),sq_nonneg (a t - 2 * a (r + 1) + c)]
  calc ∑ t ∈ Finset.Icc 1 r,(a t - c) ^ 2
      ≤ ∑ t ∈ Finset.Icc 1 r,(((t :ℝ) * D + ((r :ℝ) + 1 - t) * D) +
          ((a 0 - c) ^ 2 + (a (r + 1) - c) ^ 2)) := Finset.sum_le_sum key
    _ = ∑ t ∈ Finset.Icc 1 r,(((r :ℝ) + 1) * D + ((a 0 - c) ^ 2 + (a (r + 1) - c) ^ 2)) :=
        Finset.sum_congr rfl fun t _ => by ring
    _ = (r :ℝ) * ((r :ℝ) + 1) * D + r * ((a 0 - c) ^ 2 + (a (r + 1) - c) ^ 2) := by
        rw [Finset.sum_const,Nat.card_Icc,nsmul_eq_mul]; push_cast; ring
end OMA.S_arxiv_2609_27836.TB
namespace OMA.S_arxiv_2609_27836.TB
section EfronStein
theorem sum_fin_succ_pi {α :Type*} [Fintype α] {n :ℕ} (F :(Fin (n + 1) → α) → ℝ) :
    ∑ ω,F ω = ∑ a,∑ ω' :Fin n → α,F (Fin.cons a ω') := by
  have h := (Fin.consEquiv (fun _ :Fin (n + 1) => α)).sum_comp F
  rw [← h,Fintype.sum_prod_type]
  rfl
theorem prod_fin_cons {α :Type*} {n :ℕ} (p :Fin (n + 1) → α → ℝ) (a :α) (ω' :Fin n → α) :
    ∏ i,p i ((Fin.cons a ω' :Fin (n + 1) → α) i) = p 0 a * ∏ j,p j.succ (ω' j) := by
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ]
theorem qZ232 {α :Type*} [Fintype α] {n :ℕ} (p :Fin (n + 1) → α → ℝ) (F :(Fin (n + 1) → α) → ℝ) :
    ∑ ω,(∏ i,p i (ω i)) * F ω =
      ∑ ω' :Fin n → α,(∏ j,p j.succ (ω' j)) * ∑ a,p 0 a * F (Fin.cons a ω') := by
  rw [sum_fin_succ_pi]
  simp only [prod_fin_cons]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω' _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring
theorem sum_prodW_eq_one {α :Type*} [Fintype α] {n :ℕ} (p :Fin n → α → ℝ) (hp1 : ∀ i,∑ a,p i a = 1) :
    ∑ ω :Fin n → α,∏ i,p i (ω i) = 1 := by
  rw [← Fintype.prod_sum (fun i a => p i a)]
  simp [hp1]
theorem sq_avg_le_avg_sq {β :Type*} [Fintype β] {p :β → ℝ} (hp : ∀ i,0 ≤ p i)
    (hp1 : ∑ i,p i = 1) (x :β → ℝ) :(∑ i,p i * x i) ^ 2 ≤ ∑ i,p i * x i ^ 2 := by
  have h1 := variance_nonneg' hp x
  rw [qZ142 hp1] at h1
  linarith
theorem efron_stein {α :Type*} [Fintype α] : ∀ (n :ℕ) (p :Fin n → α → ℝ),(∀ i a,0 ≤ p i a) → (∀ i,∑ a,p i a = 1) →
    ∀ (Y :(Fin n → α) → ℝ) (Z :Fin n → (Fin n → α) → ℝ),
    (∀ i ω a,Z i (Function.update ω i a) = Z i ω) →
    variance (fun ω => ∏ i,p i (ω i)) Y ≤ ∑ i,∑ ω,(∏ j,p j (ω j)) * (Y ω - Z i ω) ^ 2
  | 0,p,_,_,Y,Z,_ => by
      have h0 :variance (fun ω :Fin 0 → α => ∏ i,p i (ω i)) Y = 0 := by
        simp [variance]
      rw [h0]
      simp
  | n + 1,p,hp,hp1,Y,Z,hZ => by
      classical
      have hne :Nonempty α := by
        by_contra h
        rw [not_nonempty_iff] at h
        have := hp1 0
        simp at this
      obtain ⟨a0⟩ := hne
      set q :(Fin n → α) → ℝ := fun ω' => ∏ j,p j.succ (ω' j) with hq
      set m0 :(Fin n → α) → ℝ := fun ω' => ∑ a,p 0 a * Y (Fin.cons a ω') with hm0
      set Z' :Fin n → (Fin n → α) → ℝ :=
        fun j ω' => ∑ a,p 0 a * Z j.succ (Fin.cons a ω') with hZ'def
      have hq0 : ∀ ω',0 ≤ q ω' := fun ω' => Finset.prod_nonneg fun j _ => hp _ _
      have hq1 : ∑ ω',q ω' = 1 := sum_prodW_eq_one (fun j => p j.succ) (fun j => hp1 _)
      have hw1 : ∑ ω :Fin (n + 1) → α,∏ i,p i (ω i) = 1 := sum_prodW_eq_one p hp1
      have hZ' : ∀ j ω' b,Z' j (Function.update ω' j b) = Z' j ω' := by
        intro j ω' b
        simp only [hZ'def]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Fin.cons_update,hZ]
      have IH := efron_stein n (fun j => p j.succ) (fun j a => hp _ a) (fun j => hp1 _) m0 Z' hZ'
      have htot :variance (fun ω => ∏ i,p i (ω i)) Y =
          ∑ ω',q ω' * variance (p 0) (fun a => Y (Fin.cons a ω')) + variance q m0 := by
        rw [qZ142 hw1,qZ142 hq1]
        simp only [qZ142 (hp1 0)]
        rw [qZ232 p (fun ω => Y ω ^ 2),qZ232 p Y]
        simp only [mul_sub,Finset.sum_sub_distrib]
        ring
      have h0 : ∀ ω',variance (p 0) (fun a => Y (Fin.cons a ω')) ≤
          ∑ a,p 0 a * (Y (Fin.cons a ω') - Z 0 (Fin.cons a ω')) ^ 2 := by
        intro ω'
        have hc : ∀ a,Z 0 (Fin.cons a ω') = Z 0 (Fin.cons a0 ω') := by
          intro a
          rw [← hZ 0 (Fin.cons a0 ω') a,Fin.update_cons_zero]
        simp only [hc]
        exact variance_le_sum_sq_sub (hp1 0) _ _
      have hj : ∀ j ω',(m0 ω' - Z' j ω') ^ 2 ≤
          ∑ a,p 0 a * (Y (Fin.cons a ω') - Z j.succ (Fin.cons a ω')) ^ 2 := by
        intro j ω'
        have e :m0 ω' - Z' j ω' =
            ∑ a,p 0 a * (Y (Fin.cons a ω') - Z j.succ (Fin.cons a ω')) := by
          simp only [hm0,hZ'def,← Finset.sum_sub_distrib,mul_sub]
        rw [e]
        exact sq_avg_le_avg_sq (hp 0) (hp1 0) _
      rw [htot,Fin.sum_univ_succ]
      have hA : ∑ ω',q ω' * variance (p 0) (fun a => Y (Fin.cons a ω')) ≤
          ∑ ω,(∏ j,p j (ω j)) * (Y ω - Z 0 ω) ^ 2 := by
        rw [qZ232 p (fun ω => (Y ω - Z 0 ω) ^ 2)]
        exact Finset.sum_le_sum fun ω' _ => mul_le_mul_of_nonneg_left (h0 ω') (hq0 ω')
      have hB :variance q m0 ≤ ∑ j :Fin n,∑ ω,(∏ i,p i (ω i)) * (Y ω - Z j.succ ω) ^ 2 := by
        refine IH.trans (Finset.sum_le_sum fun j _ => ?_)
        rw [qZ232 p (fun ω => (Y ω - Z j.succ ω) ^ 2)]
        exact Finset.sum_le_sum fun ω' _ => mul_le_mul_of_nonneg_left (hj j ω') (hq0 ω')
      linarith
theorem efron_stein_two {α :Type*} [Fintype α] (n :ℕ) (p :Fin n → α → ℝ) (hp : ∀ i a,0 ≤ p i a)
    (hp1 : ∀ i,∑ a,p i a = 1) (Y :(Fin n → α) → ℝ) (Z :Fin n → (Fin n → α) → ℝ)
    (hZ : ∀ i ω a,Z i (Function.update ω i a) = Z i ω) :
    variance (fun ω => ∏ i,p i (ω i)) Y ≤ 2 * ∑ i,∑ ω,(∏ j,p j (ω j)) * (Y ω - Z i ω) ^ 2 := by
  have h := efron_stein n p hp hp1 Y Z hZ
  have h0 :0 ≤ ∑ i,∑ ω,(∏ j,p j (ω j)) * (Y ω - Z i ω) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun ω _ =>
      mul_nonneg (Finset.prod_nonneg fun j _ => hp _ _) (sq_nonneg _)
  linarith
end EfronStein
end OMA.S_arxiv_2609_27836.TB
namespace OMA.S_arxiv_2609_27836
end OMA.S_arxiv_2609_27836
namespace OMA.S_arxiv_2609_27836.TB
section HardyA
noncomputable def cexp {Ω :Type*} [Fintype Ω] {β :ℕ → Type*} [∀ k,DecidableEq (β k)]
    (μ :Ω → ℝ) (obs :(k :ℕ) → Ω → β k) (k :ℕ) (g :Ω → ℝ) (ω :Ω) :ℝ :=
  (∑ ω',if obs k ω' = obs k ω then μ ω' * g ω' else 0) /
    (∑ ω',if obs k ω' = obs k ω then μ ω' else 0)
theorem cexp_congr {Ω :Type*} [Fintype Ω] {β :ℕ → Type*} [∀ k,DecidableEq (β k)]
    (μ :Ω → ℝ) (obs :(k :ℕ) → Ω → β k) (k :ℕ) (g :Ω → ℝ) {ω ω' :Ω}
    (h :obs k ω = obs k ω') :cexp μ obs k g ω = cexp μ obs k g ω' := by
  unfold cexp; rw [h]
theorem ce_prop {Ω :Type*} [Fintype Ω] {β :ℕ → Type*} [∀ k,DecidableEq (β k)]
    (μ :Ω → ℝ) (hμ : ∀ ω,0 ≤ μ ω) (obs :(k :ℕ) → Ω → β k) (k :ℕ) (g X :Ω → ℝ)
    (hX : ∀ ω ω',obs k ω = obs k ω' → X ω = X ω') :
    ∑ ω,μ ω * X ω * cexp μ obs k g ω = ∑ ω,μ ω * X ω * g ω := by
  set mass :Ω → ℝ := fun ω => ∑ ω',if obs k ω' = obs k ω then μ ω' else 0 with hmass
  have hm : ∀ ω ω',obs k ω = obs k ω' → mass ω = mass ω' := by
    intro ω ω' h; simp only [hmass,h]
  unfold cexp
  calc ∑ ω,μ ω * X ω * ((∑ ω',if obs k ω' = obs k ω then μ ω' * g ω' else 0) / mass ω)
      = ∑ ω,∑ ω',(if obs k ω' = obs k ω then μ ω' * g ω' * (μ ω * X ω / mass ω) else 0) := by
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [div_eq_mul_inv,Finset.sum_mul,Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω' _ => ?_
        split_ifs <;> ring
    _ = ∑ ω',∑ ω,(if obs k ω = obs k ω' then μ ω' * g ω' * (μ ω * X ω' / mass ω') else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ω' _ => Finset.sum_congr rfl fun ω _ => ?_
        by_cases h :obs k ω' = obs k ω
        · rw [if_pos h,if_pos h.symm,hX ω ω' h.symm,hm ω ω' h.symm]
        · rw [if_neg h,if_neg (fun h' => h h'.symm)]
    _ = ∑ ω',μ ω' * g ω' * X ω' * (mass ω' / mass ω') := by
        refine Finset.sum_congr rfl fun ω' _ => ?_
        have : ∀ ω,(if obs k ω = obs k ω' then μ ω' * g ω' * (μ ω * X ω' / mass ω') else 0) =
            μ ω' * g ω' * X ω' / mass ω' * (if obs k ω = obs k ω' then μ ω else 0) := by
          intro ω; split_ifs <;> ring
        rw [Finset.sum_congr rfl fun ω _ => this ω,← Finset.mul_sum]
        simp only [hmass]
        ring
    _ = ∑ ω,μ ω * X ω * g ω := by
        refine Finset.sum_congr rfl fun ω _ => ?_
        by_cases h0 :mass ω = 0
        · have hle :μ ω ≤ mass ω := by
            simp only [hmass]
            have := Finset.single_le_sum (f := fun ω' => if obs k ω' = obs k ω then μ ω' else 0)
              (fun ω' _ => by split_ifs <;> simp [hμ ω']) (Finset.mem_univ ω)
            simpa using this
          have :μ ω = 0 := le_antisymm (h0 ▸ hle) (hμ ω)
          simp [this]
        · rw [div_self h0]; ring
theorem ce_abs_le {Ω :Type*} [Fintype Ω] {β :ℕ → Type*} [∀ k,DecidableEq (β k)]
    (μ :Ω → ℝ) (hμ : ∀ ω,0 ≤ μ ω) (obs :(k :ℕ) → Ω → β k)
    (hobs : ∀ j k,j ≤ k → ∀ ω ω',obs k ω = obs k ω' → obs j ω = obs j ω')
    (k K :ℕ) (hkK :k ≤ K) (g X :Ω → ℝ) (hX0 : ∀ ω,0 ≤ X ω)
    (hX : ∀ ω ω',obs k ω = obs k ω' → X ω = X ω') :
    ∑ ω,μ ω * X ω * |cexp μ obs k g ω| ≤ ∑ ω,μ ω * X ω * |cexp μ obs K g ω| := by
  set s :Ω → ℝ := fun ω => if 0 ≤ cexp μ obs k g ω then 1 else -1 with hs
  have hsabs : ∀ ω,|cexp μ obs k g ω| = s ω * cexp μ obs k g ω := by
    intro ω; simp only [hs]; split_ifs with h
    · rw [abs_of_nonneg h,one_mul]
    · rw [abs_of_neg (lt_of_not_ge h)]; ring
  have hXs : ∀ ω ω',obs k ω = obs k ω' → X ω * s ω = X ω' * s ω' := by
    intro ω ω' h; simp only [hs,hX ω ω' h,cexp_congr μ obs k g h]
  have hXsK : ∀ ω ω',obs K ω = obs K ω' → X ω * s ω = X ω' * s ω' :=
    fun ω ω' h => hXs ω ω' (hobs k K hkK ω ω' h)
  calc ∑ ω,μ ω * X ω * |cexp μ obs k g ω|
      = ∑ ω,μ ω * (X ω * s ω) * cexp μ obs k g ω := by
        refine Finset.sum_congr rfl fun ω _ => ?_; rw [hsabs]; ring
    _ = ∑ ω,μ ω * (X ω * s ω) * g ω := ce_prop μ hμ obs k g _ hXs
    _ = ∑ ω,μ ω * (X ω * s ω) * cexp μ obs K g ω := (ce_prop μ hμ obs K g _ hXsK).symm
    _ ≤ ∑ ω,μ ω * X ω * |cexp μ obs K g ω| := by
        refine Finset.sum_le_sum fun ω _ => ?_
        have h1 :s ω * cexp μ obs K g ω ≤ |cexp μ obs K g ω| := by
          simp only [hs]; split_ifs
          · rw [one_mul]; exact le_abs_self _
          · rw [neg_one_mul]; exact neg_le_abs _
        have h2 :0 ≤ μ ω * X ω := mul_nonneg (hμ ω) (hX0 ω)
        nlinarith
theorem ce_sq_le {Ω :Type*} [Fintype Ω] {β :ℕ → Type*} [∀ k,DecidableEq (β k)]
    (μ :Ω → ℝ) (hμ : ∀ ω,0 ≤ μ ω) (obs :(k :ℕ) → Ω → β k) (K :ℕ) (g :Ω → ℝ) :
    ∑ ω,μ ω * cexp μ obs K g ω ^ 2 ≤ ∑ ω,μ ω * g ω ^ 2 := by
  have h := ce_prop μ hμ obs K g (cexp μ obs K g) (fun ω ω' h => cexp_congr μ obs K g h)
  have h2 : ∑ ω,μ ω * cexp μ obs K g ω * g ω ≤
      ∑ ω,μ ω * (cexp μ obs K g ω ^ 2 / 2 + g ω ^ 2 / 2) := by
    refine Finset.sum_le_sum fun ω _ => ?_
    have := mul_nonneg (hμ ω) (sq_nonneg (cexp μ obs K g ω - g ω))
    nlinarith
  have e1 : ∑ ω,μ ω * cexp μ obs K g ω ^ 2 =
      ∑ ω,μ ω * cexp μ obs K g ω * cexp μ obs K g ω :=
    Finset.sum_congr rfl fun ω _ => by ring
  have e2 : ∑ ω,μ ω * (cexp μ obs K g ω ^ 2 / 2 + g ω ^ 2 / 2) =
      (∑ ω,μ ω * cexp μ obs K g ω ^ 2) / 2 + (∑ ω,μ ω * g ω ^ 2) / 2 := by
    rw [Finset.sum_div,Finset.sum_div,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ω _ => by ring
  linarith
def rmax {Ω :Type*} (M :ℕ → Ω → ℝ) :ℕ → Ω → ℝ
  | 0 => fun ω => |M 0 ω|
  | k + 1 => fun ω => max (rmax M k ω) |M (k + 1) ω|
def rinc {Ω :Type*} (M :ℕ → Ω → ℝ) :ℕ → Ω → ℝ
  | 0 => fun ω => rmax M 0 ω
  | k + 1 => fun ω => rmax M (k + 1) ω - rmax M k ω
theorem rmax_nonneg {Ω :Type*} (M :ℕ → Ω → ℝ) : ∀ k ω,0 ≤ rmax M k ω
  | 0,ω => abs_nonneg _
  | k + 1,ω => le_trans (rmax_nonneg M k ω) (le_max_left _ _)
theorem rmax_le_succ {Ω :Type*} (M :ℕ → Ω → ℝ) (k :ℕ) (ω :Ω) :
    rmax M k ω ≤ rmax M (k + 1) ω := le_max_left _ _
theorem abs_le_rmax {Ω :Type*} (M :ℕ → Ω → ℝ) : ∀ k ω,|M k ω| ≤ rmax M k ω
  | 0,_ => le_refl _
  | _ + 1,_ => le_max_right _ _
theorem rinc_nonneg {Ω :Type*} (M :ℕ → Ω → ℝ) : ∀ k ω,0 ≤ rinc M k ω
  | 0,ω => rmax_nonneg M 0 ω
  | k + 1,ω => sub_nonneg.2 (rmax_le_succ M k ω)
theorem sum_rinc {Ω :Type*} (M :ℕ → Ω → ℝ) (ω :Ω) :
    ∀ K,∑ j ∈ Finset.range (K + 1),rinc M j ω = rmax M K ω
  | 0 => by simp [rinc]
  | K + 1 => by
      rw [Finset.sum_range_succ,sum_rinc M ω K]
      simp [rinc]
theorem rmax_sq_le {Ω :Type*} (M :ℕ → Ω → ℝ) (ω :Ω) :
    ∀ K,rmax M K ω ^ 2 ≤ 2 * ∑ j ∈ Finset.range (K + 1),|M j ω| * rinc M j ω
  | 0 => by
      simp only [zero_add,Finset.sum_range_one]
      show |M 0 ω| ^ 2 ≤ 2 * (|M 0 ω| * |M 0 ω|)
      nlinarith [abs_nonneg (M 0 ω)]
  | K + 1 => by
      have ih := rmax_sq_le M ω K
      rw [Finset.sum_range_succ]
      have hB := rmax_nonneg M K ω
      have hmono := rmax_le_succ M K ω
      have key :rmax M (K + 1) ω ^ 2 - rmax M K ω ^ 2 ≤
          2 * (|M (K + 1) ω| * rinc M (K + 1) ω) := by
        simp only [rinc]
        rcases (hmono).lt_or_eq with hlt | heq
        · have hEq :rmax M (K + 1) ω = |M (K + 1) ω| := by
            simp only [rmax] at hlt ⊢
            rcases le_total (rmax M K ω) |M (K + 1) ω| with h | h
            · exact max_eq_right h
            · rw [max_eq_left h] at hlt; exact absurd hlt (lt_irrefl _)
          rw [← hEq]
          nlinarith
        · rw [← heq]; simp
      linarith
theorem rmax_meas {Ω :Type*} {β :ℕ → Type*} (obs :(k :ℕ) → Ω → β k)
    (hobs : ∀ j k,j ≤ k → ∀ ω ω',obs k ω = obs k ω' → obs j ω = obs j ω')
    (M :ℕ → Ω → ℝ) (hM : ∀ k ω ω',obs k ω = obs k ω' → M k ω = M k ω') :
    ∀ k ω ω',obs k ω = obs k ω' → rmax M k ω = rmax M k ω'
  | 0,ω,ω',h => by simp only [rmax,hM 0 ω ω' h]
  | k + 1,ω,ω',h => by
      simp only [rmax]
      rw [rmax_meas obs hobs M hM k ω ω' (hobs k (k + 1) (by omega) ω ω' h),
        hM (k + 1) ω ω' h]
theorem rinc_meas {Ω :Type*} {β :ℕ → Type*} (obs :(k :ℕ) → Ω → β k)
    (hobs : ∀ j k,j ≤ k → ∀ ω ω',obs k ω = obs k ω' → obs j ω = obs j ω')
    (M :ℕ → Ω → ℝ) (hM : ∀ k ω ω',obs k ω = obs k ω' → M k ω = M k ω') :
    ∀ k ω ω',obs k ω = obs k ω' → rinc M k ω = rinc M k ω'
  | 0,ω,ω',h => by simp only [rinc]; exact rmax_meas obs hobs M hM 0 ω ω' h
  | k + 1,ω,ω',h => by
      simp only [rinc]
      rw [rmax_meas obs hobs M hM (k + 1) ω ω' h,
        rmax_meas obs hobs M hM k ω ω' (hobs k (k + 1) (by omega) ω ω' h)]
theorem doob_L2 {Ω :Type*} [Fintype Ω] {β :ℕ → Type*} [∀ k,DecidableEq (β k)]
    (μ :Ω → ℝ) (hμ : ∀ ω,0 ≤ μ ω) (obs :(k :ℕ) → Ω → β k)
    (hobs : ∀ j k,j ≤ k → ∀ ω ω',obs k ω = obs k ω' → obs j ω = obs j ω')
    (g :Ω → ℝ) (K :ℕ) :
    ∑ ω,μ ω * rmax (fun k => cexp μ obs k g) K ω ^ 2 ≤
      4 * ∑ ω,μ ω * cexp μ obs K g ω ^ 2 := by
  set M :ℕ → Ω → ℝ := fun k => cexp μ obs k g with hMdef
  have hM : ∀ k ω ω',obs k ω = obs k ω' → M k ω = M k ω' :=
    fun k ω ω' h => cexp_congr μ obs k g h
  have h1 : ∑ ω,μ ω * rmax M K ω ^ 2 ≤
      2 * ∑ j ∈ Finset.range (K + 1),∑ ω,μ ω * rinc M j ω * |M j ω| := by
    rw [Finset.sum_comm,Finset.mul_sum]
    refine Finset.sum_le_sum fun ω _ => ?_
    have := rmax_sq_le M ω K
    have e : ∑ j ∈ Finset.range (K + 1),μ ω * rinc M j ω * |M j ω| =
        μ ω * ∑ j ∈ Finset.range (K + 1),|M j ω| * rinc M j ω := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [e]
    nlinarith [hμ ω]
  have h2 : ∀ j ∈ Finset.range (K + 1),∑ ω,μ ω * rinc M j ω * |M j ω| ≤
      ∑ ω,μ ω * rinc M j ω * |M K ω| := by
    intro j hj
    exact ce_abs_le μ hμ obs hobs j K (by simpa [Nat.lt_succ_iff] using hj) g (rinc M j)
      (rinc_nonneg M j) (rinc_meas obs hobs M hM j)
  have h3 : ∑ j ∈ Finset.range (K + 1),∑ ω,μ ω * rinc M j ω * |M K ω| =
      ∑ ω,μ ω * rmax M K ω * |M K ω| := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [← sum_rinc M ω K,Finset.mul_sum,Finset.sum_mul]
  have h4 :2 * ∑ ω,μ ω * rmax M K ω * |M K ω| ≤
      2 * ∑ ω,μ ω * M K ω ^ 2 + (∑ ω,μ ω * rmax M K ω ^ 2) / 2 := by
    rw [Finset.mul_sum,Finset.mul_sum,Finset.sum_div,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ω _ => ?_
    have hsq : |M K ω| ^ 2 = M K ω ^ 2 := sq_abs _
    have h0 := mul_nonneg (hμ ω) (sq_nonneg (2 * |M K ω| - rmax M K ω))
    have e :μ ω * (2 * |M K ω| - rmax M K ω) ^ 2 = 4 * (μ ω * M K ω ^ 2) -
        4 * (μ ω * rmax M K ω * |M K ω|) + μ ω * rmax M K ω ^ 2 := by
      rw [show (2 * |M K ω| - rmax M K ω) ^ 2 =
        4 * |M K ω| ^ 2 - 4 * |M K ω| * rmax M K ω + rmax M K ω ^ 2 by ring,hsq]
      ring
    linarith
  have hsum := Finset.sum_le_sum h2
  linarith
end HardyA
end OMA.S_arxiv_2609_27836.TB
namespace OMA.S_arxiv_2609_27836.TB
section HardyB
theorem qZ152 (f :ℕ → ℝ) {n K :ℕ} (h :n ≤ K) :
    ∑ k ∈ Finset.range K,(if k < n then f k else 0) = ∑ k ∈ Finset.range n,f k := by
  rw [← Finset.sum_filter]
  congr 1
  ext k
  simp only [Finset.mem_filter,Finset.mem_range]
  omega
theorem stop_atom {Ω :Type*} {β :ℕ → Type*} (obs :(k :ℕ) → Ω → β k)
    (hobs : ∀ j k,j ≤ k → ∀ ω ω',obs k ω = obs k ω' → obs j ω = obs j ω')
    (T :Ω → ℕ) (hTstop : ∀ k ω ω',obs k ω = obs k ω' → (T ω ≤ k ↔ T ω' ≤ k))
    {j k :ℕ} (hjk :j ≤ k) {ω ω' :Ω} (h :obs k ω = obs k ω') :(T ω ≤ j ↔ T ω' ≤ j) :=
  hTstop j ω ω' (hobs j k hjk ω ω' h)
theorem stop_atom_ge {Ω :Type*} {β :ℕ → Type*} (obs :(k :ℕ) → Ω → β k)
    (hobs : ∀ j k,j ≤ k → ∀ ω ω',obs k ω = obs k ω' → obs j ω = obs j ω')
    (T :Ω → ℕ) (hTstop : ∀ k ω ω',obs k ω = obs k ω' → (T ω ≤ k ↔ T ω' ≤ k))
    {k :ℕ} (hk :1 ≤ k) {ω ω' :Ω} (h :obs k ω = obs k ω') :(k ≤ T ω ↔ k ≤ T ω') := by
  have e := stop_atom obs hobs T hTstop (Nat.sub_le k 1) h
  constructor
  · intro h1; by_contra h2; have := e.2 (by omega); omega
  · intro h1; by_contra h2; have := e.1 (by omega); omega
theorem residual_int {Ω :Type*} [Fintype Ω] {β :ℕ → Type*} [∀ k,DecidableEq (β k)]
    (μ :Ω → ℝ) (hμ : ∀ ω,0 ≤ μ ω) (obs :(k :ℕ) → Ω → β k)
    (hobs : ∀ j k,j ≤ k → ∀ ω ω',obs k ω = obs k ω' → obs j ω = obs j ω')
    (T :Ω → ℕ) (hTstop : ∀ k ω ω',obs k ω = obs k ω' → (T ω ≤ k ↔ T ω' ≤ k))
    (H :ℝ) (hH :0 ≤ H)
    (hres : ∀ k,1 ≤ k → ∀ ω₀,k ≤ T ω₀ →
      ∑ ω,(if obs k ω = obs k ω₀ then μ ω * ((T ω :ℝ) - k) else 0) ≤
        H * ∑ ω,(if obs k ω = obs k ω₀ then μ ω else 0))
    (k :ℕ) (hk :1 ≤ k) (X :Ω → ℝ) (hX0 : ∀ ω,0 ≤ X ω)
    (hX : ∀ ω ω',obs k ω = obs k ω' → X ω = X ω') :
    ∑ ω,μ ω * X ω * (if k ≤ T ω then (T ω :ℝ) - k else 0) ≤
      H * ∑ ω,μ ω * X ω * (if k ≤ T ω then 1 else 0) := by
  set φ :Ω → ℝ := fun ω => if k ≤ T ω then (T ω :ℝ) - k else 0 with hφ
  have hce := ce_prop μ hμ obs k φ X hX
  rw [← hce,Finset.mul_sum]
  refine Finset.sum_le_sum fun ω _ => ?_
  have hμX :0 ≤ μ ω * X ω := mul_nonneg (hμ ω) (hX0 ω)
  have hc :cexp μ obs k φ ω ≤ H * (if k ≤ T ω then 1 else 0) := by
    have hatom : ∀ ω',obs k ω' = obs k ω → (k ≤ T ω' ↔ k ≤ T ω) :=
      fun ω' h => stop_atom_ge obs hobs T hTstop hk h
    have hmass :0 ≤ ∑ ω',(if obs k ω' = obs k ω then μ ω' else 0) :=
      Finset.sum_nonneg fun ω' _ => by split_ifs <;> simp [hμ ω']
    unfold cexp
    by_cases hkT :k ≤ T ω
    · rw [if_pos hkT,mul_one]
      have hnum :(∑ ω',if obs k ω' = obs k ω then μ ω' * φ ω' else 0) =
          ∑ ω',if obs k ω' = obs k ω then μ ω' * ((T ω' :ℝ) - k) else 0 := by
        refine Finset.sum_congr rfl fun ω' _ => ?_
        by_cases h :obs k ω' = obs k ω
        · rw [if_pos h,if_pos h]; simp only [hφ,if_pos ((hatom ω' h).2 hkT)]
        · rw [if_neg h,if_neg h]
      rw [hnum]
      have hr := hres k hk ω hkT
      rcases hmass.lt_or_eq with hpos | hzero
      · rw [div_le_iff₀ hpos]; linarith
      · rw [← hzero,div_zero]; exact hH
    · rw [if_neg hkT,mul_zero]
      have hnum :(∑ ω',if obs k ω' = obs k ω then μ ω' * φ ω' else 0) = 0 := by
        refine Finset.sum_eq_zero fun ω' _ => ?_
        by_cases h :obs k ω' = obs k ω
        · rw [if_pos h]
          simp only [hφ,if_neg (fun h' => hkT ((hatom ω' h).1 h')),mul_zero]
        · rw [if_neg h]
      rw [hnum,zero_div]
  calc μ ω * X ω * cexp μ obs k φ ω ≤ μ ω * X ω * (H * (if k ≤ T ω then 1 else 0)) :=
        mul_le_mul_of_nonneg_left hc hμX
    _ = H * (μ ω * X ω * (if k ≤ T ω then 1 else 0)) := by ring
theorem sbp_bound {Ω :Type*} [Fintype Ω] {β :ℕ → Type*} [∀ k,DecidableEq (β k)]
    (μ :Ω → ℝ) (hμ : ∀ ω,0 ≤ μ ω) (obs :(k :ℕ) → Ω → β k)
    (hobs : ∀ j k,j ≤ k → ∀ ω ω',obs k ω = obs k ω' → obs j ω = obs j ω')
    (T :Ω → ℕ) (hT1 : ∀ ω,1 ≤ T ω)
    (hTstop : ∀ k ω ω',obs k ω = obs k ω' → (T ω ≤ k ↔ T ω' ≤ k))
    (H :ℝ) (hH :0 ≤ H)
    (hres : ∀ k,1 ≤ k → ∀ ω₀,k ≤ T ω₀ →
      ∑ ω,(if obs k ω = obs k ω₀ then μ ω * ((T ω :ℝ) - k) else 0) ≤
        H * ∑ ω,(if obs k ω = obs k ω₀ then μ ω else 0))
    (M :ℕ → Ω → ℝ) (hM : ∀ k ω ω',obs k ω = obs k ω' → M k ω = M k ω')
    (K :ℕ) (hTK : ∀ ω,T ω ≤ K) :
    ∑ ω,μ ω * ∑ k ∈ Finset.range K,(if k < T ω then rmax M (k + 1) ω ^ 2 else 0) ≤
      (H + 1) * ∑ ω,μ ω * rmax M K ω ^ 2 := by
  set δ :ℕ → Ω → ℝ := fun j ω =>
    rmax M j ω ^ 2 - (if j = 0 then 0 else rmax M (j - 1) ω ^ 2) with hδ
  have hδ0 : ∀ j ω,0 ≤ δ j ω := by
    intro j ω
    simp only [hδ]
    split_ifs with hj
    · simp only [sub_zero]; positivity
    · obtain ⟨i,rfl⟩ : ∃ i,j = i + 1 := ⟨j - 1,by omega⟩
      simp only [Nat.add_sub_cancel]
      have h1 := rmax_le_succ M i ω
      have h2 := rmax_nonneg M i ω
      nlinarith
  have hδmeas : ∀ j ω ω',obs j ω = obs j ω' → δ j ω = δ j ω' := by
    intro j ω ω' h
    simp only [hδ]
    rw [rmax_meas obs hobs M hM j ω ω' h]
    split_ifs with hj
    · rfl
    · rw [rmax_meas obs hobs M hM (j - 1) ω ω' (hobs (j - 1) j (by omega) ω ω' h)]
  have htel : ∀ n ω,rmax M n ω ^ 2 = ∑ j ∈ Finset.range (n + 1),δ j ω := by
    intro n ω
    induction n with
    | zero => simp [hδ]
    | succ n ih => rw [Finset.sum_range_succ,← ih]; simp [hδ]
  have hid : ∀ ω,∑ k ∈ Finset.range K,(if k < T ω then rmax M (k + 1) ω ^ 2 else 0) =
      ∑ j ∈ Finset.range (K + 1),δ j ω *
        ∑ k ∈ Finset.range K,(if k < T ω ∧ j < k + 1 + 1 then (1 :ℝ) else 0) := by
    intro ω
    calc ∑ k ∈ Finset.range K,(if k < T ω then rmax M (k + 1) ω ^ 2 else 0)
        = ∑ k ∈ Finset.range K,∑ j ∈ Finset.range (K + 1),
            (if k < T ω ∧ j < k + 1 + 1 then δ j ω else 0) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hkK :k < K := Finset.mem_range.1 hk
          by_cases hkT :k < T ω
          · rw [if_pos hkT,htel (k + 1) ω,
              ← qZ152 (fun j => δ j ω) (show k + 1 + 1 ≤ K + 1 by omega)]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [hkT,true_and]
          · rw [if_neg hkT]
            symm
            exact Finset.sum_eq_zero fun j _ => by simp [hkT]
      _ = ∑ j ∈ Finset.range (K + 1),∑ k ∈ Finset.range K,
            (if k < T ω ∧ j < k + 1 + 1 then δ j ω else 0) := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          split_ifs <;> simp
  have hcnt : ∀ j ω,∑ k ∈ Finset.range K,(if k < T ω ∧ j < k + 1 + 1 then (1 :ℝ) else 0) ≤
      (if max j 1 ≤ T ω then (T ω :ℝ) - ((max j 1 :ℕ) :ℝ) else 0) +
        (if max j 1 ≤ T ω then 1 else 0) := by
    intro j ω
    rw [Finset.sum_boole]
    have hsub :(Finset.range K).filter (fun k => k < T ω ∧ j < k + 1 + 1) ⊆
        Finset.Ico (max j 1 - 1) (T ω) := by
      intro k hk
      simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_Ico] at hk ⊢
      omega
    have hcard := Finset.card_le_card hsub
    rw [Nat.card_Ico] at hcard
    by_cases hℓ :max j 1 ≤ T ω
    · rw [if_pos hℓ,if_pos hℓ]
      have e :T ω - (max j 1 - 1) = T ω - max j 1 + 1 := by omega
      rw [e] at hcard
      have hc' :(((Finset.range K).filter (fun k => k < T ω ∧ j < k + 1 + 1)).card :ℝ) ≤
          ((T ω - max j 1 + 1 :ℕ) :ℝ) := by exact_mod_cast hcard
      rw [Nat.cast_add,Nat.cast_sub hℓ,Nat.cast_one] at hc'
      linarith
    · rw [if_neg hℓ,if_neg hℓ]
      have e :T ω - (max j 1 - 1) = 0 := by omega
      rw [e] at hcard
      have :((Finset.range K).filter (fun k => k < T ω ∧ j < k + 1 + 1)).card = 0 := by omega
      rw [this]; simp
  have hj : ∀ j,∑ ω,μ ω * (δ j ω *
      ∑ k ∈ Finset.range K,(if k < T ω ∧ j < k + 1 + 1 then (1 :ℝ) else 0)) ≤
      (H + 1) * ∑ ω,μ ω * δ j ω := by
    intro j
    set ℓ := max j 1 with hℓdef
    have hℓ1 :1 ≤ ℓ := le_max_right _ _
    have hjℓ :j ≤ ℓ := le_max_left _ _
    have hres' := residual_int μ hμ obs hobs T hTstop H hH hres ℓ hℓ1 (δ j) (hδ0 j)
      (fun ω ω' h => hδmeas j ω ω' (hobs j ℓ hjℓ ω ω' h))
    have h1 : ∑ ω,μ ω * (δ j ω *
        ∑ k ∈ Finset.range K,(if k < T ω ∧ j < k + 1 + 1 then (1 :ℝ) else 0)) ≤
        ∑ ω,μ ω * δ j ω * (if ℓ ≤ T ω then (T ω :ℝ) - ℓ else 0) +
          ∑ ω,μ ω * δ j ω * (if ℓ ≤ T ω then 1 else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun ω _ => ?_
      have := mul_le_mul_of_nonneg_left (hcnt j ω) (mul_nonneg (hμ ω) (hδ0 j ω))
      nlinarith
    have h2 : ∑ ω,μ ω * δ j ω * (if ℓ ≤ T ω then (1 :ℝ) else 0) ≤ ∑ ω,μ ω * δ j ω := by
      refine Finset.sum_le_sum fun ω _ => ?_
      have := mul_nonneg (hμ ω) (hδ0 j ω)
      split_ifs <;> nlinarith
    have h3 :0 ≤ ∑ ω,μ ω * δ j ω * (if ℓ ≤ T ω then (1 :ℝ) else 0) :=
      Finset.sum_nonneg fun ω _ => by
        have := mul_nonneg (hμ ω) (hδ0 j ω); split_ifs <;> nlinarith
    nlinarith
  calc ∑ ω,μ ω * ∑ k ∈ Finset.range K,(if k < T ω then rmax M (k + 1) ω ^ 2 else 0)
      = ∑ j ∈ Finset.range (K + 1),∑ ω,μ ω * (δ j ω *
          ∑ k ∈ Finset.range K,(if k < T ω ∧ j < k + 1 + 1 then (1 :ℝ) else 0)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [hid ω,Finset.mul_sum]
    _ ≤ ∑ j ∈ Finset.range (K + 1),(H + 1) * ∑ ω,μ ω * δ j ω :=
        Finset.sum_le_sum fun j _ => hj j
    _ = (H + 1) * ∑ ω,μ ω * rmax M K ω ^ 2 := by
        rw [← Finset.mul_sum,Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [htel K ω,Finset.mul_sum]
theorem hardy_cutoff {Ω :Type*} [Fintype Ω] {β :ℕ → Type*} [∀ k,DecidableEq (β k)]
    (μ :Ω → ℝ) (hμ : ∀ ω,0 ≤ μ ω) (obs :(k :ℕ) → Ω → β k)
    (hobs : ∀ j k,j ≤ k → ∀ ω ω',obs k ω = obs k ω' → obs j ω = obs j ω')
    (T :Ω → ℕ) (hT1 : ∀ ω,1 ≤ T ω)
    (hTstop : ∀ k ω ω',obs k ω = obs k ω' → (T ω ≤ k ↔ T ω' ≤ k))
    (V :ℕ → Ω → ℝ) (hV : ∀ k ω ω',obs k ω = obs k ω' → k ≤ T ω → V k ω = V k ω')
    (N :Ω → ℕ) (hN : ∀ ω ω',obs 0 ω = obs 0 ω' → N ω = N ω')
    (H :ℝ) (hH :0 ≤ H)
    (hres : ∀ k,1 ≤ k → ∀ ω₀,k ≤ T ω₀ →
      ∑ ω,(if obs k ω = obs k ω₀ then μ ω * ((T ω :ℝ) - k) else 0) ≤
        H * ∑ ω,(if obs k ω = obs k ω₀ then μ ω else 0)) :
    ∑ ω,μ ω * (if T ω ≤ N ω then (V (T ω) ω - V 0 ω) ^ 2 else 0) ≤
      4 * (H + 1) * ∑ ω,μ ω *
        ∑ k ∈ Finset.range (min (T ω) (N ω)),(V (k + 1) ω - V k ω) ^ 2 := by
  set K := Finset.univ.sup T with hK
  have hTK : ∀ ω,T ω ≤ K := fun ω => Finset.le_sup (Finset.mem_univ ω)
  set g :Ω → ℝ := fun ω => if T ω ≤ N ω then V (T ω) ω - V 0 ω else 0 with hg
  set M :ℕ → Ω → ℝ := fun k => cexp μ obs k g with hMdef
  set X :ℕ → Ω → ℝ := fun k ω => if k < T ω then V (k + 1) ω - V k ω else 0 with hXdef
  set c :ℝ := 4 * (H + 1) with hc
  have hc0 :0 < c := by positivity
  have hcne :c ≠ 0 := hc0.ne'
  have hM : ∀ k ω ω',obs k ω = obs k ω' → M k ω = M k ω' :=
    fun k ω ω' h => cexp_congr μ obs k g h
  have hLHS : ∑ ω,μ ω * (if T ω ≤ N ω then (V (T ω) ω - V 0 ω) ^ 2 else 0) =
      ∑ ω,μ ω * g ω ^ 2 := by
    refine Finset.sum_congr rfl fun ω _ => ?_
    simp only [hg]; split_ifs <;> ring
  rw [hLHS]
  have hXmeas : ∀ k ω ω',obs (k + 1) ω = obs (k + 1) ω' → X k ω = X k ω' := by
    intro k ω ω' h
    have hiff := stop_atom obs hobs T hTstop (Nat.le_succ k) h
    simp only [hXdef]
    by_cases hkT :k < T ω
    · have hkT' :k < T ω' := by by_contra h'; exact absurd (hiff.2 (by omega)) (by omega)
      rw [if_pos hkT,if_pos hkT',hV (k + 1) ω ω' h (by omega),
        hV k ω ω' (hobs k (k + 1) (Nat.le_succ k) ω ω' h) (by omega)]
    · have hkT' : ¬ k < T ω' := by intro h'; exact absurd (hiff.1 (by omega)) (by omega)
      rw [if_neg hkT,if_neg hkT']
  have hcut : ∀ k ω,k < T ω → N ω ≤ k → M (k + 1) ω = 0 := by
    intro k ω hkT hNk
    simp only [hMdef,cexp]
    have hnum :(∑ ω',if obs (k + 1) ω' = obs (k + 1) ω then μ ω' * g ω' else 0) = 0 := by
      refine Finset.sum_eq_zero fun ω' _ => ?_
      by_cases h :obs (k + 1) ω' = obs (k + 1) ω
      · rw [if_pos h]
        have hiff := stop_atom obs hobs T hTstop (Nat.le_succ k) h
        have hT' :k < T ω' := by by_contra h'; exact absurd (hiff.1 (by omega)) (by omega)
        have hN' :N ω' = N ω := hN ω' ω (hobs 0 (k + 1) (Nat.zero_le _) ω' ω h)
        have : ¬ T ω' ≤ N ω' := by omega
        simp only [hg,if_neg this,mul_zero]
      · rw [if_neg h]
    rw [hnum,zero_div]
  have hpath : ∀ ω,g ω ^ 2 = ∑ k ∈ Finset.range K,X k ω * g ω := by
    intro ω
    by_cases hTN :T ω ≤ N ω
    · have hgω :g ω = ∑ k ∈ Finset.range (T ω),(V (k + 1) ω - V k ω) := by
        simp only [hg,if_pos hTN]
        exact (Finset.sum_range_sub (fun k => V k ω) (T ω)).symm
      have e : ∑ k ∈ Finset.range K,X k ω * g ω =
          (∑ k ∈ Finset.range (T ω),(V (k + 1) ω - V k ω)) * g ω := by
        rw [Finset.sum_mul,← qZ152 _ (hTK ω)]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [hXdef]; split_ifs <;> simp
      rw [e,← hgω]; ring
    · have h0 :g ω = 0 := by simp only [hg,if_neg hTN]
      simp [h0]
  have hS : ∑ ω,μ ω * g ω ^ 2 = ∑ k ∈ Finset.range K,∑ ω,μ ω * X k ω * M (k + 1) ω := by
    calc ∑ ω,μ ω * g ω ^ 2 = ∑ ω,∑ k ∈ Finset.range K,μ ω * X k ω * g ω := by
          refine Finset.sum_congr rfl fun ω _ => ?_
          rw [hpath ω,Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ k ∈ Finset.range K,∑ ω,μ ω * X k ω * g ω := Finset.sum_comm
      _ = ∑ k ∈ Finset.range K,∑ ω,μ ω * X k ω * M (k + 1) ω :=
          Finset.sum_congr rfl fun k _ => (ce_prop μ hμ obs (k + 1) g (X k) (hXmeas k)).symm
  have hpt : ∀ k ω,μ ω * X k ω * M (k + 1) ω ≤
      μ ω * ((c / 2) * (if k < min (T ω) (N ω) then (V (k + 1) ω - V k ω) ^ 2 else 0) +
        (1 / (2 * c)) * (if k < T ω then M (k + 1) ω ^ 2 else 0)) := by
    intro k ω
    have hR0 :0 ≤ (c / 2) * (if k < min (T ω) (N ω) then (V (k + 1) ω - V k ω) ^ 2 else 0) +
        (1 / (2 * c)) * (if k < T ω then M (k + 1) ω ^ 2 else 0) := by
      have h1 :0 ≤ (if k < min (T ω) (N ω) then (V (k + 1) ω - V k ω) ^ 2 else 0) := by
        split_ifs <;> positivity
      have h2 :0 ≤ (if k < T ω then M (k + 1) ω ^ 2 else 0) := by split_ifs <;> positivity
      positivity
    by_cases hkT :k < T ω
    · by_cases hkN :k < N ω
      · have hmin :k < min (T ω) (N ω) := lt_min hkT hkN
        simp only [hXdef,if_pos hkT,if_pos hmin]
        have key :(V (k + 1) ω - V k ω) * M (k + 1) ω ≤
            (c / 2) * (V (k + 1) ω - V k ω) ^ 2 + (1 / (2 * c)) * M (k + 1) ω ^ 2 := by
          have h := div_nonneg (sq_nonneg (c * (V (k + 1) ω - V k ω) - M (k + 1) ω))
            (le_of_lt (by positivity :(0 :ℝ) < 2 * c))
          have e :(c * (V (k + 1) ω - V k ω) - M (k + 1) ω) ^ 2 / (2 * c) =
              (c / 2) * (V (k + 1) ω - V k ω) ^ 2 - (V (k + 1) ω - V k ω) * M (k + 1) ω +
                (1 / (2 * c)) * M (k + 1) ω ^ 2 := by
            field_simp; ring
          linarith
        calc μ ω * (V (k + 1) ω - V k ω) * M (k + 1) ω =
              μ ω * ((V (k + 1) ω - V k ω) * M (k + 1) ω) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left key (hμ ω)
      · have h0 := hcut k ω hkT (by omega)
        calc μ ω * X k ω * M (k + 1) ω = 0 := by rw [h0,mul_zero]
          _ ≤ _ := mul_nonneg (hμ ω) hR0
    · have hX0 :X k ω = 0 := by simp only [hXdef,if_neg hkT]
      calc μ ω * X k ω * M (k + 1) ω = 0 := by rw [hX0,mul_zero,zero_mul]
        _ ≤ _ := mul_nonneg (hμ ω) hR0
  set A := ∑ ω,μ ω * ∑ k ∈ Finset.range (min (T ω) (N ω)),(V (k + 1) ω - V k ω) ^ 2 with hA
  set C := ∑ ω,μ ω * ∑ k ∈ Finset.range K,(if k < T ω then M (k + 1) ω ^ 2 else 0) with hC
  have hS2 : ∑ ω,μ ω * g ω ^ 2 ≤ (c / 2) * A + (1 / (2 * c)) * C := by
    rw [hS]
    calc ∑ k ∈ Finset.range K,∑ ω,μ ω * X k ω * M (k + 1) ω
        ≤ ∑ k ∈ Finset.range K,∑ ω,μ ω * ((c / 2) *
            (if k < min (T ω) (N ω) then (V (k + 1) ω - V k ω) ^ 2 else 0) +
            (1 / (2 * c)) * (if k < T ω then M (k + 1) ω ^ 2 else 0)) :=
          Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun ω _ => hpt k ω
      _ = ∑ ω,((c / 2) * (μ ω * ∑ k ∈ Finset.range K,
            (if k < min (T ω) (N ω) then (V (k + 1) ω - V k ω) ^ 2 else 0)) +
            (1 / (2 * c)) * (μ ω * ∑ k ∈ Finset.range K,
              (if k < T ω then M (k + 1) ω ^ 2 else 0))) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ω _ => ?_
          rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,
            ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun k _ => by ring
      _ = (c / 2) * A + (1 / (2 * c)) * C := by
          rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
          congr 2
          refine Finset.sum_congr rfl fun ω _ => ?_
          rw [qZ152 (fun k => (V (k + 1) ω - V k ω) ^ 2)
            (le_trans (min_le_left _ _) (hTK ω))]
  have hCb :C ≤ c * ∑ ω,μ ω * g ω ^ 2 := by
    have h1 :C ≤ ∑ ω,μ ω * ∑ k ∈ Finset.range K,
        (if k < T ω then rmax M (k + 1) ω ^ 2 else 0) := by
      refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun k _ => ?_) (hμ ω)
      split_ifs
      · have h := abs_le_rmax M (k + 1) ω
        have :M (k + 1) ω ^ 2 = |M (k + 1) ω| ^ 2 := (sq_abs _).symm
        rw [this]
        exact pow_le_pow_left₀ (abs_nonneg _) h 2
      · exact le_refl _
    have h2 := sbp_bound μ hμ obs hobs T hT1 hTstop H hH hres M hM K hTK
    have h3 : ∑ ω,μ ω * rmax M K ω ^ 2 ≤ 4 * ∑ ω,μ ω * M K ω ^ 2 :=
      doob_L2 μ hμ obs hobs g K
    have h4 : ∑ ω,μ ω * M K ω ^ 2 ≤ ∑ ω,μ ω * g ω ^ 2 := ce_sq_le μ hμ obs K g
    have hH1 :0 ≤ H + 1 := by linarith
    calc C ≤ (H + 1) * ∑ ω,μ ω * rmax M K ω ^ 2 := h1.trans h2
      _ ≤ (H + 1) * (4 * ∑ ω,μ ω * g ω ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ hH1; linarith
      _ = c * ∑ ω,μ ω * g ω ^ 2 := by rw [hc]; ring
  have hhalf :(1 / (2 * c)) * C ≤ (∑ ω,μ ω * g ω ^ 2) / 2 := by
    calc (1 / (2 * c)) * C ≤ (1 / (2 * c)) * (c * ∑ ω,μ ω * g ω ^ 2) :=
          mul_le_mul_of_nonneg_left hCb (by positivity)
      _ = (∑ ω,μ ω * g ω ^ 2) / 2 := by field_simp
  have : ∑ ω,μ ω * g ω ^ 2 ≤ c * A := by linarith
  rw [hc] at this
  exact this
end HardyB
end OMA.S_arxiv_2609_27836.TB
namespace OMA.S_arxiv_2609_27836.TB
section HardyC
theorem hardy_cutoff_weighted {Ω :Type*} [Fintype Ω] {β :ℕ → Type*} [∀ k,DecidableEq (β k)]
    (μ :Ω → ℝ) (hμ : ∀ ω,0 ≤ μ ω) (obs :(k :ℕ) → Ω → β k)
    (hobs : ∀ j k,j ≤ k → ∀ ω ω',obs k ω = obs k ω' → obs j ω = obs j ω')
    (T :Ω → ℕ) (hT1 : ∀ ω,1 ≤ T ω)
    (hTstop : ∀ k ω ω',obs k ω = obs k ω' → (T ω ≤ k ↔ T ω' ≤ k))
    (V :ℕ → Ω → ℝ) (hV : ∀ k ω ω',obs k ω = obs k ω' → k ≤ T ω → V k ω = V k ω')
    (N :Ω → ℕ) (hN : ∀ ω ω',obs 0 ω = obs 0 ω' → N ω = N ω')
    (H :ℝ) (hH :0 ≤ H)
    (hres : ∀ k,1 ≤ k → ∀ ω₀,k ≤ T ω₀ →
      ∑ ω,(if obs k ω = obs k ω₀ then μ ω * ((T ω :ℝ) - k) else 0) ≤
        H * ∑ ω,(if obs k ω = obs k ω₀ then μ ω else 0))
    (w :Ω → ℝ) (hw0 : ∀ ω,0 ≤ w ω) (hw : ∀ ω ω',obs 0 ω = obs 0 ω' → w ω = w ω') :
    ∑ ω,μ ω * w ω * (if T ω ≤ N ω then (V (T ω) ω - V 0 ω) ^ 2 else 0) ≤
      4 * (H + 1) * ∑ ω,μ ω * w ω *
        ∑ k ∈ Finset.range (min (T ω) (N ω)),(V (k + 1) ω - V k ω) ^ 2 := by
  have hres' : ∀ k,1 ≤ k → ∀ ω₀,k ≤ T ω₀ →
      ∑ ω,(if obs k ω = obs k ω₀ then (μ ω * w ω) * ((T ω :ℝ) - k) else 0) ≤
        H * ∑ ω,(if obs k ω = obs k ω₀ then μ ω * w ω else 0) := by
    intro k hk ω₀ hkT
    have e1 : ∑ ω,(if obs k ω = obs k ω₀ then (μ ω * w ω) * ((T ω :ℝ) - k) else 0) =
        w ω₀ * ∑ ω,(if obs k ω = obs k ω₀ then μ ω * ((T ω :ℝ) - k) else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω _ => ?_
      split_ifs with h
      · rw [hw ω ω₀ (hobs 0 k (Nat.zero_le k) ω ω₀ h)]; ring
      · ring
    have e2 : ∑ ω,(if obs k ω = obs k ω₀ then μ ω * w ω else 0) =
        w ω₀ * ∑ ω,(if obs k ω = obs k ω₀ then μ ω else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω _ => ?_
      split_ifs with h
      · rw [hw ω ω₀ (hobs 0 k (Nat.zero_le k) ω ω₀ h)]; ring
      · ring
    rw [e1,e2]
    have := mul_le_mul_of_nonneg_left (hres k hk ω₀ hkT) (hw0 ω₀)
    linarith
  have h := hardy_cutoff (fun ω => μ ω * w ω) (fun ω => mul_nonneg (hμ ω) (hw0 ω)) obs hobs T hT1
    hTstop V hV N hN H hH hres'
  exact h
theorem hardy_weights {Ω :Type*} [Fintype Ω] {β :ℕ → Type*} [∀ k,DecidableEq (β k)]
    (μ :Ω → ℝ) (hμ : ∀ ω,0 ≤ μ ω) (obs :(k :ℕ) → Ω → β k)
    (hobs : ∀ j k,j ≤ k → ∀ ω ω',obs k ω = obs k ω' → obs j ω = obs j ω')
    (T :Ω → ℕ) (hT1 : ∀ ω,1 ≤ T ω)
    (hTstop : ∀ k ω ω',obs k ω = obs k ω' → (T ω ≤ k ↔ T ω' ≤ k))
    (V :ℕ → Ω → ℝ) (hV : ∀ k ω ω',obs k ω = obs k ω' → k ≤ T ω → V k ω = V k ω')
    (H :ℝ) (hH :0 ≤ H)
    (hres : ∀ k,1 ≤ k → ∀ ω₀,k ≤ T ω₀ →
      ∑ ω,(if obs k ω = obs k ω₀ then μ ω * ((T ω :ℝ) - k) else 0) ≤
        H * ∑ ω,(if obs k ω = obs k ω₀ then μ ω else 0))
    (a :ℕ → Ω → ℝ) (ha0 : ∀ k ω,0 ≤ a k ω) (hmono : ∀ k ω,a (k + 1) ω ≤ a k ω)
    (K0 :ℕ) (haK : ∀ k ω,K0 ≤ k → a k ω = 0)
    (ha : ∀ k ω ω',obs 0 ω = obs 0 ω' → a k ω = a k ω') :
    ∑ ω,μ ω * (a (T ω) ω * (V (T ω) ω - V 0 ω) ^ 2) ≤
      4 * (H + 1) * ∑ ω,μ ω *
        ∑ k ∈ Finset.range (T ω),a (k + 1) ω * (V (k + 1) ω - V k ω) ^ 2 := by
  set R := max K0 (Finset.univ.sup T) with hR
  have hTR : ∀ ω,T ω ≤ R := fun ω =>
    le_trans (Finset.le_sup (f := T) (Finset.mem_univ ω)) (le_max_right _ _)
  have haR : ∀ ω,a R ω = 0 := fun ω => haK R ω (le_max_left _ _)
  set cr :ℕ → Ω → ℝ := fun r ω => a r ω - a (r + 1) ω with hcr
  have hcr0 : ∀ r ω,0 ≤ cr r ω := fun r ω => sub_nonneg.2 (hmono r ω)
  have htel : ∀ ω n,∑ r ∈ Finset.range n,cr r ω = a 0 ω - a n ω := by
    intro ω n
    exact Finset.sum_range_sub' (fun r => a r ω) n
  have hlayer : ∀ ω,a (T ω) ω = ∑ r ∈ Finset.range R,(if T ω ≤ r then cr r ω else 0) := by
    intro ω
    have e : ∑ r ∈ Finset.range R,(if T ω ≤ r then cr r ω else 0) =
        ∑ r ∈ Finset.range R,cr r ω - ∑ r ∈ Finset.range R,(if r < T ω then cr r ω else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases h :T ω ≤ r
      · rw [if_pos h,if_neg (by omega)]; ring
      · rw [if_neg h,if_pos (by omega)]; ring
    rw [e,qZ152 (fun r => cr r ω) (hTR ω),htel,htel,haR]
    ring
  have hinner : ∀ ω,∑ r ∈ Finset.range R,cr r ω *
      ∑ k ∈ Finset.range (min (T ω) r),(V (k + 1) ω - V k ω) ^ 2 =
      ∑ k ∈ Finset.range (T ω),a (k + 1) ω * (V (k + 1) ω - V k ω) ^ 2 := by
    intro ω
    have hmin : ∀ r,∑ k ∈ Finset.range (min (T ω) r),(V (k + 1) ω - V k ω) ^ 2 =
        ∑ k ∈ Finset.range (T ω),(if k < r then (V (k + 1) ω - V k ω) ^ 2 else 0) := by
      intro r
      rw [← Finset.sum_filter]
      congr 1
      ext k
      simp only [Finset.mem_filter,Finset.mem_range]
      omega
    have hcol : ∀ k,k < T ω → ∑ r ∈ Finset.range R,(if k < r then cr r ω else 0) =
        a (k + 1) ω := by
      intro k hk
      have e : ∑ r ∈ Finset.range R,(if k < r then cr r ω else 0) =
          ∑ r ∈ Finset.range R,cr r ω -
            ∑ r ∈ Finset.range R,(if r < k + 1 then cr r ω else 0) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        by_cases h :k < r
        · rw [if_pos h,if_neg (by omega)]; ring
        · rw [if_neg h,if_pos (by omega)]; ring
      rw [e,qZ152 (fun r => cr r ω) (show k + 1 ≤ R by have := hTR ω; omega),
        htel,htel,haR]
      ring
    calc ∑ r ∈ Finset.range R,cr r ω *
          ∑ k ∈ Finset.range (min (T ω) r),(V (k + 1) ω - V k ω) ^ 2
        = ∑ r ∈ Finset.range R,∑ k ∈ Finset.range (T ω),
            (if k < r then cr r ω else 0) * (V (k + 1) ω - V k ω) ^ 2 := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [hmin r,Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          split_ifs <;> ring
      _ = ∑ k ∈ Finset.range (T ω),∑ r ∈ Finset.range R,
            (if k < r then cr r ω else 0) * (V (k + 1) ω - V k ω) ^ 2 := Finset.sum_comm
      _ = ∑ k ∈ Finset.range (T ω),a (k + 1) ω * (V (k + 1) ω - V k ω) ^ 2 := by
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [← Finset.sum_mul,hcol k (Finset.mem_range.1 hk)]
  have hlay : ∀ r,∑ ω,μ ω * cr r ω * (if T ω ≤ r then (V (T ω) ω - V 0 ω) ^ 2 else 0) ≤
      4 * (H + 1) * ∑ ω,μ ω * cr r ω *
        ∑ k ∈ Finset.range (min (T ω) r),(V (k + 1) ω - V k ω) ^ 2 := by
    intro r
    exact hardy_cutoff_weighted μ hμ obs hobs T hT1 hTstop V hV (fun _ => r) (fun _ _ _ => rfl)
      H hH hres (cr r) (hcr0 r) (fun ω ω' h => by simp only [hcr,ha r ω ω' h,ha (r + 1) ω ω' h])
  calc ∑ ω,μ ω * (a (T ω) ω * (V (T ω) ω - V 0 ω) ^ 2)
      = ∑ r ∈ Finset.range R,∑ ω,μ ω * cr r ω *
          (if T ω ≤ r then (V (T ω) ω - V 0 ω) ^ 2 else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [hlayer ω,Finset.sum_mul,Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        split_ifs <;> ring
    _ ≤ ∑ r ∈ Finset.range R,4 * (H + 1) * ∑ ω,μ ω * cr r ω *
          ∑ k ∈ Finset.range (min (T ω) r),(V (k + 1) ω - V k ω) ^ 2 :=
        Finset.sum_le_sum fun r _ => hlay r
    _ = 4 * (H + 1) * ∑ ω,μ ω *
          ∑ k ∈ Finset.range (T ω),a (k + 1) ω * (V (k + 1) ω - V k ω) ^ 2 := by
        rw [← Finset.mul_sum,Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [← hinner ω,Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by ring
end HardyC
end OMA.S_arxiv_2609_27836.TB
namespace OMA.S_arxiv_2609_27836.UniformLower
def qZ19 {m n :ℕ} (P :StateKernel m) (w :Path m n) :ℝ :=
  ∏ i :Fin n,P (w i.castSucc) (w i.succ)
def qZ3 {m :ℕ} (x :Fin m) (i :Fin m) :ℝ :=
  if i = x then 1 else 0
def qZ0 {m n :ℕ} (P :StateKernel m) (ρ :Fin m → ℝ)
    (g :Path m n → ℝ) :ℝ :=
  ∑ w,pathWeight P ρ w * g w
def qZ10 {m N :ℕ} (w :Fin N → Fin m) (t k :ℕ) (h :t + k ≤ N) :
    Fin k → Fin m :=
  fun i => w ⟨t + i.val,by have := i.isLt; omega⟩
def qZ34 {m N :ℕ} (w :Fin N → Fin m) :Fin N → Fin m :=
  w ∘ Fin.rev
theorem transitionWeight_nonneg {m n :ℕ} {P :StateKernel m}
    (hP : ∀ x y,0 ≤ P x y) (w :Path m n) :0 ≤ qZ19 P w :=
  Finset.prod_nonneg fun _ _ => hP _ _
theorem qZ21 {m n :ℕ} {P :StateKernel m} {ρ :Fin m → ℝ}
    (hP : ∀ x y,0 ≤ P x y) (hρ : ∀ x,0 ≤ ρ x) (w :Path m n) :
    0 ≤ pathWeight P ρ w :=
  mul_nonneg (hρ _) (transitionWeight_nonneg hP w)
theorem transitionWeight_snoc {m n :ℕ} (P :StateKernel m) (w :Path m n) (y :Fin m) :
    qZ19 P (Fin.snoc w y) = qZ19 P w * P (w (Fin.last n)) y := by
  unfold qZ19
  rw [Fin.prod_univ_castSucc]
  congr 1
  · apply Finset.prod_congr rfl
    intro i hi
    rw [Fin.snoc_castSucc,show i.castSucc.succ = i.succ.castSucc by rfl,Fin.snoc_castSucc]
  · rw [Fin.snoc_castSucc,show (Fin.last n).succ = Fin.last (n + 1) by rfl,Fin.snoc_last]
theorem qZ267 {m n :ℕ} (P :StateKernel m) (w :Path m n) (x :Fin m) :
    qZ19 P (Fin.cons x w) = P x (w 0) * qZ19 P w := by
  unfold qZ19
  rw [Fin.prod_univ_succ]
  rfl
theorem pathWeight_snoc {m n :ℕ} (P :StateKernel m) (ρ :Fin m → ℝ)
    (w :Path m n) (y :Fin m) :
    pathWeight P ρ (Fin.snoc w y) = pathWeight P ρ w * P (w (Fin.last n)) y := by
  change ρ (Fin.snoc (α := fun _ => Fin m) w y 0) * qZ19 P (Fin.snoc w y) =
    ρ (w 0) * qZ19 P w * P (w (Fin.last n)) y
  rw [Fin.snoc_apply_zero,transitionWeight_snoc,mul_assoc]
theorem pathWeight_cons {m n :ℕ} (P :StateKernel m) (ρ :Fin m → ℝ)
    (w :Path m n) (x :Fin m) :
    pathWeight P ρ (Fin.cons x w) = ρ x * P x (w 0) * qZ19 P w := by
  change ρ (Fin.cons (α := fun _ => Fin m) x w 0) * qZ19 P (Fin.cons x w) = _
  rw [Fin.cons_zero,qZ267,mul_assoc]
theorem stationary_of_reversible {m :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (y :Fin m) : ∑ x,π x * P x y = π y := by
  calc
    (∑ x,π x * P x y) = ∑ x,π y * P y x := Finset.sum_congr rfl fun x _ => hP.2.2.2.2.1 x y
    _ = π y := by rw [← Finset.mul_sum,hP.2.2.2.1,mul_one]
theorem sum_cons_word {m N :ℕ} (f :(Fin (N + 1) → Fin m) → ℝ) :
    (∑ w,f w) = ∑ x :Fin m,∑ u :Fin N → Fin m,f (Fin.cons x u) := by
  let e := Fin.consEquiv (fun _ :Fin (N + 1) => Fin m)
  rw [← e.sum_comp f,Fintype.sum_prod_type]
  rfl
theorem sum_snoc_word {m N :ℕ} (f :(Fin (N + 1) → Fin m) → ℝ) :
    (∑ w,f w) = ∑ u :Fin N → Fin m,∑ y :Fin m,f (Fin.snoc u y) := by
  let e := Fin.snocEquiv (fun _ :Fin (N + 1) => Fin m)
  rw [← e.sum_comp f,Fintype.sum_prod_type,Finset.sum_comm]
  rfl
theorem qZ179 {m n :ℕ} {P :StateKernel m} (hP : ∀ x,∑ y,P x y = 1)
    (ρ :Fin m → ℝ) (g :Path m n → ℝ) :
    qZ0 P ρ (fun w :Path m (n + 1) => g (Fin.init w)) = qZ0 P ρ g := by
  unfold qZ0
  rw [sum_snoc_word]
  apply Finset.sum_congr rfl
  intro w _
  simp only [pathWeight_snoc,Fin.init_snoc,mul_right_comm (pathWeight P ρ w)]
  rw [← Finset.mul_sum,hP,mul_one]
theorem wordExpect_tail {m n :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hπ : ∀ y,∑ x,π x * P x y = π y) (g :Path m n → ℝ) :
    qZ0 P π (fun w :Path m (n + 1) => g (Fin.tail w)) = qZ0 P π g := by
  unfold qZ0
  rw [sum_cons_word,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  calc
    (∑ x,pathWeight P π (Fin.cons x w) * g (Fin.tail (α := fun _ => Fin m) (Fin.cons x w))) =
        (∑ x,π x * P x (w 0)) * (qZ19 P w * g w) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      rw [pathWeight_cons,Fin.tail_cons,mul_assoc]
    _ = pathWeight P π w * g w := by
      rw [hπ]
      exact (mul_assoc _ _ _).symm
theorem qZ149 {m :ℕ} (P :StateKernel m) (ρ :Fin m → ℝ)
    (g :Path m 0 → ℝ) :
    qZ0 P ρ g = ∑ x :Fin m,ρ x * g (fun _ => x) := by
  let e :Path m 0 ≃ Fin m := Equiv.funUnique (Fin 1) (Fin m)
  unfold qZ0
  rw [← e.symm.sum_comp]
  apply Finset.sum_congr rfl
  intro x _
  change pathWeight P ρ (fun _ => x) * g (fun _ => x) = _
  simp [pathWeight]
theorem wordExpect_one {m n :ℕ} {P :StateKernel m} (hP : ∀ x,∑ y,P x y = 1)
    (ρ :Fin m → ℝ) :
    qZ0 P ρ (fun _ :Path m n => 1) = ∑ x,ρ x := by
  induction n with
  | zero => simp [qZ149]
  | succ n ih =>
    exact (qZ179 hP ρ (fun _ :Path m n => 1)).trans ih
theorem qZ43 {m n :ℕ} (P :StateKernel m) (ρ :Fin m → ℝ)
    (g :Path m n → ℝ) :
    qZ0 P ρ g = ∑ x,ρ x * qZ0 P (qZ3 x) g := by
  unfold qZ0
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  simp only [pathWeight,qZ3,ite_mul,one_mul,zero_mul,mul_ite,mul_zero]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ,if_true]
  ring
theorem pathWeight_reverse {m n :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP : ∀ x y,π x * P x y = π y * P y x) (w :Path m n) :
    pathWeight P π (qZ34 w) = pathWeight P π w := by
  induction n with
  | zero =>
    have h :qZ34 w = w := by
      funext i
      apply congrArg w
      apply Fin.ext
      have hi := i.isLt
      simp only [Fin.val_rev]
      omega
    rw [h]
  | succ n ih =>
    induction w using Fin.consCases with
    | cons x w =>
      rw [qZ34,Fin.cons_comp_rev]
      change pathWeight P π (Fin.snoc (qZ34 w) x) = pathWeight P π (Fin.cons x w)
      rw [pathWeight_snoc,ih,pathWeight_cons]
      have hlast :qZ34 w (Fin.last n) = w 0 := by
        apply congrArg w
        apply Fin.ext
        simp
      rw [hlast]
      change (π (w 0) * qZ19 P w) * P (w 0) x = _
      rw [mul_right_comm,hP]
theorem qZ121 {m n :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP : ∀ x y,π x * P x y = π y * P y x) (g :Path m n → ℝ) :
    qZ0 P π (fun w => g (qZ34 w)) = qZ0 P π g := by
  let e :Path m n ≃ Path m n :=
    { toFun := qZ34
      invFun := qZ34
      left_inv := fun w => by funext i; simp [qZ34]
      right_inv := fun w => by funext i; simp [qZ34] }
  unfold qZ0
  calc
    (∑ w,pathWeight P π w * g (qZ34 w)) =
        ∑ w,pathWeight P π (qZ34 w) * g (qZ34 w) :=
      Finset.sum_congr rfl fun w _ => by rw [pathWeight_reverse hP]
    _ = ∑ w,pathWeight P π w * g w :=
      e.sum_comp (fun w => pathWeight P π w * g w)
theorem qZ227 {m n :ℕ} (w :Fin n → Fin m) :
    occupation (qZ34 w) = occupation w := by
  funext x
  unfold occupation
  simp only [Finset.card_filter]
  exact Equiv.sum_comp (Fin.revPerm (n := n)) (fun i => if w i = x then 1 else 0)
theorem qZ201 {m N :ℕ} (w :Fin N → Fin m) :
    qZ10 w 0 N (by omega) = w := by
  funext i
  exact congrArg w (Fin.ext (Nat.zero_add i.val))
theorem qZ52 {m r N :ℕ} {P :StateKernel m} (hP : ∀ x,∑ y,P x y = 1)
    (ρ :Fin m → ℝ) (g :Path m r → ℝ) (hr :r ≤ N) :
    qZ0 P ρ (fun w :Path m N => g (qZ10 w 0 (r + 1) (by omega))) =
      qZ0 P ρ g := by
  induction N with
  | zero =>
    have h :r = 0 := by omega
    subst r
    simp only [qZ201]
  | succ N ih =>
    by_cases h :r ≤ N
    · rw [← ih h]
      rw [← qZ179 hP ρ (fun w :Path m N => g (qZ10 w 0 (r + 1) (by omega)))]
      rfl
    · have hrn :r = N + 1 := by omega
      subst r
      simp only [qZ201]
theorem qZ92 {m t r N :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (g :Path m r → ℝ) (h :t + r ≤ N) :
    qZ0 P π (fun w :Path m N => g (qZ10 w t (r + 1) (by omega))) =
      qZ0 P π g := by
  induction t generalizing N with
  | zero => exact qZ52 hP.2.2.2.1 π g (by omega)
  | succ t ih =>
    cases N with
    | zero => omega
    | succ N =>
      rw [← ih (N := N) (by omega)]
      rw [← wordExpect_tail (stationary_of_reversible hP)
        (fun w :Path m N => g (qZ10 w t (r + 1) (by omega)))]
      congr 1
      funext w
      congr 1
      funext i
      apply congrArg w
      apply Fin.ext
      change (t + 1) + i.val = (t + i.val) + 1
      omega
theorem windowEnergy_nonneg {m n :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (f :Counts m → ℝ) :0 ≤ windowEnergy n P π f := by
  have hmass (w :Path m n) :0 ≤ pathWeight P π w :=
    mul_nonneg (hP.1 _).le (Finset.prod_nonneg fun i _ => hP.2.2.1 _ _)
  unfold windowEnergy
  exact div_nonneg (Finset.sum_nonneg fun w _ => mul_nonneg (hmass w) (sq_nonneg _))
    (by norm_num)
theorem long_comparison {m n :ℕ} {γ V D :ℝ}
    (hm :2 ≤ m) (hγ :0 < γ) (hγ₂ :γ ≤ 2)
    (hlong :(m :ℝ) ≤ (n :ℝ) * γ) (hD :0 ≤ D)
    (hwindow :V ≤
      (64 * (3 * (m :ℝ) / γ)^2 + 136 * (n :ℝ) * (3 * (m :ℝ) / γ) +
        96 * (n :ℝ)) * D) :
    γ * V ≤ 1080 * (m :ℝ) * (n :ℝ) * D := by
  have hm₂ :(2 :ℝ) ≤ m := by exact_mod_cast hm
  have hn₀ :(0 :ℝ) ≤ n := Nat.cast_nonneg n
  have hr₁ :1 ≤ (m :ℝ) / γ := (le_div_iff₀ hγ).2 (by simpa using hγ₂.trans hm₂)
  have hrₙ :(m :ℝ) / γ ≤ n := (div_le_iff₀ hγ).2 hlong
  let r := (m :ℝ) / γ
  have hr₀ :0 ≤ r := zero_le_one.trans hr₁
  have hsq :r^2 ≤ (n :ℝ) * r := by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right hrₙ hr₀
  have hnᵣ :(n :ℝ) ≤ (n :ℝ) * r := le_mul_of_one_le_right hn₀ hr₁
  have hcoeff :64 * (3 * r)^2 + 136 * (n :ℝ) * (3 * r) + 96 * (n :ℝ) ≤
      1080 * (n :ℝ) * r := by
    nlinarith only [hsq,hnᵣ]
  have hs :3 * (m :ℝ) / γ = 3 * r := by rw [mul_div_assoc]
  rw [hs] at hwindow
  have hrγ :γ * r = (m :ℝ) := by
    dsimp [r]
    exact mul_div_cancel₀ _ hγ.ne'
  calc
    γ * V ≤ γ * ((1080 * (n :ℝ) * r) * D) :=
      mul_le_mul_of_nonneg_left (hwindow.trans (mul_le_mul_of_nonneg_right hcoeff hD)) hγ.le
    _ = 1080 * (m :ℝ) * (n :ℝ) * D := by
      calc
        _ = 1080 * (γ * r) * (n :ℝ) * D := by ring
        _ = _ := by rw [hrγ]
theorem ratio_of_window_comparison {m n :ℕ} (hm :2 ≤ m) (hn :2 ≤ n)
    {P :StateKernel m} {π :Fin m → ℝ}
    (hγ :0 < baseGap P π) (hγ₂ :baseGap P π ≤ 2)
    (hwindow : ∀ f :Counts m → ℝ,
      baseGap P π * windowVariance n P π f ≤ 1080 * (m :ℝ) * (n :ℝ) * windowEnergy n P π f) :
    1 / (1080 * (m :ℝ)) ≤ (n :ℝ) * projectedGap n P π / baseGap P π := by
  classical
  have hm₂ :(2 :ℝ) ≤ m := by exact_mod_cast hm
  have hn₂ :(2 :ℝ) ≤ n := by exact_mod_cast hn
  have hm₀ :(0 :ℝ) < m := lt_of_lt_of_le (by norm_num) hm₂
  have hn₀ :(0 :ℝ) < n := lt_of_lt_of_le (by norm_num) hn₂
  have hc :0 < 1080 * (m :ℝ) := mul_pos (by norm_num) hm₀
  have hden :0 < 1080 * (m :ℝ) * (n :ℝ) := mul_pos hc hn₀
  have hgap :baseGap P π / (1080 * (m :ℝ) * (n :ℝ)) ≤ projectedGap n P π := by
    unfold projectedGap
    split
    · rename_i hvar
      obtain ⟨f,hf⟩ := hvar
      have hne :{a :ℝ | ∃ g :Counts m → ℝ,0 < windowVariance n P π g ∧
          a = windowEnergy n P π g / windowVariance n P π g}.Nonempty :=
        ⟨windowEnergy n P π f / windowVariance n P π f,f,hf,rfl⟩
      refine le_csInf hne ?_
      rintro a ⟨g,hg,rfl⟩
      apply (le_div_iff₀ hg).2
      rw [div_mul_eq_mul_div,div_le_iff₀ hden,mul_comm (windowEnergy n P π g)]
      exact hwindow g
    · apply (div_le_iff₀ hden).2
      rw [one_mul]
      calc
        baseGap P π ≤ 2 := hγ₂
        _ ≤ (n :ℝ) := hn₂
        _ ≤ 1080 * (m :ℝ) * (n :ℝ) := le_mul_of_one_le_left hn₀.le (by nlinarith only [hm₂])
  apply (le_div_iff₀ hγ).2
  calc
    (1 / (1080 * (m :ℝ))) * baseGap P π =
        (n :ℝ) * (baseGap P π / (1080 * (m :ℝ) * (n :ℝ))) := by
      field_simp
    _ ≤ (n :ℝ) * projectedGap n P π := mul_le_mul_of_nonneg_left hgap hn₀.le
theorem qZ140
    (hγ : ∀ {m :ℕ},2 ≤ m → ∀ {P :StateKernel m} {π :Fin m → ℝ},
      ReversibleKernel P π → 0 < baseGap P π ∧ baseGap P π ≤ 2)
    (hwindow : ∀ {m n :ℕ},2 ≤ m → 2 ≤ n → ∀ {P :StateKernel m} {π :Fin m → ℝ},
      ReversibleKernel P π → ∀ f :Counts m → ℝ,
        baseGap P π * windowVariance n P π f ≤
          1080 * (m :ℝ) * (n :ℝ) * windowEnergy n P π f) :
    ∀ m :ℕ,2 ≤ m → ∀ a ∈ normalizedRatios m,1 / (1080 * (m :ℝ)) ≤ a := by
  intro m hm a ha
  obtain ⟨n,P,π,hn,hP,rfl⟩ := ha
  obtain ⟨hpos,htwo⟩ := hγ hm hP
  exact ratio_of_window_comparison hm hn hpos htwo (hwindow hm hn hP)
def qZ5 {m :ℕ} (a b :ℕ) (w :Path m (a + b)) :Path m a :=
  qZ10 w 0 (a + 1) (by omega)
def qZ6 {m :ℕ} (a b :ℕ) (w :Path m (a + b)) :Path m b :=
  qZ10 w a (b + 1) (by omega)
def qZ72 (m a b :ℕ) :(Path m a × (Fin b → Fin m)) ≃ Path m (a + b) :=
  (Fin.appendEquiv (α := Fin m) (a + 1) b).trans
    (Equiv.arrowCongr (finCongr (Nat.succ_add a b)) (Equiv.refl (Fin m)))
theorem pathPrefix_join {m a b :ℕ} (u :Path m a) (z :Fin b → Fin m) :
    qZ5 a b (qZ72 m a b (u,z)) = u := by
  funext i
  change Fin.append u z ⟨0 + i.val,_⟩ = u i
  rw [show (⟨0 + i.val,_⟩ :Fin (a + 1 + b)) = Fin.castAdd b i from
    Fin.ext (Nat.zero_add i.val),Fin.append_left]
theorem pathSuffix_join {m a b :ℕ} (u :Path m a) (z :Fin b → Fin m) :
    qZ6 a b (qZ72 m a b (u,z)) = Fin.cons (u (Fin.last a)) z := by
  funext i
  cases i using Fin.cases with
  | zero =>
    change Fin.append u z ⟨a + 0,_⟩ = _
    rw [show (⟨a + 0,_⟩ :Fin (a + 1 + b)) = Fin.castAdd b (Fin.last a) from rfl,
      Fin.append_left,Fin.cons_zero]
  | succ i =>
    change Fin.append u z ⟨a + (i.val + 1),_⟩ = _
    rw [show (⟨a + (i.val + 1),_⟩ :Fin (a + 1 + b)) = Fin.natAdd (a + 1) i from
      Fin.ext (by change a + (i.val + 1) = a + 1 + i.val; omega),
      Fin.append_right,Fin.cons_succ]
theorem transitionWeight_split {m a b :ℕ} (P :StateKernel m) (w :Path m (a + b)) :
    qZ19 P w =
      qZ19 P (qZ5 a b w) * qZ19 P (qZ6 a b w) := by
  unfold qZ19
  rw [Fin.prod_univ_add]
  apply congrArg₂ (· * ·)
  · apply Finset.prod_congr rfl
    intro i _
    apply congrArg₂ (fun x y => P x y) <;> apply congrArg w <;> apply Fin.ext <;>
      exact (Nat.zero_add _).symm
  · rfl
theorem pathWeight_split {m a b :ℕ} (P :StateKernel m) (ρ :Fin m → ℝ)
    (w :Path m (a + b)) :
    pathWeight P ρ w = pathWeight P ρ (qZ5 a b w) *
      qZ19 P (qZ6 a b w) := by
  change ρ (w 0) * qZ19 P w =
    (ρ (w 0) * qZ19 P (qZ5 a b w)) * qZ19 P (qZ6 a b w)
  rw [transitionWeight_split P w,mul_assoc]
theorem qZ30 {m n :ℕ} (P :StateKernel m) (x :Fin m) (g :Path m n → ℝ) :
    qZ0 P (qZ3 x) g =
      ∑ z :Fin n → Fin m,qZ19 P (Fin.cons x z) * g (Fin.cons x z) := by
  unfold qZ0
  rw [sum_cons_word,Finset.sum_eq_single x]
  · apply Finset.sum_congr rfl
    intro z _
    change (qZ3 x (Fin.cons (α := fun _ => Fin m) x z 0) *
      qZ19 P (Fin.cons x z)) * g (Fin.cons x z) = _
    rw [Fin.cons_zero]
    simp [qZ3]
  · intro y _ hy
    apply Finset.sum_eq_zero
    intro z _
    change (qZ3 x (Fin.cons (α := fun _ => Fin m) y z 0) *
      qZ19 P (Fin.cons y z)) * g (Fin.cons y z) = 0
    rw [Fin.cons_zero]
    simp [qZ3,hy]
  · simp
theorem qZ133 {m n :ℕ} (P :StateKernel m) (x :Fin m)
    (g :Path m n → ℝ) (k :Fin m → ℝ) :
    qZ0 P (qZ3 x) (fun w => g w * k (w 0)) =
      qZ0 P (qZ3 x) g * k x := by
  rw [qZ30,qZ30,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro z _
  rw [Fin.cons_zero,mul_assoc]
theorem qZ82 {m a b :ℕ} (P :StateKernel m) (ρ :Fin m → ℝ)
    (g :Path m a → ℝ) (h :Path m b → ℝ) :
    qZ0 P ρ (fun w => g (qZ5 a b w) * h (qZ6 a b w)) =
      qZ0 P ρ (fun u => g u * qZ0 P (qZ3 (u (Fin.last a))) h) := by
  let e := qZ72 m a b
  calc
    _ = ∑ uz :Path m a × (Fin b → Fin m),
        pathWeight P ρ (e uz) * (g (qZ5 a b (e uz)) * h (qZ6 a b (e uz))) := by
      exact (Equiv.sum_comp e _).symm
    _ = ∑ u :Path m a,∑ z :Fin b → Fin m,
        (pathWeight P ρ u * g u) *
          (qZ19 P (Fin.cons (u (Fin.last a)) z) * h (Fin.cons (u (Fin.last a)) z)) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro z _
      change pathWeight P ρ (qZ72 m a b (u,z)) * _ = _
      rw [pathWeight_split P ρ (qZ72 m a b (u,z))]
      change (pathWeight P ρ (qZ5 a b (qZ72 m a b (u,z))) *
        qZ19 P (qZ6 a b (qZ72 m a b (u,z)))) *
        (g (qZ5 a b (qZ72 m a b (u,z))) *
          h (qZ6 a b (qZ72 m a b (u,z)))) = _
      rw [pathPrefix_join,pathSuffix_join]
      ring
    _ = _ := by
      change _ = ∑ u,pathWeight P ρ u * (g u * qZ0 P (qZ3 (u (Fin.last a))) h)
      apply Finset.sum_congr rfl
      intro u _
      rw [← Finset.mul_sum,← qZ30,mul_assoc]
theorem qZ203 {m a b :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (g :Path m a → ℝ) (h :Path m b → ℝ) :
    qZ0 P π (fun w => g (qZ34 (qZ5 a b w)) * h (qZ6 a b w)) =
      ∑ x,π x * (qZ0 P (qZ3 x) g * qZ0 P (qZ3 x) h) := by
  rw [qZ82 P π (fun u => g (qZ34 u)) h]
  have hr : ∀ w :Path m a,qZ34 w 0 = w (Fin.last a) := by
    intro w
    simp [qZ34]
  change qZ0 P π (fun w =>
      g (qZ34 w) * qZ0 P (qZ3 (w (Fin.last a))) h) = _
  have hrev := qZ121 hP.2.2.2.2.1
    (fun (w :Path m a) => g w * qZ0 P (qZ3 (w 0)) h)
  simp only [hr] at hrev
  rw [hrev,qZ43]
  apply Finset.sum_congr rfl
  intro x _
  rw [qZ133 P x g (fun y => qZ0 P (qZ3 y) h)]
theorem qZ48 {m N :ℕ} (w :Fin N → Fin m) {t k u l :ℕ}
    (ht :t + k ≤ N) (hu :u + l ≤ k) :
    qZ10 (qZ10 w t k ht) u l hu = qZ10 w (t + u) l (by omega) := by
  funext i
  apply congrArg w
  apply Fin.ext
  exact (Nat.add_assoc t u i.val).symm
theorem qZ26 {m n :ℕ} {P :StateKernel m} {ρ :Fin m → ℝ}
    (hP : ∀ x y,0 ≤ P x y) (hρ : ∀ x,0 ≤ ρ x) {g h :Path m n → ℝ}
    (hgh : ∀ w,g w ≤ h w) :qZ0 P ρ g ≤ qZ0 P ρ h :=
  Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hgh w) (qZ21 hP hρ w)
theorem qZ46 {ι :Type*} [Fintype ι] {m n :ℕ} (P :StateKernel m) (ρ :Fin m → ℝ)
    (g :ι → Path m n → ℝ) :
    qZ0 P ρ (fun w => ∑ i,g i w) = ∑ i,qZ0 P ρ (g i) := by
  unfold qZ0
  simp only [Finset.mul_sum]
  exact Finset.sum_comm
theorem qZ104 {m n :ℕ} (P :StateKernel m) (ρ :Fin m → ℝ)
    (v :Fin m) (g :Path m n → ℝ) :
    qZ0 P ρ (fun w => if w 0 = v then g w else 0) =
      ρ v * qZ0 P (qZ3 v) g := by
  rw [qZ43]
  rw [Finset.sum_eq_single v]
  · congr 1
    calc
      _ = qZ0 P (qZ3 v) (fun w => g w * qZ3 v (w 0)) := by
        apply congrArg (qZ0 P (qZ3 v))
        funext w
        simp only [qZ3,mul_ite,mul_one,mul_zero]
      _ = _ := by rw [qZ133,qZ3,if_pos rfl,mul_one]
  · intro x _ hx
    have hzero :qZ0 P (qZ3 x) (fun w :Path m n =>
        if w 0 = v then g w else 0) = 0 := by
      rw [qZ30]
      apply Finset.sum_eq_zero
      intro z _
      rw [Fin.cons_zero,if_neg hx,mul_zero]
    rw [hzero,mul_zero]
  · simp
theorem sum_last_event {ι :Type*} [Fintype ι] [LinearOrder ι]
    (p :ι → Prop) [DecidablePred p] (z :ℝ) :
    (∑ j,if p j ∧ (∀ i,j < i → ¬ p i) then z else 0) = if ∃ j,p j then z else 0 := by
  classical
  by_cases hp : ∃ j,p j
  · rw [if_pos hp]
    let s := Finset.univ.filter p
    have hs :s.Nonempty := by
      obtain ⟨i,hi⟩ := hp
      exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
    let j := s.max' hs
    have hj :p j := (Finset.mem_filter.mp (Finset.max'_mem s hs)).2
    have hmax : ∀ i,p i → i ≤ j := fun i hi =>
      Finset.le_max' s i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)
    rw [Finset.sum_eq_single j]
    · exact if_pos ⟨hj,fun i hji hpi => (not_lt_of_ge (hmax i hpi)) hji⟩
    · intro i _ hi
      apply if_neg
      exact fun h => h.2 j (lt_of_le_of_ne (hmax i h.1) hi) hj
    · simp
  · rw [if_neg hp]
    apply Finset.sum_eq_zero
    intro j _
    exact if_neg fun h => hp ⟨j,h.1⟩
noncomputable def qZ76 {m r :ℕ} (P :StateKernel m) (v :Fin m)
    (g :Path m r → ℝ) (t :ℕ) :ℝ := by
  classical
  exact qZ0 P (qZ3 v) (fun w :Path m (t + r) =>
    if ∀ i :Fin t,qZ10 w 1 t (by omega) i ≠ v
    then g (qZ6 t r w)
    else 0)
theorem last_event_in_slice {m K N :ℕ} (w :Fin N → Fin m) (v :Fin m) (hK :K + 1 ≤ N)
    (j :Fin (K + 1)) :
    (∀ i :Fin (K + 1),j < i → qZ10 w 0 (K + 1) (by omega) i ≠ v) ↔
      (∀ i :Fin (K - j.val),qZ10 w (j.val + 1) (K - j.val) (by omega) i ≠ v) := by
  have hj := j.isLt
  constructor
  · intro h i
    let k :Fin (K + 1) := ⟨j.val + 1 + i.val,by have := i.isLt; omega⟩
    have hi :j < k := by
      change j.val < j.val + 1 + i.val
      omega
    have he :qZ10 w 0 (K + 1) (by omega) k =
        qZ10 w (j.val + 1) (K - j.val) (by omega) i := by
      apply congrArg w
      apply Fin.ext
      exact Nat.zero_add _
    exact he ▸ h k hi
  · intro h k hkj
    have hk := k.isLt
    have hkj' :j.val < k.val := hkj
    let i :Fin (K - j.val) := ⟨k.val - (j.val + 1),by omega⟩
    have hi :qZ10 w (j.val + 1) (K - j.val) (by omega) i =
        qZ10 w 0 (K + 1) (by omega) k := by
      apply congrArg w
      apply Fin.ext
      change j.val + 1 + (k.val - (j.val + 1)) = 0 + k.val
      omega
    exact hi ▸ h i
theorem wordExpect_last_visit {m K r :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (v :Fin m) (g :Path m r → ℝ) (j :Fin (K + 1)) :
    qZ0 P π (fun w :Path m (K + r) =>
      if qZ10 w 0 (K + 1) (by omega) j = v ∧
        (∀ i :Fin (K + 1),j < i → qZ10 w 0 (K + 1) (by omega) i ≠ v)
      then g (qZ6 K r w)
      else 0) = π v * qZ76 P v g (K - j.val) := by
  classical
  let t := K - j.val
  have hj := j.isLt
  have hjt :j.val + t = K := by dsimp [t]; omega
  have htr :j.val + (t + r) ≤ K + r := by omega
  let localObservable :Path m (t + r) → ℝ := fun u =>
    if u 0 = v then
      if ∀ i :Fin t,qZ10 u 1 t (by omega) i ≠ v then g (qZ6 t r u) else 0
    else 0
  calc
    _ = qZ0 P π (fun w :Path m (K + r) =>
        localObservable (qZ10 w j.val (t + r + 1) (by omega))) := by
      apply congrArg (qZ0 P π)
      funext w
      have hhead :qZ10 w 0 (K + 1) (by omega) j =
          qZ10 w j.val (t + r + 1) (by omega) 0 := by
        apply congrArg w
        apply Fin.ext
        exact Nat.zero_add _
      have havoid :qZ10 (qZ10 w j.val (t + r + 1) (by omega)) 1 t (by omega) =
          qZ10 w (j.val + 1) t (by omega) :=
        qZ48 w (by omega) (by omega)
      have hsuffix :qZ6 t r (qZ10 w j.val (t + r + 1) (by omega)) =
          qZ6 K r w := by
        funext i
        apply congrArg w
        apply Fin.ext
        change j.val + (t + i.val) = K + i.val
        omega
      dsimp only [localObservable]
      have hcond :(∀ i :Fin (K + 1),j < i → qZ10 w 0 (K + 1) (by omega) i ≠ v) ↔
          (∀ i :Fin t,qZ10 (qZ10 w j.val (t + r + 1) (by omega))
            1 t (by omega) i ≠ v) := by
        simp only [havoid]
        exact last_event_in_slice w v (by omega) j
      by_cases hx :qZ10 w 0 (K + 1) (by omega) j = v
      · have hy :qZ10 w j.val (t + r + 1) (by omega) 0 = v := hhead ▸ hx
        by_cases ha : ∀ i :Fin (K + 1),j < i → qZ10 w 0 (K + 1) (by omega) i ≠ v
        · rw [if_pos (And.intro hx ha),if_pos hy,if_pos (hcond.mp ha),hsuffix]
        · simp [hx,hy,ha,mt hcond.mpr ha]
      · have hy :qZ10 w j.val (t + r + 1) (by omega) 0 ≠ v := hhead ▸ hx
        simp [hx,hy]
    _ = qZ0 P π localObservable := qZ92 hP localObservable htr
    _ = _ := qZ104 P π v _
theorem finitePalm {m r :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (v :Fin m) (g :Path m r → ℝ) (K :ℕ) :
    π v * (∑ t :Fin (K + 1),qZ76 P v g t.val) =
      qZ0 P π (fun w :Path m (K + r) =>
        if ∃ j :Fin (K + 1),qZ10 w 0 (K + 1) (by omega) j = v
        then g (qZ6 K r w)
        else 0) := by
  classical
  rw [Finset.mul_sum]
  calc
    _ = ∑ j :Fin (K + 1),π v * qZ76 P v g (K - j.val) := by
      have hrev (j :Fin (K + 1)) :j.rev.val = K - j.val := by
        rw [Fin.val_rev]
        omega
      simpa only [Fin.revPerm_apply,hrev] using
        (Equiv.sum_comp Fin.revPerm (fun j :Fin (K + 1) =>
          π v * qZ76 P v g j.val)).symm
    _ = _ := by
      simp_rw [← wordExpect_last_visit hP v g]
      rw [← qZ46]
      apply congrArg (qZ0 P π)
      funext w
      have hsum := sum_last_event
        (fun j :Fin (K + 1) => qZ10 w 0 (K + 1) (by omega) j = v)
        (g (qZ6 K r w))
      convert hsum using 1 <;> first
        | (apply Finset.sum_congr rfl; intro j _; split_ifs <;> simp_all)
        | (split_ifs <;> simp_all)
theorem finitePalm_le {m r :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (v :Fin m) {g :Path m r → ℝ} (hg : ∀ w,0 ≤ g w) (K :ℕ) :
    π v * (∑ t :Fin (K + 1),qZ76 P v g t.val) ≤ qZ0 P π g := by
  rw [finitePalm hP v g]
  calc
    _ ≤ qZ0 P π (fun w :Path m (K + r) => g (qZ6 K r w)) :=
      qZ26 hP.2.2.1 (fun x => (hP.1 x).le) (fun w => by split <;> first | rfl | exact hg _)
    _ = qZ0 P π g := qZ92 hP g le_rfl
theorem qZ81 {ι :Type*} {m N :ℕ} (P :StateKernel m) (ρ :Fin m → ℝ)
    (S :Finset ι) (g :ι → Path m N → ℝ) :
    qZ0 P ρ (fun w => ∑ j ∈ S,g j w) = ∑ j ∈ S,qZ0 P ρ (g j) := by
  unfold qZ0
  simp only [Finset.mul_sum]
  exact Finset.sum_comm
theorem qZ35 {m :ℕ} (x y :Fin m) :0 ≤ qZ3 x y := by
  unfold qZ3
  split <;> norm_num
theorem qZ91 {m n :ℕ} (P :StateKernel m) (ρ :Fin m → ℝ)
    (g h :Path m n → ℝ) :
    qZ0 P ρ (fun w => g w + h w) = qZ0 P ρ g + qZ0 P ρ h := by
  simp only [qZ0,mul_add,Finset.sum_add_distrib]
theorem qZ39 {m n :ℕ} (P :StateKernel m) (ρ :Fin m → ℝ)
    (g :Path m n → ℝ) (a :ℝ) :
    qZ0 P ρ (fun w => g w * a) = qZ0 P ρ g * a := by
  simp only [qZ0,Finset.sum_mul,mul_assoc]
theorem qZ54 {m n :ℕ} {P :StateKernel m} (hrow : ∀ x,∑ y,P x y = 1) (x :Fin m) :
    qZ0 P (qZ3 x) (fun _ :Path m n => 1) = 1 := by
  rw [wordExpect_one hrow]
  simp [qZ3]
theorem qZ177 {m n :ℕ} (P :StateKernel m) (x :Fin m) (g :Path m n → ℝ) :
    qZ0 P (qZ3 x) (fun w :Path m (n + 1) => g (Fin.tail w)) =
      ∑ y,P x y * qZ0 P (qZ3 y) g := by
  rw [qZ30,← qZ43]
  unfold qZ0
  apply Finset.sum_congr rfl
  intro z _
  rw [Fin.tail_cons,qZ267]
  rfl
theorem qZ196 {m :ℕ} (P :StateKernel m) (x y :Fin m) (n :ℕ) :
    qZ0 P (qZ3 x) (fun w :Path m n => if w (Fin.last n) = y then 1 else 0) =
      (P ^ n) x y := by
  induction n generalizing x with
  | zero =>
    rw [qZ149,pow_zero,Matrix.one_apply]
    simp [qZ3,mul_ite,eq_comm]
  | succ n ih =>
    let obs :Path m n → ℝ := fun w => if w (Fin.last n) = y then 1 else 0
    change qZ0 P (qZ3 x) (fun w :Path m (n + 1) => obs (Fin.tail w)) = _
    rw [qZ177,pow_succ',Matrix.mul_apply]
    exact Finset.sum_congr rfl fun z _ => congrArg (P x z * ·) (ih z)
noncomputable def qZ7 {m N :ℕ} (v :Fin m) (w :Fin N → Fin m) :ℝ := by
  classical
  exact if ∀ i,w i ≠ v then 1 else 0
noncomputable def qZ31 {m :ℕ} (P :StateKernel m) (v x :Fin m) (n :ℕ) :ℝ :=
  qZ0 P (qZ3 x) (fun w :Path m n => qZ7 v w)
theorem qZ67 {m N :ℕ} (v :Fin m) (w :Fin N → Fin m) :0 ≤ qZ7 v w := by
  unfold qZ7
  split <;> norm_num
theorem qZ266 {m N :ℕ} (v :Fin m) (w :Fin N → Fin m) :qZ7 v w ≤ 1 := by
  unfold qZ7
  split <;> norm_num
theorem qZ79 {m :ℕ} {P :StateKernel m} (hP : ∀ x y,0 ≤ P x y)
    (v x :Fin m) (n :ℕ) :0 ≤ qZ31 P v x n :=
  Finset.sum_nonneg fun w _ =>
    mul_nonneg (qZ21 hP (qZ35 x) w) (qZ67 v w)
theorem tailMass_le_one {m :ℕ} {P :StateKernel m} {π :Fin m → ℝ} (hP :ReversibleKernel P π)
    (v x :Fin m) (n :ℕ) :qZ31 P v x n ≤ 1 := by
  calc
    _ ≤ qZ0 P (qZ3 x) (fun _ :Path m n => 1) :=
      qZ26 hP.2.2.1 (qZ35 x) (qZ266 v)
    _ = 1 := qZ54 hP.2.2.2.1 x
theorem avoidScore_split {m a b :ℕ} (v :Fin m) (w :Path m (a + b)) :
    qZ7 v w = qZ7 v (qZ5 a b w) * qZ7 v (qZ6 a b w) := by
  classical
  have h :(∀ i,w i ≠ v) ↔ (∀ i,qZ5 a b w i ≠ v) ∧ (∀ i,qZ6 a b w i ≠ v) := by
    constructor
    · intro h
      exact ⟨fun i => h ⟨0 + i.val,by have := i.isLt; omega⟩,
        fun i => h ⟨a + i.val,by have := i.isLt; omega⟩⟩
    · rintro ⟨hp,hs⟩ i
      have hi := i.isLt
      by_cases hia :i.val ≤ a
      · let j :Fin (a + 1) := ⟨i.val,by omega⟩
        have he :qZ5 a b w j = w i := congrArg w (Fin.ext (Nat.zero_add _))
        exact he ▸ hp j
      · let j :Fin (b + 1) := ⟨i.val - a,by omega⟩
        have he :qZ6 a b w j = w i := congrArg w (Fin.ext (by dsimp [j]; omega))
        exact he ▸ hs j
  unfold qZ7
  simp only [h]
  split_ifs <;> simp_all
theorem tailMass_add {m :ℕ} (P :StateKernel m) (v x :Fin m) (a b :ℕ) :
    qZ31 P v x (a + b) = qZ0 P (qZ3 x)
      (fun w :Path m a => qZ7 v w * qZ31 P v (w (Fin.last a)) b) := by
  calc
    _ = qZ0 P (qZ3 x)
        (fun w => qZ7 v (qZ5 a b w) * qZ7 v (qZ6 a b w)) :=
      congrArg (qZ0 P (qZ3 x)) (funext (avoidScore_split v))
    _ = _ := qZ82 P (qZ3 x) (qZ7 v) (qZ7 v)
theorem tailMass_add_le {m :ℕ} {P :StateKernel m} (hP : ∀ x y,0 ≤ P x y)
    (v x :Fin m) (a b :ℕ) {c :ℝ} (hc : ∀ y,qZ31 P v y b ≤ c) :
    qZ31 P v x (a + b) ≤ qZ31 P v x a * c := by
  rw [tailMass_add]
  calc
    _ ≤ qZ0 P (qZ3 x) (fun w :Path m a => qZ7 v w * c) :=
      qZ26 hP (qZ35 x) fun w =>
        mul_le_mul_of_nonneg_left (hc (w (Fin.last a))) (qZ67 v w)
    _ = _ := qZ39 P (qZ3 x) (qZ7 v) c
theorem qZ188 {m :ℕ} {P :StateKernel m} {π :Fin m → ℝ} (hP :ReversibleKernel P π)
    (v x :Fin m) :Antitone (qZ31 P v x) := by
  intro a b hab
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hab
  simpa only [mul_one] using tailMass_add_le hP.2.2.1 v x a k (fun y => tailMass_le_one hP v y k)
theorem tailMass_add_endpoint_le_one {m :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (v x :Fin m) (n :ℕ) :
    qZ31 P v x n + (P ^ n) x v ≤ 1 := by
  rw [← qZ196,qZ31,← qZ91]
  calc
    _ ≤ qZ0 P (qZ3 x) (fun _ :Path m n => 1) := by
      apply qZ26 hP.2.2.1 (qZ35 x)
      intro w
      by_cases hv :w (Fin.last n) = v
      · have ha : ¬ ∀ i,w i ≠ v := fun h => h (Fin.last n) hv
        simp [qZ7,hv,ha]
      · simpa only [if_neg hv,add_zero] using qZ266 v w
    _ = 1 := qZ54 hP.2.2.2.1 x
theorem tailMass_mul_bound {m :ℕ} {P :StateKernel m} {π :Fin m → ℝ} (hP :ReversibleKernel P π)
    (v :Fin m) (B :ℕ) {c :ℝ} (hc₀ :0 ≤ c) (hc : ∀ x,qZ31 P v x B ≤ c)
    (x :Fin m) (k :ℕ) :qZ31 P v x (k * B) ≤ c^k := by
  induction k with
  | zero => simpa only [zero_mul,pow_zero] using tailMass_le_one hP v x 0
  | succ k ih =>
    rw [Nat.succ_mul,pow_succ]
    exact (tailMass_add_le hP.2.2.1 v x (k * B) B hc).trans (mul_le_mul_of_nonneg_right ih hc₀)
theorem tailMass_geometric {m :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (v :Fin m) :
    ∃ (B :ℕ) (c :ℝ),0 < B ∧ 0 ≤ c ∧ c < 1 ∧
      ∀ x k,qZ31 P v x (k * B) ≤ c^k := by
  classical
  choose k hk using fun x => hP.2.2.2.2.2 x v
  let B := Finset.univ.sup k + 1
  have hB x :k x ≤ B := by
    exact (Finset.le_sup (f := k) (Finset.mem_univ x)).trans (Nat.le_succ _)
  have hB₀ :0 < B := Nat.succ_pos _
  have ht x :qZ31 P v x B < 1 :=
    (qZ188 hP v x (hB x)).trans_lt
      (lt_of_lt_of_le (lt_add_of_pos_right _ (hk x)) (tailMass_add_endpoint_le_one hP v x (k x)))
  let c := Finset.univ.sup' ⟨v,Finset.mem_univ _⟩ (fun x => qZ31 P v x B)
  have hc x :qZ31 P v x B ≤ c := Finset.le_sup' (fun y => qZ31 P v y B) (Finset.mem_univ x)
  have hc₀ :0 ≤ c := (qZ79 hP.2.2.1 v v B).trans (hc v)
  have hc₁ :c < 1 := (Finset.sup'_lt_iff ⟨v,Finset.mem_univ _⟩).2 (fun x _ => ht x)
  exact ⟨B,c,hB₀,hc₀,hc₁,tailMass_mul_bound hP v B hc₀ hc⟩
theorem avoidScore_succ {m N :ℕ} (v :Fin m) (w :Fin (N + 1) → Fin m) :
    qZ7 v w = if w 0 = v then 0 else qZ7 v (Fin.tail w) := by
  classical
  unfold qZ7
  by_cases hx :w 0 = v
  · have ha : ¬ ∀ i,w i ≠ v := fun h => h 0 hx
    rw [if_neg ha,if_pos hx]
  · rw [if_neg hx]
    have hc :(∀ i,w i ≠ v) ↔ ∀ i :Fin N,Fin.tail w i ≠ v :=
      ⟨fun h i => h i.succ,fun h i => Fin.cases hx h i⟩
    by_cases ha : ∀ i :Fin N,Fin.tail w i ≠ v
    · rw [if_pos (hc.mpr ha),if_pos ha]
    · rw [if_neg (mt hc.mp ha),if_neg ha]
theorem qZ224 {m :ℕ} (P :StateKernel m) (v :Fin m) (n :ℕ) :
    qZ31 P v v n = 0 := by
  rw [qZ31,qZ30]
  apply Finset.sum_eq_zero
  intro z _
  simp [avoidScore_succ]
theorem qZ195 {m :ℕ} (P :StateKernel m) (v x :Fin m) :
    qZ31 P v x 0 = if x = v then 0 else 1 := by
  rw [qZ31,qZ149]
  rw [Finset.sum_eq_single x]
  · simp [qZ3,qZ7]
  · intro y _ hy
    simp [qZ3,hy]
  · simp
theorem tailMass_succ {m :ℕ} (P :StateKernel m) (v x :Fin m) (n :ℕ) (hx :x ≠ v) :
    qZ31 P v x (n + 1) = ∑ y,P x y * qZ31 P v y n := by
  unfold qZ31
  rw [← qZ177 P x (qZ7 v),qZ30,qZ30]
  apply Finset.sum_congr rfl
  intro z _
  rw [avoidScore_succ,Fin.cons_zero,if_neg hx]
theorem qZ123 {B :ℕ} (hB :0 < B) {c :ℝ} (hc₀ :0 ≤ c) (hc₁ :c < 1) :
    Summable fun n :ℕ => c ^ (n / B) := by
  let :NeZero B := ⟨hB.ne'⟩
  let g :ℕ × Fin B → ℝ := fun p => c ^ p.1
  have hg :Summable g := by
    apply (summable_prod_of_nonneg (fun p => pow_nonneg hc₀ p.1)).2
    constructor
    · intro i
      exact (hasSum_fintype _).summable
    · simp only [tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      exact (summable_geometric_of_lt_one hc₀ hc₁).mul_left (B :ℝ)
  exact (Nat.divModEquiv B).summable_iff.mpr hg
theorem qZ97 {m :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (v x :Fin m) :Summable (qZ31 P v x) := by
  obtain ⟨B,c,hB,hc₀,hc₁,htail⟩ := tailMass_geometric hP v
  apply (qZ123 hB hc₀ hc₁).of_nonneg_of_le (qZ79 hP.2.2.1 v x)
  intro n
  exact (qZ188 hP v x (Nat.div_mul_le_self n B)).trans (htail x (n / B))
abbrev qZ138 {m :ℕ} (v :Fin m) := {x :Fin m // x ≠ v}
def qZ65 {m :ℕ} (P :StateKernel m) (v :Fin m) :
    Matrix (qZ138 v) (qZ138 v) ℝ :=
  fun x y => P x.val y.val
theorem qZ124 {m :ℕ} {P :StateKernel m} (hP : ∀ x y,0 ≤ P x y)
    (v :Fin m) (n :ℕ) (x y :qZ138 v) :0 ≤ ((qZ65 P v)^n) x y := by
  induction n generalizing x y with
  | zero => rw [pow_zero,Matrix.one_apply]; split <;> norm_num
  | succ n ih =>
    rw [pow_succ',Matrix.mul_apply]
    exact Finset.sum_nonneg fun z _ => mul_nonneg (hP x.val z.val) (ih z y)
theorem qZ107 {m :ℕ} (P :StateKernel m) (v :Fin m)
    (n :ℕ) (x :qZ138 v) :
    (∑ y,((qZ65 P v)^n) x y) = qZ31 P v x.val n := by
  classical
  induction n generalizing x with
  | zero =>
    simp [qZ195 P v x.val,x.property,Matrix.one_apply]
  | succ n ih =>
    simp only [pow_succ',Matrix.mul_apply]
    rw [Finset.sum_comm,tailMass_succ P v x.val n x.property]
    simp only [← Finset.mul_sum,ih,qZ65]
    have h := Fintype.sum_subtype_add_sum_subtype (fun y :Fin m => y ≠ v)
      (fun y => P x.val y * qZ31 P v y n)
    have hzero :(∑ y :{y :Fin m // ¬ y ≠ v},P x.val y.val * qZ31 P v y.val n) = 0 := by
      apply Finset.sum_eq_zero
      intro y _
      rw [not_not.mp y.property,qZ224,mul_zero]
    rw [hzero,add_zero] at h
    exact h
noncomputable def qZ73 {m :ℕ} (P :StateKernel m) (v x :Fin m) :ℝ :=
  ∑' n :ℕ,qZ31 P v x n
noncomputable def maxHitMean {m :ℕ} (P :StateKernel m) (v :Fin m) :ℝ :=
  Finset.univ.sup' ⟨v,Finset.mem_univ _⟩ (qZ73 P v)
noncomputable def qZ28 {m :ℕ} (P :StateKernel m) (v x :Fin m) (K :ℕ) :ℝ :=
  ∑ n ∈ Finset.range K,qZ31 P v x n
noncomputable def qZ38 {m :ℕ} (P :StateKernel m) (v x :Fin m) (K :ℕ) :ℝ :=
  ∑ n ∈ Finset.range K,(2 * (n :ℝ) + 1) * qZ31 P v x n
theorem hitMean_le_max {m :ℕ} (P :StateKernel m) (v x :Fin m) :
    qZ73 P v x ≤ maxHitMean P v :=
  Finset.le_sup' (qZ73 P v) (Finset.mem_univ x)
theorem qZ60 {m :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (v x :Fin m) (K :ℕ) :
    qZ28 P v x K ≤ qZ73 P v x :=
  (qZ97 hP v x).sum_le_tsum _ fun n _ => qZ79 hP.2.2.1 v x n
theorem hitMean_recurrence {m :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (v x :Fin m) (hx :x ≠ v) :
    qZ73 P v x = 1 + ∑ y,P x y * qZ73 P v y := by
  rw [qZ73,(qZ97 hP v x).tsum_eq_zero_add,qZ195,if_neg hx]
  congr 1
  simp_rw [tailMass_succ P v x _ hx,Summable.tsum_finsetSum (fun y _ =>
    (qZ97 hP v y).mul_left (P x y))]
  exact Finset.sum_congr rfl fun y _ => tsum_mul_left
theorem truncatedHitMean_recurrence {m :ℕ} (P :StateKernel m) (v x :Fin m)
    (K :ℕ) (hx :x ≠ v) :
    qZ28 P v x (K + 1) = 1 + ∑ y,P x y * qZ28 P v y K := by
  unfold qZ28
  rw [Finset.sum_range_succ',qZ195,if_neg hx,add_comm]
  congr 1
  simp_rw [tailMass_succ P v x _ hx,Finset.mul_sum]
  exact Finset.sum_comm
theorem qZ274 {m :ℕ} (P :StateKernel m) (v x :Fin m)
    (K :ℕ) (hx :x ≠ v) :
    qZ38 P v x (K + 1) =
      1 + ∑ y,P x y * (qZ38 P v y K + 2 * qZ28 P v y K) := by
  unfold qZ38 qZ28
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero,mul_zero,zero_add,one_mul,qZ195,if_neg hx]
  rw [add_comm]
  congr 1
  simp_rw [tailMass_succ P v x _ hx,Finset.mul_sum,← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [Nat.cast_succ]
  ring
theorem truncatedHitSecond_le {m :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (v :Fin m) {H :ℝ} (hH : ∀ x,qZ73 P v x ≤ H)
    (x :Fin m) (K :ℕ) :
    qZ38 P v x K ≤ (2 * H - 1) * qZ28 P v x K := by
  induction K generalizing x with
  | zero => simp [qZ38,qZ28]
  | succ K ih =>
    by_cases hx :x = v
    · subst x
      simp [qZ38,qZ28,qZ224]
    · rw [truncatedHitMean_recurrence P v x K hx,qZ274 P v x K hx]
      let A := ∑ y,P x y * qZ28 P v y K
      have hA :1 + A ≤ H := by
        have hHx := hH x
        rw [hitMean_recurrence hP v x hx] at hHx
        exact (add_le_add le_rfl (Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (qZ60 hP v y K) (hP.2.2.1 _ _))).trans
          hHx
      have hsecond :
          (∑ y,P x y * (qZ38 P v y K + 2 * qZ28 P v y K)) ≤
            (2 * H + 1) * A := by
        dsimp only [A]
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro y _
        have hi := ih y
        calc
          _ ≤ P x y * ((2 * H - 1) * qZ28 P v y K + 2 * qZ28 P v y K) :=
            mul_le_mul_of_nonneg_left (add_le_add hi le_rfl) (hP.2.2.1 _ _)
          _ = _ := by ring
      refine (add_le_add le_rfl hsecond).trans ?_
      change 1 + (2 * H + 1) * A ≤ (2 * H - 1) * (1 + A)
      nlinarith only [hA]
theorem qZ151 {m :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (v :Fin m) {H :ℝ} (hH₁ :1 ≤ H)
    (hH : ∀ x,qZ73 P v x ≤ H) (x :Fin m) (K :ℕ) :
    qZ38 P v x K ≤ 2 * H^2 := by
  calc
    _ ≤ (2 * H - 1) * qZ28 P v x K := truncatedHitSecond_le hP v hH x K
    _ ≤ (2 * H - 1) * H := mul_le_mul_of_nonneg_left
      ((qZ60 hP v x K).trans (hH x)) (by linarith only [hH₁])
    _ ≤ 2 * H^2 := by nlinarith only [hH₁]
def qZ22 {m N :ℕ} (F :Counts m → ℝ) (w :Fin N → Fin m)
    (t n :ℕ) (h :t + n ≤ N) :ℝ :=
  F (occupation (qZ10 w t n h))
noncomputable def qZ25 {m :ℕ} (k d :ℕ) (P :StateKernel m) (π :Fin m → ℝ)
    (F :Counts m → ℝ) :ℝ :=
  qZ0 P π (fun w :Path m (k + d) =>
    (qZ22 F w d (k + 1) (by omega) - qZ22 F w 0 (k + 1) (by omega))^2) / 2
theorem qZ171 {m k :ℕ} (P :StateKernel m) (π :Fin m → ℝ)
    (F :Counts m → ℝ) :
    windowEnergy (k + 1) P π F = qZ25 k 1 P π F := by
  unfold windowEnergy qZ25 qZ0
  congr 1
  apply Finset.sum_congr rfl
  intro w _
  have h₀ :qZ10 w 0 (k + 1) (by omega) = Fin.init w := by
    funext i
    exact congrArg w (Fin.ext (Nat.zero_add _))
  have h₁ :qZ10 w 1 (k + 1) (by omega) = Fin.tail w := by
    funext i
    exact congrArg w (Fin.ext (Nat.add_comm _ _))
  dsimp only [qZ22]
  rw [h₀,h₁]
  congr 1
  change (F (occupation (Fin.init w)) - F (occupation (Fin.tail w)))^2 =
    (F (occupation (Fin.tail w)) - F (occupation (Fin.init w)))^2
  ring
theorem qZ120 {m n :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) :qZ0 P π (fun _ :Path m n => 1) = 1 :=
  (wordExpect_one hP.2.2.2.1 π).trans hP.2.1
theorem qZ150 {m n :ℕ} (P :StateKernel m) (ρ :Fin m → ℝ) (a :ℝ) :
    qZ0 P ρ (fun _ :Path m n => a) = qZ0 P ρ (fun _ :Path m n => 1) * a := by
  rw [← qZ39]
  simp only [one_mul]
theorem qZ202 {m n :ℕ} (P :StateKernel m) (ρ :Fin m → ℝ)
    (g h :Path m n → ℝ) :
    qZ0 P ρ (fun w => g w - h w) = qZ0 P ρ g - qZ0 P ρ h := by
  simp only [qZ0,mul_sub,Finset.sum_sub_distrib]
theorem wordExpect_single_shift {m k r :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (F :Counts m → ℝ) (t :ℕ) (ht :t < r) :
    qZ0 P π (fun w :Path m (k + r) =>
      (qZ22 F w (t + 1) (k + 1) (by omega) -
        qZ22 F w t (k + 1) (by omega))^2) = 2 * qZ25 k 1 P π F := by
  let g :Path m (k + 1) → ℝ := fun w =>
    (qZ22 F w 1 (k + 1) (by omega) - qZ22 F w 0 (k + 1) (by omega))^2
  have hs := qZ92 hP g (t := t) (N := k + r) (by omega)
  have he :(fun w :Path m (k + r) => g (qZ10 w t (k + 1 + 1) (by omega))) =
      fun w :Path m (k + r) =>
        (qZ22 F w (t + 1) (k + 1) (by omega) -
          qZ22 F w t (k + 1) (by omega))^2 := by
    funext w
    dsimp only [g,qZ22]
    rw [qZ48,qZ48]
    simp only [Nat.add_zero]
  rw [he] at hs
  rw [hs,qZ25]
  change qZ0 P π g = 2 * (qZ0 P π g / 2)
  ring
theorem shiftEnergy_le_square {m k r :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (F :Counts m → ℝ) :
    qZ25 k r P π F ≤ (r :ℝ)^2 * qZ25 k 1 P π F := by
  let H (w :Path m (k + r)) (t :ℕ) :ℝ :=
    if ht :t ≤ r then qZ22 F w t (k + 1) (by omega) else 0
  let Δ (t :Fin r) (w :Path m (k + r)) :ℝ := H w (t.val + 1) - H w t.val
  have hs (w :Path m (k + r)) :(∑ t :Fin r,Δ t w) = H w r - H w 0 := by
    rw [Finset.sum_fin_eq_sum_range]
    refine (Finset.sum_congr rfl fun i hi => ?_).trans (Finset.sum_range_sub (H w) r)
    rw [dif_pos (Finset.mem_range.mp hi)]
  have hc (w :Path m (k + r)) :
      (H w r - H w 0)^2 ≤ (r :ℝ) * ∑ t :Fin r,(Δ t w)^2 := by
    rw [← hs w]
    simpa only [Finset.card_univ,Fintype.card_fin] using
      (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun t :Fin r => Δ t w))
  have he (t :Fin r) :qZ0 P π (fun w => (Δ t w)^2) = 2 * qZ25 k 1 P π F := by
    have ht := t.isLt
    simpa only [Δ,H,dif_pos (show t.val + 1 ≤ r by omega),dif_pos ht.le] using
      wordExpect_single_shift hP F t.val ht
  change qZ0 P π (fun w :Path m (k + r) =>
    (qZ22 F w r (k + 1) (by omega) - qZ22 F w 0 (k + 1) (by omega))^2) / 2 ≤
      (r :ℝ)^2 * qZ25 k 1 P π F
  apply div_le_iff₀ (show (0 :ℝ) < 2 by norm_num) |>.mpr
  calc
    _ = qZ0 P π (fun w :Path m (k + r) => (H w r - H w 0)^2) := by
      simp only [H,dif_pos le_rfl,dif_pos (Nat.zero_le r)]
    _ ≤ qZ0 P π (fun w :Path m (k + r) => (r :ℝ) * ∑ t :Fin r,(Δ t w)^2) :=
      qZ26 hP.2.2.1 (fun x => (hP.1 x).le) hc
    _ = _ := by
      simp_rw [mul_comm (r :ℝ),qZ39,qZ46,he,Finset.sum_const,
        Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      ring
theorem qZ131 {m k :ℕ} (P :StateKernel m) (π :Fin m → ℝ)
    (g :Path m k → ℝ) (h :Fin m → ℝ) :
    qZ0 P π (fun w => g w * h (w 0)) =
      ∑ x,π x * (qZ0 P (qZ3 x) g * h x) := by
  rw [qZ43]
  exact Finset.sum_congr rfl fun x _ => congrArg (π x * ·) (qZ133 P x g h)
theorem wordExpect_end_mul {m k :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (g :Path m k → ℝ) (h :Fin m → ℝ)
    (hg : ∀ w,g (qZ34 w) = g w) :
    qZ0 P π (fun w => g w * h (w (Fin.last k))) =
      ∑ x,π x * (qZ0 P (qZ3 x) g * h x) := by
  have hr := qZ121 hP.2.2.2.2.1 (fun w :Path m k => g w * h (w 0))
  have hhead (w :Path m k) :qZ34 w 0 = w (Fin.last k) := by simp [qZ34]
  simp only [hg,hhead] at hr
  rw [hr,qZ131]
theorem wordExpect_endpoint_function {m k :ℕ} (P :StateKernel m) (x :Fin m) (g :Fin m → ℝ) :
    qZ0 P (qZ3 x) (fun w :Path m k => g (w (Fin.last k))) =
      ∑ y,(P ^ k) x y * g y := by
  have he :(fun w :Path m k => g (w (Fin.last k))) =
      fun w => ∑ y,(if w (Fin.last k) = y then 1 else 0 :ℝ) * g y := by
    funext w
    simp only [ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  rw [he,qZ46]
  apply Finset.sum_congr rfl
  intro y _
  rw [qZ39,qZ196]
theorem wordExpect_endpoint_pair {m k :ℕ} (P :StateKernel m) (π :Fin m → ℝ)
    (f g :Fin m → ℝ) :
    qZ0 P π (fun w :Path m k => f (w 0) * g (w (Fin.last k))) =
      ∑ x,π x * (f x * ∑ y,(P ^ k) x y * g y) := by
  rw [show (fun w :Path m k => f (w 0) * g (w (Fin.last k))) =
    (fun w => g (w (Fin.last k)) * f (w 0)) from funext fun _ => mul_comm _ _,
    qZ131]
  apply Finset.sum_congr rfl
  intro x _
  rw [wordExpect_endpoint_function,mul_comm (f x)]
theorem wordExpect_adjacent_blocks {m k :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (g :Path m k → ℝ) (hg : ∀ w,g (qZ34 w) = g w) :
    qZ0 P π (fun w :Path m (k + (k + 1)) =>
        g (qZ5 k (k + 1) w) * g (Fin.tail (qZ6 k (k + 1) w))) =
      ∑ x,π x * (qZ0 P (qZ3 x) g *
        ∑ y,P x y * qZ0 P (qZ3 y) g) := by
  rw [qZ82 P π g (fun u :Path m (k + 1) => g (Fin.tail u))]
  simp_rw [qZ177]
  exact wordExpect_end_mul hP g (fun x => ∑ y,P x y * qZ0 P (qZ3 y) g) hg
def qZ58 {m k :ℕ} (P :StateKernel m) (π :Fin m → ℝ) (F :Counts m → ℝ)
    (w :Path m k) :ℝ :=
  F (occupation w) - qZ0 P π (fun u :Path m k => F (occupation u))
theorem qZ272 {m k :ℕ} (P :StateKernel m) (π :Fin m → ℝ) (F :Counts m → ℝ)
    (w :Path m k) :qZ58 P π F (qZ34 w) = qZ58 P π F w := by
  unfold qZ58
  rw [qZ227]
theorem centeredBlock_mean_zero {m k :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (F :Counts m → ℝ) :
    qZ0 P π (fun w :Path m k => qZ58 P π F w) = 0 := by
  unfold qZ58
  rw [qZ202,qZ150,qZ120 hP,one_mul,sub_self]
theorem qZ71 {m k :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (F :Counts m → ℝ) :
    windowVariance (k + 1) P π F =
      qZ0 P π (fun w :Path m k => qZ58 P π F w ^ 2) := by
  change qZ0 P π (fun w :Path m (k + 1) =>
    (F (occupation (Fin.init w)) -
      qZ0 P π (fun u :Path m (k + 1) => F (occupation (Fin.init u))))^2) = _
  rw [qZ179 hP.2.2.2.1 π (fun u :Path m k => F (occupation u))]
  exact qZ179 hP.2.2.2.1 π (fun u :Path m k => qZ58 P π F u ^ 2)
theorem tail_pathSuffix {m k :ℕ} (w :Path m (k + (k + 1))) :
    Fin.tail (qZ6 k (k + 1) w) = qZ10 w (k + 1) (k + 1) (by omega) := by
  funext i
  apply congrArg w
  apply Fin.ext
  change k + (i.val + 1) = k + 1 + i.val
  omega
theorem qZ250 {m k :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (F :Counts m → ℝ) :
    let h :Fin m → ℝ := fun x => qZ0 P (qZ3 x) (qZ58 (k := k) P π F)
    qZ25 k (k + 1) P π F =
      windowVariance (k + 1) P π F - ∑ x,π x * (h x * ∑ y,P x y * h y) := by
  dsimp only
  let A (w :Path m (k + (k + 1))) := qZ58 P π F (qZ5 k (k + 1) w)
  let B (w :Path m (k + (k + 1))) := qZ58 P π F (Fin.tail (qZ6 k (k + 1) w))
  have hA :qZ0 P π (fun w => A w ^ 2) = windowVariance (k + 1) P π F := by
    rw [qZ71 hP F]
    exact qZ52 hP.2.2.2.1 π (fun u => qZ58 P π F u ^ 2) (by omega)
  have hB :qZ0 P π (fun w => B w ^ 2) = windowVariance (k + 1) P π F := by
    rw [qZ71 hP F]
    simp only [B,tail_pathSuffix]
    exact qZ92 hP (fun u => qZ58 P π F u ^ 2) (by omega)
  have hAB := wordExpect_adjacent_blocks hP (qZ58 (k := k) P π F)
    (qZ272 P π F)
  change qZ0 P π (fun w => A w * B w) = _ at hAB
  calc
    qZ25 k (k + 1) P π F = qZ0 P π (fun w => (B w - A w)^2) / 2 := by
      unfold qZ25
      congr 1
      apply congrArg (qZ0 P π)
      funext w
      simp only [A,B,qZ58,qZ5,tail_pathSuffix,qZ22]
      ring
    _ = (qZ0 P π (fun w => A w ^ 2) + qZ0 P π (fun w => B w ^ 2) -
        2 * qZ0 P π (fun w => A w * B w)) / 2 := by
      have he :(fun w => (B w - A w)^2) =
          fun w => (A w ^ 2 + B w ^ 2) - (A w * B w) * 2 := by
        funext w
        ring
      rw [he,qZ202,qZ91,qZ39,mul_comm 2]
    _ = _ := by
      rw [hA,hB,hAB]
      ring
open Filter Topology
theorem phaseExpect_nonneg {m r :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (v :Fin m) {g :Path m r → ℝ} (hg : ∀ w,0 ≤ g w) (t :ℕ) :
    0 ≤ qZ76 P v g t := by
  unfold qZ76 qZ0
  apply Finset.sum_nonneg
  intro w _
  apply mul_nonneg (qZ21 hP.2.2.1 (qZ35 v) w)
  dsimp only
  split <;> first | exact hg _ | exact le_rfl
theorem finitePalm_error_le {m r :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (v :Fin m) {g :Path m r → ℝ} {M :ℝ}
    (hM₀ :0 ≤ M) (hM : ∀ w,g w ≤ M) (K :ℕ) :
    qZ0 P π g - π v * (∑ t :Fin (K + 1),qZ76 P v g t.val) ≤
      (∑ x,π x * qZ31 P v x K) * M := by
  classical
  rw [finitePalm hP v g]
  have hs :qZ0 P π (fun w :Path m (K + r) => g (qZ6 K r w)) =
      qZ0 P π g := qZ92 hP g le_rfl
  rw [← hs,← qZ202]
  calc
    _ ≤ qZ0 P π
      (fun w :Path m (K + r) => qZ7 v (qZ5 K r w) * M) := by
      apply qZ26 hP.2.2.1 (fun x => (hP.1 x).le)
      intro w
      by_cases hv : ∃ j :Fin (K + 1),qZ10 w 0 (K + 1) (by omega) j = v
      · rw [if_pos hv,sub_self]
        exact mul_nonneg (qZ67 v _) hM₀
      · have ha : ∀ j,qZ5 K r w j ≠ v := fun j hj => hv ⟨j,hj⟩
        simpa only [if_neg hv,sub_zero,qZ7,if_pos ha,one_mul] using
          hM (qZ6 K r w)
    _ = qZ0 P π (fun w :Path m K => qZ7 v w * M) :=
      qZ52 hP.2.2.2.1 π (fun w :Path m K => qZ7 v w * M) (by omega)
    _ = _ := by
      rw [qZ39,qZ43]
      rfl
theorem phaseExpect_summable {m r :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (v :Fin m) {g :Path m r → ℝ} (hg : ∀ w,0 ≤ g w) :
    Summable (qZ76 P v g) := by
  apply summable_of_sum_range_le (phaseExpect_nonneg hP v hg) (c := qZ0 P π g / π v)
  intro K
  apply (le_div_iff₀ (hP.1 v)).2
  cases K with
  | zero =>
    simp only [Finset.range_zero,Finset.sum_empty,zero_mul,qZ0]
    exact Finset.sum_nonneg fun w _ => mul_nonneg
      (qZ21 hP.2.2.1 (fun x => (hP.1 x).le) w) (hg w)
  | succ K =>
    rw [mul_comm,← Fin.sum_univ_eq_sum_range]
    exact finitePalm_le hP v hg K
theorem palmInversion {m r :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (v :Fin m) {g :Path m r → ℝ} (hg : ∀ w,0 ≤ g w) :
    π v * (∑' t :ℕ,qZ76 P v g t) = qZ0 P π g := by
  let M := ∑ w :Path m r,g w
  have hM₀ :0 ≤ M := Finset.sum_nonneg fun w _ => hg w
  have hM (w :Path m r) :g w ≤ M :=
    Finset.single_le_sum (fun w _ => hg w) (Finset.mem_univ w)
  let A (K :ℕ) := π v * (∑ t :Fin (K + 1),qZ76 P v g t.val)
  have hA :Tendsto A atTop (𝓝 (π v * ∑' t :ℕ,qZ76 P v g t)) := by
    simp only [A,Fin.sum_univ_eq_sum_range]
    exact ((phaseExpect_summable hP v hg).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).const_mul _
  have htail :Tendsto (fun K :ℕ => (∑ x,π x * qZ31 P v x K) * M) atTop (𝓝 0) := by
    have h :Tendsto (fun K :ℕ => ∑ x,π x * qZ31 P v x K) atTop
        (𝓝 (∑ x :Fin m,π x * 0)) :=
      tendsto_finsetSum _ fun x _ => (qZ97 hP v x).tendsto_atTop_zero.const_mul _
    simpa only [mul_zero,Finset.sum_const_zero,zero_mul] using h.mul_const M
  apply le_antisymm
  · exact le_of_tendsto_of_tendsto' hA tendsto_const_nhds (finitePalm_le hP v hg)
  · have hh := le_of_tendsto_of_tendsto' (tendsto_const_nhds.sub hA) htail
        (finitePalm_error_le hP v hM₀ hM)
    exact sub_nonpos.mp hh
noncomputable def qZ94 {m :ℕ} (P :StateKernel m) (v :Fin m) :
    Matrix (qZ138 v) (qZ138 v) ℝ :=
  fun x y => ∑' n :ℕ,(qZ65 P v ^ n) x y
theorem qZ259 {m :ℕ} {P :StateKernel m} (hP : ∀ x y,0 ≤ P x y)
    (v :Fin m) (n :ℕ) (x y :qZ138 v) :
    (qZ65 P v ^ n) x y ≤ qZ31 P v x.val n := by
  rw [← qZ107 P v n x]
  exact Finset.single_le_sum (fun z _ => qZ124 hP v n x z) (Finset.mem_univ y)
theorem qZ108 {m :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (v :Fin m) (x y :qZ138 v) :
    Summable (fun n :ℕ => (qZ65 P v ^ n) x y) :=
  (qZ97 hP v x.val).of_nonneg_of_le
    (fun n => qZ124 hP.2.2.1 v n x y)
    (fun n => qZ259 hP.2.2.1 v n x y)
theorem greenKernel_nonneg {m :ℕ} {P :StateKernel m} (hP : ∀ x y,0 ≤ P x y)
    (v :Fin m) (x y :qZ138 v) :0 ≤ qZ94 P v x y :=
  tsum_nonneg fun n => qZ124 hP v n x y
theorem qZ242 {m :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (v :Fin m) (x y :qZ138 v) :
    qZ94 P v x y = (1 :Matrix (qZ138 v) (qZ138 v) ℝ) x y +
      ∑ z,qZ65 P v x z * qZ94 P v z y := by
  change (∑' n :ℕ,(qZ65 P v ^ n) x y) = _
  rw [(qZ108 hP v x y).tsum_eq_zero_add,pow_zero]
  congr 1
  simp_rw [pow_succ',Matrix.mul_apply]
  rw [Summable.tsum_finsetSum (fun z _ =>
    (qZ108 hP v z y).mul_left (qZ65 P v x z))]
  exact Finset.sum_congr rfl fun z _ => tsum_mul_left
theorem greenKernel_left_inverse {m :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (v :Fin m) :
    (1 - qZ65 P v) * qZ94 P v = 1 := by
  rw [sub_mul,one_mul]
  ext x y
  rw [Matrix.sub_apply,Matrix.mul_apply,qZ242 hP v x y,add_sub_cancel_right]
theorem greenKernel_eq_inv {m :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (v :Fin m) :
    qZ94 P v = (1 - qZ65 P v)⁻¹ :=
  (Matrix.inv_eq_right_inv (greenKernel_left_inverse hP v)).symm
theorem hitMean_eq_greenKernel_row {m :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (v :Fin m) (x :qZ138 v) :
    qZ73 P v x.val = ∑ y,qZ94 P v x y := by
  unfold qZ73 qZ94
  simp_rw [← qZ107 P v _ x]
  exact Summable.tsum_finsetSum (fun y _ => qZ108 hP v x y)
theorem greenKernel_le_diagonal {m :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (v :Fin m) (x y :qZ138 v) :
    qZ94 P v x y ≤ qZ94 P v y y := by
  let G := qZ94 P v
  let M :ℝ := ∑ z,G z y
  have hG : ∀ z,0 ≤ G z y := fun z => greenKernel_nonneg hP.2.2.1 v z y
  have hM₀ :0 ≤ M := Finset.sum_nonneg fun z _ => hG z
  have hbound (n :ℕ) (z :qZ138 v) :
      G z y ≤ G y y + M * qZ31 P v z.val n := by
    induction n generalizing z with
    | zero =>
      have hM :G z y ≤ M := Finset.single_le_sum (fun q _ => hG q) (Finset.mem_univ z)
      rw [qZ195,if_neg z.property,mul_one]
      exact hM.trans (le_add_of_nonneg_left (hG y))
    | succ n ih =>
      by_cases hzy :z = y
      · subst z
        exact le_add_of_nonneg_right (mul_nonneg hM₀ (qZ79 hP.2.2.1 v y.val _))
      · have hrow : ∑ q,qZ65 P v z q ≤ 1 := by
          have hs := qZ107 P v 1 z
          rw [pow_one] at hs
          rw [hs]
          exact tailMass_le_one hP v z.val 1
        have he : ∑ q,qZ65 P v z q * qZ31 P v q.val n =
            qZ31 P v z.val (n + 1) := by
          simp_rw [← qZ107 P v n]
          rw [← qZ107 P v (n + 1),pow_succ']
          simp only [Matrix.mul_apply,Finset.mul_sum]
          exact Finset.sum_comm
        calc
          G z y = ∑ q,qZ65 P v z q * G q y := by
            change qZ94 P v z y = _
            rw [qZ242 hP v z y,Matrix.one_apply,if_neg hzy,zero_add]
          _ ≤ ∑ q,qZ65 P v z q * (G y y + M * qZ31 P v q.val n) :=
            Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left (ih q) (hP.2.2.1 _ _)
          _ = (∑ q,qZ65 P v z q) * G y y + M * qZ31 P v z.val (n + 1) := by
            simp only [mul_add,Finset.sum_add_distrib]
            rw [Finset.sum_mul,← he,Finset.mul_sum]
            congr 1
            exact Finset.sum_congr rfl fun q _ => mul_left_comm _ M _
          _ ≤ _ := add_le_add
            (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hrow (hG y)) le_rfl
  have ht :Tendsto (fun n => G y y + M * qZ31 P v x.val n) atTop (𝓝 (G y y)) := by
    simpa only [mul_zero,add_zero] using
      tendsto_const_nhds.add ((qZ97 hP v x.val).tendsto_atTop_zero.const_mul M)
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds ht fun n => hbound n x
theorem hitMean_le_green_trace {m :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (v x :Fin m) :
    qZ73 P v x ≤ Matrix.trace (qZ94 P v) := by
  by_cases hx :x = v
  · subst x
    simp only [qZ73,qZ224,tsum_zero,Matrix.trace]
    exact Finset.sum_nonneg fun y _ => greenKernel_nonneg hP.2.2.1 v y y
  · rw [hitMean_eq_greenKernel_row hP v ⟨x,hx⟩]
    exact Finset.sum_le_sum fun y _ => greenKernel_le_diagonal hP v ⟨x,hx⟩ y
theorem maxHitMean_le_green_trace {m :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (v :Fin m) :
    maxHitMean P v ≤ Matrix.trace (qZ94 P v) :=
  Finset.sup'_le _ _ (fun x _ => hitMean_le_green_trace hP v x)
noncomputable def qZ20 {m :ℕ} (π :Fin m → ℝ) :Finset (Fin m) := by
  classical
  exact Finset.univ.filter (fun v => 1 ≤ 2 * (m :ℝ) * π v)
noncomputable def qZ189 {m :ℕ} (π :Fin m → ℝ) :ℝ :=
  ∑ v ∈ qZ20 π,π v
noncomputable def qZ70 {m :ℕ} (π :Fin m → ℝ) (v :Fin m) :ℝ :=
  π v / qZ189 π
theorem mem_heavyAnchors {m :ℕ} (π :Fin m → ℝ) (v :Fin m) :
    v ∈ qZ20 π ↔ 1 ≤ 2 * (m :ℝ) * π v := by
  classical
  simp [qZ20]
theorem qZ141 {m :ℕ} (hm :2 ≤ m) {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) :1 / 2 < qZ189 π := by
  classical
  let B := Finset.univ.filter (fun v :Fin m => ¬ 1 ≤ 2 * (m :ℝ) * π v)
  have hm₀ :(0 :ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hden :0 < 2 * (m :ℝ) := mul_pos (by norm_num) hm₀
  have hsplit :qZ189 π + ∑ v ∈ B,π v = 1 := by
    have h := Finset.sum_filter_add_sum_filter_not Finset.univ (fun v => 1 ≤ 2 * (m :ℝ) * π v) π
    simpa only [qZ189,qZ20,B,hP.2.1] using h
  have hlight : ∑ v ∈ B,π v < 1 / 2 := by
    by_cases hB :B.Nonempty
    · calc
        (∑ v ∈ B,π v) < ∑ _v ∈ B,1 / (2 * (m :ℝ)) := by
          apply Finset.sum_lt_sum_of_nonempty hB
          intro v hv
          have hv' :2 * (m :ℝ) * π v < 1 :=
            lt_of_not_ge (Finset.mem_filter.mp hv).2
          apply (lt_div_iff₀ hden).2
          simpa only [mul_comm (π v)] using hv'
        _ = (B.card :ℝ) * (1 / (2 * (m :ℝ))) := by
          rw [Finset.sum_const,nsmul_eq_mul]
        _ ≤ (m :ℝ) * (1 / (2 * (m :ℝ))) := by
          apply mul_le_mul_of_nonneg_right _ (div_nonneg zero_le_one hden.le)
          exact_mod_cast (B.card_le_univ.trans_eq (Fintype.card_fin m))
        _ = 1 / 2 := by field_simp
    · rw [Finset.not_nonempty_iff_eq_empty.mp hB,Finset.sum_empty]
      norm_num
  linarith only [hsplit,hlight]
theorem anchorMass_nonneg {m :ℕ} (hm :2 ≤ m) {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (v :Fin m) :0 ≤ qZ70 π v :=
  div_nonneg (hP.1 v).le ((by norm_num :(0 :ℝ) < 1 / 2).trans (qZ141 hm hP)).le
theorem sum_anchorMass {m :ℕ} (hm :2 ≤ m) {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) :(∑ v ∈ qZ20 π,qZ70 π v) = 1 := by
  unfold qZ70
  rw [← Finset.sum_div]
  change qZ189 π / qZ189 π = 1
  exact div_self ((by norm_num :(0 :ℝ) < 1 / 2).trans (qZ141 hm hP)).ne'
theorem heavy_hitMean_bound {m :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) {v :Fin m} (hv :v ∈ qZ20 π)
    (hγ :0 < baseGap P π)
    (htrace :Matrix.trace ((1 - qZ65 P v)⁻¹) ≤
      ((π v)⁻¹ + (m :ℝ) - 2) / baseGap P π) :
    maxHitMean P v ≤ 3 * (m :ℝ) / baseGap P π := by
  have hπ' :(π v)⁻¹ ≤ 2 * (m :ℝ) := by
    rw [← one_div]
    exact (div_le_iff₀ (hP.1 v)).2 ((mem_heavyAnchors π v).mp hv)
  calc
    _ ≤ Matrix.trace (qZ94 P v) := maxHitMean_le_green_trace hP v
    _ ≤ ((π v)⁻¹ + (m :ℝ) - 2) / baseGap P π := by simpa only [greenKernel_eq_inv hP v] using htrace
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith only [hπ']) hγ.le
noncomputable def qZ9 {m n :ℕ} (v :Fin m) (w :Path m n) :ℝ := by
  classical
  exact if (∀ i :Fin n,Fin.init w i ≠ v) ∧ w (Fin.last n) = v then 1 else 0
noncomputable def qZ78 {m :ℕ} (P :StateKernel m) (v x :Fin m) (n :ℕ) :ℝ :=
  qZ0 P (qZ3 x) (fun w :Path m n => qZ9 v w)
theorem qZ66 {m n :ℕ} (v :Fin m) (w :Path m n) :0 ≤ qZ9 v w := by
  unfold qZ9
  split <;> norm_num
theorem qZ100 {m :ℕ} {P :StateKernel m} (hP : ∀ x y,0 ≤ P x y)
    (v x :Fin m) (n :ℕ) :0 ≤ qZ78 P v x n :=
  Finset.sum_nonneg fun w _ =>
    mul_nonneg (qZ21 hP (qZ35 x) w) (qZ66 v w)
theorem qZ127 {m n :ℕ} (v :Fin m) (w :Path m n) :
    qZ7 v (Fin.init w) = qZ9 v w + qZ7 v w := by
  classical
  have hs :(∀ i,w i ≠ v) ↔ (∀ i :Fin n,Fin.init w i ≠ v) ∧ w (Fin.last n) ≠ v :=
    Fin.forall_fin_succ'
  unfold qZ7 qZ9
  by_cases h : ∀ i :Fin n,Fin.init w i ≠ v
  · by_cases hlast :w (Fin.last n) = v
    · rw [if_pos h,if_pos ⟨h,hlast⟩,if_neg (mt hs.mp fun ht => ht.2 hlast),add_zero]
    · rw [if_pos h,if_neg (fun ht => hlast ht.2),if_pos (hs.mpr ⟨h,hlast⟩),zero_add]
  · rw [if_neg h,if_neg (fun ht => h ht.1),if_neg (mt hs.mp fun ht => h ht.1),zero_add]
theorem hitMass_zero {m :ℕ} {P :StateKernel m} (hrow : ∀ x,∑ y,P x y = 1) (v x :Fin m) :
    qZ78 P v x 0 = 1 - qZ31 P v x 0 := by
  apply eq_sub_of_add_eq
  rw [qZ78,qZ31,← qZ91]
  have h (w :Path m 0) :1 = qZ9 v w + qZ7 v w := by
    have ha :qZ7 v (Fin.init w) = 1 := by simp [qZ7]
    exact ha ▸ qZ127 v w
  simp only [← h,qZ54 hrow x]
theorem hitMass_succ {m :ℕ} {P :StateKernel m} (hrow : ∀ x,∑ y,P x y = 1)
    (v x :Fin m) (n :ℕ) :
    qZ78 P v x (n + 1) = qZ31 P v x n - qZ31 P v x (n + 1) := by
  apply eq_sub_of_add_eq
  change qZ0 P (qZ3 x) (qZ9 (n := n + 1) v) +
    qZ0 P (qZ3 x) (qZ7 (N := n + 1 + 1) v) = qZ31 P v x n
  rw [← qZ91]
  simp only [← qZ127]
  exact qZ179 hrow (qZ3 x) (qZ7 v)
theorem hitMass_sum_succ {m :ℕ} {P :StateKernel m} (hrow : ∀ x,∑ y,P x y = 1)
    (v x :Fin m) (n :ℕ) :
    (∑ k ∈ Finset.range (n + 1),qZ78 P v x k) = 1 - qZ31 P v x n := by
  induction n with
  | zero => simpa using hitMass_zero hrow v x
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,hitMass_succ hrow]
    ring
theorem hitMass_hasSum {m :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (v x :Fin m) :HasSum (qZ78 P v x) 1 := by
  have hs :Summable (qZ78 P v x) := by
    apply summable_of_sum_range_le (qZ100 hP.2.2.1 v x) (c := 1)
    intro n
    cases n with
    | zero => simp
    | succ n =>
      rw [hitMass_sum_succ hP.2.2.2.1]
      exact sub_le_self _ (qZ79 hP.2.2.1 v x n)
  have ht :Tendsto (fun n => ∑ k ∈ Finset.range (n + 1),qZ78 P v x k) atTop (𝓝 1) := by
    simp_rw [hitMass_sum_succ hP.2.2.2.1]
    simpa only [sub_zero] using
      tendsto_const_nhds.sub (qZ97 hP v x).tendsto_atTop_zero
  have he := tendsto_nhds_unique (hs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)) ht
  exact he ▸ hs.hasSum
theorem truncatedHitMean_eq_hitMass {m :ℕ} {P :StateKernel m}
    (hrow : ∀ x,∑ y,P x y = 1) (v x :Fin m) (K :ℕ) :
    qZ28 P v x K =
      (∑ k ∈ Finset.range (K + 1),(k :ℝ) * qZ78 P v x k) + (K :ℝ) * qZ31 P v x K := by
  induction K with
  | zero => simp [qZ28]
  | succ K ih =>
    unfold qZ28 at ⊢
    rw [Finset.sum_range_succ]
    change qZ28 P v x K + qZ31 P v x K = _
    rw [ih,Finset.sum_range_succ (fun k => (k :ℝ) * qZ78 P v x k) (K + 1),
      hitMass_succ hrow,Nat.cast_succ]
    ring
theorem qZ275 {m :ℕ} {P :StateKernel m}
    (hrow : ∀ x,∑ y,P x y = 1) (v x :Fin m) (K :ℕ) :
    qZ38 P v x K =
      (∑ k ∈ Finset.range (K + 1),(k :ℝ)^2 * qZ78 P v x k) + (K :ℝ)^2 * qZ31 P v x K := by
  induction K with
  | zero => simp [qZ38]
  | succ K ih =>
    unfold qZ38 at ⊢
    rw [Finset.sum_range_succ]
    change qZ38 P v x K + (2 * (K :ℝ) + 1) * qZ31 P v x K = _
    rw [ih,Finset.sum_range_succ (fun k => (k :ℝ)^2 * qZ78 P v x k) (K + 1),
      hitMass_succ hrow,Nat.cast_succ]
    ring
theorem qZ261 {m :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (v :Fin m) {H :ℝ} (hH₁ :1 ≤ H)
    (hH : ∀ x,qZ73 P v x ≤ H) (x :Fin m) :
    Summable (fun k :ℕ => (k :ℝ)^2 * qZ78 P v x k) ∧
      (∑' k :ℕ,(k :ℝ)^2 * qZ78 P v x k) ≤ 2 * H^2 := by
  have hnonneg (k :ℕ) :0 ≤ (k :ℝ)^2 * qZ78 P v x k :=
    mul_nonneg (sq_nonneg _) (qZ100 hP.2.2.1 v x k)
  have hbound (K :ℕ) :(∑ k ∈ Finset.range K,(k :ℝ)^2 * qZ78 P v x k) ≤ 2 * H^2 := by
    cases K with
    | zero => simp [sq_nonneg]
    | succ K =>
      have h := qZ151 hP v hH₁ hH x K
      rw [qZ275 hP.2.2.2.1] at h
      exact (le_add_of_nonneg_right
        (mul_nonneg (sq_nonneg (K :ℝ)) (qZ79 hP.2.2.1 v x K))).trans h
  exact ⟨summable_of_sum_range_le hnonneg hbound,Real.tsum_le_of_sum_range_le hnonneg hbound⟩
theorem hitMass_first_le {m :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (v x :Fin m) :
    Summable (fun k :ℕ => (k :ℝ) * qZ78 P v x k) ∧
      (∑' k :ℕ,(k :ℝ) * qZ78 P v x k) ≤ qZ73 P v x := by
  have hnonneg (k :ℕ) :0 ≤ (k :ℝ) * qZ78 P v x k :=
    mul_nonneg (Nat.cast_nonneg k) (qZ100 hP.2.2.1 v x k)
  have hbound (K :ℕ) :(∑ k ∈ Finset.range K,(k :ℝ) * qZ78 P v x k) ≤ qZ73 P v x := by
    cases K with
    | zero =>
      simp only [Finset.range_zero,Finset.sum_empty]
      exact tsum_nonneg fun n => qZ79 hP.2.2.1 v x n
    | succ K =>
      have h := qZ60 hP v x K
      rw [truncatedHitMean_eq_hitMass hP.2.2.2.1] at h
      exact (le_add_of_nonneg_right
        (mul_nonneg (Nat.cast_nonneg K) (qZ79 hP.2.2.1 v x K))).trans h
  exact ⟨summable_of_sum_range_le hnonneg hbound,Real.tsum_le_of_sum_range_le hnonneg hbound⟩
theorem qZ53 {m N :ℕ} (w :Fin N → Fin m) {a b k :ℕ}
    (hab :a = b) (ha :a + k ≤ N) (hb :b + k ≤ N) :
    qZ10 w a k ha = qZ10 w b k hb := by
  subst b
  rfl
theorem wordExpect_split_at_firstHit {m a b :ℕ} (P :StateKernel m) (ρ :Fin m → ℝ)
    (v :Fin m) (g :Path m a → ℝ) (h :Path m b → ℝ) :
    qZ0 P ρ (fun w => (qZ9 v (qZ5 a b w) * g (qZ5 a b w)) *
      h (qZ6 a b w)) =
    qZ0 P ρ (fun u => qZ9 v u * g u) * qZ0 P (qZ3 v) h := by
  rw [qZ82 P ρ (fun u => qZ9 v u * g u) h,← qZ39]
  apply congrArg (qZ0 P ρ)
  funext u
  unfold qZ9
  split
  · rename_i hu
    rw [hu.2]
  · rw [zero_mul,zero_mul,zero_mul]
theorem qZ134 {m n :ℕ} (v :Fin m) (w :Fin n → Fin m) :
    (∑ t :Fin n,qZ9 v (qZ10 w 0 (t.val + 1) (by have := t.isLt; omega))) =
      1 - qZ7 v w := by
  induction n with
  | zero => simp [qZ7]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    change (∑ t :Fin n,qZ9 v
        (qZ10 (Fin.init w) 0 (t.val + 1) (by have := t.isLt; omega))) +
      qZ9 v (qZ10 w 0 (n + 1) (by omega)) = _
    rw [ih,qZ201]
    linarith only [qZ127 v w]
theorem qZ235 {m a b :ℕ} (P :StateKernel m) (ρ :Fin m → ℝ)
    (v :Fin m) (h :Path m b → ℝ) :
    qZ0 P ρ (fun w => qZ9 v (qZ5 a b w) * h (qZ6 a b w)) =
      qZ0 P ρ (qZ9 (n := a) v) * qZ0 P (qZ3 v) h := by
  simpa only [mul_one] using wordExpect_split_at_firstHit P ρ v (fun _ :Path m a => 1) h
def qZ80 {m :ℕ} (P :StateKernel m) (v :Fin m) (k :ℕ) (F :Counts m → ℝ) :ℝ :=
  qZ0 P (qZ3 v) (fun w :Path m k => F (occupation w))
def qZ29 {m :ℕ} (P :StateKernel m) (v :Fin m) (k :ℕ) (F :Counts m → ℝ) :ℝ :=
  qZ0 P (qZ3 v) (fun w :Path m k => (F (occupation w) - qZ80 P v k F)^2)
theorem rootedCountVariance_nonneg {m :ℕ} {P :StateKernel m} (hP : ∀ x y,0 ≤ P x y)
    (v :Fin m) (k :ℕ) (F :Counts m → ℝ) :0 ≤ qZ29 P v k F :=
  Finset.sum_nonneg fun w _ => mul_nonneg
    (qZ21 hP (qZ35 v) w) (sq_nonneg _)
theorem first_hit_rooted_count_law {m t k N :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (ht :t + k ≤ N) (v :Fin m) (F :Counts m → ℝ) (φ :ℝ → ℝ) :
    qZ0 P π (fun w :Path m N =>
      qZ9 v (qZ10 w 0 (t + 1) (by omega)) *
        φ (qZ22 F w t (k + 1) (by omega))) =
      qZ0 P π (fun u :Path m t => qZ9 v u) *
        qZ0 P (qZ3 v) (fun u :Path m k => φ (F (occupation u))) := by
  let g :Path m (t + k) → ℝ := fun u =>
    qZ9 v (qZ5 t k u) *
      φ (qZ22 F u t (k + 1) (by omega))
  calc
    _ = qZ0 P π (fun w :Path m N => g (qZ10 w 0 (t + k + 1) (by omega))) := by
      apply congrArg (qZ0 P π)
      funext w
      simp only [g,qZ5,qZ22,qZ48]
      rw [qZ53 w (Nat.zero_add 0) (by omega) (by omega),
        qZ53 w (Nat.zero_add t) (by omega) (by omega)]
    _ = qZ0 P π g := qZ52 hP.2.2.2.1 π g ht
    _ = _ := qZ235 P π v (fun u => φ (F (occupation u)))
theorem qZ229 {m :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (v x :Fin m) {H :ℝ} (hH₁ :1 ≤ H)
    (hH : ∀ x,qZ73 P v x ≤ H) (K q :ℕ) :
    (∑ s ∈ Finset.range K,((s :ℝ) + q) * qZ31 P v x s) ≤ (q :ℝ) * H + H^2 := by
  have hmean := (qZ60 hP v x K).trans (hH x)
  have hsecond := qZ151 hP v hH₁ hH x K
  have hq :0 ≤ (q :ℝ) := Nat.cast_nonneg _
  have hmeanq := mul_le_mul_of_nonneg_left hmean hq
  have hweighted :(∑ s ∈ Finset.range K,((s :ℝ) + q) * qZ31 P v x s) ≤
      (q :ℝ) * qZ28 P v x K + qZ38 P v x K / 2 := by
    unfold qZ28 qZ38
    simp only [Finset.mul_sum,Finset.sum_div,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro s _
    have hs := qZ79 hP.2.2.1 v x s
    linarith only [hs]
  linarith only [hweighted,hmeanq,hsecond]
theorem sum_time_shift_triangle (n :ℕ) (f :ℕ → ℕ → ℝ) :
    (∑ t ∈ Finset.range n,∑ s ∈ Finset.range t,f t s) =
      ∑ q ∈ Finset.Ico 1 n,∑ s ∈ Finset.range (n - q),f (s + q) s := by
  classical
  rw [Finset.sum_sigma' (Finset.range n) (fun t => Finset.range t) f,
    Finset.sum_sigma' (Finset.Ico 1 n) (fun q => Finset.range (n - q)) (fun q s => f (s + q) s)]
  refine Finset.sum_bij (fun ⟨t,s⟩ _ => ⟨t - s,s⟩) ?_ ?_ ?_ ?_
  · rintro ⟨t,s⟩ hs
    simp only [Finset.mem_sigma,Finset.mem_range,Finset.mem_Ico] at hs ⊢
    omega
  · rintro ⟨t,s⟩ hs ⟨t',s'⟩ hs' he
    simp only [Finset.mem_sigma,Finset.mem_range] at hs hs'
    have ht := congrArg Sigma.fst he
    have hst := congrArg (fun x :Sigma (fun _ :ℕ => ℕ) => x.2) he
    change t - s = t' - s' at ht
    change s = s' at hst
    congr; omega
  · rintro ⟨q,s⟩ hs
    simp only [Finset.mem_sigma,Finset.mem_range,Finset.mem_Ico] at hs
    refine ⟨⟨s + q,s⟩,?_,?_⟩
    · simp only [Finset.mem_sigma,Finset.mem_range]
      omega
    · have he :s + q - s = q := by omega
      exact congrArg (fun a :ℕ => (⟨a,s⟩ :Sigma (fun _ :ℕ => ℕ))) he
  · rintro ⟨t,s⟩ hs
    simp only [Finset.mem_sigma,Finset.mem_range] at hs
    change f t s = f (s + (t - s)) s
    congr 1
    omega
theorem wordSlice_append {m N :ℕ} (w :Fin N → Fin m) (t a b :ℕ)
    (h :t + a + b ≤ N) :
    Fin.append (qZ10 w t a (by omega)) (qZ10 w (t + a) b h) =
      qZ10 w t (a + b) (by omega) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]
    rfl
  · rw [Fin.append_right]
    exact congrArg w (Fin.ext (Nat.add_assoc _ _ _))
theorem qZ135 {m N :ℕ} (w :Fin N → Fin m) (v :Fin m) :
    occupation w v = (List.ofFn w).count v := by
  induction N with
  | zero => simp [occupation]
  | succ N ih =>
    rw [List.ofFn_succ,List.count_cons]
    simp only [occupation,Finset.card_filter,Fin.sum_univ_succ]
    have he := ih (Fin.tail w)
    simp only [occupation,Finset.card_filter] at he
    change _ = (List.ofFn (Fin.tail w)).count v + _
    rw [← he]
    simp only [beq_iff_eq]
    exact add_comm _ _
theorem firstHitScore_append {m s q :ℕ} (v :Fin m) (u :Fin s → Fin m) (z :Path m q) :
    qZ9 (n := s + q) v (Fin.append (m := s) (n := q + 1) u z) = qZ7 v u * qZ9 v z := by
  have hl :(Fin.append (m := s) (n := q + 1) u z) (Fin.last (s + q)) = z (Fin.last q) :=
    Fin.append_right u z (Fin.last q)
  have hi :Fin.init (n := s + q) (Fin.append (m := s) (n := q + 1) u z) = Fin.append u (Fin.init z) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]
      change Fin.append (m := s) (n := q + 1) u z ((Fin.castAdd q j).castSucc) = u j
      change Fin.append (m := s) (n := q + 1) u z (Fin.castAdd (q + 1) j) = u j
      exact Fin.append_left u z j
    · rw [Fin.append_right]
      change Fin.append (m := s) (n := q + 1) u z ((Fin.natAdd s j).castSucc) = z j.castSucc
      change Fin.append (m := s) (n := q + 1) u z (Fin.natAdd s j.castSucc) = z j.castSucc
      exact Fin.append_right u z j.castSucc
  have hfull :(∀ i,Fin.init (n := s + q) (Fin.append (m := s) (n := q + 1) u z) i ≠ v) ↔
      (∀ i,u i ≠ v) ∧ (∀ i,Fin.init z i ≠ v) := by
    rw [hi,Fin.forall_fin_add]
    simp only [Fin.append_left,Fin.append_right]
  unfold qZ9 qZ7
  simp only [hfull,hl,and_assoc]
  by_cases ha : ∀ i,u i ≠ v <;> simp [ha]
theorem avoidScore_reverse {m N :ℕ} (v :Fin m) (w :Fin N → Fin m) :
    qZ7 v (qZ34 w) = qZ7 v w := by
  have h :(∀ i,qZ34 w i ≠ v) ↔ (∀ i,w i ≠ v) := by
    constructor
    · intro h i
      simpa only [qZ34,Function.comp_apply,Fin.rev_rev] using h i.rev
    · intro h i
      exact h i.rev
  simp only [qZ7,h]
theorem init_revWord {m s :ℕ} (w :Path m s) :
    Fin.init (qZ34 w) = qZ34 (Fin.tail w) := by
  funext i
  apply congrArg w
  apply Fin.ext
  simp only [Fin.val_rev,Fin.val_castSucc,Fin.val_succ]
  have := i.isLt
  omega
theorem qZ173 {m s :ℕ} (P :StateKernel m) (v x :Fin m) (hx :x ≠ v) :
    qZ0 P (qZ3 x) (fun w :Path m s => qZ7 v (Fin.tail w)) =
      qZ31 P v x s := by
  unfold qZ31
  rw [qZ30,qZ30]
  apply Finset.sum_congr rfl
  intro w _
  rw [avoidScore_succ v (Fin.cons x w),Fin.cons_zero,if_neg hx]
theorem qZ273 {m q n :ℕ} (P :StateKernel m) (v :Fin m)
    (hq :0 < q) (hqn :q ≤ n) (g :Path m n → ℝ) :
    qZ0 P (qZ3 v) (fun w :Path m n =>
      qZ9 v (qZ10 w 0 (q + 1) (by omega)) * g w) = 0 := by
  rw [qZ30]
  apply Finset.sum_eq_zero
  intro w _
  have havoid : ¬ ∀ i :Fin q,Fin.init (qZ10 (Fin.cons v w) 0 (q + 1) (by omega)) i ≠ v := by
    intro h
    let i :Fin q := ⟨0,hq⟩
    exact h i rfl
  have hf :qZ9 v (qZ10 (Fin.cons v w) 0 (q + 1) (by omega)) = 0 := by
    unfold qZ9
    exact if_neg (fun h => havoid h.1)
  rw [hf,zero_mul,mul_zero]
theorem tail_revWord {m s :ℕ} (w :Path m s) :
    Fin.tail (qZ34 w) = qZ34 (Fin.init w) := by
  funext i
  apply congrArg w
  apply Fin.ext
  simp only [Fin.val_rev,Fin.val_castSucc,Fin.val_succ]
  have := i.isLt
  omega
theorem qZ181 {m s q n :ℕ} (hqn :q ≤ n)
    (v :Fin m) (w :Path m (s + n)) :
    qZ9 v (qZ10 w 0 (s + q + 1) (by omega)) =
      qZ7 v (Fin.init (qZ5 s n w)) *
        qZ9 v (qZ10 (qZ6 s n w) 0 (q + 1) (by omega)) := by
  have hpre :Fin.init (qZ5 s n w) = qZ10 w 0 s (by omega) := rfl
  have hpost :qZ10 (qZ6 s n w) 0 (q + 1) (by omega) =
      qZ10 w s (q + 1) (by omega) := by
    funext i
    apply congrArg w
    apply Fin.ext
    change s + (0 + i.val) = s + i.val
    omega
  have hcat :Fin.append (qZ10 w 0 s (by omega)) (qZ10 w s (q + 1) (by omega)) =
      qZ10 w 0 (s + q + 1) (by omega) := by
    have h := wordSlice_append w 0 s (q + 1) (by omega)
    rw [qZ53 w (Nat.zero_add s) (by omega) (by omega)] at h
    exact h
  rw [hpre,hpost,← hcat,firstHitScore_append]
theorem marked_firstHit_law {m s q n :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (hq :0 < q) (hqn :q ≤ n)
    (v :Fin m) (g :Path m n → ℝ) :
    qZ0 P π (fun w :Path m (s + n) =>
      qZ9 v (qZ10 w 0 (s + q + 1) (by omega)) * g (qZ6 s n w)) =
      ∑ x,π x * (qZ31 P v x s * qZ0 P (qZ3 x)
        (fun w :Path m n => qZ9 v (qZ10 w 0 (q + 1) (by omega)) * g w)) := by
  let localObservable :Path m n → ℝ := fun w =>
    qZ9 v (qZ10 w 0 (q + 1) (by omega)) * g w
  calc
    _ = qZ0 P π (fun w :Path m (s + n) =>
        qZ7 v (Fin.tail (qZ34 (qZ5 s n w))) * localObservable (qZ6 s n w)) := by
      apply congrArg (qZ0 P π)
      funext w
      rw [qZ181 hqn,tail_revWord,avoidScore_reverse]
      unfold localObservable
      ring
    _ = ∑ x,π x * (qZ0 P (qZ3 x) (fun w :Path m s => qZ7 v (Fin.tail w)) *
        qZ0 P (qZ3 x) localObservable) :=
      qZ203 hP (fun w :Path m s => qZ7 v (Fin.tail w)) localObservable
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx :x = v
      · subst x
        have hzero :qZ0 P (qZ3 v) localObservable = 0 :=
          qZ273 P v hq hqn g
        simp only [hzero,mul_zero,localObservable]
      · rw [qZ173 P v x hx]
theorem qZ174 {m n :ℕ} (v :Fin m) (w :Path m n) :
    (∑ q :Fin (n + 1),qZ9 v
      (qZ10 w 0 (q.val + 1) (by have := q.isLt; omega))) ≤ 1 := by
  rw [qZ134]
  exact sub_le_self _ (qZ67 v w)
noncomputable def qZ83 {m n :ℕ} (P :StateKernel m) (v x :Fin m) (g :Path m n → ℝ)
    (q :Fin (n + 1)) :ℝ :=
  qZ0 P (qZ3 x) (fun w :Path m n =>
    qZ9 v (qZ10 w 0 (q.val + 1) (by have := q.isLt; omega)) * g w)
theorem qZ271 {m n :ℕ} {P :StateKernel m}
    (hP : ∀ x y,0 ≤ P x y) (v x :Fin m) {g :Path m n → ℝ} (hg : ∀ w,0 ≤ g w)
    (q :Fin (n + 1)) :0 ≤ qZ83 P v x g q :=
  Finset.sum_nonneg fun w _ => mul_nonneg (qZ21 hP (qZ35 x) w)
    (mul_nonneg (qZ66 v _) (hg w))
theorem firstHitReward_sum_le {m n :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (v :Fin m) {g :Path m n → ℝ} (hg : ∀ w,0 ≤ g w) :
    (∑ q :Fin (n + 1),∑ x,π x * qZ83 P v x g q) ≤ qZ0 P π g := by
  unfold qZ83
  simp_rw [← qZ43]
  rw [← qZ46]
  apply qZ26 hP.2.2.1 (fun x => (hP.1 x).le)
  intro w
  rw [← Finset.sum_mul]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (qZ174 v w) (hg w)
theorem qZ263 {m n :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (v :Fin m) {g :Path m n → ℝ} (hg : ∀ w,0 ≤ g w)
    {H :ℝ} (hH₁ :1 ≤ H) (hH : ∀ x,qZ73 P v x ≤ H) (K :Fin (n + 1) → ℕ) :
    (∑ q :Fin (n + 1),∑ s ∈ Finset.range (K q),((s :ℝ) + q.val) *
      ∑ x,π x * (qZ31 P v x s * qZ83 P v x g q)) ≤
      ((n :ℝ) * H + H^2) * qZ0 P π g := by
  let C := (n :ℝ) * H + H^2
  have hH₀ :0 ≤ H := zero_le_one.trans hH₁
  have hC₀ :0 ≤ C := add_nonneg (mul_nonneg (Nat.cast_nonneg n) hH₀) (sq_nonneg H)
  have hq (q :Fin (n + 1)) :(∑ s ∈ Finset.range (K q),((s :ℝ) + q.val) *
      ∑ x,π x * (qZ31 P v x s * qZ83 P v x g q)) ≤
      C * (∑ x,π x * qZ83 P v x g q) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro x _
    let A := π x * qZ83 P v x g q
    have hA :0 ≤ A := mul_nonneg (hP.1 x).le (qZ271 hP.2.2.1 v x hg q)
    have hsum :(∑ s ∈ Finset.range (K q),((s :ℝ) + q.val) * qZ31 P v x s) ≤ C := by
      have hq' :(q.val :ℝ) ≤ n :=
        Nat.cast_le.mpr (Nat.le_of_lt_succ q.isLt)
      exact (qZ229 hP v x hH₁ hH (K q) q.val).trans
        (add_le_add (mul_le_mul_of_nonneg_right hq' hH₀) le_rfl)
    calc
      _ = (∑ s ∈ Finset.range (K q),((s :ℝ) + q.val) * qZ31 P v x s) * A := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro s _
        dsimp only [A]
        ring
      _ ≤ C * A := mul_le_mul_of_nonneg_right hsum hA
  calc
    _ ≤ ∑ q :Fin (n + 1),C * (∑ x,π x * qZ83 P v x g q) :=
      Finset.sum_le_sum fun q _ => hq q
    _ = C * (∑ q :Fin (n + 1),∑ x,π x * qZ83 P v x g q) := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (firstHitReward_sum_le hP v hg) hC₀
theorem qZ132 {m a b :ℕ} (P :StateKernel m) (ρ :Fin m → ℝ)
    (g :Path m a → Path m b → ℝ) :
    qZ0 P ρ (fun w => g (qZ5 a b w) (qZ6 a b w)) =
      qZ0 P ρ (fun u => qZ0 P (qZ3 (u (Fin.last a))) (g u)) := by
  let e := qZ72 m a b
  calc
    _ = ∑ uz :Path m a × (Fin b → Fin m),
      pathWeight P ρ (e uz) * g (qZ5 a b (e uz)) (qZ6 a b (e uz)) :=
      (Equiv.sum_comp e _).symm
    _ = _ := by
      change _ = ∑ u,pathWeight P ρ u * qZ0 P (qZ3 (u (Fin.last a))) (g u)
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro u _
      rw [qZ30,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      change pathWeight P ρ (qZ72 m a b (u,z)) *
        g (qZ5 a b (qZ72 m a b (u,z)))
          (qZ6 a b (qZ72 m a b (u,z))) = _
      rw [pathWeight_split P ρ (qZ72 m a b (u,z))]
      rw [pathPrefix_join,pathSuffix_join,mul_assoc]
theorem wordExpect_root_congr {m n :ℕ} (P :StateKernel m) (x :Fin m)
    {g h :Path m n → ℝ} (hgh : ∀ w,w 0 = x → g w = h w) :
    qZ0 P (qZ3 x) g = qZ0 P (qZ3 x) h := by
  rw [qZ30,qZ30]
  apply Finset.sum_congr rfl
  intro z _
  rw [hgh (Fin.cons x z) (by rfl)]
theorem qZ221 {m a b :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (f :Path m a → Path m b → ℝ) :
    qZ0 P π (fun w => f (qZ34 (qZ5 a b w)) (qZ6 a b w)) =
      ∑ x,π x * qZ0 P (qZ3 x) (fun u =>
        qZ0 P (qZ3 x) (f u)) := by
  rw [qZ132 P π (fun u z => f (qZ34 u) z)]
  have hrev := qZ121 hP.2.2.2.2.1
    (fun (u :Path m a) => qZ0 P (qZ3 (u 0)) (f u))
  have hhead (w :Path m a) :qZ34 w 0 = w (Fin.last a) := by simp [qZ34]
  simp only [hhead] at hrev
  rw [hrev,qZ43]
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  apply wordExpect_root_congr
  intro u hu
  rw [hu]
theorem qZ252 {m n :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (x :Fin m) (a :ℝ) (g :Path m n → ℝ) :
    (a - qZ0 P (qZ3 x) g)^2 ≤
      qZ0 P (qZ3 x) (fun w => (a - g w)^2) := by
  let μ := qZ0 P (qZ3 x) g
  have hcenter :qZ0 P (qZ3 x) (fun w => g w - μ) = 0 := by
    rw [qZ202,qZ150,qZ54 hP.2.2.2.1 x,one_mul]
    exact sub_self _
  have hnonneg :0 ≤ qZ0 P (qZ3 x) (fun w => (g w - μ)^2) :=
    Finset.sum_nonneg fun w _ => mul_nonneg (qZ21 hP.2.2.1 (qZ35 x) w)
      (sq_nonneg _)
  have he :(fun w => (a - g w)^2) = (fun w =>
      ((a - μ)^2 + (g w - μ)^2) - (g w - μ) * (2 * (a - μ))) := by
    funext w
    ring
  rw [he,qZ202,qZ91,qZ150,qZ54 hP.2.2.2.1 x,
    one_mul,qZ39,hcenter,zero_mul,sub_zero]
  exact le_add_of_nonneg_right hnonneg
theorem qZ143 {a :ℕ → ℝ} (t :ℕ) :
    (a t - a 0)^2 ≤ (t :ℝ) * ∑ s ∈ Finset.range t,(a (s + 1) - a s)^2 := by
  rw [← Finset.sum_range_sub a t]
  simpa only [Finset.card_range] using
    (sq_sum_le_card_mul_sum_sq (s := Finset.range t) (f := fun s => a (s+1) - a s))
theorem windowValue_slice {m N :ℕ} (F :Counts m → ℝ) (w :Fin N → Fin m)
    {a l t n :ℕ} (ha :a + l ≤ N) (ht :t + n ≤ l) :
    qZ22 F (qZ10 w a l ha) t n ht = qZ22 F w (a + t) n (by omega) := by
  unfold qZ22
  rw [qZ48]
theorem firstAnchor_transport {m k :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (v :Fin m) (F :Counts m → ℝ) {H :ℝ}
    (hH₁ :1 ≤ H) (hH : ∀ x,qZ73 P v x ≤ H) :
    (∑ t :Fin (k + 1),qZ0 P π (fun w :Path m (k + (k + 1)) =>
      qZ9 v (qZ10 w 0 (t.val + 1) (by have := t.isLt; omega)) *
        (qZ22 F w t.val (k + 1) (by have := t.isLt; omega) -
          qZ22 F w 0 (k + 1) (by omega))^2)) ≤
      2 * (((k + 1 :ℕ) :ℝ) * H + H^2) * qZ25 k 1 P π F := by
  let n := k + 1
  let W (w :Path m (k + n)) (t :ℕ) :ℝ :=
    if ht :t ≤ n then qZ22 F w t n (by dsimp [n] at *; omega) else 0
  let I (w :Path m (k + n)) (t :ℕ) :ℝ :=
    if ht :t < n then qZ9 v (qZ10 w 0 (t + 1) (by omega)) else 0
  let R (t s :ℕ) :ℝ :=
    qZ0 P π (fun w :Path m (k + n) => I w t * (W w (s+1) - W w s)^2)
  let g :Path m n → ℝ := fun u =>
    (qZ22 F u 1 n (by omega) - qZ22 F u 0 n (by omega))^2
  have hg (w :Path m n) :0 ≤ g w := sq_nonneg _
  have hR (q :Fin (n + 1)) (hq :0 < q.val) (s :ℕ) (hs :s + q.val < n) :
      R (s + q.val) s = ∑ x,π x * (qZ31 P v x s * qZ83 P v x g q) := by
    have hqn :q.val ≤ n := Nat.le_of_lt_succ q.isLt
    have hs₀ :s ≤ n := by omega
    have hs₁ :s+1 ≤ n := by omega
    have hprefix :s+n ≤ k+n := by dsimp [n] at hs ⊢; omega
    let obs (u :Path m (s + n)) := qZ9 v
      (qZ10 u 0 (s + q.val + 1) (by omega)) * g (qZ6 s n u)
    calc
      _ = qZ0 P π (fun w :Path m (k + n) => obs (qZ10 w 0 (s+n+1) (by omega))) := by
        apply congrArg (qZ0 P π)
        funext w
        have hlocal :qZ6 s n (qZ10 w 0 (s+n+1) (by omega)) =
            qZ10 w s (n + 1) (by omega) := by
          unfold qZ6
          rw [qZ48]
          exact qZ53 w (Nat.zero_add s) (by omega) (by omega)
        simp only [I,W,obs,dif_pos hs,dif_pos hs₁,dif_pos hs₀,hlocal,g,
          qZ48,windowValue_slice]
        rw [qZ53 w (Nat.zero_add 0) (by omega) (by omega)]
        rfl
      _ = qZ0 P π obs := qZ52 hP.2.2.2.1 π obs hprefix
      _ = _ := marked_firstHit_law hP hq hqn v g
  have hb (t :ℕ) (ht :t ∈ Finset.range n) :
      qZ0 P π (fun w :Path m (k + n) => I w t * (W w t - W w 0)^2) ≤
        ∑ s ∈ Finset.range t,(t :ℝ) * R t s := by
    have ht' := Finset.mem_range.mp ht
    calc
      _ ≤ qZ0 P π (fun w :Path m (k + n) =>
          I w t * ((∑ s ∈ Finset.range t,(W w (s+1) - W w s)^2) * (t :ℝ))) := by
        apply qZ26 hP.2.2.1 (fun x => (hP.1 x).le)
        intro w
        rw [mul_comm _ (t :ℝ)]
        apply mul_le_mul_of_nonneg_left (qZ143 t)
        simpa only [I,dif_pos ht'] using qZ66 v _
      _ = _ := by
        unfold R qZ0
        simp_rw [Finset.sum_mul,Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro s _
        apply Finset.sum_congr rfl
        intro w _
        ring
  let B (q :Fin (n + 1)) := ∑ s ∈ Finset.range (n - q.val),((s :ℝ) + q.val) *
    ∑ x,π x * (qZ31 P v x s * qZ83 P v x g q)
  have hB (q :Fin (n + 1)) :0 ≤ B q := by
    apply Finset.sum_nonneg
    intro s _
    apply mul_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    exact Finset.sum_nonneg fun x _ => mul_nonneg (hP.1 x).le
      (mul_nonneg (qZ79 hP.2.2.1 v x _) (qZ271 hP.2.2.1 v x hg q))
  calc
    _ = ∑ t ∈ Finset.range n,qZ0 P π (fun w :Path m (k + n) =>
        I w t * (W w t - W w 0)^2) := by
      rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro t _
      have ht :t.val < n := t.isLt
      simp only [I,W,dif_pos ht,dif_pos ht.le,dif_pos (Nat.zero_le n)]
      rfl
    _ ≤ ∑ t ∈ Finset.range n,∑ s ∈ Finset.range t,(t :ℝ) * R t s :=
      Finset.sum_le_sum hb
    _ = ∑ q ∈ Finset.Ico 1 n,∑ s ∈ Finset.range (n-q),((s+q :ℕ) :ℝ) * R (s+q) s :=
      sum_time_shift_triangle n (fun t s => (t :ℝ) * R t s)
    _ = ∑ q ∈ Finset.Ico 1 n,if hq :q < n + 1 then B ⟨q,hq⟩ else 0 := by
      apply Finset.sum_congr rfl
      intro q hq
      obtain ⟨hq₁,hqn⟩ := Finset.mem_Ico.mp hq
      rw [dif_pos (show q < n + 1 by omega)]
      unfold B
      apply Finset.sum_congr rfl
      intro s hs
      have hs' := Finset.mem_range.mp hs
      have hsq :s + q < n := by omega
      have hq' :q < n + 1 := by omega
      have he := hR ⟨q,hq'⟩ (show 0 < q by omega) s hsq
      rw [he,Nat.cast_add]
    _ ≤ ∑ q :Fin (n + 1),B q := by
      rw [Finset.sum_fin_eq_sum_range]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro q hq
        have hqn := (Finset.mem_Ico.mp hq).2
        exact Finset.mem_range.mpr (by omega)
      · intro q hq _
        rw [dif_pos (Finset.mem_range.mp hq)]
        exact hB _
    _ ≤ ((n :ℝ) * H + H^2) * qZ0 P π g :=
      qZ263 hP v hg hH₁ hH (fun q => n - q.val)
    _ = _ := by
      change ((n :ℝ) * H + H^2) * qZ0 P π g =
        2 * ((n :ℝ) * H + H^2) * (qZ0 P π g / 2)
      ring
theorem sum_stationary_firstHitMass {m k :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (v :Fin m) :
    (∑ t :Fin (k + 1),qZ0 P π (qZ9 (n := t.val) v)) =
      qZ0 P π (fun w :Path m k => 1 - qZ7 v w) := by
  calc
    _ = ∑ t :Fin (k + 1),qZ0 P π (fun w :Path m k =>
        qZ9 v (qZ10 w 0 (t.val + 1) (by have := t.isLt; omega))) := by
      apply Finset.sum_congr rfl
      intro t _
      exact (qZ52 hP.2.2.2.1 π (qZ9 v) (Nat.le_of_lt_succ t.isLt)).symm
    _ = _ := by rw [← qZ46]; simp only [qZ134]
theorem firstAnchor_centered {m k :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (v :Fin m) (F :Counts m → ℝ) {H :ℝ}
    (hH₁ :1 ≤ H) (hH : ∀ x,qZ73 P v x ≤ H) :
    qZ0 P π (fun w :Path m k =>
      (1 - qZ7 v w) * (F (occupation w) - qZ80 P v k F)^2) ≤
      4 * (((k + 1 :ℕ) :ℝ) * H + H^2) * qZ25 k 1 P π F +
        2 * qZ0 P π (fun w :Path m k => 1 - qZ7 v w) * qZ29 P v k F := by
  let c := qZ80 P v k F
  let V := qZ29 P v k F
  let A (t :Fin (k + 1)) (w :Path m (k + (k + 1))) :=
    qZ9 v (qZ10 w 0 (t.val + 1) (by have := t.isLt; omega))
  let X (t :Fin (k + 1)) (w :Path m (k + (k + 1))) :=
    qZ22 F w t.val (k + 1) (by have := t.isLt; omega)
  let Y (w :Path m (k + (k + 1))) := qZ22 F w 0 (k + 1) (by omega)
  have hpart (w :Path m (k + (k + 1))) :
      (∑ t,A t w) = 1 - qZ7 v (qZ10 w 0 (k + 1) (by omega)) := by
    have h := qZ134 v (qZ10 w 0 (k + 1) (by omega))
    simp only [qZ48] at h
    rw [qZ53 w (Nat.zero_add 0) (by omega) (by omega)] at h
    exact h
  have hV (t :Fin (k + 1)) :
      qZ0 P π (fun w => A t w * (X t w - c)^2) =
      qZ0 P π (qZ9 (n := t.val) v) * V :=
    first_hit_rooted_count_law hP (by have := t.isLt; omega) v F (fun a => (a - c)^2)
  calc
    _ = qZ0 P π (fun w :Path m (k + (k + 1)) =>
        (∑ t,A t w) * (Y w - c)^2) := by
      simp only [hpart,Y,qZ22]
      symm
      exact qZ52 hP.2.2.2.1 π
        (fun w :Path m k => (1 - qZ7 v w) * (F (occupation w) - c)^2) (by omega)
    _ = ∑ t,qZ0 P π (fun w => A t w * (Y w - c)^2) := by
      simp only [Finset.sum_mul,qZ46]
    _ ≤ ∑ t,(qZ0 P π (fun w => A t w * (X t w - Y w)^2) * 2 +
        qZ0 P π (fun w => A t w * (X t w - c)^2) * 2) := by
      apply Finset.sum_le_sum
      intro t _
      rw [← qZ39,← qZ39,← qZ91]
      apply qZ26 hP.2.2.1 (fun x => (hP.1 x).le)
      intro w
      calc
        _ ≤ A t w * (2 * (X t w - Y w)^2 + 2 * (X t w - c)^2) :=
          mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (2 * X t w - Y w - c)])
            (qZ66 v _)
        _ = _ := by ring
    _ = (∑ t,qZ0 P π (fun w => A t w * (X t w - Y w)^2)) * 2 +
        (qZ0 P π (fun w :Path m k => 1 - qZ7 v w) * V) * 2 := by
      simp only [hV,Finset.sum_add_distrib,← Finset.sum_mul,sum_stationary_firstHitMass hP v]
    _ ≤ _ := by
      have h := firstAnchor_transport (k := k) hP v F hH₁ hH
      change (∑ t,qZ0 P π (fun w => A t w * (X t w - Y w)^2)) ≤ _ at h
      nlinarith only [h]
theorem anchor_present_mass_le_one {m k :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (v :Fin m) :
    qZ0 P π (fun w :Path m k => 1 - qZ7 v w) ≤ 1 := by
  calc
    _ ≤ qZ0 P π (fun _ :Path m k => 1) :=
      qZ26 hP.2.2.1 (fun x => (hP.1 x).le) fun w =>
        sub_le_self _ (qZ67 v w)
    _ = 1 := qZ120 hP
theorem variance_of_anchor_estimates {m k :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hm :2 ≤ m) (hP :ReversibleKernel P π) (F :Counts m → ℝ)
    {H :ℝ} (hH₁ :1 ≤ H)
    (hHit : ∀ v ∈ qZ20 π,∀ x,qZ73 P v x ≤ H)
    (hcenter : ∀ c :ℝ,windowVariance (k + 1) P π F ≤
      qZ0 P π (fun w :Path m k => (F (occupation w) - c)^2))
    (hNoAnchor : ∀ v ∈ qZ20 π,
      qZ0 P π (fun w :Path m k =>
        qZ7 v w * (F (occupation w) - qZ80 P v k F)^2) ≤
        (60 * H^2 + 4 * (k :ℝ) * H) * qZ25 k 1 P π F)
    (hEndpoint :(∑ v ∈ qZ20 π,qZ70 π v * qZ29 P v k F) ≤
      (64 * (((k + 1 :ℕ) :ℝ)) * H + 48 * (((k + 1 :ℕ) :ℝ))) * qZ25 k 1 P π F) :
    windowVariance (k + 1) P π F ≤
      (64 * H^2 + 136 * (((k + 1 :ℕ) :ℝ)) * H + 96 * (((k + 1 :ℕ) :ℝ))) *
        qZ25 k 1 P π F := by
  let D := qZ25 k 1 P π F
  let n := ((k + 1 :ℕ) :ℝ)
  let A := qZ20 π
  let w := qZ70 π
  let C := (64 * H^2 + 8 * n * H) * D
  have hD :0 ≤ D := by
    unfold D qZ25
    exact div_nonneg (Finset.sum_nonneg fun u _ =>
      mul_nonneg (qZ21 hP.2.2.1 (fun x => (hP.1 x).le) u) (sq_nonneg _))
      (by norm_num)
  have hsingle (v :Fin m) (hv :v ∈ A) :
      windowVariance (k + 1) P π F ≤ C + 2 * qZ29 P v k F := by
    let c := qZ80 P v k F
    let V := qZ29 P v k F
    let p := qZ0 P π (fun u :Path m k => 1 - qZ7 v u)
    have hsplit :qZ0 P π (fun u :Path m k => (F (occupation u) - c)^2) =
        qZ0 P π (fun u :Path m k => qZ7 v u * (F (occupation u) - c)^2) +
          qZ0 P π (fun u :Path m k => (1 - qZ7 v u) * (F (occupation u) - c)^2) := by
      rw [← qZ91]
      apply congrArg (qZ0 P π)
      funext u
      ring
    have hcentered := firstAnchor_centered (k := k) hP v F hH₁ (hHit v hv)
    have hcombine := (hcenter c).trans (le_of_eq hsplit)
    have h := hcombine.trans (add_le_add (hNoAnchor v hv) hcentered)
    change windowVariance (k + 1) P π F ≤
      (60 * H^2 + 4 * (k :ℝ) * H) * D + (4 * (n * H + H^2) * D + 2 * p * V) at h
    have hp := anchor_present_mass_le_one (k := k) hP v
    have hV := rootedCountVariance_nonneg hP.2.2.1 v k F
    have hpV :p * V ≤ V := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hp hV
    have hkn :(k :ℝ) ≤ n := Nat.cast_le.mpr (Nat.le_succ k)
    have hH₀ := zero_le_one.trans hH₁
    have hkD := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hkn hH₀) hD
    change windowVariance (k + 1) P π F ≤ (64 * H^2 + 8 * n * H) * D + 2 * V
    nlinarith only [h,hpV,hkD]
  calc
    _ = ∑ v ∈ A,w v * windowVariance (k + 1) P π F := by
      rw [← Finset.sum_mul]
      change _ = (∑ v ∈ qZ20 π,qZ70 π v) * _
      rw [sum_anchorMass hm hP,one_mul]
    _ ≤ ∑ v ∈ A,w v * (C + 2 * qZ29 P v k F) :=
      Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (hsingle v hv) (anchorMass_nonneg hm hP v)
    _ = C + 2 * (∑ v ∈ A,w v * qZ29 P v k F) := by
      simp_rw [mul_add,mul_left_comm (w _) 2,Finset.sum_add_distrib]
      rw [← Finset.sum_mul,← Finset.mul_sum]
      change (∑ v ∈ qZ20 π,qZ70 π v) * C +
        2 * (∑ v ∈ A,w v * qZ29 P v k F) = _
      rw [sum_anchorMass hm hP,one_mul]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hEndpoint (show (0 :ℝ) ≤ 2 by norm_num)
      change C + 2 * (∑ v ∈ A,w v * qZ29 P v k F) ≤
        (64 * H^2 + 136 * n * H + 96 * n) * D
      dsimp only [C]
      nlinarith only [h]
theorem qZ49 {m n :ℕ} (P :StateKernel m) (ρ :Fin m → ℝ)
    (a :ℝ) (g :Path m n → ℝ) :
    qZ0 P ρ (fun w => a * g w) = a * qZ0 P ρ g := by
  unfold qZ0
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun w _ => mul_left_comm (pathWeight P ρ w) a (g w)
noncomputable def qZ159 {m :ℕ} (P :StateKernel m) (π :Fin m → ℝ) (v :Fin m)
    (k :ℕ) (F :Counts m → ℝ) (c :ℝ) :ℝ :=
  qZ0 P π (fun w :Path m (k + 1) =>
    qZ9 v w * (qZ22 F w 1 (k + 1) (by omega) - c)^2)
noncomputable def exitTransport {m :ℕ} (P :StateKernel m) (π :Fin m → ℝ) (v :Fin m)
    (k :ℕ) (F :Counts m → ℝ) :ℝ :=
  qZ0 P π (fun w :Path m (k + 1 + k) =>
    qZ9 v (qZ5 (k + 1) k w) *
      (qZ22 F (qZ5 (k + 1) k w) 1 (k + 1) (by omega) -
        F (occupation (qZ6 (k + 1) k w)))^2)
theorem exitMoment_le_exitTransport {m k :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (v :Fin m) (F :Counts m → ℝ) :
    qZ159 P π v k F (qZ80 P v k F) ≤ exitTransport P π v k F := by
  let G (u :Path m (k + 1)) (z :Path m k) :=
    qZ9 v u * (qZ22 F u 1 (k + 1) (by omega) - F (occupation z))^2
  unfold qZ159 exitTransport
  rw [qZ132 P π G]
  apply qZ26 hP.2.2.1 (fun x => (hP.1 x).le)
  intro u
  dsimp only [G]
  rw [qZ49]
  by_cases hu :u (Fin.last (k + 1)) = v
  · rw [hu]
    exact mul_le_mul_of_nonneg_left
      (qZ252 hP v _ (fun z :Path m k => F (occupation z)))
      (qZ66 v u)
  · have hz :qZ9 v u = 0 := by
      unfold qZ9
      exact if_neg fun h => hu h.2
    rw [hz,zero_mul,zero_mul]
theorem marked_firstHit_le_stationary {m s q n :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (hqn :q ≤ n)
    (v :Fin m) {g :Path m n → ℝ} (hg : ∀ w,0 ≤ g w) :
    qZ0 P π (fun w :Path m (s + n) =>
      qZ9 v (qZ10 w 0 (s + q + 1) (by omega)) * g (qZ6 s n w)) ≤
      qZ0 P π (fun w :Path m n =>
        qZ9 v (qZ10 w 0 (q + 1) (by omega)) * g w) := by
  let obs (w :Path m n) := qZ9 v (qZ10 w 0 (q + 1) (by omega)) * g w
  calc
    _ ≤ qZ0 P π (fun w :Path m (s + n) => obs (qZ6 s n w)) := by
      apply qZ26 hP.2.2.1 (fun x => (hP.1 x).le)
      intro w
      rw [qZ181 hqn,mul_assoc]
      exact mul_le_of_le_one_left
        (mul_nonneg (qZ66 v _) (hg (qZ6 s n w)))
        (qZ266 v _)
    _ = _ := qZ92 hP obs le_rfl
theorem qZ125 {m N a b :ℕ} (v :Fin m) (w :Fin N → Fin m)
    (h :a = b) (ha :a + 1 ≤ N) (hb :b + 1 ≤ N) :
    qZ9 (n := a) v (qZ10 w 0 (a + 1) (by omega)) =
      qZ9 (n := b) v (qZ10 w 0 (b + 1) (by omega)) := by
  subst b
  rfl
theorem marked_firstHit_le_at {m N s t n :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (hst :s ≤ t) (ht :t ≤ s + n) (hN :s + n ≤ N)
    (v :Fin m) {g :Path m n → ℝ} (hg : ∀ w,0 ≤ g w) :
    qZ0 P π (fun w :Path m N =>
      qZ9 v (qZ10 w 0 (t + 1) (by omega)) * g (qZ10 w s (n + 1) (by omega))) ≤
      qZ0 P π (fun w :Path m n =>
        qZ9 v (qZ10 w 0 (t - s + 1) (by omega)) * g w) := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le hst
  have hq :(s + q) - s = q := Nat.add_sub_cancel_left s q
  let obs (w :Path m (s + n)) :=
    qZ9 v (qZ10 w 0 (s + q + 1) (by omega)) * g (qZ6 s n w)
  have h :qZ0 P π (fun w :Path m N =>
        qZ9 v (qZ10 w 0 (s + q + 1) (by omega)) * g (qZ10 w s (n + 1) (by omega))) =
      qZ0 P π obs := by
    rw [← qZ52 hP.2.2.2.1 π obs hN]
    apply congrArg (qZ0 P π)
    funext w
    simp only [obs,qZ6,qZ48]
    rw [qZ53 w (Nat.zero_add 0) (by omega) (by omega),
      qZ53 w (Nat.zero_add s) (by omega) (by omega)]
  rw [h]
  have hq' :q ≤ n := by omega
  refine (marked_firstHit_le_stationary (s := s) hP hq' v hg).trans_eq ?_
  apply congrArg (qZ0 P π)
  funext w
  exact congrArg (· * g w) (qZ125 v w hq.symm (by omega) (by omega))
theorem exitTransport_le_shifts {m k :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (v :Fin m) (F :Counts m → ℝ) :
    exitTransport P π v k F ≤ 2 * (k :ℝ) * qZ25 k 1 P π F := by
  let n := k + 1
  let N := n + k
  let W (w :Path m N) (t :ℕ) :=
    if ht :t ≤ n then qZ22 F w t n (by dsimp [n,N] at *; omega) else 0
  let I (w :Path m N) := qZ9 v (qZ5 n k w)
  let g :Path m n → ℝ := fun u =>
    (qZ22 F u 1 n (by omega) - qZ22 F u 0 n (by omega))^2
  have hg (u :Path m n) :0 ≤ g u := sq_nonneg _
  let L (q :Fin (n + 1)) :ℝ := qZ0 P π (fun u :Path m n =>
    qZ9 v (qZ10 u 0 (q.val + 1) (by have := q.isLt; omega)) * g u)
  have hL (q :Fin (n + 1)) :0 ≤ L q :=
    Finset.sum_nonneg fun u _ => mul_nonneg (qZ21 hP.2.2.1 (fun x => (hP.1 x).le) u)
      (mul_nonneg (qZ66 v _) (hg u))
  have hmarked (j :Fin k) :
      qZ0 P π (fun w :Path m N => I w * (W w (j.val+2) - W w (j.val+1))^2) ≤
        L j.rev.succ.castSucc := by
    have hj := j.isLt
    have hs :j.val+1+n ≤ N := by dsimp [N]; omega
    have hn₁ :j.val+1 ≤ n := by dsimp [n]; omega
    have hn₂ :j.val+2 ≤ n := by dsimp [n]; omega
    have h := marked_firstHit_le_at (s := j.val+1) (t := n) (N := N)
      hP hn₁ (by omega) hs v hg
    have hl :(j.rev.succ.castSucc :Fin (n+1)).val = n - (j.val+1) := by
      simp only [Fin.val_castSucc,Fin.val_succ,Fin.val_rev]
      dsimp [n]
      omega
    change _ ≤ qZ0 P π (fun u :Path m n =>
      qZ9 v (qZ10 u 0 (j.rev.succ.castSucc.val + 1) (by
        have := j.rev.succ.castSucc.isLt
        omega)) * g u)
    have hr :qZ0 P π (fun u :Path m n =>
        qZ9 v (qZ10 u 0 (j.rev.succ.castSucc.val + 1) (by
          have := j.rev.succ.castSucc.isLt
          omega)) * g u) =
      qZ0 P π (fun u :Path m n =>
        qZ9 v (qZ10 u 0 (n - (j.val+1) + 1) (by omega)) * g u) := by
      apply congrArg (qZ0 P π)
      funext u
      exact congrArg (· * g u)
        (qZ125 v u hl (by have := j.rev.succ.castSucc.isLt; omega) (by omega))
    rw [hr]
    refine le_trans (le_of_eq ?_) h
    apply congrArg (qZ0 P π)
    funext w
    simp only [I,qZ5,g,W,dif_pos hn₁,dif_pos hn₂,windowValue_slice]
  have hsum :(∑ j :Fin k,L j.rev.succ.castSucc) ≤ qZ0 P π g := by
    calc
      _ = ∑ j :Fin k,L j.succ.castSucc :=
        Equiv.sum_comp (Fin.revPerm (n := k)) (fun j => L j.succ.castSucc)
      _ ≤ ∑ q :Fin (n + 1),L q := by
        rw [Fin.sum_univ_castSucc (f := L),Fin.sum_univ_succ (f := fun j :Fin n => L j.castSucc)]
        exact (le_add_of_nonneg_left (hL _)).trans (le_add_of_nonneg_right (hL _))
      _ ≤ _ := by
        unfold L
        rw [← qZ46]
        apply qZ26 hP.2.2.1 (fun x => (hP.1 x).le)
        intro u
        rw [← Finset.sum_mul]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (qZ174 v u) (hg u)
  calc
    _ = qZ0 P π (fun w :Path m N => I w * (W w n - W w 1)^2) := by
      apply congrArg (qZ0 P π)
      funext w
      have hn₁ :1 ≤ n := Nat.succ_pos _
      simp only [I,W,dif_pos le_rfl,dif_pos hn₁,qZ5,qZ6,qZ48,
        qZ22]
      rw [qZ53 w (Nat.zero_add 1) (by omega) (by omega)]
      ring
    _ ≤ qZ0 P π (fun w :Path m N =>
        I w * ((k :ℝ) * ∑ j :Fin k,(W w (j.val+2) - W w (j.val+1))^2)) := by
      apply qZ26 hP.2.2.1 (fun x => (hP.1 x).le)
      intro w
      apply mul_le_mul_of_nonneg_left _ (qZ66 v _)
      rw [Fin.sum_univ_eq_sum_range (fun i :ℕ => (W w (i+2) - W w (i+1))^2)]
      exact qZ143 (a := fun t => W w (t+1)) k
    _ = (k :ℝ) * ∑ j :Fin k,qZ0 P π (fun w :Path m N =>
        I w * (W w (j.val+2) - W w (j.val+1))^2) := by
      have he (w :Path m N) :
          I w * ((k :ℝ) * ∑ j :Fin k,(W w (j.val+2) - W w (j.val+1))^2) =
            (k :ℝ) * ∑ j :Fin k,I w * (W w (j.val+2) - W w (j.val+1))^2 := by
        rw [← Finset.mul_sum,mul_left_comm]
      simp only [he,qZ49,qZ46]
    _ ≤ (k :ℝ) * qZ0 P π g :=
      mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun j _ => hmarked j).trans hsum) (Nat.cast_nonneg k)
    _ = _ := by
      change (k :ℝ) * qZ0 P π g = 2 * (k :ℝ) * (qZ0 P π g / 2)
      ring
theorem exitMoment_centered_le {m k :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (v :Fin m) (F :Counts m → ℝ) :
    qZ159 P π v k F (qZ80 P v k F) ≤ 2 * (k :ℝ) * qZ25 k 1 P π F :=
  (exitMoment_le_exitTransport hP v F).trans (exitTransport_le_shifts hP v F)
theorem tailMass_mul_le_hitMean {m :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (v x :Fin m) (j :ℕ) :
    ((j :ℝ) + 1) * qZ31 P v x j ≤ qZ73 P v x := by
  calc
    _ = ∑ i ∈ Finset.range (j+1),qZ31 P v x j := by
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    _ ≤ qZ28 P v x (j+1) :=
      Finset.sum_le_sum fun i hi => qZ188 hP v x (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    _ ≤ _ := qZ60 hP v x (j+1)
theorem tailMass_le_geometric_ceil {m :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (v :Fin m) {H :ℝ} (hH₁ :1 ≤ H)
    (hH : ∀ x,qZ73 P v x ≤ H) (x :Fin m) (j :ℕ) :
    qZ31 P v x j ≤ (1 / 2 :ℝ) ^ (j / ⌈2 * H⌉₊) := by
  let B := ⌈2 * H⌉₊
  have hB :2 * H ≤ (B :ℝ) := Nat.le_ceil _
  have hBpos :(0 :ℝ) < (B :ℝ) + 1 := by positivity
  have hstep (y :Fin m) :qZ31 P v y B ≤ 1 / 2 := by
    apply le_of_mul_le_mul_left _ hBpos
    calc
      _ ≤ H := (tailMass_mul_le_hitMean hP v y B).trans (hH y)
      _ ≤ _ := by linarith only [hB]
  exact (qZ188 hP v x (Nat.div_mul_le_self j B)).trans
    (tailMass_mul_bound hP v B (by norm_num :(0 :ℝ) ≤ 1 / 2) hstep x (j / B))
theorem geometric_blocks_tsum {B :ℕ} (hB :0 < B) {c :ℝ} (hc₀ :0 ≤ c) (hc₁ :c < 1) :
    (∑' j :ℕ,c ^ (j / B)) = (B :ℝ) * (1 - c)⁻¹ := by
  let :NeZero B := ⟨hB.ne'⟩
  let e := Nat.divModEquiv B
  let g :ℕ × Fin B → ℝ := fun p => c ^ p.1
  have hg :Summable g := e.summable_iff.mp (qZ123 hB hc₀ hc₁)
  calc
    _ = ∑' p :ℕ × Fin B,g p := e.tsum_eq g
    _ = ∑' n :ℕ,∑' i :Fin B,g (n,i) := hg.tsum_prod
    _ = _ := by
      simp only [g,tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
        nsmul_eq_mul,tsum_mul_left,tsum_geometric_of_lt_one hc₀ hc₁]
theorem half_geometric_blocks_sum_le (K :ℕ) {H :ℝ} (hH₁ :1 ≤ H) :
    (∑ j ∈ Finset.range K,(1 / 2 :ℝ) ^ (j / ⌈2 * H⌉₊)) ≤ 4 * H + 2 := by
  let B := ⌈2 * H⌉₊
  have hH₀ :0 ≤ 2 * H := by linarith only [hH₁]
  have hB₀ :0 < B := Nat.ceil_pos.mpr (by linarith only [hH₁])
  have hB₁ :(B :ℝ) < 2 * H + 1 := Nat.ceil_lt_add_one hH₀
  have hc₀ :(0 :ℝ) ≤ 1 / 2 := by norm_num
  have hc₁ :(1 / 2 :ℝ) < 1 := by norm_num
  calc
    _ ≤ ∑' j :ℕ,(1 / 2 :ℝ) ^ (j / B) :=
      (qZ123 hB₀ hc₀ hc₁).sum_le_tsum _ fun _ _ => pow_nonneg hc₀ _
    _ = 2 * (B :ℝ) := by rw [geometric_blocks_tsum hB₀ hc₀ hc₁]; norm_num; ring
    _ ≤ _ := by linarith only [hB₁]
def qZ113 {m n :ℕ} (v :Fin m) (w :Path m n) (j p :Fin (n + 1)) :Prop :=
  j ≤ p ∧ p.val < n ∧ w j = v ∧ w p = v ∧ ∀ i,p < i → w i ≠ v
noncomputable def qZ33 {m n :ℕ} (v :Fin m) (w :Path m n) (j p :Fin (n + 1)) :ℝ := by
  classical
  exact if qZ113 v w j p then 1 else 0
theorem terminalMark_unique {m n :ℕ} (w :Path m n) (j :Fin (n + 1))
    {v v' :Fin m} {p p' :Fin (n + 1)} (h :qZ113 v w j p)
    (h' :qZ113 v' w j p') :v = v' ∧ p = p' := by
  obtain ⟨_,_,hj,hp,hmax⟩ := h
  obtain ⟨_,_,hj',hp',hmax'⟩ := h'
  have hv :v = v' := hj.symm.trans hj'
  rw [← hv] at hp' hmax'
  refine ⟨hv,le_antisymm ?_ ?_⟩
  · exact le_of_not_gt fun hlt => hmax' p hlt hp
  · exact le_of_not_gt fun hlt => hmax p' hlt hp'
theorem qZ204 {m n :ℕ} (v :Fin m) (w :Path m n) (j p :Fin (n + 1)) :
    0 ≤ qZ33 v w j p := by
  unfold qZ33
  split <;> norm_num
theorem sum_terminalMarkScore_le_one {m n :ℕ} (A :Finset (Fin m))
    (w :Path m n) (j :Fin (n + 1)) :
    (∑ v ∈ A,∑ p :Fin (n + 1),qZ33 v w j p) ≤ 1 := by
  classical
  by_cases h : ∃ v ∈ A,∃ p,qZ113 v w j p
  · obtain ⟨v,hv,p,hp⟩ := h
    rw [Finset.sum_eq_single v]
    · rw [Finset.sum_eq_single p]
      · simp only [qZ33,if_pos hp,le_rfl]
      · intro p' _ hne
        exact if_neg fun hp' => hne (terminalMark_unique w j hp' hp).2
      · simp
    · intro v' _ hne
      apply Finset.sum_eq_zero
      intro p' _
      exact if_neg fun hp' => hne (terminalMark_unique w j hp' hp).1
    · exact fun h => (h hv).elim
  · have hnone v (hv :v ∈ A) (p :Fin (n+1)) : ¬ qZ113 v w j p :=
      fun hp => h ⟨v,hv,p,hp⟩
    have hz :(∑ v ∈ A,∑ p :Fin (n+1),qZ33 v w j p) = 0 := by
      apply Finset.sum_eq_zero
      intro v hv
      apply Finset.sum_eq_zero
      intro p _
      unfold qZ33
      rw [if_neg (hnone v hv p)]
    rw [hz]
    exact zero_le_one
theorem terminalMark_endpoint_ne {m n :ℕ} {v :Fin m} {w :Path m n} {j p :Fin (n+1)}
    (h :qZ113 v w j p) :w (Fin.last n) ≠ v :=
  h.2.2.2.2 _ h.2.1
theorem terminal_marked_charge_le {m n :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (A :Finset (Fin m)) {H :ℝ}
    (hH₁ :1 ≤ H) (hHit : ∀ v ∈ A,∀ x,qZ73 P v x ≤ H)
    (j :Fin (n+1)) {g :Path m n → ℝ} (hg : ∀ w,0 ≤ g w) :
    (∑ v ∈ A,∑ p :Fin (n+1),
      qZ0 P π (fun w :Path m (n + j.val) =>
        (qZ33 v (qZ5 n j.val w) j p * g (qZ5 n j.val w)) *
          qZ7 v (Fin.tail (qZ6 n j.val w)))) ≤
      (1 / 2 :ℝ) ^ (j.val / ⌈2 * H⌉₊) * qZ0 P π g := by
  classical
  let c := (1 / 2 :ℝ) ^ (j.val / ⌈2 * H⌉₊)
  have hc :0 ≤ c := pow_nonneg (by norm_num) _
  have hterm (v :Fin m) (hv :v ∈ A) (p :Fin (n+1)) :
      qZ0 P π (fun w :Path m (n + j.val) =>
        (qZ33 v (qZ5 n j.val w) j p * g (qZ5 n j.val w)) *
          qZ7 v (Fin.tail (qZ6 n j.val w))) ≤
        qZ0 P π (fun u :Path m n => (qZ33 v u j p * g u) * c) := by
    rw [qZ82 P π (fun u => qZ33 v u j p * g u)
      (fun z :Path m j.val => qZ7 v (Fin.tail z))]
    apply qZ26 hP.2.2.1 (fun x => (hP.1 x).le)
    intro u
    by_cases h :qZ113 v u j p
    · rw [qZ173 P v _ (terminalMark_endpoint_ne h)]
      exact mul_le_mul_of_nonneg_left (tailMass_le_geometric_ceil hP v hH₁ (hHit v hv) _ _)
        (mul_nonneg (qZ204 v u j p) (hg u))
    · simp only [qZ33,if_neg h,zero_mul,le_rfl]
  calc
    _ ≤ ∑ v ∈ A,∑ p :Fin (n+1),qZ0 P π
        (fun u :Path m n => (qZ33 v u j p * g u) * c) :=
      Finset.sum_le_sum fun v hv => Finset.sum_le_sum fun p _ => hterm v hv p
    _ = qZ0 P π (fun u :Path m n =>
        (∑ v ∈ A,∑ p :Fin (n+1),qZ33 v u j p) * (g u * c)) := by
      simp_rw [← qZ46]
      rw [← qZ81]
      apply congrArg (qZ0 P π)
      funext u
      simp only [Finset.sum_mul,mul_assoc]
    _ ≤ qZ0 P π (fun u :Path m n => g u * c) := by
      apply qZ26 hP.2.2.1 (fun x => (hP.1 x).le)
      intro u
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (sum_terminalMarkScore_le_one A u j) (mul_nonneg (hg u) hc)
    _ = _ := by rw [qZ39,mul_comm]
theorem qZ254 {m n :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (A :Finset (Fin m)) {H :ℝ}
    (hH₁ :1 ≤ H) (hHit : ∀ v ∈ A,∀ x,qZ73 P v x ≤ H)
    {g :Path m n → ℝ} (hg : ∀ w,0 ≤ g w) :
    (∑ j :Fin (n+1),∑ v ∈ A,∑ p :Fin (n+1),
      qZ0 P π (fun w :Path m (n+j.val) =>
        (qZ33 v (qZ5 n j.val w) j p * g (qZ5 n j.val w)) *
          qZ7 v (Fin.tail (qZ6 n j.val w)))) ≤
      (4*H+2) * qZ0 P π g := by
  let c (j :ℕ) := (1 / 2 :ℝ) ^ (j / ⌈2 * H⌉₊)
  have hc :(∑ j :Fin (n+1),c j.val) ≤ 4*H+2 := by
    rw [Fin.sum_univ_eq_sum_range c]
    exact half_geometric_blocks_sum_le _ hH₁
  have hp :0 ≤ qZ0 P π g :=
    Finset.sum_nonneg fun w _ =>
      mul_nonneg (qZ21 hP.2.2.1 (fun x => (hP.1 x).le) w) (hg w)
  calc
    _ ≤ ∑ j :Fin (n+1),c j.val * qZ0 P π g :=
      Finset.sum_le_sum fun j _ => terminal_marked_charge_le hP A hH₁ hHit j hg
    _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hc hp
def qZ41 {m n :ℕ} (v :Fin m) (w :Path m n) :ℝ :=
  ∑ i :Fin n,if w i.succ = v then 1 else 0
theorem sum_futureAnchorVisits_le {m n :ℕ} (A :Finset (Fin m)) (w :Path m n) :
    (∑ v ∈ A,qZ41 v w) ≤ n := by
  unfold qZ41
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _i :Fin n,(1 :ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      rw [Finset.sum_ite_eq]
      split <;> norm_num
    _ = _ := by simp
theorem sum_complete_palm_charges_le {m n :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (A :Finset (Fin m)) {g :Path m n → ℝ} (hg : ∀ w,0 ≤ g w) :
    (∑ v ∈ A,qZ0 P π (fun w => qZ41 v w * g w)) ≤
      (n :ℝ) * qZ0 P π g := by
  rw [← qZ81,← qZ49]
  apply qZ26 hP.2.2.1 (fun x => (hP.1 x).le)
  intro w
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (sum_futureAnchorVisits_le A w) (hg w)
theorem qZ268 {m :ℕ} (π C :Fin m → ℝ) :
    (∑ v ∈ qZ20 π,qZ70 π v * C v) =
      (∑ v ∈ qZ20 π,π v * C v) / qZ189 π := by
  unfold qZ70
  simp only [div_mul_eq_mul_div,Finset.sum_div]
theorem qZ211 {m :ℕ} (hm :2 ≤ m) {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) {t :ℝ} (ht :0 ≤ t) :
    t / qZ189 π ≤ 2 * t := by
  have hα := qZ141 hm hP
  apply (div_le_iff₀ ((by norm_num :(0 :ℝ) < 1/2).trans hα)).2
  have h := mul_le_mul_of_nonneg_right (show (1 :ℝ) ≤ 2 * qZ189 π by linarith only [hα]) ht
  calc
    t = 1 * t := (one_mul _).symm
    _ ≤ (2 * qZ189 π) * t := h
    _ = _ := by ring
theorem qZ249 {m n :ℕ} (hm :2 ≤ m) {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) {H :ℝ} (hH :0 ≤ H)
    {g :Path m n → ℝ} (hg : ∀ w,0 ≤ g w) (C :Fin m → ℝ)
    (hC : ∀ v ∈ qZ20 π,π v * C v ≤
      4 * (H+1) * qZ0 P π (fun w => qZ41 v w * g w)) :
    (∑ v ∈ qZ20 π,qZ70 π v * C v) ≤
      8 * (H+1) * (n :ℝ) * qZ0 P π g := by
  have hα := qZ141 hm hP
  have hg₀ :0 ≤ qZ0 P π g :=
    Finset.sum_nonneg fun w _ =>
      mul_nonneg (qZ21 hP.2.2.1 (fun x => (hP.1 x).le) w) (hg w)
  have h₁ :0 ≤ 4 * (H+1) := mul_nonneg (by norm_num) (add_nonneg hH zero_le_one)
  rw [qZ268]
  calc
    _ ≤ (4 * (H+1) * ((n :ℝ) * qZ0 P π g)) / qZ189 π := by
      apply div_le_div_of_nonneg_right _ (by linarith only [hα])
      calc
        _ ≤ ∑ v ∈ qZ20 π,4 * (H+1) *
          qZ0 P π (fun w => qZ41 v w * g w) := Finset.sum_le_sum hC
        _ ≤ _ := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (sum_complete_palm_charges_le hP (qZ20 π) hg) h₁
    _ ≤ 2 * (4 * (H+1) * ((n :ℝ) * qZ0 P π g)) :=
      qZ211 hm hP (mul_nonneg h₁ (mul_nonneg (Nat.cast_nonneg n) hg₀))
    _ = _ := by ring
theorem qZ213 {m n :ℕ} (hm :2 ≤ m)
    {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) {H :ℝ} (hH₁ :1 ≤ H)
    (hHit : ∀ v ∈ qZ20 π,∀ x,qZ73 P v x ≤ H)
    {g :Path m n → ℝ} (hg : ∀ w,0 ≤ g w) (T :Fin m → ℝ)
    (hT : ∀ v ∈ qZ20 π,π v * T v ≤
      (n :ℝ) * ∑ j :Fin (n+1),∑ p :Fin (n+1),
        qZ0 P π (fun w :Path m (n+j.val) =>
          (qZ33 v (qZ5 n j.val w) j p * g (qZ5 n j.val w)) *
            qZ7 v (Fin.tail (qZ6 n j.val w)))) :
    (∑ v ∈ qZ20 π,qZ70 π v * T v) ≤ (8 * (n :ℝ) * H + 4 * (n :ℝ)) * qZ0 P π g := by
  have hα := qZ141 hm hP
  have hg₀ :0 ≤ qZ0 P π g :=
    Finset.sum_nonneg fun w _ =>
      mul_nonneg (qZ21 hP.2.2.1 (fun x => (hP.1 x).le) w) (hg w)
  rw [qZ268]
  calc
    _ ≤ ((n :ℝ) * ((4*H+2) * qZ0 P π g)) / qZ189 π := by
      apply div_le_div_of_nonneg_right _ (by linarith only [hα])
      refine (Finset.sum_le_sum hT).trans ?_
      rw [← Finset.mul_sum,Finset.sum_comm (s := qZ20 π)]
      exact mul_le_mul_of_nonneg_left (qZ254 hP (qZ20 π) hH₁ hHit hg)
        (Nat.cast_nonneg n)
    _ ≤ 2 * ((n :ℝ) * ((4*H+2) * qZ0 P π g)) :=
      qZ211 hm hP (mul_nonneg (Nat.cast_nonneg n)
        (mul_nonneg (by linarith only [hH₁]) hg₀))
    _ = _ := by ring
theorem qZ200 {m k :ℕ} (hm :2 ≤ m)
    {P :StateKernel m} {π :Fin m → ℝ} (hP :ReversibleKernel P π)
    (F :Counts m → ℝ) (H :ℝ) (C T :Fin m → ℝ)
    (hDel : ∀ v ∈ qZ20 π,qZ29 P v k F ≤ 2 * (C v + T v))
    (hC :(∑ v ∈ qZ20 π,qZ70 π v * C v) ≤
      16 * (k+1 :ℕ) * (H+1) * qZ25 k 1 P π F)
    (hT :(∑ v ∈ qZ20 π,qZ70 π v * T v) ≤
      (16 * (k+1 :ℕ) * H + 8 * (k+1 :ℕ)) * qZ25 k 1 P π F) :
    (∑ v ∈ qZ20 π,qZ70 π v * qZ29 P v k F) ≤
      (64 * (k+1 :ℕ) * H + 48 * (k+1 :ℕ)) * qZ25 k 1 P π F := by
  calc
    _ ≤ ∑ v ∈ qZ20 π,qZ70 π v * (2 * (C v + T v)) :=
      Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (hDel v hv)
        (anchorMass_nonneg hm hP v)
    _ = 2 * ((∑ v ∈ qZ20 π,qZ70 π v * C v) +
        (∑ v ∈ qZ20 π,qZ70 π v * T v)) := by
      simp only [Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro v _
      ring
    _ ≤ _ := by linarith only [hC,hT]
theorem centered_noAnchor_of_affine {m k :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (v :Fin m) (F :Counts m → ℝ) {H :ℝ} (hH :0 ≤ H)
    (hAffine : ∀ c :ℝ,qZ0 P π (fun u :Path m k =>
      qZ7 v u * (F (occupation u) - c)^2) ≤
      60 * H^2 * qZ25 k 1 P π F + 2 * H * qZ159 P π v k F c) :
    qZ0 P π (fun u :Path m k =>
      qZ7 v u * (F (occupation u) - qZ80 P v k F)^2) ≤
      (60 * H^2 + 4 * (k :ℝ) * H) * qZ25 k 1 P π F := by
  have h := hAffine (qZ80 P v k F)
  have hb := mul_le_mul_of_nonneg_left (exitMoment_centered_le (k := k) hP v F)
    (mul_nonneg (by norm_num :(0 :ℝ) ≤ 2) hH)
  nlinarith only [h,hb]
theorem qZ180 {m k :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hm :2 ≤ m) (hP :ReversibleKernel P π) (F :Counts m → ℝ)
    {H :ℝ} (hH₁ :1 ≤ H)
    (hHit : ∀ v ∈ qZ20 π,∀ x,qZ73 P v x ≤ H)
    (hcenter : ∀ c :ℝ,windowVariance (k + 1) P π F ≤
      qZ0 P π (fun w :Path m k => (F (occupation w) - c)^2))
    (hAffine : ∀ v ∈ qZ20 π,∀ c :ℝ,
      qZ0 P π (fun u :Path m k => qZ7 v u * (F (occupation u) - c)^2) ≤
        60 * H^2 * qZ25 k 1 P π F + 2 * H * qZ159 P π v k F c)
    (hEndpoint :(∑ v ∈ qZ20 π,qZ70 π v * qZ29 P v k F) ≤
      (64 * (((k + 1 :ℕ) :ℝ)) * H + 48 * (((k + 1 :ℕ) :ℝ))) * qZ25 k 1 P π F) :
    windowVariance (k + 1) P π F ≤
      (64 * H^2 + 136 * (((k + 1 :ℕ) :ℝ)) * H + 96 * (((k + 1 :ℕ) :ℝ))) *
        qZ25 k 1 P π F :=
  variance_of_anchor_estimates hm hP F hH₁ hHit hcenter
    (fun v hv => centered_noAnchor_of_affine hP v F (zero_le_one.trans hH₁) (hAffine v hv)) hEndpoint
theorem qZ228 {m :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (v x :Fin m) (S :Finset ℕ) :
    (∑ j ∈ S,qZ78 P v x j) ≤ 1 := by
  have h := hitMass_hasSum hP v x
  rw [← h.tsum_eq]
  exact h.summable.sum_le_tsum S fun j _ => qZ100 hP.2.2.1 v x j
theorem hitMass_boundary_second_le {m :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (v x :Fin m) {H :ℝ} (hH₁ :1 ≤ H)
    (hH : ∀ x,qZ73 P v x ≤ H) (S :Finset ℕ) :
    (∑ j ∈ S,((j :ℝ) + 1)^2 * qZ78 P v x j) ≤ 6 * H^2 := by
  let f := qZ78 P v x
  obtain ⟨hs₁,hb₁⟩ := hitMass_first_le hP v x
  obtain ⟨hs₂,hb₂⟩ := qZ261 hP v hH₁ hH x
  have hp := qZ228 hP v x S
  have h₁ :(∑ j ∈ S,(j :ℝ) * f j) ≤ H :=
    (hs₁.sum_le_tsum S fun j _ => mul_nonneg (Nat.cast_nonneg j) (qZ100 hP.2.2.1 v x j)).trans
      (hb₁.trans (hH x))
  have h₂ :(∑ j ∈ S,(j :ℝ)^2 * f j) ≤ 2 * H^2 :=
    (hs₂.sum_le_tsum S fun j _ => mul_nonneg (sq_nonneg _) (qZ100 hP.2.2.1 v x j)).trans hb₂
  have hH₀ := zero_le_one.trans hH₁
  have hH₂ :H ≤ H^2 := by
    simpa only [one_mul,pow_two] using mul_le_mul_of_nonneg_right hH₁ hH₀
  have hHsq :1 ≤ H^2 := hH₁.trans hH₂
  calc
    _ = (∑ j ∈ S,(j :ℝ)^2 * f j) + 2 * (∑ j ∈ S,(j :ℝ) * f j) + ∑ j ∈ S,f j := by
      simp only [Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ ≤ _ := by
      change (∑ j ∈ S,f j) ≤ 1 at hp
      nlinarith only [h₁,h₂,hp,hH₂,hHsq]
theorem hitMass_two_sided_second_le {m :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (v x y :Fin m) {H :ℝ} (hH₁ :1 ≤ H)
    (hH : ∀ x,qZ73 P v x ≤ H) (S T :Finset ℕ) :
    (∑ a ∈ S,∑ b ∈ T,((a :ℝ) + b + 1)^2 * qZ78 P v x a * qZ78 P v y b) ≤
      15 * H^2 := by
  let f := qZ78 P v x
  let g := qZ78 P v y
  have hf (a :ℕ) :0 ≤ f a := qZ100 hP.2.2.1 v x a
  have hg (b :ℕ) :0 ≤ g b := qZ100 hP.2.2.1 v y b
  have hx := qZ228 hP v x S
  have hy := qZ228 hP v y T
  obtain ⟨hsx,hbx⟩ := qZ261 hP v hH₁ hH x
  obtain ⟨hsy,hby⟩ := qZ261 hP v hH₁ hH y
  have hx₂ :(∑ a ∈ S,(a :ℝ)^2 * f a) ≤ 2 * H^2 :=
    (hsx.sum_le_tsum S fun a _ => mul_nonneg (sq_nonneg _) (hf a)).trans hbx
  have hy₂ :(∑ b ∈ T,(b :ℝ)^2 * g b) ≤ 2 * H^2 :=
    (hsy.sum_le_tsum T fun b _ => mul_nonneg (sq_nonneg _) (hg b)).trans hby
  have hx₀ :0 ≤ ∑ a ∈ S,f a := Finset.sum_nonneg fun a _ => hf a
  have hy₀ :0 ≤ ∑ b ∈ T,g b := Finset.sum_nonneg fun b _ => hg b
  have hsum (a :ℕ) :(∑ b ∈ T,((a :ℝ) + b + 1)^2 * f a * g b) ≤
      3 * (((a :ℝ)^2 + 1) + 2 * H^2) * f a := by
    calc
      _ ≤ ∑ b ∈ T,(3 * (((a :ℝ)^2 + 1) + (b :ℝ)^2)) * f a * g b := by
        apply Finset.sum_le_sum
        intro b _
        apply mul_le_mul_of_nonneg_right _ (hg b)
        apply mul_le_mul_of_nonneg_right _ (hf a)
        nlinarith only [sq_nonneg ((a :ℝ)-b),sq_nonneg ((a :ℝ)-1),sq_nonneg ((b :ℝ)-1)]
      _ = 3 * ((((a :ℝ)^2 + 1) * ∑ b ∈ T,g b) + ∑ b ∈ T,(b :ℝ)^2 * g b) * f a := by
        simp only [Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro b _
        ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (hf a)
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact add_le_add
          (by simpa only [mul_one] using
            mul_le_mul_of_nonneg_left hy (add_nonneg (sq_nonneg _) zero_le_one))
          hy₂
  calc
    _ ≤ ∑ a ∈ S,3 * (((a :ℝ)^2 + 1) + 2 * H^2) * f a := Finset.sum_le_sum fun a _ => hsum a
    _ = 3 * ((∑ a ∈ S,(a :ℝ)^2 * f a) + (1 + 2 * H^2) * ∑ a ∈ S,f a) := by
      simp only [Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a _
      ring
    _ ≤ 3 * (2 * H^2 + (1 + 2 * H^2)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact add_le_add hx₂ (by simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hx (by positivity :0 ≤ 1 + 2 * H^2))
    _ ≤ _ := by nlinarith only [hH₁,sq_nonneg (H - 1)]
def qZ1 {m N :ℕ} (v :Fin m) (w :Path m N) :ℕ :=
  (List.ofFn (Fin.tail w)).findIdx (· == v) + 1
def qZ8 {m N :ℕ} (v :Fin m) (w :Path m N) :List (Fin m) :=
  (List.ofFn w).take (qZ1 v w)
theorem qZ36 {m N :ℕ} (v :Fin m) (w :Path m N) :
    0 < qZ1 v w := Nat.succ_pos _
theorem qZ112 {m N :ℕ} (v :Fin m) (w :Path m N) :
    qZ1 v w ≤ N + 1 := by
  unfold qZ1
  apply Nat.succ_le_succ
  exact List.findIdx_le_length.trans_eq List.length_ofFn
theorem qZ17 {m N :ℕ} (v :Fin m) (w :Path m N) :
    (qZ8 v w).length = qZ1 v w := by
  unfold qZ8
  rw [List.length_take,List.length_ofFn,min_eq_left (qZ112 v w)]
theorem qZ248 {m N :ℕ} (v :Fin m) (w :Path m N) (j :Fin N) :
    qZ1 v w = j.val + 1 ↔
      w j.succ = v ∧ ∀ i :Fin N,i < j → w i.succ ≠ v := by
  unfold qZ1
  rw [Nat.add_right_cancel_iff]
  have hj :j.val < (List.ofFn (Fin.tail w)).length := by simpa only [List.length_ofFn] using j.isLt
  rw [List.findIdx_eq hj]
  constructor
  · rintro ⟨hv,h⟩
    constructor
    · simpa only [List.getElem_ofFn,Fin.tail,beq_iff_eq] using hv
    · intro i hi
      have hh := h i.val hi
      simpa only [List.getElem_ofFn,Fin.tail,beq_eq_false_iff_ne] using hh
  · rintro ⟨hv,h⟩
    constructor
    · simpa only [List.getElem_ofFn,Fin.tail,beq_iff_eq] using hv
    · intro i hi
      have h' :i < N := hi.trans j.isLt
      simpa only [List.getElem_ofFn,Fin.tail,beq_eq_false_iff_ne] using h ⟨i,h'⟩ hi
def qZ4 {m N K :ℕ} (v :Fin m) (ω :Fin K → Path m N) :List (Fin m) :=
  (List.ofFn ω).flatMap (qZ8 v)
theorem qZ101 {m N K :ℕ} (v :Fin m) (ω :Fin K → Path m N) :
    K ≤ (qZ4 v ω).length := by
  induction K with
  | zero => simp
  | succ K ih =>
    unfold qZ4
    rw [List.ofFn_succ,List.flatMap_cons,List.length_append,qZ17]
    have ht := ih (Fin.tail ω)
    have h₀ := qZ36 v (ω 0)
    change K ≤ ((List.ofFn fun i :Fin K => ω i.succ).flatMap (qZ8 v)).length at ht
    omega
def qZ14 {m :ℕ} (l :List (Fin m)) :Counts m :=
  fun v => l.count v
theorem qZ98 {m :ℕ} (l r :List (Fin m)) :
    qZ14 (l ++ r) = qZ14 l + qZ14 r := by
  funext v
  exact List.count_append
theorem listOccupation_ofFn {m N :ℕ} (w :Fin N → Fin m) :
    qZ14 (List.ofFn w) = occupation w :=
  funext fun v => (qZ135 w v).symm
theorem complete_block_count_rotate {m :ℕ} (u e r :List (Fin m)) {n :ℕ}
    (h :u.length + e.length ≤ n) :
    qZ14 ((u ++ e ++ r).take n) = qZ14 ((e ++ u ++ r).take n) := by
  have h₁ :(u ++ e).length ≤ n := by simpa only [List.length_append] using h
  have h₂ :(e ++ u).length ≤ n := by simpa only [List.length_append,Nat.add_comm] using h
  rw [List.take_append (l₁ := u ++ e) (l₂ := r),List.take_append (l₁ := e ++ u) (l₂ := r),
    List.take_of_length_le h₁,List.take_of_length_le h₂]
  simp only [qZ98,List.length_append]
  rw [Nat.add_comm e.length u.length,add_comm (qZ14 e)]
theorem product_word_expect_relabel {β :Type*} [Fintype β] {K :ℕ} (p :β → ℝ)
    (f :(Fin K → β) → ℝ) (σ :Equiv.Perm (Fin K)) :
    (∑ ω :Fin K → β,(∏ i,p (ω i)) * f (ω ∘ σ)) =
      ∑ ω :Fin K → β,(∏ i,p (ω i)) * f ω := by
  let e := Equiv.arrowCongr σ.symm (Equiv.refl β)
  calc
    _ = ∑ ω :Fin K → β,(∏ i,p ((e ω) i)) * f (e ω) := by
      apply Finset.sum_congr rfl
      intro ω _
      change (∏ i,p (ω i)) * f (ω ∘ σ) = (∏ i,p (ω (σ i))) * f (ω ∘ σ)
      rw [Equiv.prod_comp σ (fun i => p (ω i))]
    _ = _ := Equiv.sum_comp e (fun ω => (∏ i,p (ω i)) * f ω)
theorem qZ270 {m n :ℕ} (v :Fin m) (w :Path m n) :
    qZ9 v (qZ34 w) = if w 0 = v then qZ7 v (Fin.tail w) else 0 := by
  have hl :qZ34 w (Fin.last n) = w 0 := by
    apply congrArg w
    apply Fin.ext
    simp
  have havoid :(∀ i,Fin.init (qZ34 w) i ≠ v) ↔ ∀ i,Fin.tail w i ≠ v := by
    rw [init_revWord]
    constructor
    · intro h i
      simpa only [qZ34,Function.comp_apply,Fin.rev_rev] using h i.rev
    · intro h i
      exact h i.rev
  unfold qZ9 qZ7
  simp only [hl,havoid]
  by_cases hv :w 0 = v <;> simp [hv]
theorem exitMoment_eq_rootedBoundary {m k :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (v :Fin m) (F :Counts m → ℝ) (c :ℝ) :
    qZ159 P π v k F c =
      π v * qZ0 P (qZ3 v) (fun w :Path m (k + 1) =>
        qZ7 v (Fin.tail w) * (F (occupation (Fin.init w)) - c)^2) := by
  let obs (w :Path m (k + 1)) := qZ9 v w *
    (qZ22 F w 1 (k + 1) (by omega) - c)^2
  let rootedObs (w :Path m (k + 1)) :=
    qZ7 v (Fin.tail w) * (F (occupation (Fin.init w)) - c)^2
  calc
    _ = qZ0 P π (fun w => obs (qZ34 w)) :=
      (qZ121 hP.2.2.2.2.1 obs).symm
    _ = qZ0 P π (fun w => if w 0 = v then rootedObs w else 0) := by
      apply congrArg (qZ0 P π)
      funext w
      have hw :qZ10 (qZ34 w) 1 (k + 1) (by omega) = Fin.tail (qZ34 w) := by
        funext i
        exact congrArg (qZ34 w) (Fin.ext (Nat.add_comm 1 i.val))
      simp only [obs,qZ22,hw,tail_revWord,qZ227,qZ270,rootedObs]
      split <;> simp
    _ = _ := qZ104 P π v rootedObs
noncomputable def qZ42 {m n :ℕ} (v :Fin m) (w :Path m (n + 1)) :ℝ :=
  qZ9 v (Fin.tail w)
theorem qZ236 {m a b :ℕ} (P :StateKernel m)
    (v :Fin m) (g :Path m (a + 1) → Path m b → ℝ) :
    qZ0 P (qZ3 v) (fun w :Path m (a + 1 + b) =>
      qZ42 v (qZ5 (a + 1) b w) * g (qZ5 (a + 1) b w) (qZ6 (a + 1) b w)) =
    qZ0 P (qZ3 v) (fun u :Path m (a + 1) =>
      qZ42 v u * qZ0 P (qZ3 v) (g u)) := by
  rw [qZ132 P (qZ3 v) (fun u z => qZ42 v u * g u z)]
  apply congrArg (qZ0 P (qZ3 v))
  funext u
  rw [qZ49]
  by_cases hu :u (Fin.last (a + 1)) = v
  · rw [hu]
  · have hz :qZ42 v u = 0 := by
      unfold qZ42 qZ9
      apply if_neg
      exact fun h => hu h.2
    rw [hz,zero_mul,zero_mul]
theorem qZ154 {m k :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (v :Fin m) (F :Counts m → ℝ) (c :ℝ)
    {H :ℝ} (hH : ∀ x,qZ73 P v x ≤ H) (S :Finset ℕ) :
    π v * qZ0 P (qZ3 v) (fun w :Path m (k + 1) =>
      (qZ7 v (Fin.tail w) * (F (occupation (Fin.init w)) - c)^2) *
        ∑ r ∈ S,(r :ℝ) * qZ78 P v (w (Fin.last (k + 1))) r) ≤
    H * qZ159 P π v k F c := by
  rw [exitMoment_eq_rootedBoundary hP v F c,mul_left_comm H (π v)]
  apply mul_le_mul_of_nonneg_left _ (hP.1 v).le
  rw [← qZ49]
  apply qZ26 hP.2.2.1 (qZ35 v)
  intro w
  rw [mul_comm H]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (qZ67 v _) (sq_nonneg _))
  let x := w (Fin.last (k + 1))
  obtain ⟨hs,hb⟩ := hitMass_first_le hP v x
  exact (hs.sum_le_tsum S (fun r _ => mul_nonneg (Nat.cast_nonneg r)
    (qZ100 hP.2.2.1 v x r))).trans (hb.trans (hH x))
theorem qZ144 {m k :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (v :Fin m) {H :ℝ} (hH₁ :1 ≤ H)
    (hH : ∀ x,qZ73 P v x ≤ H) {g :Path m (k + 1) → ℝ}
    (hg : ∀ w,0 ≤ g w) (S :Finset ℕ) :
    qZ0 P (qZ3 v) (fun w :Path m (k + 1) =>
      (qZ7 v (Fin.tail w) * g w) *
        ∑ r ∈ S,((r :ℝ) + 1)^2 * qZ78 P v (w (Fin.last (k + 1))) r) ≤
      qZ0 P (qZ3 v) (fun w => qZ7 v (Fin.tail w) * g w) * (6 * H^2) := by
  rw [← qZ39]
  exact qZ26 hP.2.2.1 (qZ35 v) fun w =>
    mul_le_mul_of_nonneg_left (hitMass_boundary_second_le hP v _ hH₁ hH S)
      (mul_nonneg (qZ67 v _) (hg w))
def qZ23 {m N K :ℕ} (v :Fin m) (n :ℕ) (ω :Fin K → Path m N) :Counts m :=
  qZ14 ((qZ4 v ω).take n)
def qZ27 {m N K :ℕ} (v :Fin m) (n :ℕ)
    (i :Fin (K + 1)) (ω :Fin (K + 1) → Path m N) :Counts m :=
  qZ23 v n (fun j :Fin K => ω (i.succAbove j))
theorem excursionWindowDelete_update {m N K :ℕ} (v :Fin m) (n :ℕ)
    (i :Fin (K + 1)) (ω :Fin (K + 1) → Path m N) (u :Path m N) :
    qZ27 v n i (Function.update ω i u) = qZ27 v n i ω := by
  unfold qZ27
  apply congrArg (qZ23 v n)
  funext j
  rw [Function.update_of_ne (Fin.succAbove_ne i j)]
theorem qZ265 {m N :ℕ} (v :Fin m) (w :Path m N)
    (r :List (Fin m)) {n :ℕ} (h :n ≤ qZ1 v w) :
    (qZ8 v w ++ r).take n = (List.ofFn w).take n := by
  rw [List.take_append_of_le_length (by simpa only [qZ17] using h)]
  unfold qZ8
  rw [List.take_take,min_eq_left h]
theorem qZ193 {m N :ℕ} (v :Fin m) (w :Path m N)
    (r :List (Fin m)) {n :ℕ} (h :qZ1 v w ≤ n) :
    (qZ8 v w ++ r).take n =
      qZ8 v w ++ r.take (n - qZ1 v w) := by
  rw [List.take_append,qZ17]
  rw [List.take_of_length_le (by simpa only [qZ17] using h)]
theorem concat_prefix_read {m N K :ℕ} (v :Fin m) (ω :Fin (K + 1) → Path m N)
    (r :ℕ) :
    (qZ4 v ω).take r =
      (qZ8 v (ω 0) ++ qZ4 v (Fin.tail ω)).take r := by
  unfold qZ4
  rw [List.ofFn_succ,List.flatMap_cons]
  rfl
theorem qZ55 {m N :ℕ} (w :Fin N → Fin m) (t k :ℕ) (h :t + k ≤ N) :
    List.ofFn (qZ10 w t k h) = ((List.ofFn w).drop t).take k := by
  apply List.ext_getElem
  · simp only [List.length_ofFn,List.length_take,List.length_drop]
    exact (min_eq_left (by omega)).symm
  · intro i hi₁ hi₂
    simp only [List.getElem_ofFn,List.getElem_take,List.getElem_drop]
    rfl
theorem qZ197 {m a b :ℕ} (w :Path m (a + b)) :
    (List.ofFn (qZ5 a b w)).take a = (List.ofFn w).take a := by
  unfold qZ5
  rw [qZ55,List.drop_zero,List.take_take,min_eq_left (Nat.le_succ a)]
theorem qZ191 {m a b :ℕ} (w :Path m (a + b)) :
    List.ofFn (qZ6 a b w) = (List.ofFn w).drop a := by
  unfold qZ6
  rw [qZ55]
  apply List.take_of_length_le
  simp only [List.length_drop,List.length_ofFn]
  omega
theorem list_ofFn_split {m a b :ℕ} (w :Path m (a + b)) :
    ((List.ofFn (qZ5 a b w)).take a) ++ List.ofFn (qZ6 a b w) = List.ofFn w := by
  rw [qZ197,qZ191,List.take_append_drop]
theorem firstHitScore_prefix_ite {m N :ℕ} (v :Fin m) (w :Fin N → Fin m) (j :Fin N) :
    qZ9 (n := j.val) v (qZ10 w 0 (j.val + 1) (by have := j.isLt; omega)) =
      (if w j = v ∧ (∀ i :Fin N,i < j → w i ≠ v) then 1 else 0) := by
  have hj := j.isLt
  have hl :qZ10 w 0 (j.val+1) (by omega) (Fin.last j.val) = w j :=
    congrArg w (Fin.ext (Nat.zero_add _))
  have ha :
      (∀ i :Fin j.val,Fin.init (qZ10 w 0 (j.val+1) (by omega)) i ≠ v) ↔
        (∀ i :Fin N,i < j → w i ≠ v) := by
    constructor
    · intro h i hij
      let i' :Fin j.val := ⟨i.val,hij⟩
      have he :Fin.init (qZ10 w 0 (j.val+1) (by omega)) i' = w i :=
        congrArg w (Fin.ext (Nat.zero_add _))
      exact he ▸ h i'
    · intro h i
      let i' :Fin N := ⟨i.val,by have := i.isLt; omega⟩
      have he :Fin.init (qZ10 w 0 (j.val+1) (by omega)) i = w i' :=
        congrArg w (Fin.ext (Nat.zero_add _))
      exact he ▸ h i' i.isLt
  unfold qZ9
  simp only [hl,ha,and_comm]
theorem qZ153 {m N :ℕ} (v :Fin m) (w :Path m N) (j :Fin N) :
    qZ42 (n := j.val) v (qZ10 w 0 (j.val + 2) (by have := j.isLt; omega)) =
      (if qZ1 v w = j.val + 1 then 1 else 0) := by
  have hj := j.isLt
  have htail :Fin.tail (qZ10 w 0 (j.val+2) (by omega)) =
      qZ10 (Fin.tail w) 0 (j.val+1) (by omega) := by
    funext i
    apply congrArg w
    apply Fin.ext
    change 0 + (i.val+1) = (0+i.val)+1
    omega
  unfold qZ42
  rw [htail,firstHitScore_prefix_ite v (Fin.tail w) j]
  exact if_congr (qZ248 v w j).symm rfl rfl
theorem qZ251 {m a b :ℕ} (P :StateKernel m) (v :Fin m)
    (f :List (Fin m) → ℝ) (r :ℕ) (hr :a+1 ≤ r) :
    qZ0 P (qZ3 v) (fun w :Path m (a+1+b) =>
      qZ42 v (qZ5 (a+1) b w) * f ((List.ofFn w).take r)) =
    qZ0 P (qZ3 v) (fun u :Path m (a+1) =>
      qZ42 v u * qZ0 P (qZ3 v) (fun z :Path m b =>
        f (((List.ofFn u).take (a+1)) ++ (List.ofFn z).take (r-(a+1))))) := by
  let g (u :Path m (a+1)) (z :Path m b) :=
    f (((List.ofFn u).take (a+1)) ++ (List.ofFn z).take (r-(a+1)))
  refine (congrArg (qZ0 P (qZ3 v)) (funext fun w => ?_)).trans
    (qZ236 P v g)
  have hl :((List.ofFn (qZ5 (a+1) b w)).take (a+1)).length = a+1 := by
    simp only [List.length_take,List.length_ofFn]
    exact min_eq_left (Nat.le_succ _)
  dsimp only [g]
  congr 2
  nth_rewrite 1 [← list_ofFn_split w]
  rw [List.take_append,hl,List.take_of_length_le (hl.trans_le hr)]
theorem qZ59 {m N a :ℕ} {P :StateKernel m} (hrow : ∀ x,∑ y,P x y = 1)
    (ρ :Fin m → ℝ) (f :List (Fin m) → ℝ) (r :ℕ) (ha :a ≤ N) (hr :r ≤ a+1) :
    qZ0 P ρ (fun w :Path m N => f ((List.ofFn w).take r)) =
      qZ0 P ρ (fun w :Path m a => f ((List.ofFn w).take r)) := by
  rw [← qZ52 hrow ρ (fun w :Path m a => f ((List.ofFn w).take r)) ha]
  apply congrArg (qZ0 P ρ)
  funext w
  simp only [qZ55,List.drop_zero,List.take_take,min_eq_left hr]
theorem qZ214 {m N t :ℕ} {P :StateKernel m}
    (hrow : ∀ x,∑ y,P x y = 1) (v :Fin m) (f :List (Fin m) → ℝ)
    (r :ℕ) (ht :0 < t) (htN :t ≤ N) (htr :t ≤ r) (hr :r ≤ N+1) :
    qZ0 P (qZ3 v) (fun w :Path m N =>
      if qZ1 v w = t then f ((List.ofFn w).take r) else 0) =
    qZ0 P (qZ3 v) (fun w :Path m N =>
      if qZ1 v w = t then
        qZ0 P (qZ3 v) (fun z :Path m N =>
          f (qZ8 v w ++ (List.ofFn z).take (r-t)))
      else 0) := by
  cases t with
  | zero => omega
  | succ a =>
    obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le htN
    have hmark (w :Path m (a+1+b)) :
        qZ42 v (qZ5 (a+1) b w) =
          if qZ1 v w = a+1 then 1 else 0 :=
      qZ153 v w ⟨a,by omega⟩
    let G (u :Path m (a+1)) :ℝ := qZ42 v u *
      qZ0 P (qZ3 v) (fun z :Path m b =>
        f ((List.ofFn u).take (a+1) ++ (List.ofFn z).take (r-(a+1))))
    calc
      _ = qZ0 P (qZ3 v) (fun w :Path m (a+1+b) =>
          qZ42 v (qZ5 (a+1) b w) * f ((List.ofFn w).take r)) := by
        apply congrArg (qZ0 P (qZ3 v))
        funext w
        rw [hmark]
        split <;> simp
      _ = qZ0 P (qZ3 v) G := qZ251 P v f r htr
      _ = qZ0 P (qZ3 v) (fun w :Path m (a+1+b) => G (qZ5 (a+1) b w)) := by
        exact (qZ52 hrow (qZ3 v) G (Nat.le_add_right _ _)).symm
      _ = _ := by
        apply congrArg (qZ0 P (qZ3 v))
        funext w
        dsimp only [G]
        rw [hmark]
        by_cases hw :qZ1 v w = a+1
        · rw [if_pos hw,if_pos hw,one_mul,qZ197]
          have hb :b ≤ a+1+b := by omega
          have ht' :r-(a+1) ≤ b+1 := by omega
          unfold qZ8
          rw [hw]
          exact (qZ59 hrow (qZ3 v) (fun l =>
            f ((List.ofFn w).take (a+1) ++ l)) _ hb ht').symm
        · rw [if_neg hw,if_neg hw,zero_mul]
theorem qZ145 {m N :ℕ} {P :StateKernel m}
    (hrow : ∀ x,∑ y,P x y = 1) (v :Fin m) (f :List (Fin m) → ℝ) (r :ℕ)
    (hr :r ≤ N+1) :
    qZ0 P (qZ3 v) (fun w :Path m N => f ((List.ofFn w).take r)) =
    qZ0 P (qZ3 v) (fun w :Path m N =>
      if qZ1 v w < r then
        qZ0 P (qZ3 v) (fun z :Path m N =>
          f (qZ8 v w ++ (List.ofFn z).take (r-qZ1 v w)))
      else f ((List.ofFn w).take r)) := by
  let L := fun w :Path m N => qZ1 v w
  let G := fun w :Path m N => f ((List.ofFn w).take r)
  let H (t :ℕ) := fun w :Path m N => qZ0 P (qZ3 v) (fun z :Path m N =>
    f (qZ8 v w ++ (List.ofFn z).take (r-t)))
  have hpiece (t :ℕ) (ht :t ∈ Finset.range r) :
      qZ0 P (qZ3 v) (fun w => if L w = t then G w else 0) =
        qZ0 P (qZ3 v) (fun w => if L w = t then H t w else 0) := by
    have ht' := Finset.mem_range.mp ht
    by_cases ht₀ :t = 0
    · subst t
      have hz (w :Path m N) :L w ≠ 0 := (qZ36 v w).ne'
      simp only [if_neg (hz _)]
    · exact qZ214 hrow v f r (Nat.pos_of_ne_zero ht₀)
        (by omega) ht'.le hr
  have hmarked :
      qZ0 P (qZ3 v) (fun w => if L w < r then G w else 0) =
        qZ0 P (qZ3 v) (fun w => if L w < r then H (L w) w else 0) := by
    have hG (w :Path m N) :(∑ t ∈ Finset.range r,if L w = t then G w else 0) =
        if L w < r then G w else 0 := by
      rw [Finset.sum_ite_eq]
      simp only [Finset.mem_range]
    have hH (w :Path m N) :(∑ t ∈ Finset.range r,if L w = t then H t w else 0) =
        if L w < r then H (L w) w else 0 := by
      rw [Finset.sum_ite_eq]
      simp only [Finset.mem_range]
    calc
      _ = ∑ t ∈ Finset.range r,qZ0 P (qZ3 v) (fun w => if L w = t then G w else 0) := by
        rw [← qZ81]
        simp only [hG]
      _ = ∑ t ∈ Finset.range r,qZ0 P (qZ3 v) (fun w => if L w = t then H t w else 0) :=
        Finset.sum_congr rfl hpiece
      _ = _ := by rw [← qZ81]; simp only [hH]
  have hG :G = (fun w => (if L w < r then G w else 0) + (if L w < r then 0 else G w)) := by
    funext w
    split <;> simp
  calc
    _ = qZ0 P (qZ3 v) (fun w => if L w < r then G w else 0) +
        qZ0 P (qZ3 v) (fun w => if L w < r then 0 else G w) := by
      rw [← qZ91]
      exact congrArg (qZ0 P (qZ3 v)) hG
    _ = _ := by
      rw [hmarked,← qZ91]
      apply congrArg (qZ0 P (qZ3 v))
      funext w
      change (if L w < r then H (L w) w else 0) + (if L w < r then 0 else G w) =
        if L w < r then H (L w) w else G w
      split <;> simp
def qZ15 {β :Type*} [Fintype β] {K :ℕ} (p :β → ℝ)
    (f :(Fin K → β) → ℝ) :ℝ :=
  ∑ ω,(∏ i,p (ω i)) * f ω
theorem qZ165 {β :Type*} [Fintype β] {K :ℕ} (p :β → ℝ)
    (f :(Fin (K+1) → β) → ℝ) :
    qZ15 p f = ∑ u,p u * qZ15 p (fun ω => f (Fin.cons u ω)) := by
  let e := Fin.consEquiv (fun _ :Fin (K+1) => β)
  unfold qZ15
  rw [← Equiv.sum_comp e,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ω _
  change (∏ i,p (Fin.cons (α := fun _ => β) u ω i)) * f (Fin.cons u ω) = _
  rw [Fin.prod_univ_succ,Fin.cons_zero]
  simp only [Fin.cons_succ,mul_assoc]
theorem qZ209 {β :Type*} [Fintype β] {K :ℕ} (p :β → ℝ)
    (hp : ∑ u,p u = 1) (c :ℝ) :qZ15 p (fun _ :Fin K → β => c) = c := by
  induction K with
  | zero => simp [qZ15]
  | succ K ih =>
    rw [qZ165]
    simp only [ih,← Finset.sum_mul,hp,one_mul]
theorem qZ86 {m N K :ℕ} {P :StateKernel m}
    (hrow : ∀ x,∑ y,P x y = 1) (v :Fin m) (r :ℕ) (hrK :r ≤ K) (hrN :r ≤ N+1)
    (f :List (Fin m) → ℝ) :
    qZ15 (fun u :Path m N => pathWeight P (qZ3 v) u)
      (fun ω :Fin K → Path m N => f ((qZ4 v ω).take r)) =
    qZ0 P (qZ3 v) (fun w :Path m N => f ((List.ofFn w).take r)) := by
  let p := fun u :Path m N => pathWeight P (qZ3 v) u
  have hp : ∑ u,p u = 1 := by
    simpa only [p,qZ0,mul_one] using qZ54 (n := N) hrow v
  induction K generalizing r f with
  | zero =>
    have hr :r = 0 := by omega
    subst r
    simp only [List.take_zero]
    rw [qZ150,qZ54 hrow v,one_mul]
    exact qZ209 p hp _
  | succ K ih =>
    rw [qZ165]
    rw [qZ145 hrow v f r hrN]
    change (∑ u,p u * _) = ∑ u :Path m N,p u * _
    apply Finset.sum_congr rfl
    intro u _
    congr 1
    let ℓ := qZ1 v u
    let block := qZ8 v u
    have hℓ₀ :0 < ℓ := qZ36 v u
    by_cases hℓ :ℓ < r
    · rw [if_pos hℓ]
      have hr' :r-ℓ ≤ K := by omega
      have hrN' :r-ℓ ≤ N+1 := by omega
      calc
        _ = qZ15 p (fun ω :Fin K → Path m N =>
            f (block ++ (qZ4 v ω).take (r-ℓ))) := by
          apply congrArg (qZ15 p)
          funext ω
          rw [concat_prefix_read,Fin.cons_zero,Fin.tail_cons]
          rw [qZ193 v u _ hℓ.le]
        _ = _ := ih (r-ℓ) hr' hrN' (fun l => f (block ++ l))
    · rw [if_neg hℓ]
      have hℓ' :r ≤ ℓ := Nat.le_of_not_gt hℓ
      calc
        _ = qZ15 p (fun _ :Fin K → Path m N => f ((List.ofFn u).take r)) := by
          apply congrArg (qZ15 p)
          funext ω
          rw [concat_prefix_read,Fin.cons_zero,Fin.tail_cons]
          rw [qZ265 v u _ hℓ']
        _ = _ := qZ209 p hp _
theorem qZ183 {m N K k :ℕ} {P :StateKernel m}
    (hrow : ∀ x,∑ y,P x y = 1) (v :Fin m) (hK :k+1 ≤ K) (hN :k ≤ N)
    (f :Counts m → ℝ) :
    qZ15 (fun u :Path m N => pathWeight P (qZ3 v) u)
      (fun ω :Fin K → Path m N => f (qZ23 v (k+1) ω)) =
    qZ0 P (qZ3 v) (fun w :Path m k => f (occupation w)) := by
  let g (l :List (Fin m)) := f (qZ14 l)
  calc
    _ = qZ0 P (qZ3 v) (fun w :Path m N => g ((List.ofFn w).take (k+1))) :=
      qZ86 hrow v (k+1) hK (Nat.succ_le_succ hN) g
    _ = qZ0 P (qZ3 v) (fun w :Path m k => g ((List.ofFn w).take (k+1))) :=
      qZ59 hrow (qZ3 v) g _ hN le_rfl
    _ = _ := by
      apply congrArg (qZ0 P (qZ3 v))
      funext w
      dsimp only [g]
      rw [List.take_of_length_le (by rw [List.length_ofFn]),listOccupation_ofFn]
theorem qZ244 {m N K k :ℕ} {P :StateKernel m}
    (hrow : ∀ x,∑ y,P x y = 1) (v :Fin m) (hK :k+1 ≤ K) (hN :k ≤ N)
    (F :Counts m → ℝ) :
    variance (fun ω :Fin K → Path m N => ∏ i,pathWeight P (qZ3 v) (ω i))
        (fun ω => F (qZ23 v (k+1) ω)) = qZ29 P v k F := by
  let p := fun u :Path m N => pathWeight P (qZ3 v) u
  change qZ15 p (fun ω :Fin K → Path m N => (F (qZ23 v (k+1) ω) -
    qZ15 p (fun η :Fin K → Path m N => F (qZ23 v (k+1) η)))^2) = _
  rw [qZ183 hrow v hK hN F]
  exact qZ183 hrow v hK hN (fun x => (F x - qZ80 P v k F)^2)
noncomputable def qZ77 {K :ℕ} (i :Fin (K+1)) :Equiv.Perm (Fin (K+1)) :=
  Equiv.ofBijective (Fin.cons (α := fun _ => Fin (K+1)) i i.succAbove) (by
    constructor
    · intro j k h
      cases j using Fin.cases <;> cases k using Fin.cases
      · rfl
      · rw [Fin.cons_zero,Fin.cons_succ] at h
        exact (Fin.succAbove_ne _ _ h.symm).elim
      · rw [Fin.cons_succ,Fin.cons_zero] at h
        exact (Fin.succAbove_ne _ _ h).elim
      · rw [Fin.cons_succ,Fin.cons_succ] at h
        exact congrArg Fin.succ (Fin.succAbove_right_injective h)
    · intro j
      refine Fin.succAboveCases i ?_ (fun k => ?_) j
      · exact ⟨0,by rfl⟩
      · exact ⟨k.succ,by rfl⟩)
theorem qZ106 {β :Type*} {K :ℕ} (ω :Fin (K+1) → β)
    (i :Fin (K+1)) :
    List.ofFn (ω ∘ qZ77 i) = ω i :: List.ofFn (fun j :Fin K => ω (i.succAbove j)) := by
  rw [List.ofFn_succ]
  rfl
theorem qZ117 {β :Type*} {K :ℕ} (ω :Fin (K+1) → β) (i :Fin (K+1)) :
    List.ofFn (fun j :Fin K => ω (i.succAbove j)) = (List.ofFn ω).eraseIdx i.val := by
  have hi := i.isLt
  apply List.ext_getElem
  · simp [List.length_ofFn,List.length_eraseIdx,hi]
  · intro j hj₁ hj₂
    rw [List.getElem_ofFn]
    have hj :j < K := by simpa only [List.length_ofFn] using hj₁
    let j' :Fin K := ⟨j,hj⟩
    change ω (i.succAbove j') = _
    by_cases hji :j < i.val
    · rw [Fin.succAbove_of_castSucc_lt i j' hji,List.getElem_eraseIdx_of_lt hj₂ hji]
      simp only [List.getElem_ofFn]
      rfl
    · have hij :i.val ≤ j := Nat.le_of_not_gt hji
      rw [Fin.succAbove_of_le_castSucc i j' hij,List.getElem_eraseIdx_of_ge hj₂ hij]
      simp only [List.getElem_ofFn]
      rfl
theorem qZ182 {m N K :ℕ} (v :Fin m) (n :ℕ)
    (ω :Fin (K + 1) → Path m N) (i :Fin (K + 1)) :
    qZ27 v n i ω =
      qZ14 (((qZ4 v (ω ∘ qZ77 i)).drop
        (qZ1 v (ω i))).take n) := by
  unfold qZ27 qZ23 qZ4
  rw [qZ106,List.flatMap_cons,← qZ17 v (ω i),
    List.drop_append_length]
theorem qZ243 {m N K :ℕ} (v :Fin m) (n :ℕ)
    (ω :Fin (K + 1) → Path m N) (i :Fin (K + 1))
    (hi :(((List.ofFn ω).take (i.val + 1)).flatMap (qZ8 v)).length ≤ n) :
    qZ23 v n ω = qZ23 v n (ω ∘ qZ77 i) := by
  let pre := (List.ofFn ω).take i.val
  let post := (List.ofFn ω).drop (i.val + 1)
  have hi' :i.val < (List.ofFn ω).length := by simpa only [List.length_ofFn] using i.isLt
  have hpre :((List.ofFn ω).take (i.val + 1)) = pre ++ [ω i] := by
    rw [← List.take_append_getElem hi',List.getElem_ofFn]
  have hsplit :List.ofFn ω = pre ++ [ω i] ++ post := by
    rw [← hpre]
    exact (List.take_append_drop _ _).symm
  have hrot :List.ofFn (ω ∘ qZ77 i) = [ω i] ++ pre ++ post := by
    rw [qZ106,qZ117,List.eraseIdx_eq_take_drop_succ]
    rfl
  have hlength :(pre.flatMap (qZ8 v)).length + (qZ8 v (ω i)).length ≤ n := by
    rw [hpre,List.flatMap_append,List.length_append] at hi
    simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil] using hi
  unfold qZ23 qZ4
  rw [hrot,hsplit]
  simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  exact complete_block_count_rotate _ _ _ hlength
def qZ2 {m N K :ℕ} (v :Fin m) (ω :Fin K → Path m N) (i :ℕ) :ℕ :=
  (((List.ofFn ω).take i).flatMap (qZ8 v)).length
theorem qZ245 {m N K :ℕ} (v :Fin m)
    (ω :Fin (K+1) → Path m N) (i :Fin (K+1)) :
    qZ2 v (ω ∘ qZ77 i) (i.val+1) =
      qZ2 v ω (i.val+1) := by
  let pre := (List.ofFn ω).take i.val
  let post := (List.ofFn ω).drop (i.val+1)
  have hi :i.val < (List.ofFn ω).length := by simpa only [List.length_ofFn] using i.isLt
  have hlen :pre.length = i.val := by
    dsimp only [pre]
    rw [List.length_take,min_eq_left hi.le]
  have hpre :(List.ofFn ω).take (i.val+1) = pre ++ [ω i] := by
    rw [← List.take_append_getElem hi,List.getElem_ofFn]
  have hrot :(List.ofFn (ω ∘ qZ77 i)).take (i.val+1) = ω i :: pre := by
    rw [qZ106,qZ117,List.eraseIdx_eq_take_drop_succ,
      List.take_succ_cons]
    change ω i :: (pre ++ post).take i.val = ω i :: pre
    rw [← hlen,List.take_append_length]
  unfold qZ2
  rw [hpre,hrot]
  simp only [List.flatMap_cons,List.flatMap_nil,List.flatMap_append,List.append_nil,
    List.length_append,add_comm]
def qZ111 {m N K :ℕ} (v :Fin m) (n :ℕ)
    (ω :Fin (K+1) → Path m N) :Counts m :=
  qZ14 (((qZ4 v ω).drop (qZ1 v (ω 0))).take n)
noncomputable def qZ51 {m N K :ℕ} (P :StateKernel m)
    (v :Fin m) (n :ℕ) (F :Counts m → ℝ) (i :Fin (K+1)) :ℝ :=
  qZ15 (fun u :Path m N => pathWeight P (qZ3 v) u)
    (fun ω => if qZ2 v ω (i.val+1) ≤ n then
      (F (qZ23 v n ω) - F (qZ27 v n i ω))^2 else 0)
theorem completeDeletionCost_eq_shift {m N K :ℕ} (P :StateKernel m)
    (v :Fin m) (n :ℕ) (F :Counts m → ℝ) (i :Fin (K+1)) :
    qZ51 (N := N) P v n F i =
      qZ15 (fun u :Path m N => pathWeight P (qZ3 v) u)
        (fun ω :Fin (K+1) → Path m N => if qZ2 v ω (i.val+1) ≤ n then
          (F (qZ23 v n ω) - F (qZ111 v n ω))^2 else 0) := by
  let G (ω :Fin (K+1) → Path m N) :=
    if qZ2 v ω (i.val+1) ≤ n then
      (F (qZ23 v n ω) - F (qZ111 v n ω))^2 else 0
  calc
    _ = qZ15 (fun u :Path m N => pathWeight P (qZ3 v) u)
        (fun ω :Fin (K+1) → Path m N => G (ω ∘ qZ77 i)) := by
      apply congrArg (qZ15 (fun u :Path m N => pathWeight P (qZ3 v) u))
      funext ω
      dsimp only [G]
      rw [qZ245]
      by_cases hi :qZ2 v ω (i.val+1) ≤ n
      · rw [if_pos hi,if_pos hi,qZ243 v n ω i hi,
          qZ182]
        rfl
      · rw [if_neg hi,if_neg hi]
    _ = _ := product_word_expect_relabel _ G (qZ77 i)
theorem productExpect_sum {ι β :Type*} [Fintype ι] [Fintype β] {K :ℕ}
    (p :β → ℝ) (g :ι → (Fin K → β) → ℝ) :
    qZ15 p (fun ω => ∑ i,g i ω) = ∑ i,qZ15 p (g i) := by
  unfold qZ15
  simp only [Finset.mul_sum]
  exact Finset.sum_comm
theorem qZ160 {m N K :ℕ} (P :StateKernel m)
    (v :Fin m) (n :ℕ) (F :Counts m → ℝ) :
    (∑ i :Fin (K+1),qZ51 (N := N) P v n F i) =
    qZ15 (fun u :Path m N => pathWeight P (qZ3 v) u)
      (fun ω :Fin (K+1) → Path m N =>
        (∑ i :Fin (K+1),if qZ2 v ω (i.val+1) ≤ n then (1 :ℝ) else 0) *
        (F (qZ23 v n ω) - F (qZ111 v n ω))^2) := by
  simp_rw [completeDeletionCost_eq_shift]
  rw [← productExpect_sum]
  apply congrArg (qZ15 (fun u :Path m N => pathWeight P (qZ3 v) u))
  funext ω
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp
theorem wordExpect_three_segments {m a n b :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (left :Path m a → ℝ) (middle :Path m n → ℝ)
    (right :Path m b → ℝ) :
    qZ0 P π (fun w :Path m (a+(n+b)) =>
      left (qZ34 (qZ5 a (n+b) w)) *
        (middle (qZ5 n b (qZ6 a (n+b) w)) *
          right (qZ6 n b (qZ6 a (n+b) w)))) =
      qZ0 P π (fun u :Path m n =>
        qZ0 P (qZ3 (u 0)) left *
          (middle u * qZ0 P (qZ3 (u (Fin.last n))) right)) := by
  let next (z :Path m (n+b)) := middle (qZ5 n b z) * right (qZ6 n b z)
  rw [qZ203 hP left next]
  have hs (x :Fin m) :
      qZ0 P (qZ3 x) next =
        qZ0 P (qZ3 x) (fun u => middle u * qZ0 P (qZ3 (u (Fin.last n))) right) :=
    qZ82 P (qZ3 x) middle right
  simp only [hs]
  let mid (u :Path m n) := middle u * qZ0 P (qZ3 (u (Fin.last n))) right
  have hr := qZ131 P π mid (fun x => qZ0 P (qZ3 x) left)
  calc
    _ = ∑ x,π x * (qZ0 P (qZ3 x) mid * qZ0 P (qZ3 x) left) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [mul_comm (qZ0 P (qZ3 x) mid)]
    _ = qZ0 P π (fun u :Path m n => mid u * qZ0 P (qZ3 (u 0)) left) := hr.symm
    _ = _ := by
      apply congrArg (qZ0 P π)
      funext u
      exact mul_comm _ _
theorem marked_bridge_word_factor {m a n b :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (v :Fin m) (g :Path m n → ℝ) :
    qZ0 P π (fun w :Path m (a+(n+b)) =>
      qZ9 v (qZ34 (qZ5 a (n+b) w)) *
        ((qZ7 v (qZ5 n b (qZ6 a (n+b) w)) *
          g (qZ5 n b (qZ6 a (n+b) w))) *
          qZ9 v (qZ6 n b (qZ6 a (n+b) w)))) =
      qZ0 P π (fun u :Path m n =>
        qZ78 P v (u 0) a * ((qZ7 v u * g u) * qZ78 P v (u (Fin.last n)) b)) :=
  wordExpect_three_segments hP (qZ9 v) (fun u => qZ7 v u * g u) (qZ9 v)
noncomputable def qZ11 {m N :ℕ} (v :Fin m) (w :Path m N) :ℝ := by
  classical
  exact if w (Fin.last N) = v ∧ (∀ i :Fin N,0 < i.val → w i.castSucc ≠ v) then 1 else 0
theorem bridge_avoidance_iff {m a n b :ℕ} (ha :0 < a) (hb :0 < b) (v :Fin m)
    (w :Path m (a+(n+b))) :
    ((∀ i :Fin a,Fin.tail (qZ5 a (n+b) w) i ≠ v) ∧
      (∀ i :Fin (n+1),qZ5 n b (qZ6 a (n+b) w) i ≠ v) ∧
      (∀ i :Fin b,Fin.init (qZ6 n b (qZ6 a (n+b) w)) i ≠ v)) ↔
        (∀ i :Fin (a+(n+b)),0 < i.val → w i.castSucc ≠ v) := by
  constructor
  · rintro ⟨hleft,hmid,hright⟩ i hi
    have hiN := i.isLt
    by_cases hil :i.val ≤ a
    · let j :Fin a := ⟨i.val-1,by omega⟩
      have he :Fin.tail (qZ5 a (n+b) w) j = w i.castSucc := by
        apply congrArg w
        apply Fin.ext
        change 0 + (i.val-1+1) = i.val
        omega
      exact he ▸ hleft j
    · by_cases him :i.val ≤ a+n
      · let j :Fin (n+1) := ⟨i.val-a,by omega⟩
        have he :qZ5 n b (qZ6 a (n+b) w) j = w i.castSucc := by
          apply congrArg w
          apply Fin.ext
          change a + (0 + (i.val-a)) = i.val
          omega
        exact he ▸ hmid j
      · let j :Fin b := ⟨i.val-(a+n),by omega⟩
        have he :Fin.init (qZ6 n b (qZ6 a (n+b) w)) j = w i.castSucc := by
          apply congrArg w
          apply Fin.ext
          change a + (n + (i.val-(a+n))) = i.val
          omega
        exact he ▸ hright j
  · intro h
    refine ⟨?_,?_,?_⟩
    · intro j
      have hj := j.isLt
      let i :Fin (a+(n+b)) := ⟨j.val+1,by omega⟩
      have he :w i.castSucc = Fin.tail (qZ5 a (n+b) w) j :=
        congrArg w (Fin.ext (Nat.zero_add _).symm)
      exact he ▸ h i (Nat.succ_pos _)
    · intro j
      have hj := j.isLt
      let i :Fin (a+(n+b)) := ⟨a+j.val,by omega⟩
      have he :w i.castSucc = qZ5 n b (qZ6 a (n+b) w) j := by
        apply congrArg w
        apply Fin.ext
        change a + j.val = a + (0 + j.val)
        rw [Nat.zero_add]
      exact he ▸ h i (Nat.add_pos_left ha _)
    · intro j
      have hj := j.isLt
      let i :Fin (a+(n+b)) := ⟨a+(n+j.val),by omega⟩
      exact h i (Nat.add_pos_left ha _)
theorem marked_bridge_rooted_factor {m a n b :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (ha :0 < a) (hb :0 < b)
    (v :Fin m) (g :Path m n → ℝ) :
    π v * qZ0 P (qZ3 v) (fun w :Path m (a+(n+b)) =>
      qZ11 v w * g (qZ5 n b (qZ6 a (n+b) w))) =
      qZ0 P π (fun u :Path m n =>
        qZ78 P v (u 0) a * ((qZ7 v u * g u) * qZ78 P v (u (Fin.last n)) b)) := by
  rw [← qZ104]
  rw [← marked_bridge_word_factor hP v g]
  apply congrArg (qZ0 P π)
  funext w
  have hhead :qZ5 a (n+b) w 0 = w 0 := rfl
  have hlast :qZ6 n b (qZ6 a (n+b) w) (Fin.last b) = w (Fin.last (a+(n+b))) := rfl
  rw [qZ270,hhead]
  by_cases hv :w 0 = v
  · rw [if_pos hv,if_pos hv]
    have ha' := bridge_avoidance_iff ha hb v w
    unfold qZ11 qZ7 qZ9
    simp only [← ha',hlast]
    split_ifs <;> simp_all
  · simp only [if_neg hv,zero_mul]
def qZ57 {m N :ℕ} (v :Fin m) (w :Path m N) :ℕ :=
  (List.ofFn w).findIdx (· == v)
theorem clippedEntranceTime_le {m N :ℕ} (v :Fin m) (w :Path m N) :
    qZ57 v w ≤ N + 1 :=
  List.findIdx_le_length.trans_eq List.length_ofFn
theorem avoidScore_prefix_eq_survival {m N :ℕ} (v :Fin m) (w :Path m N) (j :Fin (N+1)) :
    qZ7 v (qZ10 w 0 (j.val+1) (by have := j.isLt; omega)) =
      if j.val < qZ57 v w then 1 else 0 := by
  have hj := j.isLt
  have htest :(∀ i :Fin (j.val+1),qZ10 w 0 (j.val+1) (by omega) i ≠ v) ↔
      j.val < qZ57 v w := by
    unfold qZ57
    rw [List.lt_findIdx_iff]
    constructor
    · intro h
      refine ⟨by simpa only [List.length_ofFn] using hj,?_⟩
      intro i hi
      have hh := h (⟨i,Nat.lt_succ_of_le hi⟩ :Fin (j.val+1))
      simpa only [qZ10,Nat.zero_add,List.getElem_ofFn,beq_eq_false_iff_ne] using hh
    · rintro ⟨hj',h⟩ i
      have hi :i.val ≤ j.val := Nat.le_of_lt_succ i.isLt
      have hh := h i.val hi
      simpa only [qZ10,Nat.zero_add,List.getElem_ofFn,beq_eq_false_iff_ne] using hh
  unfold qZ7
  exact if_congr htest rfl rfl
theorem clippedEntranceTime_eq_sum {m N :ℕ} (v :Fin m) (w :Path m N) :
    (qZ57 v w :ℝ) = ∑ j :Fin (N+1),
      qZ7 v (qZ10 w 0 (j.val+1) (by have := j.isLt; omega)) := by
  simp only [avoidScore_prefix_eq_survival]
  let T := qZ57 v w
  have hT :T ≤ N+1 := clippedEntranceTime_le v w
  change (T :ℝ) = ∑ j :Fin (N+1),if j.val < T then (1 :ℝ) else 0
  rw [Fin.sum_univ_eq_sum_range (fun j :ℕ => if j < T then (1 :ℝ) else 0),← Finset.sum_filter]
  have hfilter :(Finset.range (N+1)).filter (fun j => j < T) = Finset.range T := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_range]
    omega
  rw [hfilter]
  simp
theorem qZ253 {m N :ℕ} {P :StateKernel m} (hrow : ∀ x,∑ y,P x y = 1)
    (v x :Fin m) :
    qZ0 P (qZ3 x) (fun w :Path m N => (qZ57 v w :ℝ)) =
      qZ28 P v x (N+1) := by
  simp only [clippedEntranceTime_eq_sum,qZ46,qZ28,
    ← Fin.sum_univ_eq_sum_range (qZ31 P v x)]
  apply Finset.sum_congr rfl
  intro j _
  exact qZ52 hrow (qZ3 x) (qZ7 v) (Nat.le_of_lt_succ j.isLt)
theorem qZ247 {m k b :ℕ} (v :Fin m) (w :Path m (k+b))
    (hk :0 < k) (hT :k ≤ qZ1 v w) :
    qZ1 v w - k = qZ57 v (qZ6 k b w) := by
  let l := List.ofFn (Fin.tail w)
  let p :Fin m → Bool := (· == v)
  let pre := l.take (k-1)
  let post := l.drop (k-1)
  have hl :l = pre ++ post := (List.take_append_drop _ _).symm
  have hpre :pre.length = k-1 := by
    dsimp only [pre,l]
    rw [List.length_take,List.length_ofFn,min_eq_left (by omega)]
  have hT' :k ≤ l.findIdx p + 1 := hT
  have hnone : ¬ pre.findIdx p < pre.length := by
    intro h
    rw [hl,List.findIdx_append,if_pos h] at hT'
    omega
  have hfind :l.findIdx p = post.findIdx p + (k-1) := by
    rw [hl,List.findIdx_append,if_neg hnone,hpre]
  have hpost :post = List.ofFn (qZ6 k b w) := by
    have ht :l = (List.ofFn w).drop 1 := by
      unfold l
      rw [List.ofFn_succ]
      rfl
    unfold post
    rw [ht,List.drop_drop,qZ191]
    have hkk :1 + (k-1) = k := by omega
    rw [hkk]
  change l.findIdx p + 1 - k = _
  rw [hfind,hpost]
  change _ = (List.ofFn (qZ6 k b w)).findIdx p
  omega
theorem qZ237 {m k b :ℕ} {P :StateKernel m} (ρ :Fin m → ℝ)
    (u :Path m k) (f :Path m b → ℝ) :
    qZ0 P ρ (fun w :Path m (k+b) =>
      if qZ5 k b w = u then f (qZ6 k b w) else 0) =
      pathWeight P ρ u * qZ0 P (qZ3 (u (Fin.last k))) f := by
  classical
  let g :Path m k → ℝ := fun z => if z = u then 1 else 0
  have h :(fun w :Path m (k+b) =>
      if qZ5 k b w = u then f (qZ6 k b w) else 0) =
    (fun w :Path m (k+b) => g (qZ5 k b w) * f (qZ6 k b w)) := by
    funext w
    simp only [g,ite_mul,one_mul,zero_mul]
  rw [h,qZ82 P ρ g f,qZ0]
  simp only [g,ite_mul,one_mul,zero_mul,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
theorem qZ187 {m k b :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (v :Fin m) (u :Path m k) (hk :0 < k)
    (hStop : ∀ w :Path m (k+b),qZ5 k b w = u → k ≤ qZ1 v w)
    {H :ℝ} (hH : ∀ x,qZ73 P v x ≤ H) :
    qZ0 P (qZ3 v) (fun w :Path m (k+b) =>
      if qZ5 k b w = u then (qZ1 v w :ℝ) - k else 0) ≤
      H * qZ0 P (qZ3 v) (fun w :Path m (k+b) =>
        if qZ5 k b w = u then 1 else 0) := by
  classical
  let f (z :Path m b) :ℝ := qZ57 v z
  have he :qZ0 P (qZ3 v) (fun w :Path m (k+b) =>
      if qZ5 k b w = u then (qZ1 v w :ℝ) - k else 0) =
    qZ0 P (qZ3 v) (fun w :Path m (k+b) =>
      if qZ5 k b w = u then f (qZ6 k b w) else 0) := by
    apply congrArg (qZ0 P (qZ3 v))
    funext w
    by_cases hu :qZ5 k b w = u
    · have ht := hStop w hu
      rw [if_pos hu,if_pos hu,← Nat.cast_sub ht,qZ247 v w hk ht]
    · rw [if_neg hu,if_neg hu]
  rw [he,qZ237 (qZ3 v) u f,
    qZ237 (qZ3 v) u (fun _ :Path m b => 1),
    qZ54 hP.2.2.2.1,mul_one,mul_comm H]
  apply mul_le_mul_of_nonneg_left _ (qZ21 hP.2.2.1 (qZ35 v) u)
  change qZ0 P (qZ3 (u (Fin.last k))) (fun z :Path m b => (qZ57 v z :ℝ)) ≤ H
  rw [qZ253 hP.2.2.2.1]
  exact (qZ60 hP v _ _).trans (hH _)
def qZ13 {m N :ℕ} (k :ℕ) (w :Path m N) :Path m (min k N) :=
  qZ10 w 0 (min k N+1) (by have := min_le_right k N; omega)
theorem qZ129 {m N j k :ℕ} (hjk :j ≤ k) {u w :Path m N}
    (h :qZ13 k u = qZ13 k w) :
    qZ13 j u = qZ13 j w := by
  funext i
  let i' :Fin (min k N + 1) := ⟨i.val,
    i.isLt.trans_le (Nat.succ_le_succ (min_le_min hjk le_rfl))⟩
  exact congrFun h i'
theorem qZ89 {m N k :ℕ} (v :Fin m) (w :Path m N) (hk :k ≤ N) :
    qZ1 v w ≤ k ↔ ∃ i :Fin N,i.val < k ∧ w i.succ = v := by
  let tail := List.ofFn (Fin.tail w)
  let p :Fin m → Bool := (· == v)
  have hlen :tail.length = N := List.length_ofFn
  constructor
  · intro h
    have h' :tail.findIdx p + 1 ≤ k := h
    have hidx :tail.findIdx p < tail.length := by omega
    let i :Fin N := ⟨tail.findIdx p,by omega⟩
    refine ⟨i,by change tail.findIdx p < k; omega,?_⟩
    have hm := @List.findIdx_getElem (Fin m) p tail hidx
    simpa only [tail,p,List.getElem_ofFn,Fin.tail,beq_iff_eq,i] using hm
  · rintro ⟨i,hik,hi⟩
    by_contra! h
    have hi' :i.val < tail.findIdx p := by
      change k < tail.findIdx p + 1 at h
      omega
    have hn := List.not_of_lt_findIdx hi'
    have hn' :w i.succ ≠ v := by
      simpa only [tail,p,List.getElem_ofFn,Fin.tail,beq_eq_false_iff_ne] using hn
    exact hn' hi
theorem qZ161 {m N k :ℕ} (v :Fin m) {u w :Path m N}
    (h :qZ13 k u = qZ13 k w) :
    (qZ1 v u ≤ k ↔ qZ1 v w ≤ k) := by
  by_cases hk :k ≤ N
  · simp only [qZ89 v _ hk]
    have hpoint (i :Fin N) (hi :i.val < k) :u i.succ = w i.succ := by
      let j :Fin (min k N + 1) := ⟨i.val+1,by rw [min_eq_left hk]; omega⟩
      have hu :qZ13 k u j = u i.succ :=
        congrArg u (Fin.ext (Nat.zero_add _))
      have hw :qZ13 k w j = w i.succ :=
        congrArg w (Fin.ext (Nat.zero_add _))
      exact hu.symm.trans ((congrFun h j).trans hw)
    constructor <;> rintro ⟨i,hi,hiv⟩
    · exact ⟨i,hi,(hpoint i hi).symm.trans hiv⟩
    · exact ⟨i,hi,(hpoint i hi).trans hiv⟩
  · have hn :N+1 ≤ k := by omega
    exact iff_of_true ((qZ112 v u).trans hn) ((qZ112 v w).trans hn)
def qZ12 {m N M :ℕ} (F :Counts m → ℝ) (n k :ℕ)
    (w :Path m N) (Z :Path m M) :ℝ :=
  F (qZ14 (((List.ofFn (qZ13 k w)).reverse ++
    (List.ofFn Z).drop 1).take n))
def qZ16 {m n :ℕ} (v :Fin m) (Z :Path m n) (k :ℕ) :ℝ :=
  ∑ j :Fin (n+1),if k + j.val ≤ n ∧ Z j = v then 1 else 0
theorem futureRenewalWeight_nonneg {m n :ℕ} (v :Fin m) (Z :Path m n) (k :ℕ) :
    0 ≤ qZ16 v Z k :=
  Finset.sum_nonneg fun j _ => by split <;> norm_num
theorem qZ262 {m n :ℕ} (v :Fin m) (Z :Path m n) (k :ℕ) :
    qZ16 v Z (k+1) ≤ qZ16 v Z k := by
  apply Finset.sum_le_sum
  intro j _
  split_ifs with hleft hright
  · norm_num
  · exfalso
    exact hright ⟨by have := hleft.1; omega,hleft.2⟩
  · norm_num
  · norm_num
theorem qZ114 {m n :ℕ} (v :Fin m) (Z :Path m n) (k :ℕ) (hk :n < k) :
    qZ16 v Z k = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  apply if_neg
  intro h
  have hj := h.1
  omega
theorem qZ103 {m k b :ℕ} {w u :Path m (k+b)} :
    qZ13 k w = qZ13 k u ↔
      qZ5 k b w = qZ5 k b u := by
  have hk :min k (k+b) = k := min_eq_left (Nat.le_add_right _ _)
  constructor
  · intro h
    funext i
    let j :Fin (min k (k+b)+1) := ⟨i.val,by rw [hk]; exact i.isLt⟩
    exact congrFun h j
  · intro h
    funext j
    let i :Fin (k+1) := ⟨j.val,by have := j.isLt; omega⟩
    exact congrFun h i
def qZ50 {m n :ℕ} (k :ℕ) (w :Path m n × Path m n) :
    Path m (min k n) × Path m n :=
  (qZ13 k w.1,w.2)
def qZ56 {m n :ℕ} (P :StateKernel m) (v :Fin m)
    (w :Path m n × Path m n) :ℝ :=
  pathWeight P (qZ3 v) w.1 * pathWeight P (qZ3 v) w.2
theorem qZ157 {m n :ℕ} {P :StateKernel m} (hP : ∀ x y,0 ≤ P x y) (v :Fin m)
    (w :Path m n × Path m n) :0 ≤ qZ56 P v w :=
  mul_nonneg (qZ21 hP (qZ35 v) _) (qZ21 hP (qZ35 v) _)
theorem qZ172 {α β :Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (p :α → ℝ) (r :β → ℝ) (y :β) (q :α → Prop) [DecidablePred q] (f :α → ℝ) :
    (∑ w :α × β,if q w.1 ∧ w.2 = y then p w.1 * r w.2 * f w.1 else 0) =
      r y * ∑ x,if q x then p x * f x else 0 := by
  rw [Fintype.sum_prod_type,Finset.sum_comm,Finset.sum_eq_single y]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    by_cases h :q x
    · simp only [h,true_and,if_true]
      ring
    · simp [h]
  · intro z _ hz
    simp [hz]
  · simp
theorem hardyWords_atom_residual {m n :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (v :Fin m) {H :ℝ} (hH₀ :0 ≤ H)
    (hH : ∀ x,qZ73 P v x ≤ H) (k :ℕ) (hk :1 ≤ k)
    (w₀ :Path m n × Path m n) (hT :k ≤ qZ1 v w₀.1) :
    (∑ w :Path m n × Path m n,if qZ50 k w = qZ50 k w₀ then
      qZ56 P v w * ((qZ1 v w.1 :ℝ) - k) else 0) ≤
        H * ∑ w :Path m n × Path m n,
          if qZ50 k w = qZ50 k w₀ then qZ56 P v w else 0 := by
  classical
  by_cases hkn :k ≤ n
  · obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hkn
    let u := qZ5 k b w₀.1
    let p := pathWeight P (qZ3 v) (n := k+b)
    have hStop (w :Path m (k+b)) (hw :qZ5 k b w = u) :
        k ≤ qZ1 v w := by
      have hp :qZ13 k w = qZ13 k w₀.1 :=
        qZ103.mpr hw
      have hprev := qZ129 (Nat.sub_le k 1) hp
      by_contra! h
      have h' :qZ1 v w ≤ k-1 := by omega
      have ha := (qZ161 v hprev).mp h'
      omega
    have hr := qZ187 hP v u hk hStop hH
    have hp₀ :0 ≤ p w₀.2 := qZ21 hP.2.2.1 (qZ35 v) _
    have hobs (w :Path m (k+b) × Path m (k+b)) :
        qZ50 k w = qZ50 k w₀ ↔
          qZ5 k b w.1 = u ∧ w.2 = w₀.2 := by
      simp only [qZ50,Prod.mk.injEq,qZ103,u]
    simp only [hobs,qZ56]
    rw [qZ172 p p w₀.2 (fun w => qZ5 k b w = u)
      (fun w => (qZ1 v w :ℝ) - k)]
    have hrhs :
        (∑ w :Path m (k+b) × Path m (k+b),
          if qZ5 k b w.1 = u ∧ w.2 = w₀.2 then p w.1 * p w.2 else 0) =
        p w₀.2 * ∑ w :Path m (k+b),if qZ5 k b w = u then p w else 0 := by
      simpa only [mul_one] using
        qZ172 p p w₀.2 (fun w => qZ5 k b w = u) (fun _ => 1)
    rw [hrhs,mul_left_comm H (p w₀.2)]
    apply mul_le_mul_of_nonneg_left _ hp₀
    simpa only [qZ0,mul_ite,mul_zero,mul_one,p] using hr
  · have h₁ :(∑ w :Path m n × Path m n,
        if qZ50 k w = qZ50 k w₀ then
          qZ56 P v w * ((qZ1 v w.1 :ℝ) - k) else 0) ≤ 0 := by
      apply Finset.sum_nonpos
      intro w _
      split
      · apply mul_nonpos_of_nonneg_of_nonpos (qZ157 hP.2.2.1 v w)
        apply sub_nonpos.mpr
        exact_mod_cast (qZ112 v w.1).trans (by omega :n+1 ≤ k)
      · exact le_rfl
    exact h₁.trans (mul_nonneg hH₀ (Finset.sum_nonneg fun w _ => by
      split
      · exact qZ157 hP.2.2.1 v w
      · exact le_rfl))
theorem marked_interior_bridge_sum_le {m n :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (v :Fin m) {g :Path m n → ℝ} (hg : ∀ w,0 ≤ g w)
    {H :ℝ} (hH₁ :1 ≤ H) (hH : ∀ x,qZ73 P v x ≤ H)
    (S T :Finset ℕ) (hS : ∀ a ∈ S,0 < a) (hT : ∀ b ∈ T,0 < b) :
    π v * (∑ a ∈ S,∑ b ∈ T,((a :ℝ) + b + 1)^2 *
        qZ0 P (qZ3 v) (fun w :Path m (a+(n+b)) =>
          qZ11 v w * g (qZ5 n b (qZ6 a (n+b) w)))) ≤
      15 * H^2 * qZ0 P π (fun u => qZ7 v u * g u) := by
  let M (a b :ℕ) (u :Path m n) :=
    ((a :ℝ) + b + 1)^2 * qZ78 P v (u 0) a * qZ78 P v (u (Fin.last n)) b
  calc
    _ = ∑ a ∈ S,∑ b ∈ T,qZ0 P π (fun u => M a b u * (qZ7 v u * g u)) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro b hb
      rw [mul_left_comm,marked_bridge_rooted_factor hP (hS a ha) (hT b hb) v g,
        ← qZ49]
      apply congrArg (qZ0 P π)
      funext u
      dsimp only [M]
      ring
    _ = qZ0 P π (fun u => (∑ a ∈ S,∑ b ∈ T,M a b u) * (qZ7 v u * g u)) := by
      simp_rw [← qZ81]
      apply congrArg (qZ0 P π)
      funext u
      simp only [Finset.sum_mul]
    _ ≤ _ := by
      rw [← qZ49]
      apply qZ26 hP.2.2.1 (fun x => (hP.1 x).le)
      intro u
      exact mul_le_mul_of_nonneg_right (hitMass_two_sided_second_le hP v (u 0) (u (Fin.last n)) hH₁ hH S T)
        (mul_nonneg (qZ67 v _) (hg u))
theorem qZ240 {m n r :ℕ} (hn :0 < n) (hr :0 < r) (v :Fin m) (w :Path m (n+r)) :
    qZ11 v w =
      qZ7 v (Fin.tail (qZ5 n r w)) * qZ9 v (qZ6 n r w) := by
  have hlast :qZ6 n r w (Fin.last r) = w (Fin.last (n+r)) := rfl
  have hcond :
      ((∀ i :Fin n,Fin.tail (qZ5 n r w) i ≠ v) ∧
        (∀ i :Fin r,Fin.init (qZ6 n r w) i ≠ v)) ↔
      (∀ i :Fin (n+r),0 < i.val → w i.castSucc ≠ v) := by
    constructor
    · rintro ⟨hp,hs⟩ i hi
      have hiN := i.isLt
      by_cases hi' :i.val ≤ n
      · let j :Fin n := ⟨i.val-1,by omega⟩
        have he :Fin.tail (qZ5 n r w) j = w i.castSucc := by
          apply congrArg w
          apply Fin.ext
          change 0 + (i.val-1+1) = i.val
          omega
        exact he ▸ hp j
      · let j :Fin r := ⟨i.val-n,by omega⟩
        have he :Fin.init (qZ6 n r w) j = w i.castSucc := by
          apply congrArg w
          apply Fin.ext
          change n + (i.val-n) = i.val
          omega
        exact he ▸ hs j
    · intro h
      constructor
      · intro j
        have hj := j.isLt
        let i :Fin (n+r) := ⟨j.val+1,by omega⟩
        have he :w i.castSucc = Fin.tail (qZ5 n r w) j :=
          congrArg w (Fin.ext (Nat.zero_add _).symm)
        exact he ▸ h i (Nat.succ_pos _)
      · intro j
        let i :Fin (n+r) := ⟨n+j.val,by have := j.isLt; omega⟩
        exact h i (Nat.add_pos_left hn _)
  unfold qZ11 qZ7 qZ9
  simp only [← hcond,hlast]
  split_ifs <;> simp_all
theorem qZ146 {m n :ℕ} (P :StateKernel m) (v :Fin m)
    (hn :0 < n) (S :Finset ℕ) (hS : ∀ r ∈ S,0 < r) (c :ℕ → ℝ) (g :Path m n → ℝ) :
    (∑ r ∈ S,c r * qZ0 P (qZ3 v) (fun w :Path m (n+r) =>
      qZ11 v w * g (qZ5 n r w))) =
      qZ0 P (qZ3 v) (fun u :Path m n =>
        (qZ7 v (Fin.tail u) * g u) * ∑ r ∈ S,c r * qZ78 P v (u (Fin.last n)) r) := by
  calc
    _ = ∑ r ∈ S,c r * qZ0 P (qZ3 v) (fun w :Path m (n+r) =>
        (qZ7 v (Fin.tail (qZ5 n r w)) * g (qZ5 n r w)) *
          qZ9 v (qZ6 n r w)) := by
      apply Finset.sum_congr rfl
      intro r hr
      apply congrArg (c r * ·)
      apply congrArg (qZ0 P (qZ3 v))
      funext w
      rw [qZ240 hn (hS r hr)]
      ring
    _ = ∑ r ∈ S,qZ0 P (qZ3 v) (fun u :Path m n =>
        (qZ7 v (Fin.tail u) * g u) * (c r * qZ78 P v (u (Fin.last n)) r)) := by
      apply Finset.sum_congr rfl
      intro r _
      rw [qZ82 P (qZ3 v) (fun u => qZ7 v (Fin.tail u) * g u)
        (qZ9 v),← qZ49]
      apply congrArg (qZ0 P (qZ3 v))
      funext u
      exact mul_left_comm _ _ _
    _ = _ := by
      rw [← qZ81]
      apply congrArg (qZ0 P (qZ3 v))
      funext u
      rw [Finset.mul_sum]
theorem qZ225 {m N :ℕ} (v :Fin m) (w :Path m N) :
    (∀ i :Fin N,0 < i.val → qZ34 w i.castSucc ≠ v) ↔
      (∀ i :Fin N,0 < i.val → w i.castSucc ≠ v) := by
  constructor
  · intro h i hi
    have hiN := i.isLt
    let j :Fin N := ⟨N-i.val,by omega⟩
    have he :qZ34 w j.castSucc = w i.castSucc := by
      apply congrArg w
      apply Fin.ext
      simp only [Fin.val_rev,Fin.val_castSucc]
      dsimp only [j]
      omega
    exact he ▸ h j (by change 0 < N-i.val; omega)
  · intro h i hi
    have hiN := i.isLt
    let j :Fin N := ⟨N-i.val,by omega⟩
    have he :qZ34 w i.castSucc = w j.castSucc := by
      apply congrArg w
      apply Fin.ext
      simp only [Fin.val_rev,Fin.val_castSucc]
      dsimp only [j]
      omega
    exact he.symm ▸ h j (by change 0 < N-i.val; omega)
theorem qZ96 {m N :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (v :Fin m) (g :Path m N → ℝ) :
    qZ0 P (qZ3 v) (fun w => qZ11 v w * g (qZ34 w)) =
      qZ0 P (qZ3 v) (fun w => qZ11 v w * g w) := by
  apply mul_left_cancel₀ (hP.1 v).ne'
  rw [← qZ104,← qZ104]
  let f (w :Path m N) := if w 0 = v then qZ11 v w * g w else 0
  calc
    _ = qZ0 P π (fun w => f (qZ34 w)) := by
      apply congrArg (qZ0 P π)
      funext w
      have hh :qZ34 w 0 = w (Fin.last N) := by simp [qZ34]
      have hl :qZ34 w (Fin.last N) = w 0 := by
        apply congrArg w
        apply Fin.ext
        simp
      simp only [f,hh,qZ11,hl,qZ225]
      split_ifs <;> simp_all
    _ = _ := qZ121 hP.2.2.2.2.1 f
theorem windowValue_reverse {m N :ℕ} (F :Counts m → ℝ) (w :Fin N → Fin m)
    (t k :ℕ) (ht :t+k ≤ N) :
    qZ22 F (qZ34 w) t k ht =
      qZ22 F w (N-(t+k)) k (by omega) := by
  have hslice :qZ10 (qZ34 w) t k ht = qZ34 (qZ10 w (N-(t+k)) k (by omega)) := by
    funext i
    have hi := i.isLt
    apply congrArg w
    apply Fin.ext
    simp only [Fin.val_rev]
    omega
  unfold qZ22
  rw [hslice,qZ227]
theorem noAnchor_phase_avoidance {m t k :ℕ} (ht :0 < t) (v :Fin m) (w :Path m (t+k)) :
    ((∀ i :Fin t,qZ10 w 1 t (by omega) i ≠ v) ∧
      (∀ i :Fin (k+1),qZ6 t k w i ≠ v)) ↔
      (∀ i :Fin (t+k),Fin.tail w i ≠ v) := by
  constructor
  · rintro ⟨h₁,h₂⟩ i
    have hi := i.isLt
    by_cases hit :i.val < t
    · let j :Fin t := ⟨i.val,hit⟩
      have he :qZ10 w 1 t (by omega) j = Fin.tail w i :=
        congrArg w (Fin.ext (Nat.add_comm _ _))
      exact he ▸ h₁ j
    · let j :Fin (k+1) := ⟨i.val+1-t,by omega⟩
      have he :qZ6 t k w j = Fin.tail w i := by
        apply congrArg w
        apply Fin.ext
        change t + (i.val+1-t) = i.val+1
        omega
      exact he ▸ h₂ j
  · intro h
    constructor
    · intro j
      have hj := j.isLt
      let i :Fin (t+k) := ⟨j.val,by omega⟩
      have he :Fin.tail w i = qZ10 w 1 t (by omega) j :=
        congrArg w (Fin.ext (Nat.add_comm _ _))
      exact he ▸ h i
    · intro j
      have hj := j.isLt
      let i :Fin (t+k) := ⟨t+j.val-1,by omega⟩
      have he :Fin.tail w i = qZ6 t k w j := by
        apply congrArg w
        apply Fin.ext
        change t + j.val - 1 + 1 = t + j.val
        omega
      exact he ▸ h i
theorem noAnchor_phase_eq {m t k :ℕ} (ht :0 < t) (P :StateKernel m) (v :Fin m)
    (g :Path m k → ℝ) :
    qZ76 P v (fun w => qZ7 v w * g w) t =
      qZ0 P (qZ3 v) (fun w :Path m (t+k) =>
        qZ7 v (Fin.tail w) * g (qZ6 t k w)) := by
  unfold qZ76
  apply congrArg (qZ0 P (qZ3 v))
  funext w
  have h := noAnchor_phase_avoidance ht v w
  unfold qZ7
  simp only [← h]
  split_ifs <;> simp_all
theorem noAnchor_phase_zero {m k :ℕ} (P :StateKernel m) (v :Fin m)
    (g :Path m k → ℝ) :
    qZ76 P v (fun w => qZ7 v w * g w) 0 = 0 := by
  unfold qZ76
  rw [qZ30]
  apply Finset.sum_eq_zero
  intro z _
  let u :Path m k := qZ6 0 k (Fin.cons v z)
  have hu :u 0 = v := rfl
  have hz :qZ7 v u = 0 := by
    unfold qZ7
    exact if_neg fun h => h 0 hu
  change qZ19 P (Fin.cons v z) *
    (if ∀ i :Fin 0,qZ10 (Fin.cons v z) 1 0 (by omega) i ≠ v then qZ7 v u * g u else 0) = 0
  simp only [hz,zero_mul,ite_self,mul_zero]
theorem qZ199 {m j :ℕ} (hj :0 < j) {P :StateKernel m}
    (hrow : ∀ x,∑ y,P x y = 1) (v :Fin m) (w :Path m j) :
    qZ7 v (Fin.tail w) * qZ78 P v (w (Fin.last j)) 0 = 0 := by
  by_cases hv :w (Fin.last j) = v
  · have ha : ¬ ∀ i :Fin j,Fin.tail w i ≠ v := by
      intro h
      let i :Fin j := ⟨j-1,by omega⟩
      have he :Fin.tail w i = w (Fin.last j) := by
        apply congrArg w
        apply Fin.ext
        change j-1+1 = j
        omega
      exact h i (he.trans hv)
    simp only [qZ7,if_neg ha,zero_mul]
  · rw [hitMass_zero hrow,qZ195,if_neg hv,sub_self,mul_zero]
theorem qZ176 {m j :ℕ} (hj :0 < j)
    {P :StateKernel m} {π :Fin m → ℝ} (hP :ReversibleKernel P π) (v :Fin m)
    (g :Path m j → ℝ) :
    HasSum (fun r :ℕ => if 0 < r then
      qZ0 P (qZ3 v) (fun w :Path m (j+r) =>
        qZ11 v w * g (qZ5 j r w)) else 0)
      (qZ0 P (qZ3 v) (fun w :Path m j => qZ7 v (Fin.tail w) * g w)) := by
  have hf (r :ℕ) :
      (if 0 < r then qZ0 P (qZ3 v) (fun w :Path m (j+r) =>
        qZ11 v w * g (qZ5 j r w)) else 0) =
        qZ0 P (qZ3 v) (fun w :Path m j =>
          (qZ7 v (Fin.tail w) * g w) * qZ78 P v (w (Fin.last j)) r) := by
    by_cases hr :0 < r
    · rw [if_pos hr]
      calc
        _ = qZ0 P (qZ3 v) (fun w :Path m (j+r) =>
            (qZ7 v (Fin.tail (qZ5 j r w)) * g (qZ5 j r w)) *
              qZ9 v (qZ6 j r w)) := by
          apply congrArg (qZ0 P (qZ3 v))
          funext w
          rw [qZ240 hj hr]
          ring
        _ = _ := qZ82 P (qZ3 v)
          (fun u :Path m j => qZ7 v (Fin.tail u) * g u) (qZ9 v)
    · have hr₀ :r = 0 := by omega
      subst r
      rw [if_neg hr]
      symm
      unfold qZ0
      apply Finset.sum_eq_zero
      intro w _
      dsimp only
      rw [mul_right_comm (qZ7 v (Fin.tail w)) (g w),
        qZ199 hj hP.2.2.2.1,zero_mul,mul_zero]
  simp_rw [hf,qZ0]
  have hsum (w :Path m j) :HasSum
      (fun r :ℕ => pathWeight P (qZ3 v) w *
        ((qZ7 v (Fin.tail w) * g w) * qZ78 P v (w (Fin.last j)) r))
      (pathWeight P (qZ3 v) w * (qZ7 v (Fin.tail w) * g w)) := by
    simpa only [mul_assoc,mul_one] using
      ((hitMass_hasSum hP v (w (Fin.last j))).mul_left (qZ7 v (Fin.tail w) * g w)).mul_left
        (pathWeight P (qZ3 v) w)
  exact hasSum_sum fun w _ => hsum w
theorem hasSum_succ_of_zero {f :ℕ → ℝ} {s :ℝ} (h₀ :f 0 = 0) (hs :HasSum f s) :
    HasSum (fun i :ℕ => f (i+1)) s := by
  have h := hs.summable.tsum_eq_zero_add
  rw [hs.tsum_eq,h₀,zero_add] at h
  rw [h]
  exact ((summable_nat_add_iff 1).2 hs.summable).hasSum
noncomputable def qZ62 {m k :ℕ} (P :StateKernel m) (v :Fin m)
    (g :Path m k → ℝ) (a b :ℕ) :ℝ :=
  qZ0 P (qZ3 v) (fun w :Path m ((a+1)+k+(b+1)) =>
    qZ11 v w * g (qZ6 (a+1) k (qZ5 ((a+1)+k) (b+1) w)))
theorem noAnchorMarkedCharge_hasSum {m k :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (v :Fin m) (g :Path m k → ℝ) (a :ℕ) :
    HasSum (qZ62 P v g a) (qZ76 P v (fun w => qZ7 v w * g w) (a+1)) := by
  let G (u :Path m ((a+1)+k)) := g (qZ6 (a+1) k u)
  have h := qZ176 (by omega :0 < (a+1)+k) hP v G
  have hs := hasSum_succ_of_zero (by simp) h
  rw [noAnchor_phase_eq (Nat.succ_pos a) P v g]
  exact hs
theorem qZ280 {m k :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (v :Fin m) {g :Path m k → ℝ} (hg : ∀ w,0 ≤ g w) :
    Summable (fun z :ℕ × ℕ => qZ62 P v g z.1 z.2) ∧
      π v * (∑' z :ℕ × ℕ,qZ62 P v g z.1 z.2) =
        qZ0 P π (fun w => qZ7 v w * g w) := by
  let G (w :Path m k) := qZ7 v w * g w
  have hG (w :Path m k) :0 ≤ G w := mul_nonneg (qZ67 v w) (hg w)
  have hn (a :ℕ) := noAnchorMarkedCharge_hasSum hP v g a
  have hs := phaseExpect_summable hP v hG
  have hz :(fun z :ℕ × ℕ => 0) ≤ (fun z => qZ62 P v g z.1 z.2) := by
    intro z
    exact Finset.sum_nonneg fun w _ =>
      mul_nonneg (qZ21 hP.2.2.1 (qZ35 v) w)
        (mul_nonneg (by unfold qZ11; split <;> norm_num) (hg _))
  have hprod :Summable (fun z :ℕ × ℕ => qZ62 P v g z.1 z.2) := by
    apply (summable_prod_of_nonneg hz).2
    refine ⟨fun a => (hn a).summable,?_⟩
    simp_rw [(hn _).tsum_eq]
    exact (summable_nat_add_iff 1).2 hs
  refine ⟨hprod,?_⟩
  rw [hprod.tsum_prod]
  simp_rw [(hn _).tsum_eq]
  have hpalm := palmInversion hP v hG
  rw [hs.tsum_eq_zero_add,noAnchor_phase_zero P v g,zero_add] at hpalm
  exact hpalm
theorem tsum_prod_nat_antidiagonal {f :ℕ × ℕ → ℝ} (hf :Summable f) :
    (∑' z :ℕ × ℕ,f z) = ∑' q :ℕ,∑ z ∈ Finset.HasAntidiagonal.antidiagonal q,f z := by
  let e := Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)
  have h :Summable (fun u :Σ q :ℕ,Finset.HasAntidiagonal.antidiagonal q => f (e u)) :=
    e.summable_iff.mpr hf
  calc
    _ = ∑' u :Σ q :ℕ,Finset.HasAntidiagonal.antidiagonal q,f (e u) := (e.tsum_eq f).symm
    _ = ∑' q :ℕ,∑' u :Finset.HasAntidiagonal.antidiagonal q,f u.val :=
      h.tsum_sigma' fun q => (hasSum_fintype _).summable
    _ = _ := by simp only [tsum_fintype,Finset.sum_coe_sort]
theorem noAnchorMarkedCharge_eq_slice {m k L :ℕ} (P :StateKernel m) (v :Fin m)
    (g :Path m k → ℝ) (a b :ℕ) (hL :(a+1)+k+(b+1) = L) :
    qZ62 P v g a b =
      qZ0 P (qZ3 v) (fun w :Path m L =>
        qZ11 v w * g (qZ10 w (a+1) (k+1) (by omega))) := by
  subst L
  unfold qZ62
  apply congrArg (qZ0 P (qZ3 v))
  funext w
  simp only [qZ5,qZ6,qZ48]
  rw [qZ53 w (Nat.zero_add (a+1)) (by omega) (by omega)]
theorem qZ258 {m k :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (v :Fin m) {g :Path m k → ℝ} (hg : ∀ w,0 ≤ g w) :
    π v * (∑' q :ℕ,qZ0 P (qZ3 v) (fun w :Path m (q+k+2) =>
      qZ11 v w * ∑ a :Fin (q+1),
        g (qZ10 w (a.val+1) (k+1) (by have := a.isLt; omega)))) =
      qZ0 P π (fun w => qZ7 v w * g w) := by
  obtain ⟨hs,hpalm⟩ := qZ280 hP v hg
  rw [← hpalm,tsum_prod_nat_antidiagonal hs]
  apply congrArg (π v * ·)
  apply tsum_congr
  intro q
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => qZ62 P v g a b)]
  rw [← Fin.sum_univ_eq_sum_range (fun a :ℕ => qZ62 P v g a (q-a))]
  rw [show qZ0 P (qZ3 v) (fun w :Path m (q+k+2) =>
      qZ11 v w * (∑ a :Fin (q+1),
        g (qZ10 w (a.val+1) (k+1) (by have := a.isLt; omega)))) =
    ∑ a :Fin (q+1),qZ0 P (qZ3 v) (fun w :Path m (q+k+2) =>
      qZ11 v w * g (qZ10 w (a.val+1) (k+1) (by have := a.isLt; omega))) by
    simp only [Finset.mul_sum,qZ46]]
  apply Finset.sum_congr rfl
  intro a _
  have ha := a.isLt
  exact (noAnchorMarkedCharge_eq_slice (L := q+k+2) P v g a.val (q-a.val) (by omega)).symm
def qZ40 {m L k :ℕ} (F :Counts m → ℝ) (w :Path m L) (t :ℕ) :ℝ :=
  if h :t+k ≤ L then qZ22 F w t (k+1) (by omega) else 0
def qZ18 {m L k :ℕ} (F :Counts m → ℝ) (w :Path m L) (t :ℕ) :ℝ :=
  (qZ40 (k := k) F w (t+1) - qZ40 (k := k) F w t)^2
theorem qZ47 {m L k :ℕ} (F :Counts m → ℝ) (w :Path m L) {t :ℕ}
    (ht :t+k ≤ L) :
    qZ40 (k := k) F w t = qZ22 F w t (k+1) (by omega) := dif_pos ht
theorem qZ194 {m L k :ℕ} (F :Counts m → ℝ) (w :Path m L) {t :ℕ}
    (ht :t+k ≤ L) :
    qZ40 (k := k) F (qZ34 w) t = qZ40 (k := k) F w (L-(t+k)) := by
  rw [qZ47 F _ ht,qZ47 F w (show L-(t+k)+k ≤ L by omega),
    windowValue_reverse]
  congr 1
  omega
theorem bridgeCharge_reverse_end {m L k :ℕ} (F :Counts m → ℝ) (w :Path m L)
    (h :k+1 ≤ L) :
    qZ18 (k := k) F (qZ34 w) (L-(k+1)) = qZ18 (k := k) F w 0 := by
  unfold qZ18
  rw [qZ194 F w (by omega),qZ194 F w (by omega)]
  rw [show L-(L-(k+1)+1+k) = 0 by omega,show L-(L-(k+1)+k) = 1 by omega]
  ring
theorem qZ169 {m L k :ℕ} (F :Counts m → ℝ) (w :Path m L)
    (t :ℕ) (ht :t+(k+1) ≤ L) :
    qZ18 (k := k) F w t =
      qZ18 (k := k) F (qZ10 w t (k+2) (by omega)) 0 := by
  unfold qZ18
  rw [qZ47 F w (by omega),qZ47 F w (by omega),
    qZ47 F _ (by omega),qZ47 F _ (by omega)]
  unfold qZ22
  rw [qZ48,qZ48]
  simp only [Nat.add_zero]
theorem bridgeWindow_prefix_zero {m k r :ℕ} (F :Counts m → ℝ) (w :Path m (k+1+r)) :
    qZ40 (k := k) F w 0 = F (occupation (Fin.init (qZ5 (k+1) r w))) := by
  rw [qZ47 F w (by omega)]
  unfold qZ22
  congr 1
theorem qZ87 {m k :ℕ} (P :StateKernel m) (π :Fin m → ℝ)
    (F :Counts m → ℝ) :
    qZ0 P π (fun w :Path m (k+1) => qZ18 (k := k) F w 0) =
      2 * qZ25 k 1 P π F := by
  unfold qZ25
  rw [show 2 * (qZ0 P π _ / 2) = qZ0 P π _ by ring]
  apply congrArg (qZ0 P π)
  funext w
  unfold qZ18
  rw [qZ47 F w (by omega),qZ47 F w (by omega)]
theorem bridgeCharge_prefix_zero {m k r :ℕ} (F :Counts m → ℝ) (w :Path m (k+1+r)) :
    qZ18 (k := k) F w 0 =
      qZ18 (k := k) F (qZ5 (k+1) r w) 0 :=
  qZ169 F w 0 (by omega)
theorem range_succ_image_sum {f :ℕ → ℝ} (Q :ℕ) :
    (∑ q ∈ Finset.range Q,f (q+1)) = ∑ r ∈ (Finset.range Q).image (·+1),f r :=
  (Finset.sum_image (fun _ _ _ _ h => Nat.add_right_cancel h)).symm
theorem bridge_boundary_charge_le {m k :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (v :Fin m) (F :Counts m → ℝ)
    {H :ℝ} (hH₁ :1 ≤ H) (hH : ∀ x,qZ73 P v x ≤ H) (S :Finset ℕ)
    (hS : ∀ r ∈ S,0 < r) :
    π v * (∑ r ∈ S,((r :ℝ) + 1)^2 *
      qZ0 P (qZ3 v) (fun w :Path m (k+1+r) =>
        qZ11 v w * qZ18 (k := k) F w 0)) ≤
      6 * H^2 * (2 * qZ25 k 1 P π F) := by
  let g := fun w :Path m (k+1) => qZ18 (k := k) F w 0
  simp_rw [bridgeCharge_prefix_zero F]
  rw [qZ146 P v (by omega :0 < k+1) S hS _ g]
  have h := qZ144 hP v hH₁ hH (g := g)
    (fun _ => sq_nonneg _) S
  refine (mul_le_mul_of_nonneg_left h (hP.1 v).le).trans ?_
  calc
    _ = 6 * H^2 * (π v * qZ0 P (qZ3 v) (fun w => qZ7 v (Fin.tail w) * g w)) := by ring
    _ ≤ _ := ?_
  rw [← qZ104,← qZ87 P π F]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply qZ26 hP.2.2.1 (fun x => (hP.1 x).le)
  intro w
  change (if w 0 = v then qZ7 v (Fin.tail w) * g w else 0) ≤ g w
  unfold qZ7
  split_ifs <;> simp only [one_mul,zero_mul,le_refl,g,qZ18,sq_nonneg]
theorem bridge_boundary_square_le {m k :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (v :Fin m) (F :Counts m → ℝ) (c :ℝ)
    {H :ℝ} (hH : ∀ x,qZ73 P v x ≤ H) (S :Finset ℕ)
    (hS : ∀ r ∈ S,0 < r) :
    π v * (∑ r ∈ S,(r :ℝ) *
      qZ0 P (qZ3 v) (fun w :Path m (k+1+r) =>
        qZ11 v w * (qZ40 (k := k) F w 0 - c)^2)) ≤
      H * qZ159 P π v k F c := by
  simp_rw [bridgeWindow_prefix_zero F]
  rw [qZ146 P v (by omega :0 < k+1) S hS (fun r => r)
    (fun u :Path m (k+1) => (F (occupation (Fin.init u)) - c)^2)]
  exact qZ154 hP v F c hH S
theorem bridge_range_antidiagonal_le (f :ℕ → ℕ → ℝ) (hf : ∀ a b,0 ≤ f a b) (Q :ℕ) :
    (∑ q ∈ Finset.range Q,∑ a ∈ Finset.Icc 1 q,f a (q+1-a)) ≤
      ∑ a ∈ Finset.Icc 1 Q,∑ b ∈ Finset.Icc 1 Q,f a b := by
  let S := Finset.Icc 1 Q
  let T := (Finset.range Q).sigma (Finset.Icc 1)
  let e :(Σ _ :ℕ,ℕ) → ℕ × ℕ := fun x => (x.2,x.1+1-x.2)
  rw [Finset.sum_sigma' (Finset.range Q) (Finset.Icc 1) (fun q a => f a (q+1-a)),
    ← Finset.sum_product (f := fun x :ℕ × ℕ => f x.1 x.2)]
  change ∑ x ∈ T,f (e x).1 (e x).2 ≤ ∑ y ∈ S.product S,f y.1 y.2
  have hinj :Set.InjOn e ↑T := by
    intro a ha b hb he
    have ha' := (Finset.mem_Icc.mp (Finset.mem_sigma.mp (show a ∈ T from ha)).2).2
    have hb' := (Finset.mem_Icc.mp (Finset.mem_sigma.mp (show b ∈ T from hb)).2).2
    have h₂ := congrArg Prod.fst he
    have h₁ := congrArg Prod.snd he
    change a.2 = b.2 at h₂
    change a.1+1-a.2 = b.1+1-b.2 at h₁
    exact Sigma.ext (by omega) (heq_of_eq h₂)
  rw [← Finset.sum_image (f := fun y :ℕ × ℕ => f y.1 y.2) hinj]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ => hf x.1 x.2)
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨hy₁,hy₂⟩ := Finset.mem_sigma.mp hy
  have hq := Finset.mem_range.mp hy₁
  obtain ⟨ha₁,ha₂⟩ := Finset.mem_Icc.mp hy₂
  apply Finset.mem_product.mpr
  dsimp only [e]
  exact ⟨Finset.mem_Icc.mpr ⟨ha₁,by omega⟩,Finset.mem_Icc.mpr ⟨by omega,by omega⟩⟩
theorem bridge_interior_eq_marked {m k L a b :ℕ}
    (P :StateKernel m) (v :Fin m) (F :Counts m → ℝ) (hL :a+(k+1+b) = L) :
    qZ0 P (qZ3 v) (fun w :Path m L =>
      qZ11 v w * qZ18 (k := k) F w a) =
    qZ0 P (qZ3 v) (fun w :Path m (a+(k+1+b)) =>
      qZ11 v w * qZ18 (k := k) F
        (qZ5 (k+1) b (qZ6 a (k+1+b) w)) 0) := by
  subst L
  apply congrArg (qZ0 P (qZ3 v))
  funext w
  apply congrArg (qZ11 v w * ·)
  simp only [qZ5,qZ6,qZ48,Nat.add_zero]
  exact qZ169 F w a (by omega)
theorem wordExpect_returnCycle_mono {m L :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (v :Fin m) {g h :Path m L → ℝ} (hle : ∀ w,g w ≤ h w) :
    qZ0 P (qZ3 v) (fun w => qZ11 v w * g w) ≤
      qZ0 P (qZ3 v) (fun w => qZ11 v w * h w) := by
  apply qZ26 hP.2.2.1 (qZ35 v)
  intro w
  apply mul_le_mul_of_nonneg_left (hle w)
  unfold qZ11
  split <;> norm_num
theorem bridge_return_reversal {m L k r :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (v :Fin m) (F :Counts m → ℝ) (c :ℝ)
    (hL :k+1+r = L) :
    (qZ0 P (qZ3 v) (fun w :Path m L =>
      qZ11 v w * qZ18 (k := k) F w r) =
        qZ0 P (qZ3 v) (fun w :Path m L =>
      qZ11 v w * qZ18 (k := k) F w 0)) ∧
    (qZ0 P (qZ3 v) (fun w :Path m L =>
      qZ11 v w * (qZ40 (k := k) F w (r+1) - c)^2) =
        qZ0 P (qZ3 v) (fun w :Path m L =>
      qZ11 v w * (qZ40 (k := k) F w 0 - c)^2)) := by
  constructor
  · rw [← qZ96 hP v (fun w => qZ18 (k := k) F w r)]
    apply congrArg (qZ0 P (qZ3 v))
    funext w
    rw [show r = L-(k+1) by omega,bridgeCharge_reverse_end F w (by omega)]
  · rw [← qZ96 hP v (fun w => (qZ40 (k := k) F w (r+1) - c)^2)]
    apply congrArg (qZ0 P (qZ3 v))
    funext w
    rw [qZ194 F w (by omega),show L-(r+1+k) = 0 by omega]
noncomputable def qZ234 {m k :ℕ} (P :StateKernel m) (v :Fin m)
    (F :Counts m → ℝ) (r :ℕ) :ℝ :=
  qZ0 P (qZ3 v) (fun w :Path m (k+1+r) =>
    qZ11 v w * qZ18 (k := k) F w 0)
noncomputable def qZ170 {m k :ℕ} (P :StateKernel m) (v :Fin m)
    (F :Counts m → ℝ) (c :ℝ) (r :ℕ) :ℝ :=
  qZ0 P (qZ3 v) (fun w :Path m (k+1+r) =>
    qZ11 v w * (qZ40 (k := k) F w 0 - c)^2)
noncomputable def qZ90 {m k :ℕ} (P :StateKernel m) (v :Fin m)
    (F :Counts m → ℝ) (a b :ℕ) :ℝ :=
  ((a :ℝ) + b + 1)^2 * qZ0 P (qZ3 v) (fun w :Path m (a+(k+1+b)) =>
    qZ11 v w * qZ18 (k := k) F
      (qZ5 (k+1) b (qZ6 a (k+1+b) w)) 0)
theorem bridge_interior_cost_nonneg {m k :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (v :Fin m) (F :Counts m → ℝ) (a b :ℕ) :
    0 ≤ qZ90 (k := k) P v F a b := by
  apply mul_nonneg (sq_nonneg _)
  exact Finset.sum_nonneg fun w _ =>
    mul_nonneg (qZ21 hP.2.2.1 (qZ35 v) w)
      (mul_nonneg (by unfold qZ11; split <;> norm_num) (sq_nonneg _))
noncomputable def qZ168 {m k :ℕ} (P :StateKernel m) (v :Fin m)
    (F :Counts m → ℝ) (c :ℝ) (q :ℕ) :ℝ :=
  qZ0 P (qZ3 v) (fun w :Path m (k+1+(q+1)) => qZ11 v w *
    ∑ t ∈ Finset.Icc 1 (q+1),(qZ40 (k := k) F w t - c)^2)
theorem bridgeNoAnchorCost_le {m k :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (v :Fin m) (F :Counts m → ℝ) (c :ℝ) (q :ℕ) :
    qZ168 (k := k) P v F c q ≤
      2 * (((q+1 :ℕ) :ℝ) + 1)^2 * qZ234 (k := k) P v F (q+1) +
      (∑ a ∈ Finset.Icc 1 q,qZ90 (k := k) P v F a (q+1-a)) +
      2 * (q+1 :ℕ) * qZ170 (k := k) P v F c (q+1) := by
  let r := q+1
  let e := ((r :ℝ) + 1)^2
  let L := k+1+r
  let a (w :Path m L) := qZ40 (k := k) F w
  let p := qZ0 (n := L) P (qZ3 v)
  let σ := qZ11 (N := L) v
  let A (t :ℕ) := p (fun w => σ w * qZ18 (k := k) F w t)
  let B (t :ℕ) := p (fun w => σ w * (a w t - c)^2)
  have hrev := bridge_return_reversal (k := k) (r := r) hP v F c (rfl :k+1+r = L)
  have hA :A r = A 0 := hrev.1
  have hB :B (r+1) = B 0 := hrev.2
  calc
    _ ≤ p (fun w => σ w * (e * (∑ t ∈ Finset.range (r+1),qZ18 (k := k) F w t) +
        (r :ℝ) * ((a w 0 - c)^2 + (a w (r+1) - c)^2))) := by
      apply wordExpect_returnCycle_mono hP v
      intro w
      apply (TB.affine_bridge_sharp (a w) c r).trans
      gcongr
      · dsimp only [e]
        have h :(0 :ℝ) ≤ (r :ℝ) + 1 := by positivity
        nlinarith only [h]
      · exact le_rfl
    _ = e * (∑ t ∈ Finset.range (r+1),A t) + r * (B 0 + B (r+1)) := by
      change qZ0 P (qZ3 v) _ = _
      simp only [mul_add,mul_left_comm (σ _),qZ91,qZ49,
        Finset.mul_sum,qZ81,A,B,p]
    _ = 2 * e * A 0 + (∑ t ∈ Finset.Icc 1 q,e * A t) + 2 * r * B 0 := by
      rw [hB,Finset.sum_range_succ,Finset.sum_range_eq_add_Ico _ (by omega),hA,
        show Finset.Ico 1 r = Finset.Icc 1 q by
          ext t
          simp only [r,Finset.mem_Ico,Finset.mem_Icc]
          omega,← Finset.mul_sum]
      ring
    _ = _ := by
      change 2 * e * _ + _ + 2 * (r :ℝ) * _ = 2 * e * _ + _ + 2 * (r :ℝ) * _
      congr 2
      apply Finset.sum_congr rfl
      intro t ht
      obtain ⟨ht₁,ht₂⟩ := Finset.mem_Icc.mp ht
      simp only [A,p,σ,qZ90]
      rw [bridge_interior_eq_marked P v F (a := t) (b := q+1-t) (show t+(k+1+(q+1-t)) = L by
        dsimp only [L,r]
        omega)]
      congr 1
      dsimp only [e,r]
      rw [← Nat.cast_add,show t+(q+1-t) = q+1 by omega]
theorem bridgeNoAnchorCost_palm {m k :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (v :Fin m) (F :Counts m → ℝ) (c :ℝ) :
    π v * (∑' q :ℕ,qZ168 (k := k) P v F c q) =
      qZ0 P π (fun w :Path m k => qZ7 v w * (F (occupation w) - c)^2) := by
  rw [← qZ258 hP v (g := fun w :Path m k => (F (occupation w) - c)^2)
    (fun _ => sq_nonneg _)]
  apply congrArg (π v * ·)
  apply tsum_congr
  intro q
  unfold qZ168
  have he :k+1+(q+1) = q+k+2 := by omega
  rw [show (qZ0 P (qZ3 v) (fun w :Path m (k+1+(q+1)) =>
      qZ11 v w * ∑ t ∈ Finset.Icc 1 (q+1),(qZ40 (k := k) F w t - c)^2)) =
    (fun L :ℕ => qZ0 P (qZ3 v) (fun w :Path m L =>
      qZ11 v w * ∑ t ∈ Finset.Icc 1 (q+1),(qZ40 (k := k) F w t - c)^2)) (q+k+2) by
    exact congrArg (fun L :ℕ => qZ0 P (qZ3 v) (fun w :Path m L =>
      qZ11 v w * ∑ t ∈ Finset.Icc 1 (q+1),(qZ40 (k := k) F w t - c)^2)) he]
  apply congrArg (qZ0 P (qZ3 v))
  funext w
  apply congrArg (qZ11 v w * ·)
  rw [← Finset.Ico_add_one_right_eq_Icc,← Finset.sum_Ico_add' _ 0 (q+1) 1,← Finset.range_eq_Ico,
    ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro a _
  rw [qZ47 F w (by have := a.isLt; omega)]
  rfl
theorem noAnchor_affine_estimate {m k :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (v :Fin m) (F :Counts m → ℝ) (c :ℝ)
    {H :ℝ} (hH₁ :1 ≤ H) (hH : ∀ x,qZ73 P v x ≤ H) :
    qZ0 P π (fun w :Path m k => qZ7 v w * (F (occupation w) - c)^2) ≤
      60 * H^2 * qZ25 k 1 P π F + 2 * H * qZ159 P π v k F c := by
  let E := 2 * qZ25 k 1 P π F
  let J := qZ159 P π v k F c
  let g := fun w :Path m (k+1) => qZ18 (k := k) F w 0
  have hE :0 ≤ E := by
    change 0 ≤ 2 * qZ25 k 1 P π F
    rw [← qZ87]
    exact Finset.sum_nonneg fun w _ =>
      mul_nonneg (qZ21 hP.2.2.1 (fun x => (hP.1 x).le) w) (sq_nonneg _)
  have h₀ (q :ℕ) :0 ≤ π v * qZ168 (k := k) P v F c q := by
    apply mul_nonneg (hP.1 v).le
    exact Finset.sum_nonneg fun w _ =>
      mul_nonneg (qZ21 hP.2.2.1 (qZ35 v) w)
        (mul_nonneg (by unfold qZ11; split <;> norm_num)
          (Finset.sum_nonneg fun t _ => sq_nonneg _))
  rw [← bridgeNoAnchorCost_palm hP v F c,← tsum_mul_left]
  apply Real.tsum_le_of_sum_range_le h₀
  intro Q
  let S := (Finset.range Q).image (·+1)
  let T := Finset.Icc 1 Q
  have hS : ∀ r ∈ S,0 < r := by
    intro r hr
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hr
    omega
  have hT : ∀ a ∈ T,0 < a := fun a ha => (Finset.mem_Icc.mp ha).1
  have hstart := bridge_boundary_charge_le (k := k) hP v F hH₁ hH S hS
  have hboundary := bridge_boundary_square_le (k := k) hP v F c hH S hS
  have hinterior := marked_interior_bridge_sum_le hP v (g := g) (fun _ => sq_nonneg _) hH₁ hH T T hT hT
  have hav :qZ0 P π (fun w => qZ7 v w * g w) ≤ E := by
    change _ ≤ 2 * qZ25 k 1 P π F
    rw [← qZ87]
    apply qZ26 hP.2.2.1 (fun x => (hP.1 x).le)
    intro w
    unfold qZ7
    split <;> simp [g,qZ18,sq_nonneg]
  have hinterior' :π v * (∑ a ∈ T,∑ b ∈ T,qZ90 (k := k) P v F a b) ≤
      15 * H^2 * E :=
    hinterior.trans (mul_le_mul_of_nonneg_left hav (by positivity))
  have hrect := bridge_range_antidiagonal_le (qZ90 (k := k) P v F)
    (bridge_interior_cost_nonneg (k := k) hP v F) Q
  calc
    _ ≤ π v * (∑ q ∈ Finset.range Q,
        (2 * (((q+1 :ℕ) :ℝ) + 1)^2 * qZ234 (k := k) P v F (q+1) +
        (∑ a ∈ Finset.Icc 1 q,qZ90 (k := k) P v F a (q+1-a)) +
        2 * (q+1 :ℕ) * qZ170 (k := k) P v F c (q+1))) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left
        (bridgeNoAnchorCost_le (k := k) hP v F c q) (hP.1 v).le
    _ = 2 * (π v * ∑ r ∈ S,((r :ℝ) + 1)^2 * qZ234 (k := k) P v F r) +
        π v * (∑ q ∈ Finset.range Q,∑ a ∈ Finset.Icc 1 q,qZ90 (k := k) P v F a (q+1-a)) +
        2 * (π v * ∑ r ∈ S,(r :ℝ) * qZ170 (k := k) P v F c r) := by
      simp only [Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum,mul_add,mul_left_comm (π v) 2]
      rw [range_succ_image_sum (f := fun r => ((r :ℝ) + 1)^2 * qZ234 (k := k) P v F r),
        range_succ_image_sum (f := fun r => (r :ℝ) * qZ170 (k := k) P v F c r)]
    _ ≤ 2 * (6 * H^2 * E) + 15 * H^2 * E + 2 * (H * J) := by
      exact add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left hstart (by norm_num))
        ((mul_le_mul_of_nonneg_left hrect (hP.1 v).le).trans hinterior'))
        (mul_le_mul_of_nonneg_left hboundary (by norm_num))
    _ ≤ _ := by
      have h :0 ≤ H^2 * E := mul_nonneg (sq_nonneg _) hE
      dsimp only [E,J] at h ⊢
      nlinarith only [h]
theorem qZ147 {m N :ℕ} (v :Fin m) (w :Path m N)
    (hw :w 0 = v) (r :ℕ) :
    ((qZ8 v w).take r).count v = if 0 < r then 1 else 0 := by
  cases r with
  | zero => simp
  | succ r =>
    let l := List.ofFn (Fin.tail w)
    have hnone :v ∉ l.take (min r (l.findIdx (· == v))) := by
      intro hmem
      obtain ⟨i,hi,hget⟩ := List.mem_iff_getElem.mp hmem
      have hil :i < l.length := by rw [List.length_take] at hi; omega
      have hi' :i < l.findIdx (· == v) := by rw [List.length_take] at hi; omega
      have he :l[i] = v := by simpa only [List.getElem_take] using hget
      exact (beq_eq_false_iff_ne.mp (List.not_of_lt_findIdx hi')) he
    have hlist :List.ofFn w = v :: l := by rw [List.ofFn_succ,hw]; rfl
    rw [qZ8,qZ1,hlist]
    change (((v :: l).take (l.findIdx (· == v) + 1)).take (r+1)).count v = _
    rw [List.take_succ_cons,List.take_succ_cons,List.take_take,
      List.count_cons_self,List.count_eq_zero_of_not_mem hnone]
    simp
theorem qZ115 {m N K :ℕ} (v :Fin m) (ω :Fin K → Path m N) :
    qZ2 v ω 0 = 0 := by simp [qZ2]
theorem qZ184 {m N K :ℕ} (v :Fin m) (ω :Fin (K+1) → Path m N) (i :ℕ) :
    qZ2 v ω (i+1) =
      qZ1 v (ω 0) + qZ2 v (Fin.tail ω) i := by
  unfold qZ2
  rw [List.ofFn_succ,List.take_succ_cons,List.flatMap_cons,List.length_append,qZ17]
  rfl
theorem qZ185 {m N K :ℕ} (v :Fin m) (ω :Fin K → Path m N) :
    qZ2 v ω K = (qZ4 v ω).length := by
  unfold qZ2 qZ4
  rw [List.take_of_length_le (show (List.ofFn ω).length ≤ K by simp)]
theorem excursionCount_before {m N K :ℕ} (v :Fin m) (ω :Fin K → Path m N)
    (hω : ∀ i,ω i 0 = v) (r :ℕ) :
    ((qZ4 v ω).take r).count v =
      ∑ i :Fin K,if qZ2 v ω i.val < r then 1 else 0 := by
  induction K generalizing r with
  | zero => simp [qZ4]
  | succ K ih =>
    let ω' := Fin.tail ω
    let d := qZ1 v (ω 0)
    have hconcat :qZ4 v ω =
        qZ8 v (ω 0) ++ qZ4 v ω' := by
      simp only [qZ4,List.ofFn_succ,List.flatMap_cons]
      rfl
    rw [hconcat,List.take_append,List.count_append,qZ17,
      qZ147 v _ (hω 0),ih ω' (fun i => hω i.succ),
      Fin.sum_univ_succ]
    simp only [Fin.val_zero,qZ115]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp only [Fin.val_succ,qZ184]
    apply if_congr _ rfl rfl
    change (qZ2 v ω' i.val < r-d ↔ d+qZ2 v ω' i.val < r)
    omega
theorem excursionCount_complete {m N K :ℕ} (v :Fin m) (ω :Fin (K+1) → Path m N)
    (hω : ∀ i,ω i 0 = v) (n :ℕ) (hn :n < K+1) :
    ((qZ4 v ω).take (n+1)).count v =
      1 + ∑ i :Fin (K+1),if qZ2 v ω (i.val+1) ≤ n then 1 else 0 := by
  rw [excursionCount_before v ω hω,Fin.sum_univ_succ]
  simp only [Fin.val_zero,qZ115,if_pos (Nat.succ_pos _)]
  rw [Fin.sum_univ_castSucc]
  have hlast : ¬ qZ2 v ω ((Fin.last K).val+1) ≤ n := by
    rw [Fin.val_last,qZ185]
    exact fun h => (not_le_of_gt hn) ((qZ101 v ω).trans h)
  rw [if_neg hlast,add_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [Fin.val_succ,Fin.val_castSucc,Nat.lt_succ_iff]
theorem qZ24 {m N :ℕ} (P :StateKernel m) (v :Fin m)
    {f g :Path m N → ℝ} (hfg : ∀ w,w 0 = v → f w = g w) :
    qZ0 P (qZ3 v) f = qZ0 P (qZ3 v) g := by
  simp only [qZ30]
  exact Finset.sum_congr rfl fun z _ => congrArg (qZ19 P (Fin.cons v z) * ·)
    (hfg (Fin.cons v z) rfl)
theorem qZ116 {m N K :ℕ} (P :StateKernel m) (v :Fin m)
    {f g :(Fin K → Path m N) → ℝ}
    (hfg : ∀ ω,(∀ i,ω i 0 = v) → f ω = g ω) :
    qZ15 (fun w => pathWeight P (qZ3 v) w) f =
      qZ15 (fun w => pathWeight P (qZ3 v) w) g := by
  unfold qZ15
  apply Finset.sum_congr rfl
  intro ω _
  by_cases hω : ∀ i,ω i 0 = v
  · rw [hfg ω hω]
  · push Not at hω
    obtain ⟨i,hi⟩ := hω
    have hz :(∏ i,pathWeight P (qZ3 v) (ω i)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [pathWeight,qZ3,hi])
    rw [hz,zero_mul,zero_mul]
def qZ32 {m :ℕ} (v :Fin m) (l :List (Fin m)) :ℕ :=
  l.tail.findIdx (· == v) + 1
theorem qZ84 {m N :ℕ} (v :Fin m) (w :Path m N) :
    qZ32 v (List.ofFn w) = qZ1 v w := by
  rw [qZ32,List.ofFn_succ]
  rfl
theorem qZ118 {m :ℕ} (v :Fin m) (l :List (Fin m)) (n :ℕ) :
    qZ32 v (l.take (n+1)) = min n (qZ32 v l - 1) + 1 := by
  cases l with
  | nil => simp [qZ32]
  | cons x l => simp [qZ32,List.take_succ_cons]
theorem qZ175 {m N K :ℕ} (v :Fin m) (ω :Fin (K+1) → Path m N) :
    qZ4 v ω =
      qZ8 v (ω 0) ++ qZ4 v (Fin.tail ω) := by
  rw [qZ4,List.ofFn_succ,List.flatMap_cons]
  rfl
theorem qZ88 {m N :ℕ} (v :Fin m) (w :Path m N) :
    qZ8 v w = w 0 ::
      (List.ofFn (Fin.tail w)).take ((List.ofFn (Fin.tail w)).findIdx (· == v)) := by
  unfold qZ8 qZ1
  rw [List.ofFn_succ,List.take_succ_cons]
  rfl
theorem qZ167 {m N K :ℕ}
    (v :Fin m) (ω :Fin (K+1) → Path m N) (hw :ω 0 0 = v) :
    ∃ u,qZ4 v ω = v :: u := by
  rw [qZ175,qZ88,hw,List.cons_append]
  exact ⟨_,rfl⟩
theorem qZ198 {m N K :ℕ}
    (v :Fin m) (ω :Fin (K+1+1) → Path m N) (hw : ∀ i,ω i 0 = v) :
    qZ32 v (qZ4 v ω) = qZ1 v (ω 0) := by
  obtain ⟨u,hu⟩ := qZ167 v (Fin.tail ω) (hw (Fin.succ 0))
  rw [qZ175,qZ88,List.cons_append,hu]
  unfold qZ32 qZ1
  simp only [List.tail_cons,List.findIdx_append,List.findIdx_take,
    List.length_take,List.findIdx_cons,beq_self_eq_true,cond_true]
  rw [min_self,min_eq_left List.findIdx_le_length,if_neg (lt_irrefl _),Nat.zero_add]
noncomputable def qZ37 {m :ℕ} (v :Fin m) (n :ℕ) (F :Counts m → ℝ)
    (l :List (Fin m)) :ℝ :=
  let d := qZ32 v (l.take (n+1))
  if d ≤ n then
    ((l.take (n+1)).count v - 1 :ℕ) *
      (F (qZ14 (l.take n)) - F (qZ14 ((l.drop d).take n)))^2
  else 0
theorem qZ85 {m :ℕ} (v :Fin m) (n :ℕ) (F :Counts m → ℝ)
    (hn :1 ≤ n) (l :List (Fin m)) :
    qZ37 v n F (l.take (2*n)) = qZ37 v n F l := by
  unfold qZ37
  simp only [List.take_take,min_eq_left (show n+1 ≤ 2*n by omega),min_eq_left (show n ≤ 2*n by omega)]
  split_ifs with hd
  · rw [List.drop_take,List.take_take,min_eq_left (show n ≤ 2*n-qZ32 v (l.take (n+1)) by omega)]
  · rfl
theorem qZ178 {m :ℕ} (v :Fin m) (n :ℕ) (F :Counts m → ℝ) (l :List (Fin m)) :
    qZ37 v n F l =
      if qZ32 v l ≤ n then
        ((l.take (n+1)).count v - 1 :ℕ) *
          (F (qZ14 (l.take n)) - F (qZ14 ((l.drop (qZ32 v l)).take n)))^2
      else 0 := by
  unfold qZ37
  rw [qZ118]
  have hd :0 < qZ32 v l := Nat.succ_pos _
  by_cases h :qZ32 v l ≤ n
  · rw [if_pos h,min_eq_right (by omega),Nat.sub_add_cancel (by omega),if_pos h]
  · rw [if_neg h,min_eq_left (by omega)]
    exact if_neg (by omega)
theorem qZ230 {m N K :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (v :Fin m) (n :ℕ) (F :Counts m → ℝ)
    (hn :1 ≤ n) (hK :2*n ≤ K+1+1) (hN :2*n ≤ N+1) :
    (∑ i :Fin (K+1+1),qZ51 (N := N) P v n F i) =
      qZ0 P (qZ3 v) (fun w :Path m N => qZ37 v n F (List.ofFn w)) := by
  rw [qZ160]
  calc
    _ = qZ15 (fun w :Path m N => pathWeight P (qZ3 v) w)
        (fun ω :Fin (K+1+1) → Path m N => qZ37 v n F (qZ4 v ω)) := by
      apply qZ116 P v
      intro ω hw
      have hnK :n < K+1+1 := by omega
      have hcount := excursionCount_complete v ω hw n hnK
      rw [qZ178,qZ198 v ω hw]
      unfold qZ111 qZ23
      let s :ℕ := ∑ i :Fin (K+1+1),if qZ2 v ω (i.val+1) ≤ n then 1 else 0
      have hcast :(s :ℝ) = ∑ i :Fin (K+1+1),
          if qZ2 v ω (i.val+1) ≤ n then (1 :ℝ) else 0 := by
        simp only [s,Nat.cast_sum]
        apply Finset.sum_congr rfl
        intro i _
        split <;> simp
      rw [hcount]
      change _ = if qZ1 v (ω 0) ≤ n then ((1+s-1 :ℕ) :ℝ) * _ else 0
      rw [show 1+s-1 = s by omega,hcast]
      split_ifs with hd
      · rfl
      · have hzero (i :Fin (K+1+1)) : ¬ qZ2 v ω (i.val+1) ≤ n := by
          rw [qZ184]
          omega
        simp only [if_neg (hzero _),Finset.sum_const_zero,zero_mul]
    _ = qZ15 (fun w :Path m N => pathWeight P (qZ3 v) w)
        (fun ω :Fin (K+1+1) → Path m N =>
          qZ37 v n F ((qZ4 v ω).take (2*n))) := by
      simp only [qZ85 v n F hn]
    _ = qZ0 P (qZ3 v) (fun w :Path m N => qZ37 v n F ((List.ofFn w).take (2*n))) :=
      qZ86 hP.2.2.2.1 v (2*n) hK hN (qZ37 v n F)
    _ = _ := by simp only [qZ85 v n F hn]
theorem qZ156 {m N :ℕ} (v :Fin m) (w :Path m N) (z :List (Fin m)) :
    qZ32 v (qZ8 v w ++ v :: z) = qZ1 v w := by
  rw [qZ88,List.cons_append]
  unfold qZ32 qZ1
  simp only [List.tail_cons,List.findIdx_append,List.findIdx_take,
    List.length_take,List.findIdx_cons,beq_self_eq_true,cond_true]
  rw [min_self,min_eq_left List.findIdx_le_length,if_neg (lt_irrefl _),Nat.zero_add]
theorem completeListCost_after_block {m N :ℕ} (v :Fin m) (n :ℕ) (F :Counts m → ℝ)
    (w :Path m N) (hw :w 0 = v)
    (u :List (Fin m)) (h :qZ1 v w ≤ n) :
    qZ37 v n F (qZ8 v w ++ v :: u) =
      (((v :: u).take (n+1-qZ1 v w)).count v :ℝ) *
        (F (qZ14 ((qZ8 v w ++ v :: u).take n)) -
        F (qZ14 ((v :: u).take n)))^2 := by
  rw [qZ178,qZ156,if_pos h,List.take_append,
    qZ17,List.take_of_length_le (by rw [qZ17]; omega),
    List.count_append]
  have hc :(qZ8 v w).count v = 1 := by
    have hp :0 < (qZ8 v w).length := by
      rw [qZ17]
      exact qZ36 v w
    simpa only [List.take_of_length_le le_rfl,if_pos hp] using
      qZ147 v w hw (qZ8 v w).length
  rw [hc,show ∀ x :ℕ,1+x-1 = x from fun x => by omega,
    ← qZ17 v w,List.drop_append_length]
theorem qZ158 {m n :ℕ} (v :Fin m) (z :Path m n) {d :ℕ} (hd :d ≤ n) :
    qZ16 v z d = ((List.ofFn z).take (n+1-d)).count v := by
  let u := qZ10 z 0 (n+1-d) (by omega)
  let e :Fin (n+1-d) ↪ Fin (n+1) :=
    ⟨Fin.castLE (by omega),fun _ _ h => Fin.ext (congrArg (fun i :Fin (n+1) => i.val) h)⟩
  have hu :List.ofFn u = (List.ofFn z).take (n+1-d) := by
    rw [show u = qZ10 z 0 (n+1-d) (by omega) from rfl,qZ55,List.drop_zero]
  rw [← hu,← qZ135]
  simp only [occupation,Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
    qZ16]
  let f (i :Fin (n+1)) :ℝ := if d+i.val ≤ n ∧ z i = v then 1 else 0
  calc
    (∑ i,f i) = ∑ i ∈ Finset.univ.map e,f i := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      apply if_neg
      intro hp
      apply hi
      have h :i.val < n+1-d := by have := hp.1; omega
      exact Finset.mem_map.mpr ⟨⟨i.val,h⟩,Finset.mem_univ _,Fin.ext rfl⟩
    _ = _ := by
      rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro i _
      have h :d + (e i).val ≤ n := by
        change d+i.val ≤ n
        have := i.isLt
        omega
      have hz :z (e i) = u i := congrArg z (Fin.ext (Nat.zero_add _).symm)
      simp only [f,h,true_and,hz]
theorem completeListCost_append_take {m :ℕ} (v :Fin m) (n :ℕ) (F :Counts m → ℝ)
    (u z :List (Fin m)) (r :ℕ) (hr :n+1 ≤ r)
    (hd :qZ32 v ((u ++ z).take (n+1)) ≤ u.length) :
    qZ37 v n F (u ++ z.take r) = qZ37 v n F (u ++ z) := by
  have ht (t :ℕ) (ht :t ≤ u.length+r) :
      (u ++ z.take r).take t = (u ++ z).take t := by
    simp only [List.take_append,List.take_take]
    rw [min_eq_left (by omega :t-u.length ≤ r)]
  unfold qZ37
  rw [ht (n+1) (by omega),ht n (by omega)]
  dsimp only
  split_ifs with hdn
  · let d := qZ32 v ((u ++ z).take (n+1))
    have hdrop :((u ++ z.take r).drop d).take n = ((u ++ z).drop d).take n := by
      have hd' :d ≤ u.length := hd
      have h := congrArg (List.drop d) (ht (n+d) (by omega))
      rw [List.drop_take,List.drop_take,Nat.add_sub_cancel] at h
      exact h
    rw [hdrop]
  · rfl
theorem completeListCost_root_pair {m n N :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (v :Fin m) (F :Counts m → ℝ)
    (hn :1 ≤ n) (hN :2*n ≤ N+1) :
    qZ0 P (qZ3 v) (fun w :Path m N => qZ37 v n F (List.ofFn w)) =
      qZ0 P (qZ3 v) (fun w :Path m n =>
        if qZ1 v w ≤ n then
          qZ0 P (qZ3 v) (fun z :Path m n =>
            qZ16 v z (qZ1 v w) *
              (F (qZ14 ((qZ8 v w ++ List.ofFn z).take n)) -
                F (qZ14 ((List.ofFn z).take n)))^2)
        else 0) := by
  let f := qZ37 v n F
  let B (l q :List (Fin m)) :=
    let d := qZ32 v l
    if d ≤ n then f (l.take d ++ q) else 0
  have hP' := hP.2.2.2.1
  have hnN :n ≤ N := by omega
  have hout (w :Path m N) (hw : ¬ qZ1 v w ≤ n) :
      f ((List.ofFn w).take (2*n)) = 0 := by
    rw [show f ((List.ofFn w).take (2*n)) = f (List.ofFn w) from qZ85 v n F hn _]
    unfold f
    rw [qZ178,qZ84,if_neg hw]
  calc
    _ = qZ0 P (qZ3 v) (fun w :Path m N => f ((List.ofFn w).take (2*n))) := by
      simp only [f,qZ85 v n F hn]
    _ = qZ0 P (qZ3 v) (fun w :Path m N => qZ0 P (qZ3 v)
        (fun z :Path m N => B (List.ofFn w) (List.ofFn z))) := by
      rw [qZ145 hP' v f (2*n) hN]
      apply congrArg (qZ0 P (qZ3 v))
      funext w
      change _ = qZ0 P (qZ3 v) (fun z :Path m N =>
        if qZ32 v (List.ofFn w) ≤ n then f ((List.ofFn w).take
          (qZ32 v (List.ofFn w)) ++ List.ofFn z) else 0)
      rw [qZ84]
      let d := qZ1 v w
      by_cases hd :d ≤ n
      · have hd₀ :0 < d := qZ36 v w
        have hd' :d < 2*n := by omega
        rw [if_pos (show qZ1 v w < 2*n from hd')]
        simp only [if_pos (show qZ1 v w ≤ n from hd)]
        apply congrArg (qZ0 P (qZ3 v))
        funext z
        have htake :(qZ8 v w ++ (List.ofFn z).take (2*n-d)).take (2*n) =
            (qZ8 v w ++ List.ofFn z).take (2*n) := by
          rw [List.take_append,List.take_append (l₂ := List.ofFn z),qZ17,
            List.take_take,min_self]
        exact (qZ85 v n F hn _).symm.trans
          ((congrArg f htake).trans (qZ85 v n F hn _))
      · simp only [if_neg (show ¬ qZ1 v w ≤ n from hd)]
        by_cases hd' :d < 2*n
        · rw [if_pos hd']
          apply congrArg (qZ0 P (qZ3 v))
          funext z
          have hn' :n+1 ≤ (qZ8 v w).length := by
            rw [qZ17]
            omega
          unfold f qZ37
          rw [List.take_append_of_le_length hn',qZ8,List.take_take,
            min_eq_left (by omega :n+1 ≤ qZ1 v w),qZ118,
            qZ84,min_eq_left (by omega :n ≤ qZ1 v w-1),
            if_neg (Nat.not_succ_le_self n)]
        · rw [if_neg hd',hout w hd,qZ150,mul_zero]
    _ = qZ0 P (qZ3 v) (fun w :Path m N => qZ0 P (qZ3 v)
        (fun z :Path m N => B ((List.ofFn w).take (n+1)) ((List.ofFn z).take (n+1)))) := by
      apply congrArg (qZ0 P (qZ3 v))
      funext w
      apply qZ24 P v
      intro z hz
      dsimp only [B]
      rw [qZ118,qZ84]
      let d := qZ1 v w
      by_cases hd :d ≤ n
      · have hpos :0 < d := qZ36 v w
        rw [min_eq_right (by omega :d-1 ≤ n),Nat.sub_add_cancel (by omega :1 ≤ d),
          if_pos (show qZ1 v w ≤ n from hd),List.take_take,
          min_eq_left (by omega :d ≤ n+1),if_pos hd]
        apply (completeListCost_append_take v n F (qZ8 v w) (List.ofFn z) (n+1) le_rfl ?_).symm
        rw [qZ17,qZ118,
          show List.ofFn z = v :: List.ofFn (Fin.tail z) by rw [List.ofFn_succ,hz]; rfl,
          qZ156,min_eq_right (by omega :d-1 ≤ n),
          Nat.sub_add_cancel (by omega :1 ≤ d)]
      · rw [if_neg (show ¬ qZ1 v w ≤ n from hd),
          min_eq_left (by omega :n ≤ d-1),if_neg (Nat.not_succ_le_self n)]
    _ = qZ0 P (qZ3 v) (fun w :Path m n => qZ0 P (qZ3 v)
        (fun z :Path m n => B (List.ofFn w) (List.ofFn z))) := by
      have hp (b :List (Fin m)) := qZ59 hP' (qZ3 v) (B b) (n+1) hnN le_rfl
      simp only [hp]
      rw [qZ59 hP' (qZ3 v)
        (fun l => qZ0 P (qZ3 v) (fun z :Path m n => B l ((List.ofFn z).take (n+1))))
        (n+1) hnN le_rfl]
      have hall (z :Path m n) :(List.ofFn z).take (n+1) = List.ofFn z :=
        List.take_of_length_le (by simp only [List.length_ofFn,le_refl])
      simp only [hall]
    _ = _ := by
      apply qZ24 P v
      intro w hw
      dsimp only [B]
      rw [qZ84]
      split_ifs with hd
      · apply qZ24 P v
        intro z hz
        rw [qZ158 v z hd]
        unfold f
        rw [show List.ofFn z = v :: List.ofFn (Fin.tail z) by rw [List.ofFn_succ,hz]; rfl]
        exact completeListCost_after_block v n F w hw _ hd
      · simp only [qZ0,mul_zero,Finset.sum_const_zero]
theorem list_ofFn_revWord {m N :ℕ} (w :Fin N → Fin m) :
    List.ofFn (qZ34 w) = (List.ofFn w).reverse := by
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    simp only [List.getElem_ofFn,List.getElem_reverse,List.length_ofFn]
    apply congrArg w
    apply Fin.ext
    simp only [Fin.val_rev]
    omega
theorem qZ257 {m n :ℕ} (w :Path m (n+n)) (t :ℕ) (ht :t ≤ n) :
    (List.ofFn (qZ13 t (qZ34 (qZ5 n n w)))).reverse =
      ((List.ofFn w).drop (n-t)).take (t+1) := by
  have ht' :min t n = t := min_eq_left ht
  have h :(qZ34 (qZ13 t (qZ34 (qZ5 n n w)))) =
      qZ10 w (n-t) (min t n+1) (by omega) := by
    funext i
    apply congrArg w
    apply Fin.ext
    simp only [Fin.val_rev,Nat.zero_add,ht']
    have hi :i.val < t+1 := by simpa only [ht'] using i.isLt
    omega
  rw [← list_ofFn_revWord,h,qZ55,ht']
theorem qZ64 {m k :ℕ} (F :Counts m → ℝ)
    (w :Path m (k+1+(k+1))) {t :ℕ} (ht :t ≤ k+1) :
    qZ12 F (k+1) t (qZ34 (qZ5 (k+1) (k+1) w))
      (qZ6 (k+1) (k+1) w) =
        qZ40 (k := k) F w (k+1-t) := by
  let n := k+1
  unfold qZ12
  rw [qZ257 w t ht,qZ191]
  have hdrop :((List.ofFn w).drop (n-t)).drop (t+1) = ((List.ofFn w).drop n).drop 1 := by
    rw [List.drop_drop,List.drop_drop,show n-t+(t+1) = n+1 by omega]
  rw [← hdrop,List.take_append_drop,qZ47 F w (by omega)]
  unfold qZ22
  rw [← listOccupation_ofFn,qZ55]
theorem qZ148 {m a b :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (v :Fin m) (f :Path m a → Path m b → ℝ) :
    qZ0 P π (fun w => if qZ6 a b w 0 = v then
        f (qZ34 (qZ5 a b w)) (qZ6 a b w) else 0) =
      π v * qZ0 P (qZ3 v) (fun u => qZ0 P (qZ3 v) (f u)) := by
  let g (u :Path m a) (z :Path m b) := if z 0 = v then f u z else 0
  change qZ0 P π (fun w => g (qZ34 (qZ5 a b w)) (qZ6 a b w)) = _
  rw [qZ221 hP g,Finset.sum_eq_single v]
  · congr 1
    apply congrArg (qZ0 P (qZ3 v))
    funext u
    apply qZ24 P v
    intro z hz
    exact if_pos hz
  · intro x _ hx
    have hz (u :Path m a) :qZ0 P (qZ3 x) (g u) = 0 := by
      calc
        _ = qZ0 P (qZ3 x) (fun _ => 0) := qZ24 P x (fun z hz =>
          if_neg (fun hv => hx (hz.symm.trans hv)))
        _ = _ := by simp [qZ0]
    simp only [hz]
    simp only [qZ0,mul_zero,Finset.sum_const_zero]
  · simp
theorem qZ269 {m n :ℕ} (P :StateKernel m) (v :Fin m)
    (g :Path m n → Path m n → ℝ) :
    (∑ w :Path m n × Path m n,qZ56 P v w * g w.1 w.2) =
      qZ0 P (qZ3 v) (fun u => qZ0 P (qZ3 v) (g u)) := by
  rw [Fintype.sum_prod_type]
  simp only [qZ56,qZ0,Finset.mul_sum,mul_assoc]
theorem qZ110 {m n :ℕ} (F :Counts m → ℝ)
    (u w :Path m n) (hroot :u 0 = w 0) :
    qZ12 F n 0 u w = F (qZ14 ((List.ofFn w).take n)) := by
  unfold qZ12
  have hu :List.ofFn (qZ13 0 u) = [u 0] := by
    rw [List.ofFn_succ]
    simp [qZ13,qZ10]
  rw [hu,hroot]
  have hlist :[w 0] ++ (List.ofFn w).drop 1 = List.ofFn w := by
    rw [List.ofFn_succ]
    rfl
  rw [List.reverse_singleton,hlist]
def qZ69 {m n :ℕ} (v :Fin m) (u :Path m n) (q :Fin (n+1)) :Prop :=
  0 < q.val ∧ u q = v ∧ ∀ i :Fin (n+1),0 < i.val → i.val < q.val → u i ≠ v
noncomputable def qZ45 {m n :ℕ} (v :Fin m) (u :Path m n) (q :Fin (n+1)) :ℝ := by
  classical
  exact if qZ69 v u q then 1 else 0
theorem completeFutureMark_unique {m n :ℕ} (v :Fin m) (u :Path m n)
    {q p :Fin (n+1)} (hq :qZ69 v u q) (hp :qZ69 v u p) :
    q = p := by
  apply Fin.ext
  by_contra hne
  obtain hlt | hlt := lt_or_gt_of_ne hne
  · exact hp.2.2 q hq.1 hlt hq.2.1
  · exact hq.2.2 p hp.1 hlt hp.2.1
theorem qZ207 {m n :ℕ} (v :Fin m) (u :Path m n) :
    (∑ q :Fin (n+1),qZ45 v u q) ≤ 1 := by
  classical
  by_cases h : ∃ q,qZ69 v u q
  · obtain ⟨q,hq⟩ := h
    rw [Finset.sum_eq_single q]
    · simp [qZ45,hq]
    · intro p _ hp
      exact if_neg fun hm => hp (completeFutureMark_unique v u hm hq)
    · simp
  · have hz (q :Fin (n+1)) :qZ45 v u q = 0 :=
      if_neg fun hq => h ⟨q,hq⟩
    simp only [hz,Finset.sum_const_zero,zero_le_one]
theorem qZ126 {m n :ℕ} (v :Fin m) (w :Path m n)
    (q :Fin (n+1)) (hq :0 < q.val) :
    q.val ≤ qZ1 v w ↔ ∀ i :Fin n,i.val+1 < q.val → w i.succ ≠ v := by
  let p := q.val-1
  have hp :p ≤ n := by have := q.isLt; omega
  constructor
  · intro h i hi hv
    have hbad := (qZ89 v w hp).2 ⟨i,by omega,hv⟩
    omega
  · intro h
    by_contra hn
    obtain ⟨i,hi,hv⟩ := (qZ89 v w hp).1 (by omega)
    exact h i (by omega) hv
theorem completeFutureMark_stitch {m n :ℕ} (v :Fin m) (w :Path m (n+n))
    (q :Fin (n+1)) (hq :0 < q.val) :
    let u := qZ10 w (n-q.val) (n+1) (by have := q.isLt; omega)
    ((qZ6 n n w) 0 = v ∧ q.val ≤ qZ1 v (qZ34 (qZ5 n n w))) ↔
      qZ69 v u q := by
  have hqn :q.val ≤ n := Nat.lt_succ_iff.mp q.isLt
  let u := qZ10 w (n-q.val) (n+1) (by omega)
  have hseam :qZ6 n n w 0 = u q := by
    apply congrArg w
    apply Fin.ext
    change n+0 = n-q.val+q.val
    omega
  have hin (i :Fin n) (hi :i.val+1 < q.val) :
      qZ34 (qZ5 n n w) i.succ = u ⟨q.val-(i.val+1),by omega⟩ := by
    apply congrArg w
    apply Fin.ext
    simp only [Fin.val_rev,Fin.val_succ]
    change 0+(n+1-(i.val+1)-1) = n-q.val+(q.val-(i.val+1))
    omega
  have hout (j :Fin (n+1)) (hj :0 < j.val) (hjq :j.val < q.val) :
      u j = qZ34 (qZ5 n n w) (⟨q.val-j.val-1,by omega⟩ :Fin n).succ := by
    apply congrArg w
    apply Fin.ext
    simp only [Fin.val_rev,Fin.val_succ]
    change n-q.val+j.val = 0+(n+1-(q.val-j.val-1+1)-1)
    omega
  change _ ↔ qZ69 v u q
  constructor
  · rintro ⟨hhead,hstop⟩
    refine ⟨hq,hseam ▸ hhead,?_⟩
    intro j hj hjq
    rw [hout j hj hjq]
    exact (qZ126 v _ q hq).1 hstop _
      (by change q.val-j.val-1+1 < q.val; omega)
  · rintro ⟨_,hv,ha⟩
    exact ⟨hseam.symm ▸ hv,(qZ126 v _ q hq).2 fun i hi => by
      rw [hin i hi]
      exact ha _ (by change 0 < q.val-(i.val+1); omega) (by change q.val-(i.val+1) < q.val; omega)⟩
theorem futureAnchorVisits_count {m n :ℕ} (v :Fin m) (u :Path m n) :
    qZ41 v u = (List.ofFn (Fin.tail u)).count v := by
  rw [← qZ135]
  unfold qZ41 occupation
  rw [Finset.card_filter,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (if u i.succ = v then (1 :ℝ) else 0) = ((if u i.succ = v then 1 else 0 :ℕ) :ℝ)
  split <;> norm_num
theorem qZ192 {m n :ℕ} (v :Fin m) (w :Path m (n+n))
    (q :Fin (n+1)) (hq :0 < q.val) :
    qZ16 v (qZ6 n n w) q.val ≤
      qZ41 v (qZ10 w (n-q.val) (n+1) (by have := q.isLt; omega)) := by
  have hqn :q.val ≤ n := Nat.lt_succ_iff.mp q.isLt
  let u := qZ10 w (n-q.val) (n+1) (by omega)
  rw [qZ158 v _ hqn,futureAnchorVisits_count]
  have he :(List.ofFn (qZ6 n n w)).take (n+1-q.val) =
      (List.ofFn (Fin.tail u)).drop (q.val-1) := by
    apply List.ext_getElem
    · simp only [List.length_take,List.length_drop,List.length_ofFn]
      rw [min_eq_left (Nat.sub_le _ _)]
      omega
    · intro i hi hj
      simp only [List.getElem_take,List.getElem_drop,List.getElem_ofFn]
      apply congrArg w
      apply Fin.ext
      change n+i = n-q.val+(q.val-1+i+1)
      omega
  rw [he]
  exact_mod_cast List.Sublist.count_le v (List.drop_sublist _ _)
noncomputable def qZ233 {m n :ℕ} (v :Fin m) (F :Counts m → ℝ)
    (q :Fin (n+1)) (w z :Path m n) :ℝ :=
  if 0 < q.val ∧ q.val ≤ qZ1 v w then
    qZ16 v z q.val *
      (qZ12 F n q.val w z - qZ12 F n (q.val-1) w z)^2
  else 0
theorem hardyStep_le_charge {m k :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (v :Fin m) (F :Counts m → ℝ) (q :Fin (k+1+1)) :
    π v * qZ0 P (qZ3 v) (fun w => qZ0 P (qZ3 v) (qZ233 v F q w)) ≤
    qZ0 P π (fun w => qZ45 v w q * qZ41 v w *
      qZ18 (k := k) F w 0) := by
  let n := k+1
  let g (w :Path m n) := qZ45 v w q * qZ41 v w *
      qZ18 (k := k) F w 0
  rw [← qZ148 hP v (qZ233 v F q)]
  have hqN :q.val ≤ n := Nat.lt_succ_iff.mp q.isLt
  rw [← qZ92 hP g (t := n-q.val) (N := n+n) (by omega)]
  apply qZ26 hP.2.2.1 (fun x => (hP.1 x).le)
  intro w
  let u := qZ10 w (n-q.val) (n+1) (by omega)
  change (if qZ6 n n w 0 = v then
    qZ233 v F q (qZ34 (qZ5 n n w)) (qZ6 n n w) else 0) ≤ g u
  by_cases hq :0 < q.val
  · have he := completeFutureMark_stitch v w q hq
    change (qZ6 n n w 0 = v ∧ q.val ≤ qZ1 v (qZ34 (qZ5 n n w))) ↔
        qZ69 v u q at he
    by_cases hm :qZ69 v u q
    · obtain ⟨hroot,hstop⟩ := he.2 hm
      rw [if_pos hroot,qZ233,if_pos ⟨hq,hstop⟩,
        qZ64 F w hqN,
        qZ64 F w (by omega :q.val-1 ≤ n)]
      have hg :(qZ40 (k := k) F w (n-q.val) -
          qZ40 (k := k) F w (n-(q.val-1)))^2 = qZ18 (k := k) F u 0 := by
        rw [show n-(q.val-1) = n-q.val+1 by omega,← qZ169 F w (n-q.val) (by omega)]
        unfold qZ18
        ring
      rw [hg]
      unfold g qZ45
      rw [if_pos hm,one_mul]
      exact mul_le_mul_of_nonneg_right (qZ192 v w q hq) (sq_nonneg _)
    · have hz : ¬ (qZ6 n n w 0 = v ∧ q.val ≤ qZ1 v (qZ34 (qZ5 n n w))) :=
        fun h => hm (he.1 h)
      by_cases hroot :qZ6 n n w 0 = v
      · have hnot : ¬ (0 < q.val ∧ q.val ≤ qZ1 v (qZ34 (qZ5 n n w))) :=
          fun h => hz ⟨hroot,h.2⟩
        simp only [hroot,if_pos,qZ233,if_neg hnot,g,qZ45,if_neg hm,zero_mul,le_refl]
      · simp only [if_neg hroot,g,qZ45,if_neg hm,zero_mul,le_refl]
  · have hm : ¬ qZ69 v u q := fun h => hq h.1
    simp only [qZ233,if_neg (fun h :0 < q.val ∧ _ => hq h.1),
      ite_self,g,qZ45,if_neg hm,zero_mul,le_refl]
theorem hardyStepSum_eq_clipped {m n :ℕ} (v :Fin m) (F :Counts m → ℝ) (w z :Path m n) :
    (∑ j :Fin (n+1),qZ233 v F j w z) =
      ∑ t ∈ Finset.range (qZ1 v w),qZ16 v z (t+1) *
        (qZ12 F n (t+1) w z - qZ12 F n t w z)^2 := by
  let L := qZ1 v w
  let g (t :ℕ) := qZ16 v z (t+1) *
        (qZ12 F n (t+1) w z - qZ12 F n t w z)^2
  rw [Fin.sum_univ_succ]
  simp only [qZ233,Fin.val_zero,Nat.lt_irrefl,false_and,ite_false,zero_add,Fin.val_succ,
    Nat.add_sub_cancel,Nat.succ_pos,true_and]
  rw [Fin.sum_univ_eq_sum_range (fun t :ℕ => if t+1 ≤ L then g t else 0)]
  let S := Finset.range (min n L)
  have hleft : ∑ t ∈ Finset.range n,(if t+1 ≤ L then g t else 0) = ∑ t ∈ S,g t := by
    calc
      _ = ∑ t ∈ S,(if t+1 ≤ L then g t else 0) := by
        symm
        apply Finset.sum_subset (Finset.range_mono (Nat.min_le_left _ _))
        intro t ht hs
        have ht' := Finset.mem_range.mp ht
        have hs' : ¬ t < min n L := fun hh => hs (Finset.mem_range.mpr hh)
        exact if_neg (by omega)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro t ht
        have ht' := Finset.mem_range.mp ht
        exact if_pos (by omega)
  rw [hleft]
  apply Finset.sum_subset (Finset.range_mono (Nat.min_le_right _ _))
  intro t ht hs
  have ht' := Finset.mem_range.mp ht
  have hs' : ¬ t < min n L := fun hh => hs (Finset.mem_range.mpr hh)
  simp only [g,qZ114 v z _ (by omega :n < t+1),zero_mul]
theorem hardy_complete_rhs_le_charge {m k :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (v :Fin m) (F :Counts m → ℝ) :
    π v * (∑ w :Path m (k+1) × Path m (k+1),qZ56 P v w *
        ∑ t ∈ Finset.range (qZ1 v w.1),qZ16 v w.2 (t+1) *
          (qZ12 F (k+1) (t+1) w.1 w.2 -
            qZ12 F (k+1) t w.1 w.2)^2) ≤
    qZ0 P π (fun w :Path m (k+1) =>
      qZ41 v w * qZ18 (k := k) F w 0) := by
  simp_rw [← hardyStepSum_eq_clipped]
  rw [show (∑ w :Path m (k+1) × Path m (k+1),qZ56 P v w * ∑ j,qZ233 v F j w.1 w.2) =
      ∑ j,∑ w :Path m (k+1) × Path m (k+1),qZ56 P v w * qZ233 v F j w.1 w.2
    by simp only [Finset.mul_sum]; exact Finset.sum_comm]
  simp_rw [qZ269]
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun q _ => hardyStep_le_charge (k := k) hP v F q).trans ?_
  rw [← qZ46]
  apply qZ26 hP.2.2.1 (fun x => (hP.1 x).le)
  intro w
  simp only [← Finset.sum_mul]
  have hn :0 ≤ qZ41 v w := Finset.sum_nonneg fun _ _ => by split <;> norm_num
  exact mul_le_mul_of_nonneg_right
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (qZ207 v w) hn)
    (sq_nonneg _)
theorem qZ226 {m r :ℕ} (v :Fin m) (u :Path m (r+1)) :
    qZ11 v u = qZ42 v u := by
  have hlast :Fin.tail u (Fin.last r) = u (Fin.last (r+1)) := rfl
  have havo :(∀ i :Fin (r+1),0 < i.val → u i.castSucc ≠ v) ↔
      ∀ i :Fin r,Fin.init (Fin.tail u) i ≠ v := by
    constructor
    · intro h i
      exact h i.succ (Nat.succ_pos _)
    · intro h i hi
      let j :Fin r := ⟨i.val-1,by have := i.isLt; omega⟩
      have he :Fin.init (Fin.tail u) j = u i.castSucc := by
        apply congrArg u
        apply Fin.ext
        change i.val-1+1 = i.val
        omega
      exact he ▸ h j
  unfold qZ11 qZ42 qZ9
  simp only [havo,hlast,and_comm]
theorem qZ128 {m n :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (v :Fin m) (i :Fin n) (g :Path m (i.val+1) → ℝ) :
    qZ0 P (qZ3 v) (fun w :Path m n =>
      if qZ1 v w = i.val+1 then
        g (qZ10 w 0 (i.val+2) (by have := i.isLt; omega)) else 0) =
      qZ0 P (qZ3 v) (fun u => qZ11 v u * g u) := by
  rw [← qZ52 hP.2.2.2.1 (qZ3 v)
    (fun u :Path m (i.val+1) => qZ11 v u * g u) (by have := i.isLt; omega :i.val+1 ≤ n)]
  apply congrArg (qZ0 P (qZ3 v))
  funext w
  rw [qZ226,qZ153 v w i]
  split <;> simp_all
theorem qZ218 {n L :ℕ} (hL :0 < L) (g :ℕ → ℝ) :
    (∑ i :Fin n,if L = i.val+1 then g (i.val+1) else 0) =
      if L ≤ n then g L else 0 := by
  by_cases h :L ≤ n
  · let i :Fin n := ⟨L-1,by omega⟩
    have hi :L = i.val+1 := by change L = L-1+1; omega
    rw [if_pos h,Finset.sum_eq_single i,if_pos hi,← hi]
    · intro j _ hj
      exact if_neg fun h' => hj (Fin.ext (by omega))
    · simp
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro i _
    have hi := i.isLt
    exact if_neg (by omega)
theorem completeReverse_append {m n r :ℕ} (v :Fin m) (u :Path m r) (z :Path m n)
    (hu :u 0 = v) (hz :z 0 = v) :
    (List.ofFn (qZ34 u)).take r ++ List.ofFn z =
      (List.ofFn u).reverse ++ (List.ofFn z).drop 1 := by
  have hl :r < (List.ofFn (qZ34 u)).length := by simp
  have hlast :(List.ofFn (qZ34 u))[r] = v := by
    rw [List.getElem_ofFn]
    have he :qZ34 u ⟨r,by omega⟩ = u 0 := by
      apply congrArg u
      apply Fin.ext
      simp only [Fin.val_rev,Nat.sub_self,Fin.val_zero]
    exact he.trans hu
  have hr :(List.ofFn (qZ34 u)).take r ++ [v] = List.ofFn (qZ34 u) := by
    rw [← hlast,List.take_append_getElem hl,List.take_of_length_le (by rw [List.length_ofFn])]
  calc
    _ = (List.ofFn (qZ34 u)).take r ++ [v] ++ (List.ofFn z).drop 1 := by
      have hz' :List.ofFn z = v :: List.ofFn (Fin.tail z) := by
        rw [List.ofFn_succ,hz]
        rfl
      rw [List.append_assoc,hz']
      rfl
    _ = _ := by rw [hr,list_ofFn_revWord]
theorem completeLeft_pair_reversal {m n :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (v :Fin m) (F :Counts m → ℝ) :
    qZ0 P (qZ3 v) (fun w :Path m n =>
      if qZ1 v w ≤ n then
        qZ0 P (qZ3 v) (fun z :Path m n =>
          qZ16 v z (qZ1 v w) *
            (F (qZ14 ((qZ8 v w ++ List.ofFn z).take n)) -
              F (qZ14 ((List.ofFn z).take n)))^2)
      else 0) =
    (∑ w :Path m n × Path m n,qZ56 P v w *
      (qZ16 v w.2 (qZ1 v w.1) *
        (qZ12 F n (qZ1 v w.1) w.1 w.2 -
          qZ12 F n 0 w.1 w.2)^2)) := by
  let G (q :ℕ) (u :Path m q) (z :Path m n) :=
    qZ16 v z q *
      (F (qZ14 (((List.ofFn u).take q ++ List.ofFn z).take n)) -
        F (qZ14 ((List.ofFn z).take n)))^2
  let J (q :ℕ) (u :Path m q) (z :Path m n) :=
    qZ16 v z q *
      (F (qZ14 (((List.ofFn u).reverse ++ (List.ofFn z).drop 1).take n)) -
        F (qZ14 ((List.ofFn z).take n)))^2
  let p (i :Fin n) (w :Path m n) := qZ10 w 0 (i.val+2) (by have := i.isLt; omega)
  have hpair (i :Fin n) :
      qZ0 P (qZ3 v) (fun u :Path m (i.val+1) =>
        qZ11 v u * qZ0 P (qZ3 v) (G (i.val+1) u)) =
      qZ0 P (qZ3 v) (fun u :Path m (i.val+1) =>
        qZ11 v u * qZ0 P (qZ3 v) (J (i.val+1) u)) := by
    rw [← qZ96 hP v (fun u => qZ0 P (qZ3 v) (G (i.val+1) u))]
    apply qZ24 P v
    intro u hu
    apply congrArg (qZ11 v u * ·)
    apply qZ24 P v
    intro z hz
    simp only [G,J,completeReverse_append v u z hu hz]
  rw [qZ269 P v (fun w z :Path m n =>
    qZ16 v z (qZ1 v w) *
      (qZ12 F n (qZ1 v w) w z -
        qZ12 F n 0 w z)^2)]
  calc
    _ = ∑ i :Fin n,qZ0 P (qZ3 v) (fun u :Path m (i.val+1) =>
        qZ11 v u * qZ0 P (qZ3 v) (G (i.val+1) u)) := by
      simp_rw [← qZ128 hP v]
      rw [← qZ46]
      apply congrArg (qZ0 P (qZ3 v))
      funext w
      let g (q :ℕ) := qZ0 P (qZ3 v) (fun z :Path m n =>
        qZ16 v z q *
          (F (qZ14 (((List.ofFn w).take q ++ List.ofFn z).take n)) -
            F (qZ14 ((List.ofFn z).take n)))^2)
      change (if qZ1 v w ≤ n then g (qZ1 v w) else 0) = _
      rw [← qZ218 (qZ36 v w) g]
      apply Finset.sum_congr rfl
      intro i _
      simp only [G,g,qZ55,List.drop_zero,List.take_take,min_eq_left (Nat.le_succ _)]
    _ = ∑ i :Fin n,qZ0 P (qZ3 v) (fun u :Path m (i.val+1) =>
        qZ11 v u * qZ0 P (qZ3 v) (J (i.val+1) u)) :=
      Finset.sum_congr rfl fun i _ => hpair i
    _ = _ := by
      simp_rw [← qZ128 hP v]
      rw [← qZ46]
      apply qZ24 P v
      intro w hw
      let g (q :ℕ) := qZ0 P (qZ3 v) (fun z :Path m n =>
        qZ16 v z q * (qZ12 F n q w z -
          qZ12 F n 0 w z)^2)
      calc
        _ = ∑ i :Fin n,if qZ1 v w = i.val+1 then g (i.val+1) else 0 := by
          apply Finset.sum_congr rfl
          intro i _
          have hi := i.isLt
          apply if_congr Iff.rfl _ rfl
          apply qZ24 P v
          intro z hz
          have he :List.ofFn (qZ13 (i.val+1) w) = List.ofFn (p i w) := by
            dsimp only [p,qZ13]
            rw [qZ55,qZ55,min_eq_left (show i.val+1 ≤ n by omega)]
          simp only [J,qZ110 F w z (hw.trans hz.symm)]
          unfold qZ12
          rw [he]
        _ = if qZ1 v w ≤ n then g (qZ1 v w) else 0 :=
          qZ218 (qZ36 v w) g
        _ = _ := by
          split_ifs with hl
          · rfl
          · simp only [qZ114 v _ _ (by omega :n < qZ1 v w),
              zero_mul,qZ0,mul_zero,Finset.sum_const_zero]
theorem hardy_weighted_complete_words {m n :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (v :Fin m) (F :Counts m → ℝ)
    {H :ℝ} (hH₀ :0 ≤ H) (hH : ∀ x,qZ73 P v x ≤ H) :
    (∑ w :Path m n × Path m n,qZ56 P v w *
      (qZ16 v w.2 (qZ1 v w.1) *
        (qZ12 F n (qZ1 v w.1) w.1 w.2 -
          qZ12 F n 0 w.1 w.2)^2)) ≤
      4*(H+1) * ∑ w :Path m n × Path m n,qZ56 P v w *
        ∑ k ∈ Finset.range (qZ1 v w.1),qZ16 v w.2 (k+1) *
          (qZ12 F n (k+1) w.1 w.2 - qZ12 F n k w.1 w.2)^2 := by
  classical
  let obs (k :ℕ) := qZ50 (m := m) (n := n) k
  have hrefine j k (hjk :j ≤ k) w w' (h :obs k w = obs k w') :obs j w = obs j w' := by
    have hz := congrArg (fun b :Path m (min k n) × Path m n => b.2) h
    exact Prod.ext (qZ129 hjk (congrArg Prod.fst h)) hz
  have hstop (k :ℕ) (w w' :Path m n × Path m n) (h :obs k w = obs k w') :
      (qZ1 v w.1 ≤ k ↔ qZ1 v w'.1 ≤ k) :=
    qZ161 v (congrArg Prod.fst h)
  have hV (k :ℕ) (w w' :Path m n × Path m n) (h :obs k w = obs k w')
      (_ :k ≤ qZ1 v w.1) :
      qZ12 F n k w.1 w.2 = qZ12 F n k w'.1 w'.2 := by
    have hpre := congrArg Prod.fst h
    have hz := congrArg Prod.snd h
    change qZ13 k w.1 = qZ13 k w'.1 at hpre
    change w.2 = w'.2 at hz
    rw [qZ12,qZ12,hpre,hz]
  have hw (k :ℕ) (w w' :Path m n × Path m n) (h :obs 0 w = obs 0 w') :
      qZ16 v w.2 k = qZ16 v w'.2 k :=
    congrArg (fun Z :Path m n => qZ16 v Z k)
      (congrArg (fun b :Path m (min 0 n) × Path m n => b.2) h)
  exact TB.hardy_weights (qZ56 P v) (qZ157 hP.2.2.1 v)
    obs hrefine (fun w => qZ1 v w.1)
    (fun w => qZ36 v w.1) hstop
    (fun k w => qZ12 F n k w.1 w.2) hV
    H hH₀ (fun k hk w hT => hardyWords_atom_residual hP v hH₀ hH k hk w hT)
    (fun k w => qZ16 v w.2 k) (fun k w => futureRenewalWeight_nonneg v w.2 k)
    (fun k w => qZ262 v w.2 k) (n+1)
    (fun k w hk => qZ114 v w.2 k hk) hw
theorem qZ212 {m k N K :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (v :Fin m) (F :Counts m → ℝ)
    (hK :2*(k+1) ≤ K+1+1) (hN :2*(k+1) ≤ N+1)
    {H :ℝ} (hH₀ :0 ≤ H) (hH : ∀ x,qZ73 P v x ≤ H) :
    π v * (∑ i :Fin (K+1+1),qZ51 (N := N) P v (k+1) F i) ≤
      4 * (H+1) * qZ0 P π (fun w :Path m (k+1) =>
        qZ41 v w * qZ18 (k := k) F w 0) := by
  rw [qZ230 hP v (k+1) F (by omega) hK hN,
    completeListCost_root_pair hP v F (by omega) hN,
    completeLeft_pair_reversal hP v F]
  have h := mul_le_mul_of_nonneg_left
    (hardy_weighted_complete_words (n := k+1) hP v F hH₀ hH) (hP.1 v).le
  refine h.trans ?_
  rw [mul_left_comm (π v)]
  exact mul_le_mul_of_nonneg_left (hardy_complete_rhs_le_charge hP v F)
    (mul_nonneg (by norm_num) (add_nonneg hH₀ zero_le_one))
theorem avg_completeDeletionCost_le {m k N K :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hm :2 ≤ m) (hP :ReversibleKernel P π) (F :Counts m → ℝ)
    (hK :2*(k+1) ≤ K+1+1) (hN :2*(k+1) ≤ N+1)
    {H :ℝ} (hH₀ :0 ≤ H) (hH : ∀ v ∈ qZ20 π,∀ x,qZ73 P v x ≤ H) :
    (∑ v ∈ qZ20 π,qZ70 π v *
      ∑ i :Fin (K+1+1),qZ51 (N := N) P v (k+1) F i) ≤
      16 * (k+1 :ℕ) * (H+1) * qZ25 k 1 P π F := by
  have h := qZ249 hm hP hH₀ (g := fun w :Path m (k+1) =>
      qZ18 (k := k) F w 0) (fun _ => sq_nonneg _)
    (fun v => ∑ i :Fin (K+1+1),qZ51 (N := N) P v (k+1) F i)
    (fun v hv => qZ212 (k := k) hP v F hK hN hH₀ (hH v hv))
  rw [qZ87] at h
  exact h.trans_eq (by ring)
theorem qZ216 {m N K n :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (v :Fin m) (F :Counts m → ℝ) :
    variance (fun ω :Fin (K+1) → Path m N => ∏ i,pathWeight P (qZ3 v) (ω i))
      (fun ω => F (qZ23 v n ω)) ≤
      2 * ∑ i,∑ ω :Fin (K+1) → Path m N,
        (∏ j,pathWeight P (qZ3 v) (ω j)) *
          (F (qZ23 v n ω) - F (qZ27 v n i ω))^2 := by
  have hp₀ (u :Path m N) :0 ≤ pathWeight P (qZ3 v) u :=
    qZ21 hP.2.2.1 (qZ35 v) u
  have hp₁ :(∑ u :Path m N,pathWeight P (qZ3 v) u) = 1 := by
    simpa only [qZ0,mul_one] using qZ54 (n := N) hP.2.2.2.1 v
  exact TB.efron_stein_two (K+1) (fun _ u => pathWeight P (qZ3 v) u)
    (fun _ => hp₀) (fun _ => hp₁) (fun ω => F (qZ23 v n ω))
    (fun i ω => F (qZ27 v n i ω))
    (fun i ω u => congrArg F (excursionWindowDelete_update v n i ω u))
theorem qZ74 {m N K :ℕ} (v :Fin m)
    (ω :Fin (K+1) → Path m N) (i :Fin (K+1)) :
    qZ2 v ω (i.val+1) =
      qZ2 v ω i.val + qZ1 v (ω i) := by
  have hi :i.val < (List.ofFn ω).length := by simpa only [List.length_ofFn] using i.isLt
  unfold qZ2
  rw [← List.take_append_getElem hi,List.getElem_ofFn,List.flatMap_append,List.length_append]
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,qZ17]
theorem excursionWindowDelete_late {m N K :ℕ} (v :Fin m) (n :ℕ)
    (ω :Fin (K+1) → Path m N) (i :Fin (K+1)) (hi :n ≤ qZ2 v ω i.val) :
    qZ27 v n i ω = qZ23 v n ω := by
  unfold qZ27 qZ23 qZ4
  rw [qZ117,List.eraseIdx_eq_take_drop_succ,List.flatMap_append]
  rw [List.take_append_of_le_length hi]
  have he :List.ofFn ω = (List.ofFn ω).take i.val ++ (List.ofFn ω).drop i.val :=
    (List.take_append_drop _ _).symm
  nth_rewrite 2 [he]
  rw [List.flatMap_append,List.take_append_of_le_length hi]
noncomputable def qZ61 {m N K :ℕ} (P :StateKernel m)
    (v :Fin m) (n :ℕ) (F :Counts m → ℝ) (i :Fin (K+1)) :ℝ :=
  qZ15 (fun u :Path m N => pathWeight P (qZ3 v) u)
    (fun ω => if qZ2 v ω i.val < n ∧ n < qZ2 v ω (i.val+1) then
      (F (qZ23 v n ω) - F (qZ27 v n i ω))^2 else 0)
theorem qZ264 {m N K :ℕ} (P :StateKernel m)
    (v :Fin m) (n :ℕ) (F :Counts m → ℝ) (i :Fin (K+1)) :
    qZ15 (fun u :Path m N => pathWeight P (qZ3 v) u)
      (fun ω => (F (qZ23 v n ω) - F (qZ27 v n i ω))^2) =
      qZ51 (N := N) P v n F i + qZ61 (N := N) P v n F i := by
  unfold qZ51 qZ61 qZ15
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ω _
  rw [← mul_add]
  congr 1
  by_cases hl :n ≤ qZ2 v ω i.val
  · have hnext := qZ74 v ω i
    have hp := qZ36 v (ω i)
    simp only [excursionWindowDelete_late v n ω i hl,sub_self,zero_pow (by decide :2 ≠ 0),
      if_neg (show ¬ qZ2 v ω (i.val+1) ≤ n by omega),
      if_neg (show ¬ (qZ2 v ω i.val < n ∧ n < qZ2 v ω (i.val+1)) by omega),
      add_zero]
  · by_cases hc :qZ2 v ω (i.val+1) ≤ n
    · simp only [if_pos hc,if_neg (show ¬ (qZ2 v ω i.val < n ∧
        n < qZ2 v ω (i.val+1)) by omega),add_zero]
    · simp only [if_neg hc,if_pos (show qZ2 v ω i.val < n ∧
        n < qZ2 v ω (i.val+1) by omega),zero_add]
theorem qZ208 {m N K k :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (v :Fin m) (F :Counts m → ℝ)
    (hN :k ≤ N) (hK :k+1 ≤ K+1) :
    qZ29 P v k F ≤
      2 * ((∑ i :Fin (K+1),qZ51 (N := N) P v (k+1) F i) +
        (∑ i :Fin (K+1),qZ61 (N := N) P v (k+1) F i)) := by
  have h := qZ216 (N := N) (K := K) (n := k+1) hP v F
  rw [qZ244 hP.2.2.2.1 v hK hN F] at h
  change qZ29 P v k F ≤
    2 * ∑ i :Fin (K+1),qZ15 (fun u :Path m N => pathWeight P (qZ3 v) u)
      (fun ω => (F (qZ23 v (k+1) ω) - F (qZ27 v (k+1) i ω))^2) at h
  simpa only [qZ264,Finset.sum_add_distrib] using h
def qZ75 {m n :ℕ} (v :Fin m) (s :Fin (n+1))
    (w :Path m (n+n)) :Prop :=
  s.val < n ∧ w ⟨n,by omega⟩ = v ∧ w ⟨n+s.val,by have := s.isLt; omega⟩ = v ∧
    ∀ i :Fin (n+n+1),n+s.val < i.val → w i ≠ v
noncomputable def qZ44 {m n :ℕ} (v :Fin m) (s :Fin (n+1))
    (w :Path m (n+n)) :ℝ := by
  classical
  exact if qZ75 v s w then 1 else 0
theorem qZ238 {m n :ℕ} (v :Fin m)
    (s j :Fin (n+1)) (h :j.val+s.val < n) (w :Path m (n+n)) :
    let p :Fin (n+1) := ⟨j.val+s.val,by omega⟩
    let z := qZ10 w (n-j.val) (n+j.val+1) (by have := j.isLt; omega)
    qZ75 v s w ↔ qZ113 v (qZ5 n j.val z) j p ∧
      (∀ i :Fin j.val,Fin.tail (qZ6 n j.val z) i ≠ v) := by
  dsimp only
  have hj := j.isLt
  have hs := s.isLt
  let p :Fin (n+1) := ⟨j.val+s.val,by omega⟩
  let z := qZ10 w (n-j.val) (n+j.val+1) (by omega)
  have hprefix (i :Fin (n+1)) :
      qZ5 n j.val z i = w ⟨n-j.val+i.val,by have := i.isLt; omega⟩ := by
    apply congrArg w
    apply Fin.ext
    change n-j.val+(0+i.val) = n-j.val+i.val
    rw [Nat.zero_add]
  have hsuffix (i :Fin j.val) :
      Fin.tail (qZ6 n j.val z) i = w ⟨n-j.val+n+(i.val+1),by have := i.isLt; omega⟩ := by
    apply congrArg w
    apply Fin.ext
    exact (Nat.add_assoc _ _ _).symm
  change qZ75 v s w ↔ qZ113 v (qZ5 n j.val z) j p ∧ _
  constructor
  · rintro ⟨_,h0,hp,ha⟩
    refine ⟨⟨by change j.val ≤ j.val+s.val; omega,h,?_,?_,?_⟩,?_⟩
    · rw [hprefix]
      exact (congrArg w (Fin.ext (show n-j.val+j.val = n by omega))).trans h0
    · rw [hprefix]
      convert hp using 2
      apply Fin.ext
      change n-j.val+(j.val+s.val) = n+s.val
      omega
    · intro i hi
      rw [hprefix]
      apply ha
      have hi' :j.val+s.val < i.val := hi
      change n+s.val < n-j.val+i.val
      omega
    · intro i
      rw [hsuffix]
      apply ha
      change n+s.val < n-j.val+n+(i.val+1)
      omega
  · rintro ⟨⟨_,_,h0,hp,ha⟩,hb⟩
    refine ⟨by omega,?_,?_,?_⟩
    · rw [hprefix] at h0
      exact (congrArg w (Fin.ext (show n = n-j.val+j.val by omega))).trans h0
    · rw [hprefix] at hp
      convert hp using 2
      apply Fin.ext
      change n+s.val = n-j.val+(j.val+s.val)
      omega
    · intro i hi
      have hil := i.isLt
      by_cases hleft :i.val ≤ n-j.val+n
      · let u :Fin (n+1) := ⟨i.val-(n-j.val),by omega⟩
        have hn := ha u (show j.val+s.val < i.val-(n-j.val) by omega)
        rw [hprefix] at hn
        convert hn using 2
        apply Fin.ext
        change i.val = n-j.val+(i.val-(n-j.val))
        omega
      · let u :Fin j.val := ⟨i.val-(n-j.val+n)-1,by omega⟩
        have hn := hb u
        rw [hsuffix] at hn
        convert hn using 2
        apply Fin.ext
        change i.val = n-j.val+n+(i.val-(n-j.val+n)-1+1)
        omega
theorem terminal_coupled_mark_charge {m k :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (v :Fin m) (F :Counts m → ℝ)
    (s j :Fin (k+1+1)) (h :j.val+s.val < k+1) :
    qZ0 P π (fun w :Path m (k+1+(k+1)) =>
      qZ44 v s w * qZ18 (k := k) F w (k+1-j.val)) =
      qZ0 P π (fun w :Path m (k+1+j.val) =>
        (qZ33 v (qZ5 (k+1) j.val w) j ⟨j.val+s.val,by omega⟩ *
          qZ18 (k := k) F (qZ5 (k+1) j.val w) 0) *
          qZ7 v (Fin.tail (qZ6 (k+1) j.val w))) := by
  let j' := j.val
  let n := k+1
  let p :Fin (n+1) := ⟨j'+s.val,by omega⟩
  let g (w :Path m (n+j')) := (qZ33 v (qZ5 n j' w) j p *
        qZ18 (k := k) F (qZ5 n j' w) 0) *
      qZ7 v (Fin.tail (qZ6 n j' w))
  have hj :j' ≤ n := Nat.lt_succ_iff.mp j.isLt
  rw [← qZ92 hP g (t := n-j') (N := n+n) (by omega)]
  apply congrArg (qZ0 P π)
  funext w
  have he := qZ238 v s j h w
  let z := qZ10 w (n-j') (n+j'+1) (by omega)
  change qZ75 v s w ↔ qZ113 v (qZ5 n j' z) j p ∧
    (∀ i :Fin j',Fin.tail (qZ6 n j' z) i ≠ v) at he
  change qZ44 v s w * qZ18 (k := k) F w (n-j') = g z
  have hg :qZ18 (k := k) F w (n-j') =
      qZ18 (k := k) F (qZ5 n j' z) 0 := by
    rw [qZ169 F w (n-j') (by omega)]
    congr 1
    simp only [z,qZ5,qZ48,Nat.add_zero,n]
  rw [hg]
  dsimp only [g]
  unfold qZ44 qZ33 qZ7
  classical
  rw [if_congr he rfl rfl]
  split_ifs <;> simp_all
theorem qZ222 (a :ℕ → ℝ) {n :ℕ} (s :Fin (n+1)) (hs :s.val < n) :
    (a n - a (s.val+1))^2 ≤ (n :ℝ) * ∑ j :Fin (n+1),
      if 0 < j.val ∧ j.val+s.val < n then (a (n-j.val+1) - a (n-j.val))^2 else 0 := by
  let d := n-(s.val+1)
  let b (t :ℕ) := a (n-t)
  let e :Fin d ↪ Fin (n+1) :=
    ⟨fun i => ⟨i.val+1,by have := i.isLt; dsimp only [d] at this; omega⟩,
      fun _ _ h => Fin.ext (Nat.add_right_cancel (congrArg (fun i :Fin (n+1) => i.val) h))⟩
  let g (j :Fin (n+1)) :=
    if 0 < j.val ∧ j.val+s.val < n then (a (n-j.val+1) - a (n-j.val))^2 else 0
  have hg (j :Fin (n+1)) :0 ≤ g j := by dsimp only [g]; split <;> positivity
  have hd :d ≤ n := Nat.sub_le _ _
  have hdis :(a n - a (s.val+1))^2 = (b d - b 0)^2 := by
    dsimp only [b,d]
    rw [Nat.sub_zero,Nat.sub_sub_self (by omega :s.val+1 ≤ n)]
    ring
  rw [hdis]
  calc
    _ ≤ (d :ℝ) * ∑ i ∈ Finset.range d,(b (i+1) - b i)^2 := qZ143 d
    _ = (d :ℝ) * ∑ j ∈ Finset.univ.map e,g j := by
      rw [← Fin.sum_univ_eq_sum_range,Finset.sum_map]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      have hi := i.isLt
      have hval :(e i).val = i.val+1 := rfl
      dsimp only [g]
      rw [hval,if_pos (by dsimp only [d] at hi; omega)]
      dsimp only [b]
      rw [show n-(i.val+1)+1 = n-i.val by omega]
      ring
    _ ≤ (n :ℝ) * ∑ j :Fin (n+1),g j :=
      mul_le_mul (by exact_mod_cast hd) (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) (fun i _ _ => hg i)) (Finset.sum_nonneg fun i _ => hg i) (Nat.cast_nonneg _)
noncomputable def qZ206 {m k :ℕ} (P :StateKernel m) (π :Fin m → ℝ)
    (v :Fin m) (F :Counts m → ℝ) :ℝ :=
  ∑ s :Fin (k+1+1),qZ0 P π (fun w :Path m (k+1+(k+1)) =>
    qZ44 v s w *
      (qZ40 (k := k) F w (k+1) - qZ40 (k := k) F w (s.val+1))^2)
noncomputable def qZ122 {m k :ℕ} (P :StateKernel m) (π :Fin m → ℝ)
    (v :Fin m) (F :Counts m → ℝ) (j p :Fin (k+1+1)) :ℝ :=
  qZ0 P π (fun w :Path m (k+1+j.val) =>
    (qZ33 v (qZ5 (k+1) j.val w) j p *
      qZ18 (k := k) F (qZ5 (k+1) j.val w) 0) *
      qZ7 v (Fin.tail (qZ6 (k+1) j.val w)))
theorem terminalMarkedCost_nonneg {m k :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (v :Fin m) (F :Counts m → ℝ) (j p :Fin (k+1+1)) :
    0 ≤ qZ122 P π v F j p := by
  exact Finset.sum_nonneg fun w _ =>
    mul_nonneg (qZ21 hP.2.2.1 (fun i => (hP.1 i).le) w)
      (mul_nonneg (mul_nonneg (qZ204 _ _ _ _) (sq_nonneg _)) (qZ67 _ _))
theorem qZ277 {m k :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (v :Fin m) (F :Counts m → ℝ) :
    qZ206 (k := k) P π v F ≤ (k+1 :ℕ) * ∑ j :Fin (k+1+1),∑ p :Fin (k+1+1),
      qZ122 P π v F j p := by
  let n := k+1
  let Q (s j :Fin (n+1)) := qZ0 P π (fun w :Path m (n+n) =>
    qZ44 v s w * qZ18 (k := k) F w (n-j.val))
  let f (s j :Fin (n+1)) := if 0 < j.val ∧ j.val+s.val < n then Q s j else 0
  have hdisp (s :Fin (n+1)) (w :Path m (n+n)) :
      qZ44 v s w *
        (qZ40 (k := k) F w n - qZ40 (k := k) F w (s.val+1))^2 ≤
        (n :ℝ) * ∑ j :Fin (n+1),if 0 < j.val ∧ j.val+s.val < n then
          qZ44 v s w * qZ18 (k := k) F w (n-j.val) else 0 := by
    by_cases hs :qZ75 v s w
    · have h := qZ222 (qZ40 (k := k) F w) s hs.1
      simpa only [qZ44,if_pos hs,one_mul,qZ18] using h
    · simp only [qZ44,if_neg hs,zero_mul,ite_self,Finset.sum_const_zero,mul_zero,le_refl]
  have hchange (s :Fin (n+1)) :
      qZ0 P π (fun w :Path m (n+n) =>
        (n :ℝ) * ∑ j :Fin (n+1),if 0 < j.val ∧ j.val+s.val < n then
          qZ44 v s w * qZ18 (k := k) F w (n-j.val) else 0) =
        (n :ℝ) * ∑ j :Fin (n+1),f s j := by
    rw [qZ49,qZ46]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [f,Q]
    split_ifs
    · rfl
    · simp only [qZ0,mul_zero,Finset.sum_const_zero]
  calc
    _ ≤ (n :ℝ) * ∑ s :Fin (n+1),∑ j :Fin (n+1),f s j := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro s _
      rw [← hchange s]
      exact qZ26 hP.2.2.1 (fun i => (hP.1 i).le) (hdisp s)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro j _
      let S := (Finset.univ :Finset (Fin (n+1))).filter (fun s => 0 < j.val ∧ j.val+s.val < n)
      let e (s :Fin (n+1)) :Fin (n+1) :=
        if h :j.val+s.val < n then ⟨j.val+s.val,by omega⟩ else 0
      rw [show (∑ s :Fin (n+1),f s j) = ∑ s ∈ S,Q s j from (Finset.sum_filter _ _).symm]
      have hi :Set.InjOn e ↑S := by
        intro s hs u hu he
        have hs' := (Finset.mem_filter.mp (show s ∈ S from hs)).2.2
        have hu' := (Finset.mem_filter.mp (show u ∈ S from hu)).2.2
        dsimp only [e] at he
        rw [dif_pos hs',dif_pos hu'] at he
        apply Fin.ext
        have he' := congrArg (fun i :Fin (n+1) => i.val) he
        simpa only [Fin.val_mk,Nat.add_left_cancel_iff] using he'
      calc
        _ = ∑ s ∈ S,qZ122 (k := k) P π v F j (e s) := by
          apply Finset.sum_congr rfl
          intro s hs
          have hs' := (Finset.mem_filter.mp hs).2.2
          dsimp only [e]
          rw [dif_pos hs']
          exact terminal_coupled_mark_charge (k := k) hP v F s j hs'
        _ = ∑ p ∈ S.image e,qZ122 (k := k) P π v F j p :=
          (Finset.sum_image hi).symm
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun p _ _ => terminalMarkedCost_nonneg hP v F j p)
def qZ93 {m n :ℕ} (v :Fin m) (s :Fin (n+1)) (w :Path m n) :Prop :=
  s.val < n ∧ w s = v ∧ ∀ i :Fin (n+1),s < i → w i ≠ v
theorem qZ276 {m n :ℕ} (v :Fin m) (s :Fin (n+1))
    (w :Path m (n+n)) :
    qZ75 v s w ↔ qZ6 n n w 0 = v ∧
      qZ93 v s (qZ6 n n w) := by
  constructor
  · rintro ⟨hs,hv,hm,ha⟩
    refine ⟨hv,hs,hm,?_⟩
    intro i hi
    exact ha ⟨n+i.val,by have := i.isLt; omega⟩ (by change n+s.val < n+i.val; exact Nat.add_lt_add_left hi n)
  · rintro ⟨hv,hs,hm,ha⟩
    refine ⟨hs,hv,hm,?_⟩
    intro i hi
    let j :Fin (n+1) := ⟨i.val-n,by have := i.isLt; omega⟩
    have he :qZ6 n n w j = w i := by
      apply congrArg w
      apply Fin.ext
      change n+(i.val-n) = i.val
      omega
    exact he ▸ ha j (by change s.val < i.val-n; omega)
theorem listOccupation_take_tail_eq {m :ℕ} (l :List (Fin m)) (s :ℕ)
    (hs :s < l.length) (hv :l[s] = l[0]'(by omega)) :
    qZ14 (l.tail.take s) = qZ14 (l.take s) := by
  cases l with
  | nil => simp at hs
  | cons x xs =>
    have hsplit :(x :: xs).take (s+1) = (x :: xs).take s ++ [x] := by
      rw [← List.take_append_getElem hs,hv]
      rfl
    have hcounts := congrArg qZ14 hsplit
    rw [List.take_succ_cons] at hcounts
    change qZ14 ([x] ++ xs.take s) = _ at hcounts
    rw [qZ98,qZ98,add_comm (qZ14 [x])] at hcounts
    exact add_right_cancel hcounts
theorem listOccupation_reverse {m :ℕ} (l :List (Fin m)) :
    qZ14 l.reverse = qZ14 l := by
  funext v
  simp [qZ14]
theorem qZ239 {m n :ℕ} (F :Counts m → ℝ)
    (u w :Path m n) (s :Fin (n+1)) (hs :s.val < n) (hv :w s = w 0) :
    qZ12 F n (n-(s.val+1)) u w =
      F (qZ14 ((List.ofFn w).take s.val ++ (List.ofFn u).take (n-s.val))) := by
  let t := n-(s.val+1)
  have htn :t ≤ n := Nat.sub_le _ _
  have htn' :t+1 ≤ n := by dsimp only [t]; omega
  have hts :t+1 = n-s.val := by dsimp only [t]; omega
  have hu :List.ofFn (qZ13 t u) = (List.ofFn u).take (t+1) := by
    unfold qZ13
    rw [qZ55,List.drop_zero,min_eq_left htn]
  have hlu :((List.ofFn u).take (t+1)).reverse.length = t+1 := by
    rw [List.length_reverse,List.length_take,List.length_ofFn,min_eq_left (by omega)]
  change F (qZ14 (((List.ofFn (qZ13 t u)).reverse ++
    (List.ofFn w).drop 1).take n)) = _
  rw [hu,List.take_append,hlu,List.take_of_length_le (hlu.trans_le htn'),
    qZ98,listOccupation_reverse,show n-(t+1) = s.val by omega,
    List.drop_one,listOccupation_take_tail_eq (List.ofFn w) s.val (by simpa only [List.length_ofFn] using s.isLt) (by rw [List.getElem_ofFn,List.getElem_ofFn]; convert hv using 2; exact Fin.ext rfl),
    qZ98,hts,add_comm]
noncomputable def qZ162 {m n :ℕ} (P :StateKernel m) (v :Fin m)
    (F :Counts m → ℝ) :ℝ := by
  classical
  exact ∑ s :Fin (n+1),qZ0 P (qZ3 v) (fun u :Path m n =>
    qZ0 P (qZ3 v) (fun w :Path m n =>
      if qZ93 v s w then
        (F (qZ14 ((List.ofFn w).take n)) -
          F (qZ14 ((List.ofFn w).take s.val ++ (List.ofFn u).take (n-s.val))))^2
      else 0))
theorem qZ278 {m k :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (v :Fin m) (F :Counts m → ℝ) :
    qZ206 (k := k) P π v F = π v * qZ162 (n := k+1) P v F := by
  classical
  let n := k+1
  unfold qZ206 qZ162
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  let f (u w :Path m n) := if qZ93 v s w then
    (qZ12 F n 0 u w - qZ12 F n (n-(s.val+1)) u w)^2 else 0
  calc
    _ = qZ0 P π (fun w :Path m (n+n) => if qZ6 n n w 0 = v then
        f (qZ34 (qZ5 n n w)) (qZ6 n n w) else 0) := by
      apply congrArg (qZ0 P π)
      funext w
      have he :qZ75 v s w ↔
          qZ6 n n w 0 = v ∧ qZ93 v s (qZ6 n n w) :=
        qZ276 v s w
      unfold qZ44 f
      rw [if_congr he rfl rfl,qZ64 F w (Nat.zero_le n),
        qZ64 F w (Nat.sub_le _ _)]
      by_cases hroot :qZ6 n n w 0 = v
      · by_cases hs :qZ93 v s (qZ6 n n w)
        · have hs' := hs.1
          rw [if_pos hroot,if_pos hs,if_pos ⟨hroot,hs⟩,one_mul,Nat.sub_zero,
            Nat.sub_sub_self (by omega :s.val+1 ≤ n)]
        · rw [if_pos hroot,if_neg hs,
            if_neg (fun h :qZ6 n n w 0 = v ∧ _ => hs h.2),zero_mul]
      · rw [if_neg hroot,if_neg (fun h :qZ6 n n w 0 = v ∧ _ => hroot h.1),zero_mul]
    _ = π v * qZ0 P (qZ3 v) (fun u => qZ0 P (qZ3 v) (f u)) :=
      qZ148 hP v f
    _ = _ := by
      apply congrArg (π v * ·)
      apply qZ24 P v
      intro u hu
      apply qZ24 P v
      intro w hw
      unfold f
      split_ifs with hs
      · rw [qZ110 F u w (hu.trans hw.symm),
          qZ239 F u w s hs.1 (hs.2.1.trans hw.symm)]
      · rfl
def qZ63 {m :ℕ} (v :Fin m) (n s :ℕ) (l :List (Fin m)) :Prop :=
  s < n ∧ l[s]? = some v ∧ ∀ i,s < i → i ≤ n → l[i]? ≠ some v
theorem terminalListEvent_take {m :ℕ} (v :Fin m) (n s :ℕ) (l :List (Fin m)) :
    qZ63 v n s (l.take (n+1)) ↔ qZ63 v n s l := by
  unfold qZ63
  constructor <;> rintro ⟨hs,hv,ha⟩ <;> refine ⟨hs,?_,?_⟩
  · simpa only [List.getElem?_take,if_pos (Nat.lt_succ_of_lt hs)] using hv
  · intro i hi hin
    simpa only [List.getElem?_take,if_pos (Nat.lt_succ_of_le hin)] using ha i hi hin
  · simpa only [List.getElem?_take,if_pos (Nat.lt_succ_of_lt hs)] using hv
  · intro i hi hin
    simpa only [List.getElem?_take,if_pos (Nat.lt_succ_of_le hin)] using ha i hi hin
theorem terminalListEvent_ofFn {m n :ℕ} (v :Fin m) (w :Path m n) (s :Fin (n+1)) :
    qZ63 v n s.val (List.ofFn w) ↔ qZ93 v s w := by
  have hs :s.val < (List.ofFn w).length := by simpa only [List.length_ofFn] using s.isLt
  constructor
  · rintro ⟨h,hv,ha⟩
    refine ⟨h,?_,?_⟩
    · rw [List.getElem?_eq_getElem hs,List.getElem_ofFn,Option.some_inj] at hv
      exact hv
    · intro i hi
      have hil :i.val < (List.ofFn w).length := by simpa only [List.length_ofFn] using i.isLt
      have hh := ha i.val hi (Nat.lt_succ_iff.mp i.isLt)
      rw [List.getElem?_eq_getElem hil,List.getElem_ofFn,ne_eq,Option.some_inj] at hh
      exact hh
  · rintro ⟨h,hv,ha⟩
    refine ⟨h,?_,?_⟩
    · rw [List.getElem?_eq_getElem hs,List.getElem_ofFn,Option.some_inj]
      exact hv
    · intro i hi hin
      have hil :i < (List.ofFn w).length := by rw [List.length_ofFn]; omega
      rw [List.getElem?_eq_getElem hil,List.getElem_ofFn,ne_eq,Option.some_inj]
      exact ha ⟨i,Nat.lt_succ_of_le hin⟩ hi
theorem clippedReturnBlock_at_zero {m N :ℕ} (v :Fin m) (w :Path m N) :
    (qZ8 v w)[0]? = some (w 0) := by
  rw [qZ88]
  rfl
theorem qZ217 {m N :ℕ} (v :Fin m) (w :Path m N) (j :ℕ)
    (hj :0 < j) (hl :j < qZ1 v w) :
    (qZ8 v w)[j]? ≠ some v := by
  let l := List.ofFn (Fin.tail w)
  have hfind :j-1 < l.findIdx (· == v) := by
    change j < l.findIdx (· == v)+1 at hl
    omega
  have hlen :j-1 < l.length := hfind.trans_le List.findIdx_le_length
  have hne :l[j-1] ≠ v := beq_eq_false_iff_ne.mp (List.not_of_lt_findIdx hfind)
  rw [qZ88,show j = j-1+1 by omega,List.getElem?_cons_succ,
    List.getElem?_take,if_pos hfind,List.getElem?_eq_getElem hlen]
  exact fun h => hne (Option.some_inj.mp h)
theorem qZ246 {m N K :ℕ} (v :Fin m) (ω :Fin (K+1) → Path m N)
    (i :Fin (K+1)) :
    qZ4 v ω = ((List.ofFn ω).take i.val).flatMap (qZ8 v) ++
      qZ8 v (ω i) ++ ((List.ofFn ω).drop (i.val+1)).flatMap (qZ8 v) := by
  have hi :i.val < (List.ofFn ω).length := by simpa only [List.length_ofFn] using i.isLt
  nth_rewrite 1 [qZ4,
    ← List.take_append_drop (i.val+1) (List.ofFn ω),
    ← List.take_append_getElem hi,List.getElem_ofFn]
  simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
theorem qZ130 {m N K :ℕ} (v :Fin m) (ω :Fin (K+1) → Path m N)
    (i :Fin (K+1)) {j :ℕ} (hj₁ :qZ2 v ω i.val ≤ j)
    (hj₂ :j < qZ2 v ω (i.val+1)) :
    (qZ4 v ω)[j]? =
      (qZ8 v (ω i))[j-qZ2 v ω i.val]? := by
  let pre := ((List.ofFn ω).take i.val).flatMap (qZ8 v)
  rw [qZ246,List.append_assoc]
  change (pre ++ _)[j]? = _
  have hp :pre.length ≤ j := hj₁
  rw [List.getElem?_append_right hp,List.getElem?_append_left (by
    rw [qZ17]
    have hstep := qZ74 v ω i
    change _ = pre.length + qZ1 v (ω i) at hstep
    omega)]
  rfl
theorem qZ99 {m N K :ℕ} (v :Fin m) (ω :Fin (K+1) → Path m N)
    (i :Fin (K+1)) (hw :ω i 0 = v) :
    (qZ4 v ω)[qZ2 v ω i.val]? = some v := by
  rw [qZ130 v ω i le_rfl
    (by rw [qZ74]; exact Nat.lt_add_of_pos_right (qZ36 v (ω i))),
    Nat.sub_self,clippedReturnBlock_at_zero,hw]
theorem qZ95 {m N K :ℕ} (v :Fin m) (ω :Fin (K+1) → Path m N)
    (i :Fin (K+1)) {j :ℕ} (hj₁ :qZ2 v ω i.val < j)
    (hj₂ :j < qZ2 v ω (i.val+1)) :
    (qZ4 v ω)[j]? ≠ some v := by
  rw [qZ130 v ω i hj₁.le hj₂]
  apply qZ217 v (ω i) _
  · omega
  · rw [qZ74] at hj₂
    omega
theorem excursionBlock_containing {m N K :ℕ} (v :Fin m) (ω :Fin (K+1) → Path m N)
    (n :ℕ) (hn :n < K+1) :
    ∃ i :Fin (K+1),qZ2 v ω i.val ≤ n ∧
      n < qZ2 v ω (i.val+1) := by
  have hk :n < qZ2 v ω (K+1) := by
    rw [qZ185]
    exact hn.trans_le (qZ101 v ω)
  have hx : ∃ i :ℕ,n < qZ2 v ω (i+1) := ⟨K,hk⟩
  let i := Nat.find hx
  have hi :i ≤ K := Nat.find_min' hx hk
  have hend :n < qZ2 v ω (i+1) := Nat.find_spec hx
  refine ⟨⟨i,Nat.lt_succ_of_le hi⟩,?_,hend⟩
  change qZ2 v ω i ≤ n
  cases h :i with
  | zero => simp only [qZ115,Nat.zero_le]
  | succ r =>
    apply le_of_not_gt
    intro hlt
    have :r < Nat.find hx := by change r < i; omega
    exact Nat.find_min hx this hlt
theorem excursionTerminal_list_event {m N K :ℕ} (v :Fin m) (ω :Fin (K+1) → Path m N)
    (i :Fin (K+1)) (hw :ω i 0 = v) (n :ℕ)
    (hi₁ :qZ2 v ω i.val < n) (hi₂ :n < qZ2 v ω (i.val+1)) :
    qZ63 v n (qZ2 v ω i.val) (qZ4 v ω) :=
  ⟨hi₁,qZ99 v ω i hw,
    fun _ hj₁ hj₂ => qZ95 v ω i hj₁ (hj₂.trans_lt hi₂)⟩
theorem qZ215 {m N K :ℕ} (v :Fin m) (ω :Fin (K+1) → Path m N)
    (hω : ∀ i,ω i 0 = v) (n s :ℕ) (hn :n < K+1)
    (h :qZ63 v n s (qZ4 v ω)) :
    ∃ i :Fin (K+1),s = qZ2 v ω i.val ∧
      qZ2 v ω i.val < n ∧ n < qZ2 v ω (i.val+1) := by
  obtain ⟨i,hi₁,hi₂⟩ := excursionBlock_containing v ω n hn
  obtain ⟨hs,hv,ha⟩ := h
  have he :s = qZ2 v ω i.val := by
    by_contra hne
    obtain hl | hr := lt_or_gt_of_ne hne
    · exact ha _ hl hi₁ (qZ99 v ω i (hω i))
    · exact qZ95 v ω i hr (hs.trans hi₂) hv
  exact ⟨i,he,he ▸ hs,hi₂⟩
theorem productExpect_append {β :Type*} [Fintype β] (p :β → ℝ) {a b :ℕ}
    (g :(Fin (a+b) → β) → ℝ) :
    qZ15 p g = qZ15 p (fun x :Fin a → β =>
      qZ15 p (fun y :Fin b → β => g (Fin.append x y))) := by
  let e :((Fin a → β) × (Fin b → β)) ≃ (Fin (a+b) → β) :=
    { toFun := fun x => Fin.append x.1 x.2
      invFun := fun w => (fun i => w (Fin.castAdd b i),fun i => w (Fin.natAdd a i))
      left_inv := fun x => Prod.ext (funext fun i => Fin.append_left _ _ i)
        (funext fun i => Fin.append_right _ _ i)
      right_inv := fun w => funext (Fin.addCases (fun i => Fin.append_left _ _ i)
        (fun i => Fin.append_right _ _ i)) }
  unfold qZ15
  rw [← e.sum_comp (fun w => (∏ i,p (w i)) * g w),Fintype.sum_prod_type]
  simp only [e,Equiv.coe_fn_mk,Fin.prod_univ_add,Fin.append_left,Fin.append_right,
    Finset.mul_sum,mul_assoc]
theorem list_ofFn_finAppend {β :Type*} {a b :ℕ} (x :Fin a → β) (y :Fin b → β) :
    List.ofFn (Fin.append x y) = List.ofFn x ++ List.ofFn y := by
  rw [List.ofFn_add (n := a) (m := b)]
  have hleft (i :Fin a) :Fin.append x y (Fin.castLE (Nat.le_add_right a b) i) = x i := by
    exact Fin.append_left x y i
  simp only [hleft,Fin.append_right]
theorem terminal_split_append {m N a b :ℕ} (v :Fin m)
    (x :Fin a → Path m N) (u :Path m N) (y :Fin b → Path m N) :
    let ω := Fin.append x (Fin.cons u y)
    let i :Fin (a+b+1) := ⟨a,by omega⟩
    (qZ2 v ω i.val = (qZ4 v x).length) ∧
    (qZ2 v ω (i.val+1) =
      (qZ4 v x).length + qZ1 v u) ∧
    (qZ4 v ω = qZ4 v x ++
      qZ8 v u ++ qZ4 v y) ∧
    (qZ4 v (fun j => ω (i.succAbove j)) =
      qZ4 v x ++ qZ4 v y) := by
  let ω := Fin.append x (Fin.cons u y)
  let i :Fin (a+b+1) := ⟨a,by omega⟩
  have hω :List.ofFn ω = List.ofFn x ++ u :: List.ofFn y := by
    change List.ofFn (Fin.append x (Fin.cons u y)) = _
    rw [list_ofFn_finAppend,List.ofFn_succ]
    simp only [Fin.cons_zero,Fin.cons_succ]
  have hpre :(List.ofFn ω).take i.val = List.ofFn x := by
    rw [hω]
    change (List.ofFn x ++ u :: List.ofFn y).take a = List.ofFn x
    simpa only [List.length_ofFn] using (List.take_append_length (l₁ := List.ofFn x) (l₂ := u :: List.ofFn y))
  have hiu :ω i = u := by
    have hi :i = Fin.natAdd a (0 :Fin (b+1)) := Fin.ext (Nat.add_zero a).symm
    rw [hi]
    exact (Fin.append_right x (Fin.cons u y) 0).trans (Fin.cons_zero _ _)
  change _ ∧ _ ∧ _ ∧ _
  refine ⟨congrArg (fun l => (l.flatMap (qZ8 v)).length) hpre,?_,?_,?_⟩
  · rw [qZ74 v ω i,hiu,qZ2,hpre]
    rfl
  · change (List.ofFn ω).flatMap (qZ8 v) = _
    rw [hω,List.flatMap_append,List.flatMap_cons,List.append_assoc]
    rfl
  · unfold qZ4
    rw [qZ117,hω,
      show i.val = (List.ofFn x).length by simp only [i,List.length_ofFn],List.eraseIdx_eq_take_drop_succ,
      List.take_append_length,List.drop_append,Nat.add_sub_cancel_left,List.drop_succ_cons,List.drop_zero,
      List.drop_of_length_le (Nat.le_succ _),List.nil_append,List.flatMap_append]
noncomputable def qZ68 {m N K :ℕ} (v :Fin m) (n :ℕ) (F :Counts m → ℝ)
    (i :Fin (K+1)) (ω :Fin (K+1) → Path m N) (fresh :Path m N) :ℝ :=
  let s := qZ2 v ω i.val
  if s < n ∧ n < qZ2 v ω (i.val+1) then
    (F (qZ23 v n ω) -
      F (qZ14 ((qZ4 v ω).take s ++ (List.ofFn fresh).take (n-s))))^2
  else 0
theorem qZ163 {m N a b :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (v :Fin m) (n :ℕ) (F :Counts m → ℝ)
    (hK :n ≤ a+b) (hN :n ≤ N+1) :
    let i :Fin (a+b+1) := ⟨a,by omega⟩
    qZ61 (N := N) P v n F i =
      qZ15 (fun w :Path m N => pathWeight P (qZ3 v) w) (fun ω =>
        qZ0 P (qZ3 v) (qZ68 v n F i ω)) := by
  let p (w :Path m N) := pathWeight P (qZ3 v) w
  let i :Fin (a+b+1) := ⟨a,by omega⟩
  let E (ω :Fin (a+b+1) → Path m N) :=
    if qZ2 v ω i.val < n ∧ n < qZ2 v ω (i.val+1) then
      (F (qZ23 v n ω) - F (qZ27 v n i ω))^2 else 0
  let A (ω :Fin (a+b+1) → Path m N) := qZ0 P (qZ3 v) (qZ68 v n F i ω)
  have hp :(∑ w,p w) = 1 := by
    simpa only [p,qZ0,mul_one] using qZ54 (n := N) hP.2.2.2.1 v
  change qZ15 p E = qZ15 p A
  rw [productExpect_append (a := a) (b := b+1) p E,productExpect_append (a := a) (b := b+1) p A]
  apply congrArg (qZ15 p)
  funext x
  rw [qZ165,qZ165]
  apply Finset.sum_congr rfl
  intro u _
  apply congrArg (p u * ·)
  let l := qZ4 v x
  let d := qZ1 v u
  have hx :a ≤ l.length := qZ101 v x
  let w (y :Fin b → Path m N) := Fin.append x (Fin.cons u y)
  have hs (y :Fin b → Path m N) := terminal_split_append v x u y
  change qZ15 p (fun y => E (w y)) = qZ15 p (fun y => A (w y))
  by_cases h :l.length < n ∧ n < l.length + d
  · let c := F (qZ14 ((l ++ qZ8 v u).take n))
    let g (z :List (Fin m)) := (c - F (qZ14 (l ++ z)))^2
    have hlen :n ≤ (l ++ qZ8 v u).length := by
      rw [List.length_append,qZ17]
      exact h.2.le
    have hpre (y :Fin b → Path m N) :(qZ4 v (w y)).take l.length = l := by
      rw [(hs y).2.2.1,List.append_assoc,List.take_append_length]
    have hval (y :Fin b → Path m N) :F (qZ23 v n (w y)) = c := by
      rw [qZ23,(hs y).2.2.1,List.take_append_of_le_length hlen]
    have hdel (y :Fin b → Path m N) :qZ27 v n i (w y) =
        qZ14 (l ++ (qZ4 v y).take (n-l.length)) := by
      unfold qZ27 qZ23
      rw [(hs y).2.2.2,List.take_append,List.take_of_length_le h.1.le]
    have hE (y :Fin b → Path m N) :E (w y) =
        g ((qZ4 v y).take (n-l.length)) := by
      unfold E
      rw [(hs y).1,(hs y).2.1,if_pos h,hval y,hdel y]
    have hA (y :Fin b → Path m N) :A (w y) =
        qZ0 P (qZ3 v) (fun z :Path m N => g ((List.ofFn z).take (n-l.length))) := by
      unfold A
      apply congrArg (qZ0 P (qZ3 v))
      funext z
      unfold qZ68
      dsimp only
      rw [(hs y).1,(hs y).2.1,if_pos h,hval y,hpre y]
    simp only [hE,hA,qZ209 p hp]
    exact qZ86 hP.2.2.2.1 v _ (by omega) (by omega) g
  · have hE (y :Fin b → Path m N) :E (w y) = 0 := by
      unfold E
      rw [(hs y).1,(hs y).2.1,if_neg h]
    have hA (y :Fin b → Path m N) :A (w y) = 0 := by
      unfold A
      have hz (z :Path m N) :qZ68 v n F i (w y) z = 0 := by
        unfold qZ68
        dsimp only
        rw [(hs y).1,(hs y).2.1,if_neg h]
      simp only [hz,qZ0,mul_zero,Finset.sum_const_zero]
    simp only [hE,hA]
theorem qZ256 {m N K :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (v :Fin m) (n :ℕ) (F :Counts m → ℝ)
    (hK :n ≤ K) (hN :n ≤ N+1) (i :Fin (K+1)) :
    qZ61 (N := N) P v n F i =
      qZ15 (fun w :Path m N => pathWeight P (qZ3 v) w) (fun ω =>
        qZ0 P (qZ3 v) (qZ68 v n F i ω)) := by
  obtain ⟨i,hi⟩ := i
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.mp hi)
  exact qZ163 (a := i) (b := b) hP v n F hK hN
theorem qZ186 {m N K :ℕ} (v :Fin m) (ω :Fin K → Path m N) :
    Monotone (qZ2 v ω) := by
  intro a b hab
  let l := (List.ofFn ω).take b
  have htake :l.take a = (List.ofFn ω).take a := by
    dsimp only [l]
    rw [List.take_take,min_eq_left hab]
  unfold qZ2
  change _ ≤ (l.flatMap (qZ8 v)).length
  rw [← htake]
  conv_rhs => rw [← List.take_append_drop a l,List.flatMap_append,List.length_append]
  exact Nat.le_add_right _ _
theorem terminal_sector_unique {m N K :ℕ} (v :Fin m) (ω :Fin (K+1) → Path m N)
    (n :ℕ) {i j :Fin (K+1)}
    (hi :qZ2 v ω i.val < n ∧ n < qZ2 v ω (i.val+1))
    (hj :qZ2 v ω j.val < n ∧ n < qZ2 v ω (j.val+1)) :
    i = j := by
  apply Fin.ext
  by_contra hne
  obtain h | h := lt_or_gt_of_ne hne
  · exact (not_le_of_gt (hi.2)) ((qZ186 v ω (Nat.succ_le_of_lt h)).trans hj.1.le)
  · exact (not_le_of_gt (hj.2)) ((qZ186 v ω (Nat.succ_le_of_lt h)).trans hi.1.le)
theorem terminalListEvent_unique {m :ℕ} (v :Fin m) (n :ℕ) (l :List (Fin m))
    {s t :ℕ} (hs :qZ63 v n s l) (ht :qZ63 v n t l) :s = t := by
  by_contra hne
  obtain h | h := lt_or_gt_of_ne hne
  · exact hs.2.2 t h ht.1.le ht.2.1
  · exact ht.2.2 s h hs.1.le hs.2.1
noncomputable def qZ223 {m :ℕ} (F :Counts m → ℝ) (n s :ℕ)
    (l fresh :List (Fin m)) :ℝ :=
  (F (qZ14 (l.take n)) -
    F (qZ14 (l.take s ++ fresh.take (n-s))))^2
noncomputable def qZ102 {m :ℕ} (v :Fin m) (n :ℕ) (F :Counts m → ℝ)
    (l fresh :List (Fin m)) :ℝ := by
  classical
  exact ∑ s :Fin (n+1),if qZ63 v n s.val l then qZ223 F n s.val l fresh else 0
theorem qZ255 {m N K :ℕ} (v :Fin m) (n :ℕ) (F :Counts m → ℝ)
    (ω :Fin (K+1) → Path m N) (hω : ∀ i,ω i 0 = v) (hn :n < K+1) (u :Path m N) :
    (∑ i :Fin (K+1),qZ68 v n F i ω u) =
      qZ102 v n F (qZ4 v ω) (List.ofFn u) := by
  classical
  let Q (i :Fin (K+1)) := qZ2 v ω i.val < n ∧ n < qZ2 v ω (i.val+1)
  let l := qZ4 v ω
  by_cases he : ∃ i,Q i
  · obtain ⟨i,hi⟩ := he
    let s :Fin (n+1) := ⟨qZ2 v ω i.val,Nat.lt_succ_of_lt hi.1⟩
    have hs :qZ63 v n s.val (qZ4 v ω) := excursionTerminal_list_event v ω i (hω i) n hi.1 hi.2
    rw [Finset.sum_eq_single i]
    · unfold qZ102
      rw [Finset.sum_eq_single s]
      · simp only [if_pos hs,qZ68]
        rw [if_pos hi]
        rfl
      · intro t _ ht
        exact if_neg fun h => ht (Fin.ext (terminalListEvent_unique v n l h hs))
      · simp
    · intro j _ hj
      have hq : ¬ Q j := fun hj' => hj (terminal_sector_unique v ω n hj' hi)
      exact if_neg hq
    · simp
  · have hz (i :Fin (K+1)) :qZ68 v n F i ω u = 0 := if_neg fun h => he ⟨i,h⟩
    have hs (s :Fin (n+1)) : ¬ qZ63 v n s.val (qZ4 v ω) := by
      intro h
      obtain ⟨i,_,hi₁,hi₂⟩ := qZ215 v ω hω n s.val hn h
      exact he ⟨i,hi₁,hi₂⟩
    simp only [hz,Finset.sum_const_zero,qZ102,if_neg (hs _)]
theorem terminalListSum_take {m :ℕ} (v :Fin m) (n :ℕ) (F :Counts m → ℝ)
    (l fresh :List (Fin m)) :
    qZ102 v n F (l.take (n+1)) (fresh.take (n+1)) =
      qZ102 v n F l fresh := by
  classical
  unfold qZ102
  apply Finset.sum_congr rfl
  intro s _
  rw [if_congr (terminalListEvent_take v n s.val l) rfl rfl]
  split_ifs with hs
  · unfold qZ223
    have hlt := s.isLt
    rw [List.take_take,List.take_take,List.take_take,min_eq_left (Nat.le_succ _),
      min_eq_left (show s.val ≤ n+1 by omega),min_eq_left (show n-s.val ≤ n+1 by omega)]
  · rfl
theorem qZ279 {β :Type*} [Fintype β] {m N K :ℕ}
    (p :β → ℝ) (P :StateKernel m) (ρ :Fin m → ℝ)
    (g :(Fin K → β) → Path m N → ℝ) :
    qZ15 p (fun ω => qZ0 P ρ (g ω)) =
      qZ0 P ρ (fun w => qZ15 p (fun ω => g ω w)) := by
  unfold qZ15 qZ0
  simp only [Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun ω _ => by ring
theorem qZ205 {m N K n :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) (v :Fin m) (F :Counts m → ℝ)
    (hK :n ≤ K) (hN :n ≤ N) :
    (∑ i :Fin (K+1),qZ61 (N := N) P v n F i) =
      qZ162 (n := n) P v F := by
  classical
  let p (w :Path m N) := pathWeight P (qZ3 v) w
  let G := qZ102 v n F
  have hrow := hP.2.2.2.1
  simp_rw [qZ256 hP v n F hK (hN.trans (Nat.le_succ _))]
  rw [← productExpect_sum]
  calc
    _ = qZ15 p (fun ω :Fin (K+1) → Path m N =>
        qZ0 P (qZ3 v) (fun u :Path m N => G (qZ4 v ω) (List.ofFn u))) := by
      apply qZ116 P v
      intro ω hω
      rw [← qZ46]
      apply congrArg (qZ0 P (qZ3 v))
      funext u
      exact qZ255 v n F ω hω (Nat.lt_succ_of_le hK) u
    _ = qZ0 P (qZ3 v) (fun u :Path m N =>
        qZ0 P (qZ3 v) (fun w :Path m N => G ((List.ofFn w).take (n+1)) ((List.ofFn u).take (n+1)))) := by
      rw [qZ279]
      apply congrArg (qZ0 P (qZ3 v))
      funext u
      rw [show (fun ω :Fin (K+1) → Path m N => G (qZ4 v ω) (List.ofFn u)) =
          (fun ω :Fin (K+1) → Path m N =>
            G ((qZ4 v ω).take (n+1)) ((List.ofFn u).take (n+1))) by
        funext ω
        exact (terminalListSum_take v n F _ _).symm]
      exact qZ86 hrow v (n+1) (Nat.succ_le_succ hK) (Nat.succ_le_succ hN)
        (fun l => G l ((List.ofFn u).take (n+1)))
    _ = qZ0 P (qZ3 v) (fun u :Path m n =>
        qZ0 P (qZ3 v) (fun w :Path m n => G (List.ofFn w) (List.ofFn u))) := by
      have hi (l :List (Fin m)) := qZ59 hrow (qZ3 v)
        (fun w => G w l) (n+1) hN le_rfl
      simp only [hi]
      rw [qZ59 hrow (qZ3 v)
        (fun l => qZ0 P (qZ3 v) (fun w :Path m n => G ((List.ofFn w).take (n+1)) l)) (n+1) hN le_rfl]
      have hall (w :Path m n) :(List.ofFn w).take (n+1) = List.ofFn w :=
        List.take_of_length_le (by simp only [List.length_ofFn,le_refl])
      simp only [hall]
    _ = _ := by
      simp only [G,qZ102,qZ223,terminalListEvent_ofFn,qZ46,
        qZ162]
theorem avg_terminalDeletionCost_le {m k N K :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hm :2 ≤ m) (hP :ReversibleKernel P π) (F :Counts m → ℝ)
    (hK :k+1 ≤ K) (hN :k+1 ≤ N)
    {H :ℝ} (hH₁ :1 ≤ H) (hH : ∀ v ∈ qZ20 π,∀ x,qZ73 P v x ≤ H) :
    (∑ v ∈ qZ20 π,qZ70 π v *
      ∑ i :Fin (K+1),qZ61 (N := N) P v (k+1) F i) ≤
      (16 * (k+1 :ℕ) * H + 8 * (k+1 :ℕ)) * qZ25 k 1 P π F := by
  let T (v :Fin m) := ∑ i :Fin (K+1),qZ61 (N := N) P v (k+1) F i
  let g (w :Path m (k+1)) := qZ18 (k := k) F w 0
  have hT (v :Fin m) :
      π v * T v ≤ (k+1 :ℕ) * ∑ j :Fin (k+1+1),∑ p :Fin (k+1+1),
        qZ122 P π v F j p := by
    unfold T
    rw [qZ205 hP v F hK hN,← qZ278 hP v F]
    exact qZ277 hP v F
  have h := qZ213 hm hP hH₁ hH (g := g) (fun _ => sq_nonneg _) T
    (fun v _ => hT v)
  have he :qZ0 P π g = 2 * qZ25 k 1 P π F := qZ87 P π F
  rw [he] at h
  exact h.trans_eq (by ring)
theorem average_endpoint_excursions {m k :ℕ} {P :StateKernel m} {π :Fin m → ℝ}
    (hm :2 ≤ m) (hP :ReversibleKernel P π) (F :Counts m → ℝ)
    {H :ℝ} (hH₁ :1 ≤ H) (hH : ∀ v ∈ qZ20 π,∀ x,qZ73 P v x ≤ H) :
    (∑ v ∈ qZ20 π,qZ70 π v * qZ29 P v k F) ≤
      (64 * (k+1 :ℕ) * H + 48 * (k+1 :ℕ)) * qZ25 k 1 P π F := by
  let K := (2*k+1)+1
  let N := 2*(k+1)
  let C (v :Fin m) := ∑ i :Fin (K+1),qZ51 (N := N) P v (k+1) F i
  let T (v :Fin m) := ∑ i :Fin (K+1),qZ61 (N := N) P v (k+1) F i
  apply qZ200 hm hP F H C T
  · intro v _
    exact qZ208 (N := N) (K := K) hP v F (by omega) (by omega)
  · exact avg_completeDeletionCost_le (K := 2*k+1) (N := N) (k := k) hm hP F
      (by omega) (by omega) (zero_le_one.trans hH₁) hH
  · exact avg_terminalDeletionCost_le (K := K) (N := N) (k := k) hm hP F (by omega) (by omega) hH₁ hH
theorem qZ136 {m :ℕ} (hm :2 ≤ m) {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) {v :Fin m} (hv :v ∈ qZ20 π) (x :Fin m) :
    qZ73 P v x ≤ 3 * (m :ℝ) / baseGap P π :=
  (hitMean_le_max P v x).trans (heavy_hitMean_bound hP hv (baseGap_pos hm hP)
    (killedGreen_trace_bound hm hP v))
theorem qZ155 {m :ℕ} (hm :2 ≤ m) {P :StateKernel m} {π :Fin m → ℝ}
    (hP :ReversibleKernel P π) :1 ≤ 3 * (m :ℝ) / baseGap P π := by
  apply (le_div_iff₀ (baseGap_pos hm hP)).2
  rw [one_mul]
  have hm' :(2 :ℝ) ≤ m := by exact_mod_cast hm
  linarith only [baseGap_le_two hm hP,hm']
theorem shiftEnergy_two_block {m k :ℕ} (hm :2 ≤ m)
    {P :StateKernel m} {π :Fin m → ℝ} (hP :ReversibleKernel P π) (F :Counts m → ℝ) :
    min 1 (((k+1 :ℕ) :ℝ) * baseGap P π) / 4 * windowVariance (k+1) P π F ≤
      qZ25 k (k+1) P π F := by
  let G (w :Path m k) := qZ58 P π F w
  let h (x :Fin m) := qZ0 P (qZ3 x) G
  have hμ (w :Path m k) :0 ≤ pathWeight P π w :=
    qZ21 hP.2.2.1 (fun x => (hP.1 x).le) w
  have hblock := TB.two_block_energy hm hP (fun w :Path m k => pathWeight P π w)
    hμ G (fun w => w 0) (fun w => w (Fin.last k)) k h
    (centeredBlock_mean_zero hP F) (qZ131 P π G)
    (fun u => wordExpect_end_mul hP G u (qZ272 P π F))
    (wordExpect_endpoint_pair P π)
  change min 1 (((k :ℝ) + 1) * baseGap P π) / 4 *
      qZ0 P π (fun w :Path m k => qZ58 P π F w ^ 2) ≤
    qZ0 P π (fun w :Path m k => qZ58 P π F w ^ 2) -
      ∑ x,π x * (h x * ∑ y,P x y * h y) at hblock
  rw [← qZ71 hP F] at hblock
  rw [qZ250 hP F]
  simpa only [Nat.cast_succ] using hblock
theorem shortWindow_comparison {m n :ℕ} (hm :2 ≤ m) (hn :2 ≤ n)
    {P :StateKernel m} {π :Fin m → ℝ} (hP :ReversibleKernel P π)
    (hshort :(n :ℝ) * baseGap P π ≤ (m :ℝ)) (F :Counts m → ℝ) :
    baseGap P π * windowVariance n P π F ≤ 4 * (m :ℝ) * (n :ℝ) * windowEnergy n P π F := by
  cases n with
  | zero => omega
  | succ k =>
    have hv :0 ≤ windowVariance (k+1) P π F :=
      TB.variance_nonneg' (fun w => qZ21 hP.2.2.1 (fun x => (hP.1 x).le) w) _
    rw [qZ171]
    exact TB.short_window_scalar (by omega) (by omega) (baseGap_pos hm hP) hshort hv
      ((shiftEnergy_two_block hm hP F).trans (shiftEnergy_le_square hP F))
theorem qZ190
    (hAffine : ∀ {m k :ℕ},2 ≤ m → 2 ≤ k+1 → ∀ {P :StateKernel m} {π :Fin m → ℝ},
      ReversibleKernel P π → (m :ℝ) < (k+1 :ℕ) * baseGap P π →
      ∀ (F :Counts m → ℝ) (v :Fin m),v ∈ qZ20 π → ∀ c :ℝ,
        let H := 3 * (m :ℝ) / baseGap P π
        qZ0 P π (fun u :Path m k => qZ7 v u * (F (occupation u) - c)^2) ≤
          60 * H^2 * qZ25 k 1 P π F + 2 * H * qZ159 P π v k F c)
    (hEndpoint : ∀ {m k :ℕ},2 ≤ m → 2 ≤ k+1 → ∀ {P :StateKernel m} {π :Fin m → ℝ},
      ReversibleKernel P π → (m :ℝ) < (k+1 :ℕ) * baseGap P π →
      ∀ F :Counts m → ℝ,
        (∑ v ∈ qZ20 π,qZ70 π v * qZ29 P v k F) ≤
          (64 * (k+1 :ℕ) * (3 * (m :ℝ) / baseGap P π) + 48 * (k+1 :ℕ)) * qZ25 k 1 P π F) :
    ∀ m :ℕ,2 ≤ m → ∀ a ∈ normalizedRatios m,1 / (1080 * (m :ℝ)) ≤ a := by
  have hγ : ∀ {m :ℕ},2 ≤ m → ∀ {P :StateKernel m} {π :Fin m → ℝ},
      ReversibleKernel P π → 0 < baseGap P π ∧ baseGap P π ≤ 2 := by
    intro m hm P π hP
    exact ⟨baseGap_pos hm hP,baseGap_le_two hm hP⟩
  apply qZ140 hγ
  intro m n hm hn P π hP F
  have hD := windowEnergy_nonneg (n := n) hP F
  by_cases hs :(n :ℝ) * baseGap P π ≤ (m :ℝ)
  · exact (shortWindow_comparison hm hn hP hs F).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num :(4 :ℝ) ≤ 1080) (Nat.cast_nonneg m))
        (Nat.cast_nonneg n)) hD)
  · cases n with
    | zero => omega
    | succ k =>
      have hl := lt_of_not_ge hs
      have hh := qZ155 hm hP
      have hsE := qZ171 (k := k) P π F
      have hcenter (c :ℝ) :windowVariance (k + 1) P π F ≤
          qZ0 P π (fun w :Path m k => (F (occupation w) - c)^2) := by
        rw [qZ71 hP F]
        change variance (fun w :Path m k => pathWeight P π w) (fun w => F (occupation w)) ≤ _
        exact TB.variance_le_sum_sq_sub
          (by simpa only [qZ0,mul_one] using qZ120 (n := k) hP)
          (fun w => F (occupation w)) c
      have hwindow := qZ180 hm hP F hh
        (fun _ hv x => qZ136 hm hP hv x) hcenter
        (hAffine hm hn hP hl F) (hEndpoint hm hn hP hl F)
      rw [← hsE] at hwindow
      exact long_comparison hm (baseGap_pos hm hP) (baseGap_le_two hm hP) hl.le hD hwindow
theorem normalizedRatios_lower :
    ∀ m :ℕ,2 ≤ m → ∀ a ∈ normalizedRatios m,1 / (1080 * (m :ℝ)) ≤ a := by
  apply qZ190
  · intro m k hm _ P π hP _ F v hv c
    exact noAnchor_affine_estimate hP v F c (qZ155 hm hP)
      (qZ136 hm hP hv)
  · intro m k hm _ P π hP _ F
    exact average_endpoint_excursions hm hP F (qZ155 hm hP)
      (fun _ hv => qZ136 hm hP hv)
end OMA.S_arxiv_2609_27836.UniformLower
private theorem composedChild0 :OMA.R_arxiv_2609_27836_R1_H1_R1.H1 :=
  OMA.S_arxiv_2609_27836.UniformLower.normalizedRatios_lower
-- Credit: @mjkang-estrella; local identifiers shortened for size.
open OMA.S_arxiv_2609_27836
open scoped BigOperators
namespace OM32
open OMA.S_arxiv_2609_27836
def Pn (d :ℕ) (a e h :ℝ) (i j :ℕ) :ℝ :=
  if i = 0 then (if j = 0 then 1 - h else if j = 1 then h else 0)
  else if j + 1 = i then a
  else if j = i then (if i < d then 1 - a - e else 1 - a)
  else if j = i + 1 then (if i < d then e else 0)
  else 0
noncomputable def nu (a e h :ℝ) :ℕ → ℝ
  | 0 => 1
  | k + 1 => h * e ^ k / a ^ (k + 1)
def PM (d :ℕ) (a e h :ℝ) :StateKernel (d + 1) := fun i j => Pn d a e h i j
noncomputable def Zs (d :ℕ) (a e h :ℝ) :ℝ := ∑ i :Fin (d + 1),nu a e h i
noncomputable def piv (d :ℕ) (a e h :ℝ) :Fin (d + 1) → ℝ := fun i => nu a e h i / Zs d a e h
section params
variable {d :ℕ} {a e h :ℝ}
lemma Pn_zero_zero :Pn d a e h 0 0 = 1 - h := by simp [Pn]
lemma qZ231 :Pn d a e h 0 1 = h := by simp [Pn]
lemma Pn_zero_ge2 {j :ℕ} (hj :2 ≤ j) :Pn d a e h 0 j = 0 := by
  unfold Pn; split_ifs <;> first | rfl | (exfalso; omega)
lemma Pn_down {i :ℕ} :Pn d a e h (i + 1) i = a := by simp [Pn]
lemma Pn_diag_lt {i :ℕ} (hi :1 ≤ i) (hid :i < d) :Pn d a e h i i = 1 - a - e := by
  unfold Pn; split_ifs <;> first | rfl | (exfalso; omega)
lemma Pn_diag_d (hd :1 ≤ d) :Pn d a e h d d = 1 - a := by
  unfold Pn; split_ifs <;> first | rfl | (exfalso; omega)
lemma Pn_up {i :ℕ} (hi :1 ≤ i) (hid :i < d) :Pn d a e h i (i + 1) = e := by
  unfold Pn; split_ifs <;> first | rfl | (exfalso; omega)
lemma Pn_far {i j :ℕ} (hi :1 ≤ i) (h1 :j + 1 ≠ i) (h2 :j ≠ i) (h3 :j ≠ i + 1) :
    Pn d a e h i j = 0 := by
  unfold Pn; split_ifs <;> first | rfl | (exfalso; omega)
lemma Pn_up_d {i :ℕ} (hid :d ≤ i) (hi :1 ≤ i) :Pn d a e h i (i + 1) = 0 := by
  unfold Pn; split_ifs <;> first | rfl | (exfalso; omega)
lemma Pn_rare_eq {i :ℕ} (hi :1 ≤ i) (j :ℕ) :
    Pn d a e h i j = (if j = i - 1 then a else 0) +
      (if j = i then (if i < d then 1 - a - e else 1 - a) else 0) +
      (if j = i + 1 then (if i < d then e else 0) else 0) := by
  unfold Pn; split_ifs <;> first | (exfalso; omega) | ring
lemma Pn_row_sum (hd :1 ≤ d) (i :ℕ) (hi :i ≤ d) :
    ∑ j ∈ Finset.range (d + 1),Pn d a e h i j = 1 := by
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · have : ∀ j,Pn d a e h 0 j = (if j = 0 then 1 - h else 0) + (if j = 1 then h else 0) := by
      intro j; unfold Pn; split_ifs <;> first | (exfalso; omega) | ring
    simp only [this,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_range]
    split_ifs <;> first | (exfalso; omega) | ring
  · simp only [Pn_rare_eq (d := d) (a := a) (e := e) (h := h) hi0,Finset.sum_add_distrib,
      Finset.sum_ite_eq',Finset.mem_range]
    split_ifs <;> first | (exfalso; omega) | ring
lemma PM_row_sum (hd :1 ≤ d) (i :Fin (d + 1)) : ∑ j,PM d a e h i j = 1 := by
  have := Pn_row_sum (d := d) (a := a) (e := e) (h := h) hd i.val (by omega)
  rw [← this,← Fin.sum_univ_eq_sum_range (fun j => Pn d a e h i j)]
  rfl
lemma Pn_nonneg (ha :0 ≤ a) (he :0 ≤ e) (hh :0 ≤ h) (hh1 :h ≤ 1) (hae :a + e ≤ 1)
    (i j :ℕ) :0 ≤ Pn d a e h i j := by
  unfold Pn
  split_ifs <;> linarith
lemma Pn_le_one (ha :0 ≤ a) (he :0 ≤ e) (hh :0 ≤ h) (hh1 :h ≤ 1) (hae :a + e ≤ 1)
    (i j :ℕ) :Pn d a e h i j ≤ 1 := by
  unfold Pn
  split_ifs <;> linarith
lemma nu_pos (ha :0 < a) (he :0 < e) (hh :0 < h) (i :ℕ) :0 < nu a e h i := by
  cases i with
  | zero => simp [nu]
  | succ k => simp only [nu]; positivity
lemma nu_succ_succ (ha :0 < a) (k :ℕ) :
    nu a e h (k + 2) = nu a e h (k + 1) * e / a := by
  simp only [nu]; field_simp; ring
lemma nu_one :nu a e h 1 = h / a := by simp [nu]
lemma nu_balance (ha :0 < a) (i j :ℕ) (hi :i ≤ d) (hj :j ≤ d) :
    nu a e h i * Pn d a e h i j = nu a e h j * Pn d a e h j i := by
  rcases lt_trichotomy i j with hij | rfl | hij
  ·
    by_cases hj1 :j = i + 1
    · subst hj1
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · rw [qZ231,Pn_down,nu_one]; simp [nu]; field_simp
      · obtain ⟨k,rfl⟩ : ∃ k,i = k + 1 := ⟨i - 1,by omega⟩
        rw [Pn_up (by omega) (by omega),Pn_down,nu_succ_succ ha]; field_simp
    · have h1 :Pn d a e h i j = 0 := by
        rcases Nat.eq_zero_or_pos i with rfl | hi0
        · exact Pn_zero_ge2 (by omega)
        · exact Pn_far hi0 (by omega) (by omega) hj1
      have h2 :Pn d a e h j i = 0 := Pn_far (by omega) (by omega) (by omega) (by omega)
      rw [h1,h2]; ring
  · ring
  · by_cases hi1 :i = j + 1
    · subst hi1
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · rw [qZ231,Pn_down,nu_one]; simp [nu]; field_simp
      · obtain ⟨k,rfl⟩ : ∃ k,j = k + 1 := ⟨j - 1,by omega⟩
        rw [Pn_up (by omega) (by omega),Pn_down,nu_succ_succ ha]; field_simp
    · have h1 :Pn d a e h j i = 0 := by
        rcases Nat.eq_zero_or_pos j with rfl | hj0
        · exact Pn_zero_ge2 (by omega)
        · exact Pn_far hj0 (by omega) (by omega) hi1
      have h2 :Pn d a e h i j = 0 := Pn_far (by omega) (by omega) (by omega) (by omega)
      rw [h1,h2]; ring
lemma Zs_pos (ha :0 < a) (he :0 < e) (hh :0 < h) :0 < Zs d a e h :=
  Finset.sum_pos (fun i _ => nu_pos ha he hh i) Finset.univ_nonempty
lemma piv_pos (ha :0 < a) (he :0 < e) (hh :0 < h) (i :Fin (d + 1)) :0 < piv d a e h i :=
  div_pos (nu_pos ha he hh i) (Zs_pos ha he hh)
lemma piv_sum (ha :0 < a) (he :0 < e) (hh :0 < h) : ∑ i,piv d a e h i = 1 := by
  unfold piv; rw [← Finset.sum_div]; exact div_self (Zs_pos ha he hh).ne'
lemma piv_balance (ha :0 < a) (i j :Fin (d + 1)) :
    piv d a e h i * PM d a e h i j = piv d a e h j * PM d a e h j i := by
  unfold piv PM
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,nu_balance ha i j (by omega) (by omega)]
lemma PM_nonneg (ha :0 ≤ a) (he :0 ≤ e) (hh :0 ≤ h) (hh1 :h ≤ 1) (hae :a + e ≤ 1)
    (i j :Fin (d + 1)) :0 ≤ PM d a e h i j := Pn_nonneg ha he hh hh1 hae _ _
lemma mat_pow_nonneg {m :ℕ} {M :Matrix (Fin m) (Fin m) ℝ} (hM : ∀ i j,0 ≤ M i j) (k :ℕ) :
    ∀ i j,0 ≤ (M ^ k) i j := by
  induction k with
  | zero => intro i j; rw [pow_zero,Matrix.one_apply]; split_ifs <;> norm_num
  | succ k ih =>
    intro i j; rw [pow_succ,Matrix.mul_apply]
    exact Finset.sum_nonneg (fun l _ => mul_nonneg (ih i l) (hM l j))
lemma mat_pow_trans {m :ℕ} {M :Matrix (Fin m) (Fin m) ℝ} (hM : ∀ i j,0 ≤ M i j)
    {i l j :Fin m} {k1 k2 :ℕ} (h1 :0 < (M ^ k1) i l) (h2 :0 < (M ^ k2) l j) :
    0 < (M ^ (k1 + k2)) i j := by
  rw [pow_add,Matrix.mul_apply]
  refine lt_of_lt_of_le (mul_pos h1 h2) ?_
  exact Finset.single_le_sum (f := fun x => (M ^ k1) i x * (M ^ k2) x j)
    (fun x _ => mul_nonneg (mat_pow_nonneg hM k1 i x) (mat_pow_nonneg hM k2 x j))
    (Finset.mem_univ l)
lemma mat_reach_step {m :ℕ} {M :Matrix (Fin m) (Fin m) ℝ} (hM : ∀ i j,0 ≤ M i j)
    {i l j :Fin m} (h1 : ∃ k,0 < (M ^ k) i l) (h2 :0 < M l j) : ∃ k,0 < (M ^ k) i j := by
  obtain ⟨k,hk⟩ := h1
  exact ⟨k + 1,mat_pow_trans hM hk (by rwa [pow_one])⟩
lemma PM_irred (hd :1 ≤ d) (ha :0 < a) (he :0 < e) (hh :0 < h) (hh1 :h ≤ 1)
    (hae :a + e ≤ 1) (i j :Fin (d + 1)) : ∃ k,0 < (PM d a e h ^ k) i j := by
  have hM := PM_nonneg (d := d) ha.le he.le hh.le hh1 hae
  have down : ∀ t :ℕ,∀ ht :t < d + 1,∃ k,0 < (PM d a e h ^ k) ⟨t,ht⟩ 0 := by
    intro t
    induction t with
    | zero => intro ht; exact ⟨0,by simp⟩
    | succ t ih =>
      intro ht
      obtain ⟨k,hk⟩ := ih (by omega)
      refine ⟨1 + k,mat_pow_trans hM (l := ⟨t,by omega⟩) ?_ hk⟩
      rw [pow_one]; show 0 < Pn d a e h (t + 1) t; rw [Pn_down]; exact ha
  have up : ∀ t :ℕ,∀ ht :t < d + 1,∃ k,0 < (PM d a e h ^ k) 0 ⟨t,ht⟩ := by
    intro t
    induction t with
    | zero => intro ht; exact ⟨0,by simp⟩
    | succ t ih =>
      intro ht
      refine mat_reach_step hM (ih (by omega)) ?_
      show 0 < Pn d a e h t (t + 1)
      rcases Nat.eq_zero_or_pos t with rfl | ht0
      · rw [qZ231]; exact hh
      · rw [Pn_up ht0 (by omega)]; exact he
  obtain ⟨k1,h1⟩ := down i.val i.isLt
  obtain ⟨k2,h2⟩ := up j.val j.isLt
  exact ⟨k1 + k2,mat_pow_trans hM h1 h2⟩
theorem reversible (hd :1 ≤ d) (ha :0 < a) (he :0 < e) (hh :0 < h) (hh1 :h ≤ 1)
    (hae :a + e ≤ 1) :ReversibleKernel (PM d a e h) (piv d a e h) :=
  ⟨piv_pos ha he hh,piv_sum ha he hh,PM_nonneg ha.le he.le hh.le hh1 hae,
    PM_row_sum hd,piv_balance ha,PM_irred hd ha he hh hh1 hae⟩
end params
end OM32
open scoped BigOperators
namespace OM32
open OMA.S_arxiv_2609_27836
lemma variance_le_moment {α :Type*} [Fintype α] (p f :α → ℝ) (hp1 : ∑ i,p i = 1) (c :ℝ) :
    variance p f ≤ ∑ i,p i * (f i - c) ^ 2 := by
  unfold variance
  set μ := ∑ i,p i * f i with hμ
  have hexp : ∀ i,p i * (f i - c) ^ 2 =
      p i * (f i - μ) ^ 2 + 2 * (μ - c) * (p i * f i) - 2 * (μ - c) * μ * p i + (μ - c) ^ 2 * p i := by
    intro i; ring
  have : ∑ i,p i * (f i - c) ^ 2 = ∑ i,p i * (f i - μ) ^ 2 + (μ - c) ^ 2 := by
    rw [Finset.sum_congr rfl (fun i _ => hexp i)]
    simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,hp1,← hμ]
    ring
  rw [this]; nlinarith [sq_nonneg (μ - c)]
section params
variable {d :ℕ} {a e h :ℝ}
lemma piv_succ (ha :0 < a) (i j :Fin (d + 1)) (hi :1 ≤ i.val) (hj :j.val = i.val + 1) :
    piv d a e h j = piv d a e h i * e / a := by
  unfold piv
  obtain ⟨k,hk⟩ : ∃ k,i.val = k + 1 := ⟨i.val - 1,by omega⟩
  have hj' :j.val = k + 2 := by omega
  rw [hj',hk,nu_succ_succ ha]; ring
lemma amgm_w {w p q δ x y :ℝ} (hp :0 < p) (hδ :0 < δ) (hw :w ^ 2 ≤ δ ^ 2 * (p * q)) :
    w * (x * y) ≤ δ / 2 * (p * x ^ 2 + q * y ^ 2) := by
  have h1 :0 ≤ δ * p * (δ * (p * x ^ 2 + q * y ^ 2) - 2 * (w * (x * y))) := by
    nlinarith [sq_nonneg (δ * p * x - w * y),mul_nonneg (sub_nonneg.mpr hw) (sq_nonneg y)]
  have h2 :0 ≤ δ * (p * x ^ 2 + q * y ^ 2) - 2 * (w * (x * y)) := by
    by_contra hc; push_neg at hc
    have := mul_neg_of_pos_of_neg (mul_pos hδ hp) hc; linarith
  linarith
lemma pair_bound (hd :1 ≤ d) (ha :0 < a) (ha1 :a ≤ 1) (he :0 < e) (hh :0 < h)
    (hh1 :h ≤ 1) (hae :a + e ≤ 1)
    (δ :ℝ) (hδ :0 < δ) (heδ :e = δ ^ 2) (g :Fin (d + 1) → ℝ) (hg0 :g 0 = 0)
    (i j :Fin (d + 1)) :
    piv d a e h i * PM d a e h i j * (g i * g j) ≤
      (if i = j then (1 - a) * (piv d a e h i * g i ^ 2) else 0) +
        δ / 2 * (piv d a e h i * g i ^ 2 + piv d a e h j * g j ^ 2) := by
  have hpi : ∀ k,0 < piv d a e h k := piv_pos ha he hh
  have hnn :0 ≤ δ / 2 * (piv d a e h i * g i ^ 2 + piv d a e h j * g j ^ 2) := by
    have := hpi i; have := hpi j; positivity
  by_cases hij :i = j
  · subst hij
    rw [if_pos rfl]
    by_cases hi0 :i = 0
    · subst hi0; rw [hg0] at hnn ⊢; nlinarith [hnn]
    · have hiv :1 ≤ i.val := Nat.pos_of_ne_zero (fun h0 => hi0 (Fin.ext h0))
      have hP :PM d a e h i i ≤ 1 - a := by
        show Pn d a e h i i ≤ 1 - a
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp i.isLt) with hlt | heq
        · rw [Pn_diag_lt hiv hlt]; linarith
        · rw [heq,Pn_diag_d hd]
      have :piv d a e h i * PM d a e h i i * (g i * g i) ≤ (1 - a) * (piv d a e h i * g i ^ 2) := by
        have := hpi i
        have hsq :0 ≤ g i * g i := mul_self_nonneg _
        calc piv d a e h i * PM d a e h i i * (g i * g i)
            ≤ piv d a e h i * (1 - a) * (g i * g i) := by gcongr
          _ = (1 - a) * (piv d a e h i * g i ^ 2) := by ring
      linarith
  · rw [if_neg hij,zero_add]
    by_cases hz :i = 0 ∨ j = 0
    · rcases hz with hz | hz <;> (subst hz; rw [hg0] at hnn ⊢; nlinarith [hnn])
    push_neg at hz
    have hiv :1 ≤ i.val := Nat.pos_of_ne_zero (fun h0 => hz.1 (Fin.ext h0))
    have hjv :1 ≤ j.val := Nat.pos_of_ne_zero (fun h0 => hz.2 (Fin.ext h0))
    have hpii := hpi i
    have hpij := hpi j
    have key :(piv d a e h i * PM d a e h i j) ^ 2 ≤ δ ^ 2 * (piv d a e h i * piv d a e h j) := by
      by_cases hup :j.val = i.val + 1
      · have hid :i.val < d := by omega
        have hP :PM d a e h i j = e := by
          show Pn d a e h i j = e; rw [hup,Pn_up hiv hid]
        rw [hP,piv_succ ha i j hiv hup,← heδ]
        have hrw :e * (piv d a e h i * (piv d a e h i * e / a)) = (piv d a e h i * e) ^ 2 / a := by
          field_simp
        rw [hrw,le_div_iff₀ ha]
        nlinarith [sq_nonneg (piv d a e h i * e)]
      · by_cases hdn :i.val = j.val + 1
        · have hP :PM d a e h i j = a := by
            show Pn d a e h i j = a; rw [hdn,Pn_down]
          rw [hP,piv_succ ha j i hjv hdn,← heδ]
          have hrw1 :piv d a e h j * e / a * a = piv d a e h j * e := by field_simp
          have hrw2 :e * (piv d a e h j * e / a * piv d a e h j) = (piv d a e h j * e) ^ 2 / a := by
            field_simp
          rw [hrw1,hrw2,le_div_iff₀ ha]
          nlinarith [sq_nonneg (piv d a e h j * e)]
        · have hP :PM d a e h i j = 0 := by
            show Pn d a e h i j = 0
            exact Pn_far hiv (by omega) (by intro h'; exact hij (Fin.ext h'.symm)) hup
          rw [hP,mul_zero,zero_pow two_ne_zero]; have := mul_pos hpii hpij; positivity
    exact amgm_w hpii hδ key
lemma pair_sum (hd :1 ≤ d) (ha :0 < a) (ha1 :a ≤ 1) (he :0 < e) (hh :0 < h)
    (hh1 :h ≤ 1) (hae :a + e ≤ 1)
    (δ :ℝ) (hδ :0 < δ) (heδ :e = δ ^ 2) (g :Fin (d + 1) → ℝ) (hg0 :g 0 = 0) :
    ∑ i,∑ j,piv d a e h i * PM d a e h i j * (g i * g j) ≤
      (1 - a + (d + 1) * δ) * ∑ i,piv d a e h i * g i ^ 2 := by
  set A :Fin (d + 1) → ℝ := fun i => piv d a e h i * g i ^ 2 with hA
  have h2 : ∑ i :Fin (d + 1),∑ j :Fin (d + 1),δ / 2 * (A i + A j) = (d + 1) * δ * ∑ i,A i := by
    simp only [mul_add,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,← Finset.mul_sum]
    push_cast; ring
  calc ∑ i,∑ j,piv d a e h i * PM d a e h i j * (g i * g j)
      ≤ ∑ i,∑ j,((if i = j then (1 - a) * A i else 0) + δ / 2 * (A i + A j)) :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ =>
          pair_bound hd ha ha1 he hh hh1 hae δ hδ heδ g hg0 i j))
    _ = (1 - a + (d + 1) * δ) * ∑ i,A i := by
        rw [Finset.sum_congr rfl (fun i _ => Finset.sum_add_distrib),Finset.sum_add_distrib,h2]
        simp only [Finset.sum_ite_eq,Finset.mem_univ,if_true,← Finset.mul_sum]
        ring
lemma dirichlet_eq (hd :1 ≤ d) (ha :0 < a) (he :0 < e) (hh :0 < h) (hh1 :h ≤ 1)
    (hae :a + e ≤ 1) (g :Fin (d + 1) → ℝ) :
    ∑ i,∑ j,piv d a e h i * PM d a e h i j * (g i - g j) ^ 2 =
      2 * ∑ i,piv d a e h i * g i ^ 2 -
        2 * ∑ i,∑ j,piv d a e h i * PM d a e h i j * (g i * g j) := by
  have hrow := PM_row_sum (a := a) (e := e) (h := h) hd
  have hbal := piv_balance (d := d) (e := e) (h := h) ha
  have e1 : ∑ i,∑ j,piv d a e h i * PM d a e h i j * g i ^ 2 = ∑ i,piv d a e h i * g i ^ 2 := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.sum_mul,← Finset.mul_sum,hrow i,mul_one]
  have e2 : ∑ i,∑ j,piv d a e h i * PM d a e h i j * g j ^ 2 = ∑ i,piv d a e h i * g i ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.sum_congr rfl (fun i _ => by rw [hbal i j])]
    rw [← Finset.sum_mul,← Finset.mul_sum,hrow j,mul_one]
  have hexp : ∀ i j,piv d a e h i * PM d a e h i j * (g i - g j) ^ 2 =
      piv d a e h i * PM d a e h i j * g i ^ 2 + piv d a e h i * PM d a e h i j * g j ^ 2 -
        2 * (piv d a e h i * PM d a e h i j * (g i * g j)) := by intro i j; ring
  simp only [hexp,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,e1,e2]
  ring
theorem baseGap_ge (hd :1 ≤ d) (ha :0 < a) (ha1 :a ≤ 1) (he :0 < e) (hh :0 < h)
    (hh1 :h ≤ 1) (hae :a + e ≤ 1)
    (δ :ℝ) (hδ :0 < δ) (heδ :e = δ ^ 2) (hγ :0 ≤ a - (d + 1) * δ) :
    a - (d + 1) * δ ≤ baseGap (PM d a e h) (piv d a e h) := by
  unfold baseGap
  have hpi : ∀ k,0 < piv d a e h k := piv_pos ha he hh
  have hsum : ∑ i,piv d a e h i = 1 := piv_sum ha he hh
  apply le_csInf
  ·
    set f :Fin (d + 1) → ℝ := fun i => if i = 0 then 1 else 0 with hf
    have hV :0 < variance (piv d a e h) f := by
      unfold variance
      have hmean : ∑ i,piv d a e h i * f i = piv d a e h 0 := by
        simp [hf]
      simp only [hmean]
      have h1 :(1 :Fin (d + 1)) ≠ 0 := by
        intro h'; have := congrArg Fin.val h'; simp at this; omega
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun i =>
        piv d a e h i * (f i - piv d a e h 0) ^ 2) (fun i _ => by
          have := hpi i; positivity) (Finset.mem_univ (1 :Fin (d + 1))))
      simp only [hf,if_neg h1,zero_sub,neg_sq]
      exact mul_pos (hpi 1) (pow_pos (hpi 0) 2)
    exact ⟨_,f,hV,rfl⟩
  · rintro b ⟨f,hV,rfl⟩
    rw [le_div_iff₀ (by linarith)]
    set g :Fin (d + 1) → ℝ := fun i => f i - f 0 with hg
    have hg0 :g 0 = 0 := by simp [hg]
    have hfg : ∀ i j,f i - f j = g i - g j := by intro i j; simp [hg]
    have hVle :variance (piv d a e h) f ≤ ∑ i,piv d a e h i * g i ^ 2 :=
      variance_le_moment _ _ hsum (f 0)
    simp only [hfg]
    rw [dirichlet_eq hd ha he hh hh1 hae g]
    have hps := pair_sum hd ha ha1 he hh hh1 hae δ hδ heδ g hg0
    have hS :0 ≤ ∑ i,piv d a e h i * g i ^ 2 :=
      Finset.sum_nonneg (fun i _ => by have := hpi i; positivity)
    nlinarith
end params
end OM32
open scoped BigOperators
namespace OM32
open OMA.S_arxiv_2609_27836
def cw (P :ℕ → ℕ → ℝ) :ℕ → List ℕ → ℝ
  | _,[] => 1
  | p,x :: l => P p x * cw P x l
@[simp] lemma cw_nil (P :ℕ → ℕ → ℝ) (p :ℕ) :cw P p [] = 1 := rfl
@[simp] lemma cw_cons (P :ℕ → ℕ → ℝ) (p x :ℕ) (l :List ℕ) :
    cw P p (x :: l) = P p x * cw P x l := rfl
lemma cw_append (P :ℕ → ℕ → ℝ) : ∀ (p :ℕ) (l₁ l₂ :List ℕ),
    cw P p (l₁ ++ l₂) = cw P p l₁ * cw P (l₁.getLastD p) l₂
  | p,[],l₂ => by simp
  | p,x :: l,l₂ => by
    rw [List.cons_append,cw_cons,cw_cons,cw_append P x l l₂,List.getLastD_cons]; ring
lemma cw_replicate (P :ℕ → ℕ → ℝ) (p x :ℕ) : ∀ k :ℕ,
    cw P p (List.replicate (k + 1) x) = P p x * P x x ^ k
  | 0 => by simp
  | k + 1 => by
    rw [List.replicate_succ,cw_cons,cw_replicate P x x k]; ring
lemma qZ137 {P :ℕ → ℕ → ℝ} (hP : ∀ i j,0 ≤ P i j) : ∀ (p :ℕ) (l :List ℕ),0 ≤ cw P p l
  | p,[] => by simp
  | p,x :: l => by rw [cw_cons]; exact mul_nonneg (hP p x) (qZ137 hP x l)
lemma cw_le_one {P :ℕ → ℕ → ℝ} (hP : ∀ i j,0 ≤ P i j) (hP1 : ∀ i j,P i j ≤ 1) :
    ∀ (p :ℕ) (l :List ℕ),cw P p l ≤ 1
  | p,[] => by simp
  | p,x :: l => by
    rw [cw_cons]
    exact mul_le_one₀ (hP1 p x) (qZ137 hP x l) (cw_le_one hP hP1 x l)
lemma prod_path_eq_cw (P :ℕ → ℕ → ℝ) : ∀ (n :ℕ) (v :Fin (n + 1) → ℕ),
    ∏ i :Fin n,P (v i.castSucc) (v i.succ) = cw P (v 0) (List.ofFn fun i :Fin n => v i.succ)
  | 0,v => by simp
  | n + 1,v => by
    rw [Fin.prod_univ_succ,List.ofFn_succ,cw_cons]
    have := prod_path_eq_cw P n (fun i => v i.succ)
    simp only [Fin.succ_castSucc,Fin.succ_zero_eq_one] at this
    simp only [Fin.castSucc_zero,Fin.succ_zero_eq_one]
    rw [this]
def Lst (m :ℕ) :ℕ → Finset (List ℕ)
  | 0 => {[]}
  | ℓ + 1 => (Finset.range m ×ˢ Lst m ℓ).image (fun p => p.1 :: p.2)
lemma mem_Lst (m :ℕ) : ∀ (ℓ :ℕ) (l :List ℕ),l ∈ Lst m ℓ ↔ l.length = ℓ ∧ ∀ x ∈ l,x < m
  | 0,l => by
    simp only [Lst,Finset.mem_singleton,List.length_eq_zero_iff]
    constructor
    · rintro rfl; simp
    · exact fun h => h.1
  | ℓ + 1,l => by
    simp only [Lst,Finset.mem_image,Finset.mem_product,Finset.mem_range]
    constructor
    · rintro ⟨⟨x,r⟩,⟨hx,hr⟩,rfl⟩
      rw [mem_Lst m ℓ r] at hr
      refine ⟨by simp [hr.1],?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hx
      · exact hr.2 y hy
    · intro ⟨hl,hm⟩
      cases l with
      | nil => simp at hl
      | cons x r =>
        refine ⟨⟨x,r⟩,⟨hm x (by simp),?_⟩,rfl⟩
        rw [mem_Lst m ℓ r]
        exact ⟨by simpa using hl,fun y hy => hm y (by simp [hy])⟩
lemma sum_Lst_succ {β :Type*} [AddCommMonoid β] (m ℓ :ℕ) (G :List ℕ → β) :
    ∑ l ∈ Lst m (ℓ + 1),G l = ∑ x ∈ Finset.range m,∑ r ∈ Lst m ℓ,G (x :: r) := by
  rw [Lst,Finset.sum_image,Finset.sum_product]
  rintro ⟨x,r⟩ _ ⟨y,t⟩ _ h
  simp only [List.cons.injEq] at h
  rw [h.1,h.2]
lemma qZ164 {β :Type*} [AddCommMonoid β] (m :ℕ) : ∀ (ℓ :ℕ) (G :List ℕ → β),
    ∑ w :Fin ℓ → Fin m,G (List.ofFn fun i => (w i :ℕ)) = ∑ l ∈ Lst m ℓ,G l
  | 0,G => by simp [Lst]
  | ℓ + 1,G => by
    rw [sum_Lst_succ,← (Fin.consEquiv (fun _ :Fin (ℓ + 1) => Fin m)).sum_comp]
    simp only [Fin.consEquiv_apply,Fintype.sum_prod_type]
    rw [← Fin.sum_univ_eq_sum_range (fun x => ∑ r ∈ Lst m ℓ,G (x :: r))]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [← qZ164 m ℓ (fun r => G ((x :ℕ) :: r))]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [List.ofFn_succ]
    simp [Fin.cons_zero,Fin.cons_succ]
lemma sum_cw_Lst {m :ℕ} {P :ℕ → ℕ → ℝ} (hrow : ∀ p < m,∑ x ∈ Finset.range m,P p x = 1) :
    ∀ (ℓ :ℕ) (p :ℕ),p < m → ∑ l ∈ Lst m ℓ,cw P p l = 1
  | 0,p,_ => by simp [Lst]
  | ℓ + 1,p,hp => by
    rw [sum_Lst_succ]
    simp only [cw_cons,← Finset.mul_sum]
    rw [Finset.sum_congr rfl (fun x hx => by
      rw [sum_cw_Lst hrow ℓ x (Finset.mem_range.mp hx),mul_one])]
    exact hrow p hp
noncomputable def Wt (ν :ℕ → ℝ) (P :ℕ → ℕ → ℝ) :List ℕ → ℝ
  | [] => 0
  | x :: r => ν x * cw P x r
lemma Wt_append_single (ν :ℕ → ℝ) (P :ℕ → ℕ → ℝ) (x :ℕ) (r :List ℕ) (y :ℕ) :
    Wt ν P ((x :: r) ++ [y]) = Wt ν P (x :: r) * P ((x :: r).getLastD x) y := by
  simp only [List.cons_append,Wt,cw_append,cw_cons,cw_nil,mul_one]
  rw [List.getLastD_cons]
  ring
lemma Wt_reverse {ν :ℕ → ℝ} {P :ℕ → ℕ → ℝ} {d :ℕ}
    (hbal : ∀ i j,i ≤ d → j ≤ d → ν i * P i j = ν j * P j i) :
    ∀ (l :List ℕ),(∀ x ∈ l,x ≤ d) → Wt ν P l.reverse = Wt ν P l
  | [],_ => rfl
  | [x],_ => rfl
  | x :: y :: r,hl => by
    have ih := Wt_reverse hbal (y :: r) (fun z hz => hl z (List.mem_cons_of_mem _ hz))
    rw [List.reverse_cons]
    obtain ⟨z,t,hzt⟩ : ∃ z t,(y :: r).reverse = z :: t := by
      cases h :(y :: r).reverse with
      | nil => simp at h
      | cons z t => exact ⟨z,t,rfl⟩
    rw [hzt,Wt_append_single,← hzt,ih]
    have hlast :((y :: r).reverse).getLastD z = y := by
      rw [List.getLastD_eq_getLast?,List.getLast?_reverse]; simp
    rw [hlast]
    simp only [Wt,cw_cons]
    rw [show ν y * cw P y r * P y x = (ν y * P y x) * cw P y r by ring,
      ← hbal x y (hl x (by simp)) (hl y (by simp))]
    ring
lemma sum_Lst_reverse {β :Type*} [AddCommMonoid β] (m ℓ :ℕ) (G :List ℕ → β) :
    ∑ l ∈ Lst m ℓ,G l.reverse = ∑ l ∈ Lst m ℓ,G l := by
  refine Finset.sum_nbij' List.reverse List.reverse ?_ ?_ ?_ ?_ ?_
  · intro l hl
    rw [mem_Lst] at hl ⊢
    exact ⟨by simp [hl.1],fun x hx => hl.2 x (List.mem_reverse.mp hx)⟩
  · intro l hl
    rw [mem_Lst] at hl ⊢
    exact ⟨by simp [hl.1],fun x hx => hl.2 x (List.mem_reverse.mp hx)⟩
  · intro l _; simp
  · intro l _; simp
  · intro l _; rfl
lemma occupation_eq_count {m :ℕ} : ∀ {n :ℕ} (v :Fin n → Fin m) (j :Fin m),
    occupation v j = (List.ofFn fun i => (v i :ℕ)).count (j :ℕ)
  | 0,v,j => by simp [occupation]
  | n + 1,v,j => by
    have ih := occupation_eq_count (fun i :Fin n => v i.succ) j
    unfold occupation at ih ⊢
    rw [List.ofFn_succ,List.count_cons,← ih]
    rw [Finset.card_filter,Finset.card_filter,Fin.sum_univ_succ]
    by_cases h0 :v 0 = j
    · have h0' :(v 0 :ℕ) = (j :ℕ) := by rw [h0]
      simp [h0,h0',add_comm]
    · have h0' : ¬ ((v 0 :ℕ) = (j :ℕ)) := fun h => h0 (Fin.ext h)
      simp [h0,h0']
lemma toL_dropLast {m n :ℕ} (w :Fin (n + 1) → Fin m) :
    (List.ofFn fun i => (w i :ℕ)).dropLast = List.ofFn fun i :Fin n => (w i.castSucc :ℕ) := by
  rw [List.ofFn_succ',List.concat_eq_append,List.dropLast_concat]
lemma toL_tail {m n :ℕ} (w :Fin (n + 1) → Fin m) :
    (List.ofFn fun i => (w i :ℕ)).tail = List.ofFn fun i :Fin n => (w i.succ :ℕ) := by
  rw [List.ofFn_succ,List.tail_cons]
end OM32
open scoped BigOperators
namespace OM32
def ent :List ℕ → ℕ
  | x :: y :: r => (if x = 0 ∧ y ≠ 0 then 1 else 0) + ent (y :: r)
  | _ => 0
def ups :List ℕ → ℕ
  | x :: y :: r => (if y = x + 1 then 1 else 0) + ups (y :: r)
  | _ => 0
@[simp] lemma ent_nil :ent [] = 0 := rfl
@[simp] lemma ent_single (x :ℕ) :ent [x] = 0 := rfl
lemma ent_cons_cons (x y :ℕ) (r :List ℕ) :
    ent (x :: y :: r) = (if x = 0 ∧ y ≠ 0 then 1 else 0) + ent (y :: r) := rfl
@[simp] lemma ups_nil :ups [] = 0 := rfl
@[simp] lemma ups_single (x :ℕ) :ups [x] = 0 := rfl
lemma qZ109 (x y :ℕ) (r :List ℕ) :
    ups (x :: y :: r) = (if y = x + 1 then 1 else 0) + ups (y :: r) := rfl
lemma qZ220 : ∀ (l :List ℕ),ent l = 0 → l.getLastD 0 ≠ 0 → ∀ x ∈ l,x ≠ 0
  | [],_,h,_,hx => by simp at hx
  | [x],_,h,y,hy => by simp at hy h; rw [hy]; exact h
  | x :: y :: r,he,hl,z,hz => by
    rw [ent_cons_cons] at he
    have he2 :ent (y :: r) = 0 := by omega
    have hl2 :(y :: r).getLastD 0 ≠ 0 := by
      rwa [List.getLastD_cons] at hl
    have ih := qZ220 (y :: r) he2 hl2
    rcases List.mem_cons.mp hz with rfl | hz
    · have hy :y ≠ 0 := ih y (by simp)
      by_contra hz0
      have :(if z = 0 ∧ y ≠ 0 then 1 else 0) = 1 := if_pos ⟨hz0,hy⟩
      omega
    · exact ih z hz
lemma single_run : ∀ (r :List ℕ),ent (0 :: r) = 1 → (0 :: r).getLastD 0 ≠ 0 →
    ∃ k u,0 :: r = List.replicate (k + 1) 0 ++ u ∧ u ≠ [] ∧ ∀ y ∈ u,y ≠ 0
  | [],_,h => by simp at h
  | y :: r,he,hl => by
    rw [ent_cons_cons] at he
    by_cases hy :y = 0
    · subst hy
      rw [if_neg (by simp)] at he
      have hl2 :(0 :: r).getLastD 0 ≠ 0 := by rwa [List.getLastD_cons] at hl
      obtain ⟨k,u,hku,hu,hu0⟩ := single_run r (by omega) hl2
      refine ⟨k + 1,u,?_,hu,hu0⟩
      rw [hku]; simp [List.replicate_succ]
    · rw [if_pos ⟨rfl,hy⟩] at he
      have hl2 :(y :: r).getLastD 0 ≠ 0 := by rwa [List.getLastD_cons] at hl
      exact ⟨0,y :: r,by simp,by simp,qZ220 (y :: r) (by omega) hl2⟩
lemma qZ105 {x :ℕ} : ∀ {k k' :ℕ} {s s' :List ℕ},s.head? ≠ some x →
    s'.head? ≠ some x → List.replicate k x ++ s = List.replicate k' x ++ s' → k = k' ∧ s = s'
  | 0,0,s,s',_,_,h => ⟨rfl,by simpa using h⟩
  | 0,k' + 1,s,s',hs,_,h => by
    exfalso; apply hs; rw [List.replicate_succ] at h; simp at h; rw [h]; simp
  | k + 1,0,s,s',_,hs',h => by
    exfalso; apply hs'; rw [List.replicate_succ] at h; simp at h; rw [← h]; simp
  | k + 1,k' + 1,s,s',hs,hs',h => by
    simp only [List.replicate_succ,List.cons_append,List.cons.injEq,true_and] at h
    obtain ⟨h1,h2⟩ := qZ105 hs hs' h
    exact ⟨by rw [h1],h2⟩
lemma count_replicate_append_of_ne {x i :ℕ} (hi :i ≠ x) (k :ℕ) (s :List ℕ) :
    (List.replicate k x ++ s).count i = s.count i := by
  rw [List.count_append,List.count_replicate]; simp [Ne.symm hi]
def stepOK :List ℕ → Prop
  | x :: y :: r => y ≤ x + 1 ∧ stepOK (y :: r)
  | _ => True
lemma ups_ge_of_mem : ∀ (x :ℕ) (r :List ℕ),stepOK (x :: r) → ∀ t ∈ x :: r,t - x ≤ ups (x :: r)
  | x,[],_,t,ht => by simp at ht; subst ht; simp
  | x,y :: r,hs,t,ht => by
    rw [qZ109]
    have hs2 :stepOK (y :: r) := hs.2
    have hxy :y ≤ x + 1 := hs.1
    rcases List.mem_cons.mp ht with rfl | ht
    · omega
    · have := ups_ge_of_mem y r hs2 t ht
      split_ifs <;> omega
end OM32
open scoped BigOperators
namespace OM32
open OMA.S_arxiv_2609_27836
structure Prm (a e h :ℝ) :Prop where
  ha :0 < a
  he :0 < e
  hh :0 < h
  hh1 :h ≤ 1
  hae :a + e ≤ 1
section window
variable {d :ℕ} {a e h :ℝ}
lemma Prm.ha1 (hp :Prm a e h) :a ≤ 1 := by linarith [hp.he,hp.hae]
lemma Prm.he1 (hp :Prm a e h) :e ≤ 1 := by linarith [hp.ha,hp.hae]
lemma Prm.P0 (hp :Prm a e h) (i j :ℕ) :0 ≤ Pn d a e h i j :=
  Pn_nonneg hp.ha.le hp.he.le hp.hh.le hp.hh1 hp.hae i j
lemma Prm.P1 (hp :Prm a e h) (i j :ℕ) :Pn d a e h i j ≤ 1 :=
  Pn_le_one hp.ha.le hp.he.le hp.hh.le hp.hh1 hp.hae i j
noncomputable def pw (d :ℕ) (a e h :ℝ) (l :List ℕ) :ℝ :=
  Wt (nu a e h) (Pn d a e h) l / Zs d a e h
lemma pathWeight_eq {n :ℕ} (w :Fin (n + 1) → Fin (d + 1)) :
    pathWeight (PM d a e h) (piv d a e h) w = pw d a e h (List.ofFn fun i => (w i :ℕ)) := by
  unfold pathWeight pw piv
  have := prod_path_eq_cw (Pn d a e h) n (fun i => (w i :ℕ))
  have h2 : ∏ i :Fin n,PM d a e h (w i.castSucc) (w i.succ) =
      ∏ i :Fin n,Pn d a e h (w i.castSucc) (w i.succ) := rfl
  rw [h2,this,List.ofFn_succ]
  simp only [Wt]
  ring
lemma Zs_ge_one (hp :Prm a e h) :1 ≤ Zs d a e h := by
  unfold Zs
  have h0 :nu a e h ((0 :Fin (d + 1)) :ℕ) = 1 := by simp [nu]
  calc (1 :ℝ) = nu a e h ((0 :Fin (d + 1)) :ℕ) := h0.symm
    _ ≤ ∑ i :Fin (d + 1),nu a e h i :=
      Finset.single_le_sum (f := fun i :Fin (d + 1) => nu a e h i)
        (fun i _ => (nu_pos hp.ha hp.he hp.hh i).le) (Finset.mem_univ _)
lemma sum_Wt_Lst (hd :1 ≤ d) (n :ℕ) :
    ∑ l ∈ Lst (d + 1) (n + 1),Wt (nu a e h) (Pn d a e h) l = Zs d a e h := by
  rw [sum_Lst_succ]
  simp only [Wt]
  rw [Finset.sum_congr rfl (fun x hx => by
    rw [← Finset.mul_sum,sum_cw_Lst (fun p hp => Pn_row_sum hd p (by omega)) n x
      (Finset.mem_range.mp hx),mul_one])]
  unfold Zs
  rw [Fin.sum_univ_eq_sum_range (fun i => nu a e h i)]
lemma sum_pw (hp :Prm a e h) (hd :1 ≤ d) (n :ℕ) :
    ∑ l ∈ Lst (d + 1) (n + 1),pw d a e h l = 1 := by
  unfold pw
  rw [← Finset.sum_div,sum_Wt_Lst hd n]
  exact div_self (Zs_pos hp.ha hp.he hp.hh).ne'
lemma Wt_nonneg (hp :Prm a e h) (l :List ℕ) :0 ≤ Wt (nu a e h) (Pn d a e h) l := by
  cases l with
  | nil => simp [Wt]
  | cons x r => exact mul_nonneg (nu_pos hp.ha hp.he hp.hh x).le (qZ137 hp.P0 x r)
lemma pw_nonneg (hp :Prm a e h) (l :List ℕ) :0 ≤ pw d a e h l :=
  div_nonneg (Wt_nonneg hp l) (Zs_pos hp.ha hp.he hp.hh).le
lemma pw_le_Wt (hp :Prm a e h) (l :List ℕ) :pw d a e h l ≤ Wt (nu a e h) (Pn d a e h) l :=
  div_le_self (Wt_nonneg hp l) (Zs_ge_one hp)
lemma card_Lst (m :ℕ) : ∀ ℓ,(Lst m ℓ).card ≤ m ^ ℓ
  | 0 => by simp [Lst]
  | ℓ + 1 => by
    rw [Lst]
    calc ((Finset.range m ×ˢ Lst m ℓ).image (fun p => p.1 :: p.2)).card
        ≤ (Finset.range m ×ˢ Lst m ℓ).card := Finset.card_image_le
      _ = m * (Lst m ℓ).card := by rw [Finset.card_product,Finset.card_range]
      _ ≤ m * m ^ ℓ := Nat.mul_le_mul_left _ (card_Lst m ℓ)
      _ = m ^ (ℓ + 1) := by ring
open Classical in
noncomputable def fL (d N :ℕ) (xs :ℕ → ℝ) (l :List ℕ) :ℝ :=
  if (∀ i ∈ Finset.Icc 1 d,l.count i ≤ N) ∧ d ∈ l then (l.map xs).prod else 0
noncomputable def fC (d N :ℕ) (xs :ℕ → ℝ) (k :Counts (d + 1)) :ℝ :=
  if (∀ i :Fin (d + 1),1 ≤ (i :ℕ) → k i ≤ N) ∧ 1 ≤ k (Fin.last d) then
    ∏ i :Fin (d + 1),xs i ^ k i else 0
noncomputable def Xb (d N :ℕ) (xs :ℕ → ℝ) :ℝ := ∏ i ∈ Finset.range (d + 1),xs i ^ N
lemma qZ241 (xs :ℕ → ℝ) (l :List ℕ) (hl : ∀ x ∈ l,x ≤ d) :
    (l.map xs).prod = ∏ i ∈ Finset.range (d + 1),xs i ^ l.count i := by
  rw [Finset.prod_list_map_count]
  apply Finset.prod_subset
  · intro x hx
    rw [List.mem_toFinset] at hx
    rw [Finset.mem_range]
    have := hl x hx
    omega
  · intro x _ hx
    rw [List.mem_toFinset] at hx
    rw [List.count_eq_zero.mpr hx,pow_zero]
lemma fC_count (N :ℕ) (xs :ℕ → ℝ) (l :List ℕ) (hl : ∀ x ∈ l,x ≤ d) :
    fC d N xs (fun j => l.count (j :ℕ)) = fL d N xs l := by
  have hc :((∀ i :Fin (d + 1),1 ≤ (i :ℕ) → l.count (i :ℕ) ≤ N) ∧
      1 ≤ l.count ((Fin.last d :Fin (d + 1)) :ℕ)) ↔
      ((∀ i ∈ Finset.Icc 1 d,l.count i ≤ N) ∧ d ∈ l) := by
    constructor
    · rintro ⟨h1,h2⟩
      refine ⟨fun i hi => ?_,?_⟩
      · rw [Finset.mem_Icc] at hi
        exact h1 ⟨i,by omega⟩ hi.1
      · rw [Fin.val_last] at h2
        exact List.count_pos_iff.mp h2
    · rintro ⟨h1,h2⟩
      refine ⟨fun i hi => h1 i (Finset.mem_Icc.mpr ⟨hi,by omega⟩),?_⟩
      rw [Fin.val_last]
      exact List.count_pos_iff.mpr h2
  unfold fC fL
  by_cases H :(∀ i ∈ Finset.Icc 1 d,l.count i ≤ N) ∧ d ∈ l
  · rw [if_pos (hc.mpr H),if_pos H,qZ241 xs l hl,
      ← Fin.prod_univ_eq_prod_range (fun i => xs i ^ l.count i)]
  · rw [if_neg (fun h' => H (hc.mp h')),if_neg H]
lemma toL_le {k :ℕ} (v :Fin k → Fin (d + 1)) : ∀ x ∈ List.ofFn (fun i => (v i :ℕ)),x ≤ d := by
  intro x hx
  rw [List.mem_ofFn] at hx
  obtain ⟨i,rfl⟩ := hx
  exact Nat.lt_succ_iff.mp (v i).isLt
lemma F_window {k :ℕ} (N :ℕ) (xs :ℕ → ℝ) (v :Fin k → Fin (d + 1)) :
    fC d N xs (occupation v) = fL d N xs (List.ofFn fun i => (v i :ℕ)) := by
  rw [← fC_count N xs _ (toL_le v)]
  congr 1
  funext j
  exact occupation_eq_count v j
lemma F0_window {n :ℕ} (N :ℕ) (xs :ℕ → ℝ) (w :Fin (n + 1) → Fin (d + 1)) :
    fC d N xs (occupation fun i :Fin n => w i.castSucc) =
      fL d N xs (List.ofFn fun i => (w i :ℕ)).dropLast := by
  rw [F_window,toL_dropLast]
lemma F1_window {n :ℕ} (N :ℕ) (xs :ℕ → ℝ) (w :Fin (n + 1) → Fin (d + 1)) :
    fC d N xs (occupation fun i :Fin n => w i.succ) =
      fL d N xs (List.ofFn fun i => (w i :ℕ)).tail := by
  rw [F_window,toL_tail]
noncomputable def lvar (S :Finset (List ℕ)) (p F :List ℕ → ℝ) :ℝ :=
  ∑ l ∈ S,p l * (F l - ∑ l' ∈ S,p l' * F l') ^ 2
lemma wvar_eq (n N :ℕ) (xs :ℕ → ℝ) :
    windowVariance n (PM d a e h) (piv d a e h) (fC d N xs) =
      lvar (Lst (d + 1) (n + 1)) (pw d a e h) (fun l => fL d N xs l.dropLast) := by
  unfold windowVariance variance lvar
  simp only [pathWeight_eq,F0_window]
  rw [qZ164 (d + 1) (n + 1) (fun l => pw d a e h l * fL d N xs l.dropLast)]
  exact qZ164 (d + 1) (n + 1) (fun l => pw d a e h l * (fL d N xs l.dropLast -
    ∑ l' ∈ Lst (d + 1) (n + 1),pw d a e h l' * fL d N xs l'.dropLast) ^ 2)
lemma wen_eq (n N :ℕ) (xs :ℕ → ℝ) :
    windowEnergy n (PM d a e h) (piv d a e h) (fC d N xs) =
      (∑ l ∈ Lst (d + 1) (n + 1),
        pw d a e h l * (fL d N xs l.dropLast - fL d N xs l.tail) ^ 2) / 2 := by
  unfold windowEnergy
  simp only [pathWeight_eq,F0_window,F1_window]
  rw [qZ164 (d + 1) (n + 1)
    (fun l => pw d a e h l * (fL d N xs l.dropLast - fL d N xs l.tail) ^ 2)]
lemma lvar_eq {S :Finset (List ℕ)} {p F :List ℕ → ℝ} (hp : ∑ l ∈ S,p l = 1) :
    lvar S p F = ∑ l ∈ S,p l * F l ^ 2 - (∑ l ∈ S,p l * F l) ^ 2 := by
  unfold lvar
  set μ := ∑ l ∈ S,p l * F l
  have : ∀ l ∈ S,p l * (F l - μ) ^ 2 = p l * F l ^ 2 - 2 * μ * (p l * F l) + μ ^ 2 * p l :=
    fun l _ => by ring
  rw [Finset.sum_congr rfl this,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum,← Finset.mul_sum,hp]
  ring
end window
end OM32
open scoped BigOperators
namespace OM32
open OMA.S_arxiv_2609_27836
section lists
lemma eq_dropLast_append {l :List ℕ} (hl :l ≠ []) :l = l.dropLast ++ [l.getLastD 0] := by
  obtain ⟨r,z,rfl⟩ : ∃ r z,l = r ++ [z] := by
    rcases List.eq_nil_or_concat l with h | ⟨r,z,h⟩
    · exact absurd h hl
    · exact ⟨r,z,by simpa using h⟩
  simp
lemma eq_cons_tail {l :List ℕ} (hl :l ≠ []) :l = l.headD 0 :: l.tail := by
  cases l with
  | nil => exact absurd rfl hl
  | cons x r => rfl
lemma count_dropLast_of_ne {l :List ℕ} (hl :l ≠ []) {i :ℕ} (hi :l.getLastD 0 ≠ i) :
    l.count i = l.dropLast.count i := by
  conv_lhs => rw [eq_dropLast_append hl]
  have hi' : ¬ (l.getLast?.getD 0 = i) := by simpa using hi
  simp [hi']
lemma count_tail_of_ne {l :List ℕ} (hl :l ≠ []) {i :ℕ} (hi :l.headD 0 ≠ i) :
    l.count i = l.tail.count i := by
  conv_lhs => rw [eq_cons_tail hl]
  have hi' : ¬ (l.head?.getD 0 = i) := by simpa using hi
  simp [hi']
lemma prod_dropLast (xs :ℕ → ℝ) {l :List ℕ} (hl :l ≠ []) :
    (l.map xs).prod = (l.dropLast.map xs).prod * xs (l.getLastD 0) := by
  conv_lhs => rw [eq_dropLast_append hl]
  rw [List.map_append,List.prod_append]
  simp
lemma prod_tail (xs :ℕ → ℝ) {l :List ℕ} (hl :l ≠ []) :
    (l.map xs).prod = xs (l.headD 0) * (l.tail.map xs).prod := by
  conv_lhs => rw [eq_cons_tail hl]
  rw [List.map_cons,List.prod_cons]
lemma headD_reverse (l :List ℕ) :l.reverse.headD 0 = l.getLastD 0 := by simp
lemma getLastD_reverse (l :List ℕ) :l.reverse.getLastD 0 = l.headD 0 := by simp
lemma getLastD_rep_zero (k :ℕ) :(List.replicate k 0).getLastD 0 = 0 := by
  cases k with
  | zero => rfl
  | succ k => simp [List.getLast?_replicate]
end lists
section fLprops
variable {d N :ℕ} {xs :ℕ → ℝ}
lemma fL_congr (hd :1 ≤ d) {l l' :List ℕ} (hc : ∀ i,1 ≤ i → l.count i = l'.count i)
    (hpr :(l.map xs).prod = (l'.map xs).prod) :fL d N xs l = fL d N xs l' := by
  have h1 :(∀ i ∈ Finset.Icc 1 d,l.count i ≤ N) ↔ (∀ i ∈ Finset.Icc 1 d,l'.count i ≤ N) := by
    refine forall₂_congr (fun i hi => ?_)
    rw [hc i (Finset.mem_Icc.mp hi).1]
  have h2 :d ∈ l ↔ d ∈ l' := by
    rw [← List.count_pos_iff,← List.count_pos_iff,hc d hd]
  unfold fL
  rw [hpr]
  by_cases H :(∀ i ∈ Finset.Icc 1 d,l.count i ≤ N) ∧ d ∈ l
  · rw [if_pos H,if_pos (by rwa [← h1,← h2])]
  · rw [if_neg H,if_neg (by rwa [← h1,← h2])]
lemma fL_dropLast_of_last_zero (hd :1 ≤ d) (hxs0 :xs 0 = 1) {l :List ℕ} (hl :l ≠ [])
    (h0 :l.getLastD 0 = 0) :fL d N xs l.dropLast = fL d N xs l := by
  apply fL_congr hd
  · intro i hi
    exact (count_dropLast_of_ne hl (by omega)).symm
  · rw [prod_dropLast xs hl,h0,hxs0,mul_one]
lemma fL_tail_of_head_zero (hd :1 ≤ d) (hxs0 :xs 0 = 1) {l :List ℕ} (hl :l ≠ [])
    (h0 :l.headD 0 = 0) :fL d N xs l.tail = fL d N xs l := by
  apply fL_congr hd
  · intro i hi
    exact (count_tail_of_ne hl (by omega)).symm
  · rw [prod_tail xs hl,h0,hxs0,one_mul]
lemma fL_reverse (hd :1 ≤ d) (l :List ℕ) :fL d N xs l.reverse = fL d N xs l := by
  apply fL_congr hd
  · intro i _; exact List.count_reverse
  · rw [List.map_reverse,List.prod_reverse]
lemma fL_rep_append (hd :1 ≤ d) (hxs0 :xs 0 = 1) (k :ℕ) (l :List ℕ) :
    fL d N xs (List.replicate k 0 ++ l) = fL d N xs l := by
  apply fL_congr hd
  · intro i hi
    exact count_replicate_append_of_ne (by omega) k l
  · rw [List.map_append,List.prod_append,List.map_replicate,List.prod_replicate,hxs0,
      one_pow,one_mul]
lemma fL_append_rep (hd :1 ≤ d) (hxs0 :xs 0 = 1) (k :ℕ) (l :List ℕ) :
    fL d N xs (l ++ List.replicate k 0) = fL d N xs l := by
  rw [← fL_reverse hd,List.reverse_append,List.reverse_replicate,fL_rep_append hd hxs0,
    fL_reverse hd]
lemma qZ166 {l :List ℕ} (hl :d ∉ l) :fL d N xs l = 0 := by
  unfold fL
  rw [if_neg (fun h => hl h.2)]
lemma fL_nonneg (hxs : ∀ i,1 ≤ xs i) (l :List ℕ) :0 ≤ fL d N xs l := by
  unfold fL
  split_ifs
  · apply List.prod_nonneg
    intro y hy
    rw [List.mem_map] at hy
    obtain ⟨x,_,rfl⟩ := hy
    linarith [hxs x]
  · exact le_refl 0
lemma Xb_nonneg (hxs : ∀ i,1 ≤ xs i) :0 ≤ Xb d N xs :=
  Finset.prod_nonneg (fun i _ => pow_nonneg (by linarith [hxs i]) N)
lemma fL_le (hxs0 :xs 0 = 1) (hxs : ∀ i,1 ≤ xs i) {l :List ℕ} (hl : ∀ x ∈ l,x ≤ d) :
    fL d N xs l ≤ Xb d N xs := by
  unfold fL
  split_ifs with H
  · rw [qZ241 xs l hl]
    unfold Xb
    apply Finset.prod_le_prod
    · intro i _; exact pow_nonneg (by linarith [hxs i]) _
    · intro i hi
      rw [Finset.mem_range] at hi
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · rw [hxs0,one_pow,one_pow]
      · exact pow_le_pow_right₀ (hxs i) (H.1 i (Finset.mem_Icc.mpr ⟨hi0,by omega⟩))
  · exact Xb_nonneg hxs
lemma sq_sub_le_Xb (hxs0 :xs 0 = 1) (hxs : ∀ i,1 ≤ xs i) {l l' :List ℕ} (hl : ∀ x ∈ l,x ≤ d)
    (hl' : ∀ x ∈ l',x ≤ d) :(fL d N xs l - fL d N xs l') ^ 2 ≤ Xb d N xs ^ 2 := by
  have h1 := fL_nonneg (d := d) (N := N) hxs l
  have h2 := fL_nonneg (d := d) (N := N) hxs l'
  have h3 := fL_le (N := N) hxs0 hxs hl
  have h4 := fL_le (N := N) hxs0 hxs hl'
  exact sq_le_sq' (by linarith) (by linarith)
lemma fL_zero_of_long {l :List ℕ} (hl : ∀ x ∈ l,1 ≤ x ∧ x ≤ d) (hlen :d * N < l.length) :
    fL d N xs l = 0 := by
  unfold fL
  rw [if_neg]
  rintro ⟨hc,_⟩
  have hsum :l.length = ∑ i ∈ Finset.Icc 1 d,l.count i := by
    rw [← List.sum_toFinset_count_eq_length]
    apply Finset.sum_subset
    · intro x hx
      rw [List.mem_toFinset] at hx
      exact Finset.mem_Icc.mpr (hl x hx)
    · intro x _ hx
      rw [List.mem_toFinset] at hx
      exact List.count_eq_zero.mpr hx
  have : ∑ i ∈ Finset.Icc 1 d,l.count i ≤ ∑ _i ∈ Finset.Icc 1 d,N := Finset.sum_le_sum hc
  rw [Finset.sum_const,Nat.card_Icc,smul_eq_mul] at this
  have :d + 1 - 1 = d := by omega
  nlinarith
end fLprops
section crude
variable {d :ℕ} {a e h :ℝ}
def vstep :List ℕ → Prop
  | x :: y :: r => (y ≤ x + 1 ∧ x ≤ y + 1) ∧ vstep (y :: r)
  | _ => True
lemma Pn_zero_le (hp :Prm a e h) {y :ℕ} (hy :y ≠ 0) :Pn d a e h 0 y ≤ h := by
  rcases Nat.lt_or_ge y 2 with h2 | h2
  · have :y = 1 := by omega
    rw [this,qZ231]
  · rw [Pn_zero_ge2 h2]; exact hp.hh.le
lemma Pn_eq_zero_of_jump {x y :ℕ} (hxy : ¬ (y ≤ x + 1 ∧ x ≤ y + 1)) :Pn d a e h x y = 0 := by
  unfold Pn
  split_ifs <;> first | rfl | (exfalso; omega)
lemma qZ219 : ∀ (p :ℕ) (u :List ℕ),¬ vstep (p :: u) →
    cw (Pn d a e h) p u = 0
  | p,[],hv => absurd trivial hv
  | p,y :: r,hv => by
    rw [cw_cons]
    by_cases h1 :y ≤ p + 1 ∧ p ≤ y + 1
    · have : ¬ vstep (y :: r) := fun h' => hv ⟨h1,h'⟩
      rw [qZ219 y r this,mul_zero]
    · rw [Pn_eq_zero_of_jump h1,zero_mul]
lemma cw_le_ent (hp :Prm a e h) : ∀ (p :ℕ) (r :List ℕ),cw (Pn d a e h) p r ≤ h ^ ent (p :: r)
  | p,[] => by simp
  | p,y :: r => by
    rw [cw_cons,ent_cons_cons]
    have ih := cw_le_ent hp y r
    have hc := qZ137 (hp.P0 (d := d)) y r
    split_ifs with hpy
    · obtain ⟨rfl,hy⟩ := hpy
      calc Pn d a e h 0 y * cw (Pn d a e h) y r ≤ h * h ^ ent (y :: r) :=
            mul_le_mul (Pn_zero_le hp hy) ih hc hp.hh.le
        _ = h ^ (1 + ent (y :: r)) := by ring
    · calc Pn d a e h p y * cw (Pn d a e h) y r ≤ 1 * h ^ ent (y :: r) :=
            mul_le_mul (hp.P1 p y) ih hc zero_le_one
        _ = h ^ (0 + ent (y :: r)) := by ring
lemma cw_le_ups (hp :Prm a e h) : ∀ (p :ℕ) (r :List ℕ),1 ≤ p → (∀ y ∈ r,1 ≤ y) →
    cw (Pn d a e h) p r ≤ e ^ ups (p :: r)
  | p,[],_,_ => by simp
  | p,y :: r,hp1,hr => by
    rw [cw_cons,qZ109]
    have hy :1 ≤ y := hr y (by simp)
    have ih := cw_le_ups hp y r hy (fun z hz => hr z (by simp [hz]))
    have hc := qZ137 (hp.P0 (d := d)) y r
    split_ifs with hpy
    · have hP :Pn d a e h p y ≤ e := by
        subst hpy
        rcases Nat.lt_or_ge p d with hpd | hpd
        · rw [Pn_up hp1 hpd]
        · rw [Pn_up_d hpd hp1]; exact hp.he.le
      calc Pn d a e h p y * cw (Pn d a e h) y r ≤ e * e ^ ups (y :: r) :=
            mul_le_mul hP ih hc hp.he.le
        _ = e ^ (1 + ups (y :: r)) := by ring
    · calc Pn d a e h p y * cw (Pn d a e h) y r ≤ 1 * e ^ ups (y :: r) :=
            mul_le_mul (hp.P1 p y) ih hc zero_le_one
        _ = e ^ (0 + ups (y :: r)) := by ring
lemma cw_zero_le_h (hp :Prm a e h) : ∀ (r :List ℕ),(∃ y ∈ r,y ≠ 0) →
    cw (Pn d a e h) 0 r ≤ h
  | [],⟨y,hy,_⟩ => by simp at hy
  | y :: r,hex => by
    rw [cw_cons]
    have hc := qZ137 (hp.P0 (d := d)) y r
    by_cases hy :y = 0
    · subst hy
      have : ∃ z ∈ r,z ≠ 0 := by
        obtain ⟨z,hz,hz0⟩ := hex
        rcases List.mem_cons.mp hz with rfl | hz
        · exact absurd rfl hz0
        · exact ⟨z,hz,hz0⟩
      calc Pn d a e h 0 0 * cw (Pn d a e h) 0 r ≤ 1 * h :=
            mul_le_mul (hp.P1 0 0) (cw_zero_le_h hp r this) hc zero_le_one
        _ = h := one_mul h
    · calc Pn d a e h 0 y * cw (Pn d a e h) y r ≤ h * 1 :=
            mul_le_mul (Pn_zero_le hp hy) (cw_le_one hp.P0 hp.P1 y r) hc hp.hh.le
        _ = h := mul_one h
lemma nu_le (hp :Prm a e h) {x :ℕ} (hx1 :1 ≤ x) (hx :x ≤ d) :nu a e h x ≤ h / a ^ d := by
  obtain ⟨k,rfl⟩ : ∃ k,x = k + 1 := ⟨x - 1,by omega⟩
  simp only [nu]
  have hak :0 < a ^ (k + 1) := pow_pos hp.ha _
  calc h * e ^ k / a ^ (k + 1) ≤ h / a ^ (k + 1) := by
        apply div_le_div_of_nonneg_right _ hak.le
        calc h * e ^ k ≤ h * 1 :=
              mul_le_mul_of_nonneg_left (pow_le_one₀ hp.he.le hp.he1) hp.hh.le
          _ = h := mul_one h
    _ ≤ h / a ^ d := by
        apply div_le_div_of_nonneg_left hp.hh.le (pow_pos hp.ha _)
        exact pow_le_pow_of_le_one hp.ha.le hp.ha1 (by omega)
lemma h_le_div (hp :Prm a e h) :h ≤ h / a ^ d :=
  le_div_self hp.hh.le (pow_pos hp.ha _) (pow_le_one₀ hp.ha.le hp.ha1)
lemma Wt_le_rare (hp :Prm a e h) {l :List ℕ} (hl : ∀ x ∈ l,x ≤ d) (hne : ∃ y ∈ l,y ≠ 0) :
    Wt (nu a e h) (Pn d a e h) l ≤ h / a ^ d := by
  cases l with
  | nil => obtain ⟨y,hy,_⟩ := hne; simp at hy
  | cons x r =>
    simp only [Wt]
    have hc := qZ137 (hp.P0 (d := d)) x r
    by_cases hx :x = 0
    · subst hx
      have : ∃ z ∈ r,z ≠ 0 := by
        obtain ⟨z,hz,hz0⟩ := hne
        rcases List.mem_cons.mp hz with rfl | hz
        · exact absurd rfl hz0
        · exact ⟨z,hz,hz0⟩
      calc nu a e h 0 * cw (Pn d a e h) 0 r = cw (Pn d a e h) 0 r := by simp [nu]
        _ ≤ h := cw_zero_le_h hp r this
        _ ≤ h / a ^ d := h_le_div hp
    · calc nu a e h x * cw (Pn d a e h) x r ≤ h / a ^ d * 1 :=
            mul_le_mul (nu_le hp (by omega) (hl x (by simp))) (cw_le_one hp.P0 hp.P1 x r) hc
              (div_nonneg hp.hh.le (pow_pos hp.ha _).le)
        _ = h / a ^ d := mul_one _
lemma one_le_ent : ∀ (l :List ℕ),0 ∈ l → l.getLastD 0 ≠ 0 → 1 ≤ ent l
  | [],h0,_ => by simp at h0
  | [x],h0,hl => by simp at h0 hl; omega
  | x :: y :: r,h0,hl => by
    rw [ent_cons_cons]
    have hl' :(y :: r).getLastD 0 ≠ 0 := by
      intro h'; apply hl; simpa using h'
    by_cases hx :x = 0 ∧ y ≠ 0
    · rw [if_pos hx]; omega
    · rw [if_neg hx]
      have :0 ∈ y :: r := by
        rcases List.mem_cons.mp h0 with h | h
        · have :y = 0 := by
            by_contra hy
            exact hx ⟨h.symm,hy⟩
          rw [this]; simp
        · exact h
      have := one_le_ent (y :: r) this hl'
      omega
lemma cw_rep_self (P :ℕ → ℕ → ℝ) (x :ℕ) : ∀ k :ℕ,cw P x (List.replicate k x) = P x x ^ k
  | 0 => by simp
  | k + 1 => by rw [List.replicate_succ,cw_cons,cw_rep_self P x k]; ring
lemma cw_zero_rep_append (P :ℕ → ℕ → ℝ) (k :ℕ) (u :List ℕ) :
    cw P 0 (List.replicate k 0 ++ u) = P 0 0 ^ k * cw P 0 u := by
  rw [cw_append,cw_rep_self,getLastD_rep_zero]
end crude
end OM32
open scoped BigOperators
namespace OM32
open OMA.S_arxiv_2609_27836
section varen
variable {d N :ℕ} {a e h :ℝ} {xs :ℕ → ℝ}
def uf (l :List ℕ) :List ℕ := l.dropWhile (fun x => decide (x = 0))
lemma uf_rep_append : ∀ (k :ℕ) (u :List ℕ),u.head? ≠ some 0 →
    uf (List.replicate k 0 ++ u) = u
  | 0,[],_ => rfl
  | 0,y :: r,hu => by
    have hy :y ≠ 0 := fun h' => hu (by rw [h']; rfl)
    simp [uf,List.dropWhile_cons,hy]
  | k + 1,u,hu => by
    rw [List.replicate_succ,List.cons_append]
    unfold uf
    rw [List.dropWhile_cons_of_pos (by simp)]
    exact uf_rep_append k u hu
lemma run_decomp {l :List ℕ} (hl :l ≠ []) (h0 :l.headD 0 = 0) (hlast :l.getLastD 0 ≠ 0)
    (he :ent l = 1) :
    ∃ k,l = List.replicate (k + 1) 0 ++ uf l ∧ uf l ≠ [] ∧ ∀ y ∈ uf l,y ≠ 0 := by
  have hl' := eq_cons_tail hl
  rw [h0] at hl'
  rw [hl'] at he hlast
  obtain ⟨k,u,hku,hu,hu0⟩ := single_run l.tail he hlast
  have huf :uf l = u := by
    rw [hl',hku]
    apply uf_rep_append
    cases u with
    | nil => exact absurd rfl hu
    | cons y r =>
      intro h'
      simp only [List.head?_cons,Option.some.injEq] at h'
      exact hu0 y (by simp) h'
  refine ⟨k,?_,?_,?_⟩
  · rw [huf,← hku]; exact hl'
  · rw [huf]; exact hu
  · rw [huf]; exact hu0
noncomputable def Tl (d N :ℕ) (a e h :ℝ) (xs :ℕ → ℝ) (l :List ℕ) :ℝ :=
  pw d a e h l * (fL d N xs l.dropLast - fL d N xs l.tail) ^ 2
noncomputable def Gu (d N :ℕ) (a e h :ℝ) (xs :ℕ → ℝ) (u :List ℕ) :ℝ :=
  cw (Pn d a e h) 0 u * (fL d N xs u.dropLast - fL d N xs u) ^ 2
noncomputable def Aa (d N :ℕ) (a e h :ℝ) (xs :ℕ → ℝ) (l :List ℕ) :ℝ :=
  if l.headD 0 = 0 ∧ l.getLastD 0 ≠ 0 then Tl d N a e h xs l else 0
noncomputable def Cc (d N :ℕ) (a e h :ℝ) (xs :ℕ → ℝ) (l :List ℕ) :ℝ :=
  if l.headD 0 ≠ 0 ∧ l.getLastD 0 ≠ 0 then Tl d N a e h xs l else 0
noncomputable def A1 (d N :ℕ) (a e h :ℝ) (xs :ℕ → ℝ) (l :List ℕ) :ℝ :=
  if l.headD 0 = 0 ∧ l.getLastD 0 ≠ 0 ∧ ent l = 1 then Gu d N a e h xs (uf l) else 0
lemma Tl_nonneg (hp :Prm a e h) (l :List ℕ) :0 ≤ Tl d N a e h xs l :=
  mul_nonneg (pw_nonneg hp l) (sq_nonneg _)
lemma Gu_nonneg (hp :Prm a e h) (u :List ℕ) :0 ≤ Gu d N a e h xs u :=
  mul_nonneg (qZ137 hp.P0 0 u) (sq_nonneg _)
lemma Aa_nonneg (hp :Prm a e h) (l :List ℕ) :0 ≤ Aa d N a e h xs l := by
  unfold Aa; split_ifs
  · exact Tl_nonneg hp l
  · exact le_refl 0
lemma Cc_nonneg (hp :Prm a e h) (l :List ℕ) :0 ≤ Cc d N a e h xs l := by
  unfold Cc; split_ifs
  · exact Tl_nonneg hp l
  · exact le_refl 0
lemma A1_nonneg (hp :Prm a e h) (l :List ℕ) :0 ≤ A1 d N a e h xs l := by
  unfold A1; split_ifs
  · exact Gu_nonneg hp _
  · exact le_refl 0
lemma Tl_reverse (hp :Prm a e h) (hd :1 ≤ d) {l :List ℕ} (hl : ∀ x ∈ l,x ≤ d) :
    Tl d N a e h xs l.reverse = Tl d N a e h xs l := by
  unfold Tl pw
  rw [Wt_reverse (fun i j hi hj => nu_balance hp.ha i j hi hj) l hl,List.dropLast_reverse,
    List.tail_reverse,fL_reverse hd,fL_reverse hd]
  ring
lemma Tl_split (hp :Prm a e h) (hd :1 ≤ d) (hxs0 :xs 0 = 1) {l :List ℕ}
    (hl : ∀ x ∈ l,x ≤ d) (hne :l ≠ []) :
    Tl d N a e h xs l ≤ Aa d N a e h xs l + Aa d N a e h xs l.reverse + Cc d N a e h xs l := by
  have hA := Aa_nonneg (d := d) (N := N) (xs := xs) hp l
  have hAr := Aa_nonneg (d := d) (N := N) (xs := xs) hp l.reverse
  have hC := Cc_nonneg (d := d) (N := N) (xs := xs) hp l
  by_cases h0 :l.headD 0 = 0 <;> by_cases h1 :l.getLastD 0 = 0
  · have :Tl d N a e h xs l = 0 := by
      unfold Tl
      rw [fL_dropLast_of_last_zero hd hxs0 hne h1,fL_tail_of_head_zero hd hxs0 hne h0]
      ring
    linarith
  · have :Aa d N a e h xs l = Tl d N a e h xs l := by unfold Aa; rw [if_pos ⟨h0,h1⟩]
    linarith
  · have :Aa d N a e h xs l.reverse = Tl d N a e h xs l := by
      unfold Aa
      rw [headD_reverse,getLastD_reverse,if_pos ⟨h1,h0⟩,Tl_reverse hp hd hl]
    linarith
  · have :Cc d N a e h xs l = Tl d N a e h xs l := by unfold Cc; rw [if_pos ⟨h0,h1⟩]
    linarith
lemma Aa_le (hp :Prm a e h) (hd :1 ≤ d) (hxs0 :xs 0 = 1) (hxs : ∀ i,1 ≤ xs i) {l :List ℕ}
    (hl : ∀ x ∈ l,x ≤ d) (hne :l ≠ []) :
    Aa d N a e h xs l ≤ h ^ 2 * Xb d N xs ^ 2 + A1 d N a e h xs l := by
  have hX := Xb_nonneg (d := d) (N := N) hxs
  have hA1 := A1_nonneg (d := d) (N := N) (xs := xs) hp l
  have hK :0 ≤ h ^ 2 * Xb d N xs ^ 2 := by positivity
  unfold Aa
  split_ifs with hc
  swap
  · linarith
  obtain ⟨h0,hlast⟩ := hc
  have hcons := eq_cons_tail hne
  rw [h0] at hcons
  have hD :(fL d N xs l.dropLast - fL d N xs l.tail) ^ 2 ≤ Xb d N xs ^ 2 :=
    sq_sub_le_Xb hxs0 hxs (fun x hx => hl x (List.mem_of_mem_dropLast hx))
      (fun x hx => hl x (List.mem_of_mem_tail hx))
  have hent :1 ≤ ent l := one_le_ent l (by rw [hcons]; simp) hlast
  have hWt :Wt (nu a e h) (Pn d a e h) l = cw (Pn d a e h) 0 l.tail := by
    conv_lhs => rw [hcons]
    simp [Wt,nu]
  rcases Nat.lt_or_ge 1 (ent l) with h2 | h1
  · have hcw :cw (Pn d a e h) 0 l.tail ≤ h ^ 2 := by
      have := cw_le_ent (d := d) hp 0 l.tail
      rw [← hcons] at this
      exact this.trans (pow_le_pow_of_le_one hp.hh.le hp.hh1 h2)
    have hpw :pw d a e h l ≤ h ^ 2 := (pw_le_Wt hp l).trans (by rw [hWt]; exact hcw)
    have :Tl d N a e h xs l ≤ h ^ 2 * Xb d N xs ^ 2 :=
      mul_le_mul hpw hD (sq_nonneg _) (by positivity)
    linarith
  · have he1 :ent l = 1 := by omega
    obtain ⟨k,hk,hu,_⟩ := run_decomp hne h0 hlast he1
    have hA1eq :A1 d N a e h xs l = Gu d N a e h xs (uf l) := by
      unfold A1; rw [if_pos ⟨h0,hlast,he1⟩]
    rw [hA1eq]
    have hdl :fL d N xs l.dropLast = fL d N xs (uf l).dropLast := by
      conv_lhs => rw [hk]
      rw [List.dropLast_append_of_ne_nil hu,fL_rep_append hd hxs0]
    have htl :fL d N xs l.tail = fL d N xs (uf l) := by
      rw [fL_tail_of_head_zero hd hxs0 hne h0]
      conv_lhs => rw [hk]
      rw [fL_rep_append hd hxs0]
    have hpw :pw d a e h l ≤ cw (Pn d a e h) 0 (uf l) := by
      calc pw d a e h l ≤ Wt (nu a e h) (Pn d a e h) l := pw_le_Wt hp l
        _ = cw (Pn d a e h) 0 (List.replicate k 0 ++ uf l) := by
            conv_lhs => rw [hk]
            rw [List.replicate_succ,List.cons_append]
            simp [Wt,nu]
        _ = Pn d a e h 0 0 ^ k * cw (Pn d a e h) 0 (uf l) := cw_zero_rep_append _ k _
        _ ≤ 1 * cw (Pn d a e h) 0 (uf l) := mul_le_mul_of_nonneg_right
              (pow_le_one₀ (hp.P0 0 0) (hp.P1 0 0)) (qZ137 hp.P0 0 _)
        _ = cw (Pn d a e h) 0 (uf l) := one_mul _
    have hT :Tl d N a e h xs l ≤ Gu d N a e h xs (uf l) := by
      unfold Tl Gu
      rw [hdl,htl]
      exact mul_le_mul_of_nonneg_right hpw (sq_nonneg _)
    linarith
lemma sum_A1_le (hp :Prm a e h) (hd :1 ≤ d) (hxs0 :xs 0 = 1) (hxs : ∀ i,1 ≤ xs i) {n :ℕ}
    (S :Finset (List ℕ))
    (hcov : ∀ u :List ℕ,u ≠ [] → (∀ y ∈ u,y ≠ 0 ∧ y ≤ d) → u.length ≤ n → vstep (0 :: u) →
      d ∈ u → ups (0 :: u) ≤ d → u ∈ S) :
    ∑ l ∈ Lst (d + 1) (n + 1),A1 d N a e h xs l ≤
      ∑ u ∈ S,Gu d N a e h xs u +
        ((Lst (d + 1) (n + 1)).card :ℝ) * (h * e ^ d * Xb d N xs ^ 2) := by
  set c := h * e ^ d * Xb d N xs ^ 2 with hc_def
  have hX := Xb_nonneg (d := d) (N := N) hxs
  have hc0 :0 ≤ c := by have := hp.hh; have := hp.he; positivity
  set F := (Lst (d + 1) (n + 1)).filter
    (fun l => l.headD 0 = 0 ∧ l.getLastD 0 ≠ 0 ∧ ent l = 1) with hF
  have h1 : ∑ l ∈ Lst (d + 1) (n + 1),A1 d N a e h xs l = ∑ l ∈ F,Gu d N a e h xs (uf l) := by
    rw [hF,Finset.sum_filter]; rfl
  have hinj :Set.InjOn uf (F :Set (List ℕ)) := by
    intro l1 hl1 l2 hl2 heq
    rw [Finset.mem_coe,hF,Finset.mem_filter] at hl1 hl2
    obtain ⟨hl1m,h01,hla1,he1⟩ := hl1
    obtain ⟨hl2m,h02,hla2,he2⟩ := hl2
    have hlen1 := ((mem_Lst _ _ _).mp hl1m).1
    have hlen2 := ((mem_Lst _ _ _).mp hl2m).1
    have hne1 :l1 ≠ [] := by intro h'; rw [h'] at hlen1; simp at hlen1
    have hne2 :l2 ≠ [] := by intro h'; rw [h'] at hlen2; simp at hlen2
    obtain ⟨k1,hk1,-,-⟩ := run_decomp hne1 h01 hla1 he1
    obtain ⟨k2,hk2,-,-⟩ := run_decomp hne2 h02 hla2 he2
    have hkk :k1 = k2 := by
      have e1 := congrArg List.length hk1
      have e2 := congrArg List.length hk2
      simp only [List.length_append,List.length_replicate] at e1 e2
      rw [heq] at e1
      omega
    rw [hk1,hk2,heq,hkk]
  have hbound : ∀ u ∈ F.image uf,Gu d N a e h xs u ≤ if u ∈ S then Gu d N a e h xs u else c := by
    intro u hu
    split_ifs with huS
    · exact le_refl _
    rw [Finset.mem_image] at hu
    obtain ⟨l,hlF,rfl⟩ := hu
    rw [hF,Finset.mem_filter] at hlF
    obtain ⟨hlm,h0,hla,he1⟩ := hlF
    have hlen := ((mem_Lst _ _ _).mp hlm).1
    have hlet := ((mem_Lst _ _ _).mp hlm).2
    have hne :l ≠ [] := by intro h'; rw [h'] at hlen; simp at hlen
    obtain ⟨k,hk,hu,hu0⟩ := run_decomp hne h0 hla he1
    have hmem : ∀ y ∈ uf l,y ∈ l := fun y hy => by rw [hk]; exact List.mem_append_right _ hy
    have hlet' : ∀ y ∈ uf l,y ≠ 0 ∧ y ≤ d := fun y hy =>
      ⟨hu0 y hy,by have := hlet y (hmem y hy); omega⟩
    have hlen' :(uf l).length ≤ n := by
      have := congrArg List.length hk
      simp only [List.length_append,List.length_replicate] at this
      omega
    by_cases hv :vstep (0 :: uf l)
    swap
    · unfold Gu; rw [qZ219 0 _ hv,zero_mul]; exact hc0
    by_cases hdu :d ∈ uf l
    swap
    · unfold Gu
      rw [qZ166 hdu,qZ166 (fun h' => hdu (List.mem_of_mem_dropLast h'))]
      simp only [sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero]
      exact hc0
    have hups :d < ups (0 :: uf l) := by
      by_contra hcon
      exact huS (hcov _ hu hlet' hlen' hv hdu (by omega))
    obtain ⟨y,r,hyr⟩ : ∃ y r,uf l = y :: r := by
      cases h' :uf l with
      | nil => exact absurd h' hu
      | cons y r => exact ⟨y,r,rfl⟩
    unfold Gu
    rw [hyr] at hups hlet' ⊢
    have hy1 :1 ≤ y := by have := (hlet' y (by simp)).1; omega
    have hr1 : ∀ z ∈ r,1 ≤ z := fun z hz => by have := (hlet' z (by simp [hz])).1; omega
    rw [qZ109] at hups
    have hups' :d ≤ ups (y :: r) := by split_ifs at hups <;> omega
    have hcw :cw (Pn d a e h) 0 (y :: r) ≤ h * e ^ d := by
      rw [cw_cons]
      calc Pn d a e h 0 y * cw (Pn d a e h) y r ≤ h * e ^ ups (y :: r) :=
            mul_le_mul (Pn_zero_le hp (by omega)) (cw_le_ups hp y r hy1 hr1)
              (qZ137 hp.P0 y r) hp.hh.le
        _ ≤ h * e ^ d := mul_le_mul_of_nonneg_left
              (pow_le_pow_of_le_one hp.he.le hp.he1 hups') hp.hh.le
    have hD :(fL d N xs (y :: r).dropLast - fL d N xs (y :: r)) ^ 2 ≤ Xb d N xs ^ 2 :=
      sq_sub_le_Xb hxs0 hxs (fun x hx => (hlet' x (List.mem_of_mem_dropLast hx)).2)
        (fun x hx => (hlet' x hx).2)
    calc cw (Pn d a e h) 0 (y :: r) * (fL d N xs (y :: r).dropLast - fL d N xs (y :: r)) ^ 2
        ≤ (h * e ^ d) * Xb d N xs ^ 2 :=
          mul_le_mul hcw hD (sq_nonneg _) (by have := hp.hh; have := hp.he; positivity)
      _ = c := by rw [hc_def]
  rw [h1,← Finset.sum_image hinj]
  calc ∑ u ∈ F.image uf,Gu d N a e h xs u
      ≤ ∑ u ∈ F.image uf,(if u ∈ S then Gu d N a e h xs u else c) := Finset.sum_le_sum hbound
    _ = ∑ u ∈ (F.image uf).filter (fun u => u ∈ S),Gu d N a e h xs u +
          ∑ u ∈ (F.image uf).filter (fun u => u ∉ S),c := Finset.sum_ite _ _
    _ ≤ ∑ u ∈ S,Gu d N a e h xs u + ((Lst (d + 1) (n + 1)).card :ℝ) * c := by
        apply add_le_add
        · apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro u hu; exact (Finset.mem_filter.mp hu).2
          · intro u _ _; exact Gu_nonneg hp u
        · rw [Finset.sum_const,nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ hc0
          exact_mod_cast (Finset.card_filter_le _ _).trans
            (Finset.card_image_le.trans (Finset.card_filter_le _ _))
lemma Cc_le (hp :Prm a e h) (hd :1 ≤ d) (hxs0 :xs 0 = 1) (hxs : ∀ i,1 ≤ xs i) {n :ℕ}
    (hn :d * N < n) {l :List ℕ} (hl :l ∈ Lst (d + 1) (n + 1)) :
    Cc d N a e h xs l ≤ h / a ^ d * h * Xb d N xs ^ 2 := by
  have hlen := ((mem_Lst _ _ _).mp hl).1
  have hlet : ∀ x ∈ l,x ≤ d := fun x hx => by have := ((mem_Lst _ _ _).mp hl).2 x hx; omega
  have hX := Xb_nonneg (d := d) (N := N) hxs
  have hb :0 ≤ h / a ^ d * h * Xb d N xs ^ 2 := by
    have := pow_pos hp.ha d; have := hp.hh; positivity
  unfold Cc
  split_ifs with hc
  swap
  · exact hb
  obtain ⟨h0,hlast⟩ := hc
  unfold Tl
  by_cases hz :0 ∈ l
  · have hent := one_le_ent l hz hlast
    have hD := sq_sub_le_Xb (N := N) hxs0 hxs (fun x hx => hlet x (List.mem_of_mem_dropLast hx))
      (fun x hx => hlet x (List.mem_of_mem_tail hx))
    have hWt :Wt (nu a e h) (Pn d a e h) l ≤ h / a ^ d * h := by
      cases l with
      | nil => simp at hz
      | cons x r =>
        simp only [Wt]
        have hx0 :x ≠ 0 := by simpa using h0
        have hcw :cw (Pn d a e h) x r ≤ h := by
          have := cw_le_ent (d := d) hp x r
          exact this.trans ((pow_le_pow_of_le_one hp.hh.le hp.hh1 hent).trans (by rw [pow_one]))
        exact mul_le_mul (nu_le hp (by omega) (hlet x (by simp))) hcw (qZ137 hp.P0 x r)
          (div_nonneg hp.hh.le (pow_pos hp.ha _).le)
    exact mul_le_mul ((pw_le_Wt hp l).trans hWt) hD (sq_nonneg _)
      (by have := pow_pos hp.ha d; have := hp.hh; positivity)
  · have hrare : ∀ x ∈ l,1 ≤ x ∧ x ≤ d := fun x hx =>
      ⟨by rcases Nat.eq_zero_or_pos x with h' | h'
          · rw [h'] at hx; exact absurd hx hz
          · exact h',hlet x hx⟩
    rw [fL_zero_of_long (fun x hx => hrare x (List.mem_of_mem_dropLast hx))
        (by rw [List.length_dropLast,hlen]; omega),
      fL_zero_of_long (fun x hx => hrare x (List.mem_of_mem_tail hx))
        (by rw [List.length_tail,hlen]; omega)]
    simp only [sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero]
    exact hb
theorem energy_upper (hp :Prm a e h) (hd :1 ≤ d) {n :ℕ} (hn :d * N < n)
    (hxs0 :xs 0 = 1) (hxs : ∀ i,1 ≤ xs i) (S :Finset (List ℕ))
    (hcov : ∀ u :List ℕ,u ≠ [] → (∀ y ∈ u,y ≠ 0 ∧ y ≤ d) → u.length ≤ n → vstep (0 :: u) →
      d ∈ u → ups (0 :: u) ≤ d → u ∈ S) :
    (∑ l ∈ Lst (d + 1) (n + 1),pw d a e h l * (fL d N xs l.dropLast - fL d N xs l.tail) ^ 2) / 2 ≤
      ∑ u ∈ S,Gu d N a e h xs u +
        (d + 1 :ℝ) ^ (n + 1) * (h ^ 2 + h * e ^ d + h ^ 2 / a ^ d) * Xb d N xs ^ 2 := by
  set L := Lst (d + 1) (n + 1) with hL
  have hX := Xb_nonneg (d := d) (N := N) hxs
  have hmem : ∀ l ∈ L,(∀ x ∈ l,x ≤ d) ∧ l ≠ [] := by
    intro l hl
    have hlen := ((mem_Lst _ _ _).mp hl).1
    refine ⟨fun x hx => by have := ((mem_Lst _ _ _).mp hl).2 x hx; omega,?_⟩
    intro h'; rw [h'] at hlen; simp at hlen
  have hsumT : ∑ l ∈ L,Tl d N a e h xs l ≤
      2 * ∑ l ∈ L,Aa d N a e h xs l + ∑ l ∈ L,Cc d N a e h xs l := by
    calc ∑ l ∈ L,Tl d N a e h xs l
        ≤ ∑ l ∈ L,(Aa d N a e h xs l + Aa d N a e h xs l.reverse + Cc d N a e h xs l) :=
          Finset.sum_le_sum (fun l hl => Tl_split hp hd hxs0 (hmem l hl).1 (hmem l hl).2)
      _ = ∑ l ∈ L,Aa d N a e h xs l + ∑ l ∈ L,Aa d N a e h xs l.reverse +
            ∑ l ∈ L,Cc d N a e h xs l := by
          rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
      _ = 2 * ∑ l ∈ L,Aa d N a e h xs l + ∑ l ∈ L,Cc d N a e h xs l := by
          rw [hL,sum_Lst_reverse (d + 1) (n + 1) (Aa d N a e h xs)]; ring
  have hA : ∑ l ∈ L,Aa d N a e h xs l ≤
      (L.card :ℝ) * (h ^ 2 * Xb d N xs ^ 2) + ∑ l ∈ L,A1 d N a e h xs l := by
    calc ∑ l ∈ L,Aa d N a e h xs l ≤ ∑ l ∈ L,(h ^ 2 * Xb d N xs ^ 2 + A1 d N a e h xs l) :=
          Finset.sum_le_sum (fun l hl => Aa_le hp hd hxs0 hxs (hmem l hl).1 (hmem l hl).2)
      _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
  have hA1 := sum_A1_le (N := N) hp hd hxs0 hxs S hcov
  have hC : ∑ l ∈ L,Cc d N a e h xs l ≤ (L.card :ℝ) * (h / a ^ d * h * Xb d N xs ^ 2) := by
    calc ∑ l ∈ L,Cc d N a e h xs l ≤ ∑ _l ∈ L,h / a ^ d * h * Xb d N xs ^ 2 :=
          Finset.sum_le_sum (fun l hl => Cc_le hp hd hxs0 hxs hn hl)
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]
  have hC0 :0 ≤ ∑ l ∈ L,Cc d N a e h xs l := Finset.sum_nonneg (fun l _ => Cc_nonneg hp l)
  have hcard :(L.card :ℝ) ≤ (d + 1 :ℝ) ^ (n + 1) := by
    rw [hL]; exact_mod_cast card_Lst (d + 1) (n + 1)
  have hK :0 ≤ (h ^ 2 + h * e ^ d + h ^ 2 / a ^ d) * Xb d N xs ^ 2 := by
    have := pow_pos hp.ha d; have := hp.hh; have := hp.he; positivity
  have hfin :(L.card :ℝ) * (h ^ 2 * Xb d N xs ^ 2) + (L.card :ℝ) * (h * e ^ d * Xb d N xs ^ 2) +
      (L.card :ℝ) * (h / a ^ d * h * Xb d N xs ^ 2) ≤
      (d + 1 :ℝ) ^ (n + 1) * (h ^ 2 + h * e ^ d + h ^ 2 / a ^ d) * Xb d N xs ^ 2 := by
    have e1 :(L.card :ℝ) * (h ^ 2 * Xb d N xs ^ 2) + (L.card :ℝ) * (h * e ^ d * Xb d N xs ^ 2) +
        (L.card :ℝ) * (h / a ^ d * h * Xb d N xs ^ 2) =
        (L.card :ℝ) * ((h ^ 2 + h * e ^ d + h ^ 2 / a ^ d) * Xb d N xs ^ 2) := by ring
    rw [e1,mul_assoc]
    exact mul_le_mul_of_nonneg_right hcard hK
  have hT :(∑ l ∈ L,pw d a e h l * (fL d N xs l.dropLast - fL d N xs l.tail) ^ 2) =
      ∑ l ∈ L,Tl d N a e h xs l := rfl
  rw [hT]
  linarith
def emb (n :ℕ) (x :(_ :List ℕ) × ℕ) :List ℕ :=
  List.replicate x.2 0 ++ (x.1 ++ List.replicate (n + 1 - x.2 - x.1.length) 0)
lemma emb_split (n :ℕ) (u :List ℕ) (a1 b1 :ℕ) (hab :a1 + 1 + u.length + (b1 + 1) = n + 1) :
    emb n ⟨u,a1 + 1⟩ = List.replicate (a1 + 1) 0 ++ (u ++ List.replicate (b1 + 1) 0) := by
  unfold emb
  simp only
  rw [show n + 1 - (a1 + 1) - u.length = b1 + 1 by omega]
lemma Wt_emb (hd :1 ≤ d) (u :List ℕ) (hlast :u.getLastD 0 = 1) (a1 b1 :ℕ) :
    Wt (nu a e h) (Pn d a e h) (List.replicate (a1 + 1) 0 ++ (u ++ List.replicate (b1 + 1) 0)) =
      (1 - h) ^ (a1 + b1) * a * cw (Pn d a e h) 0 u := by
  rw [List.replicate_succ,List.cons_append]
  simp only [Wt]
  rw [cw_zero_rep_append,cw_append,hlast,cw_replicate,Pn_zero_zero]
  have :Pn d a e h 1 0 = a := Pn_down
  rw [this]
  simp [nu]
  ring
lemma fL_emb (hd :1 ≤ d) (hxs0 :xs 0 = 1) (u :List ℕ) (a1 b1 :ℕ) :
    fL d N xs (List.replicate (a1 + 1) 0 ++ (u ++ List.replicate (b1 + 1) 0)).dropLast =
      fL d N xs u := by
  rw [List.replicate_succ' (n := b1),← List.append_assoc u,← List.append_assoc,
    List.dropLast_concat,fL_rep_append hd hxs0,fL_append_rep hd hxs0]
theorem variance_lower (hp :Prm a e h) (hd :1 ≤ d) {n L :ℕ} (hLn :L ≤ n)
    (hxs0 :xs 0 = 1) (hxs : ∀ i,1 ≤ xs i) (U :Finset (List ℕ))
    (hU : ∀ u ∈ U,u ≠ [] ∧ (∀ y ∈ u,y ≠ 0 ∧ y ≤ d) ∧ u.getLastD 0 = 1 ∧ u.length ≤ L) :
    ((n :ℝ) - L) * ((1 - h) ^ n * a / Zs d a e h) *
        ∑ u ∈ U,cw (Pn d a e h) 0 u * fL d N xs u ^ 2 -
      ((d + 1 :ℝ) ^ (n + 1) * (h / a ^ d) * Xb d N xs) ^ 2 ≤
    lvar (Lst (d + 1) (n + 1)) (pw d a e h) (fun l => fL d N xs l.dropLast) := by
  rw [lvar_eq (sum_pw hp hd n)]
  have hX := Xb_nonneg (d := d) (N := N) hxs
  have had :0 < a ^ d := pow_pos hp.ha d
  have hμ0 :0 ≤ ∑ l ∈ Lst (d + 1) (n + 1),pw d a e h l * fL d N xs l.dropLast :=
    Finset.sum_nonneg (fun l _ => mul_nonneg (pw_nonneg hp l) (fL_nonneg hxs _))
  have hμ : ∑ l ∈ Lst (d + 1) (n + 1),pw d a e h l * fL d N xs l.dropLast ≤
      (d + 1 :ℝ) ^ (n + 1) * (h / a ^ d) * Xb d N xs := by
    calc _ ≤ ∑ _l ∈ Lst (d + 1) (n + 1),h / a ^ d * Xb d N xs := by
          apply Finset.sum_le_sum
          intro l hl
          have hlet : ∀ x ∈ l,x ≤ d := fun x hx => by
            have := ((mem_Lst _ _ _).mp hl).2 x hx; omega
          by_cases hdl :d ∈ l.dropLast
          · apply mul_le_mul _ (fL_le hxs0 hxs (fun x hx => hlet x (List.mem_of_mem_dropLast hx)))
              (fL_nonneg hxs _) (div_nonneg hp.hh.le had.le)
            exact (pw_le_Wt hp l).trans
              (Wt_le_rare hp hlet ⟨d,List.mem_of_mem_dropLast hdl,by omega⟩)
          · rw [qZ166 hdl,mul_zero]
            have := hp.hh; positivity
      _ = (Lst (d + 1) (n + 1)).card * (h / a ^ d * Xb d N xs) := by
          rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ (d + 1 :ℝ) ^ (n + 1) * (h / a ^ d * Xb d N xs) := by
          apply mul_le_mul_of_nonneg_right _ (by have := hp.hh; positivity)
          exact_mod_cast card_Lst (d + 1) (n + 1)
      _ = _ := by ring
  have hμ2 := pow_le_pow_left₀ hμ0 hμ 2
  set c := (1 - h) ^ n * a / Zs d a e h with hc_def
  have hZ := Zs_pos (d := d) hp.ha hp.he hp.hh
  have h1h :0 ≤ 1 - h := by linarith [hp.hh1]
  have hc0 :0 ≤ c := by have := hp.ha; positivity
  set V := U.sigma (fun u => Finset.Icc 1 (n - u.length)) with hV
  have hsub :V.image (emb n) ⊆ Lst (d + 1) (n + 1) := by
    intro l hl
    rw [Finset.mem_image] at hl
    obtain ⟨⟨u,a'⟩,hx,rfl⟩ := hl
    rw [hV,Finset.mem_sigma,Finset.mem_Icc] at hx
    obtain ⟨huU,ha1,ha2⟩ := hx
    dsimp only at huU ha1 ha2
    obtain ⟨_,hlet,_,hlen⟩ := hU u huU
    rw [mem_Lst]
    dsimp only [emb]
    constructor
    · simp only [List.length_append,List.length_replicate]; omega
    · intro x hx
      simp only [List.mem_append,List.mem_replicate] at hx
      rcases hx with ⟨_,rfl⟩ | hx | ⟨_,rfl⟩
      · omega
      · have := (hlet x hx).2; omega
      · omega
  have hinj :Set.InjOn (emb n) (V :Set ((_ :List ℕ) × ℕ)) := by
    rintro ⟨u1,a1⟩ hx1 ⟨u2,a2⟩ hx2 heq
    rw [Finset.mem_coe,hV,Finset.mem_sigma] at hx1 hx2
    obtain ⟨hne1,hlet1,hl1,_⟩ := hU u1 hx1.1
    obtain ⟨hne2,hlet2,hl2,_⟩ := hU u2 hx2.1
    dsimp only [emb] at heq
    have hh1 : ∀ (u :List ℕ) (s :List ℕ),u ≠ [] → (∀ y ∈ u,y ≠ 0 ∧ y ≤ d) →
        (u ++ s).head? ≠ some 0 := by
      intro u s hu hl h'
      cases u with
      | nil => exact hu rfl
      | cons y r =>
        simp only [List.cons_append,List.head?_cons,Option.some.injEq] at h'
        exact (hl y (by simp)).1 h'
    obtain ⟨ha,hrest⟩ := qZ105 (hh1 u1 _ hne1 hlet1) (hh1 u2 _ hne2 hlet2) heq
    have hrev := congrArg List.reverse hrest
    simp only [List.reverse_append,List.reverse_replicate] at hrev
    have hh2 : ∀ (u :List ℕ),u.getLastD 0 = 1 → u.reverse.head? ≠ some 0 := by
      intro u hu h'
      rw [List.head?_reverse] at h'
      rw [List.getLastD_eq_getLast?,h'] at hu
      simp at hu
    obtain ⟨_,hu⟩ := qZ105 (hh2 u1 hl1) (hh2 u2 hl2) hrev
    have hu' :u1 = u2 := List.reverse_inj.mp hu
    subst hu'
    rw [ha]
  have hstep : ∀ u ∈ U,((n :ℝ) - L) * c * (cw (Pn d a e h) 0 u * fL d N xs u ^ 2) ≤
      ∑ a' ∈ Finset.Icc 1 (n - u.length),
        pw d a e h (emb n ⟨u,a'⟩) * fL d N xs (emb n ⟨u,a'⟩).dropLast ^ 2 := by
    intro u hu
    obtain ⟨_,_,hlast,hlen⟩ := hU u hu
    have hterm : ∀ a' ∈ Finset.Icc 1 (n - u.length),c * (cw (Pn d a e h) 0 u * fL d N xs u ^ 2) ≤
        pw d a e h (emb n ⟨u,a'⟩) * fL d N xs (emb n ⟨u,a'⟩).dropLast ^ 2 := by
      intro a' ha'
      rw [Finset.mem_Icc] at ha'
      obtain ⟨a1,rfl⟩ : ∃ a1,a' = a1 + 1 := ⟨a' - 1,by omega⟩
      obtain ⟨b1,hb1⟩ : ∃ b1,a1 + 1 + u.length + (b1 + 1) = n + 1 :=
        ⟨n - 1 - a1 - u.length,by omega⟩
      rw [emb_split n u a1 b1 hb1,fL_emb hd hxs0]
      unfold pw
      rw [Wt_emb hd u hlast a1 b1,hc_def]
      have hpow :(1 - h) ^ n ≤ (1 - h) ^ (a1 + b1) :=
        pow_le_pow_of_le_one h1h (by linarith [hp.hh]) (by omega)
      have hcw := qZ137 (hp.P0 (d := d) (a := a) (e := e) (h := h)) 0 u
      have hf := sq_nonneg (fL d N xs u)
      have :(1 - h) ^ n * a / Zs d a e h * (cw (Pn d a e h) 0 u * fL d N xs u ^ 2) =
          ((1 - h) ^ n * a * cw (Pn d a e h) 0 u / Zs d a e h) * fL d N xs u ^ 2 := by ring
      rw [this]
      apply mul_le_mul_of_nonneg_right _ hf
      apply div_le_div_of_nonneg_right _ hZ.le
      have := hp.ha
      apply mul_le_mul_of_nonneg_right _ hcw
      exact mul_le_mul_of_nonneg_right hpow hp.ha.le
    calc ((n :ℝ) - L) * c * (cw (Pn d a e h) 0 u * fL d N xs u ^ 2)
        ≤ ((n - u.length :ℕ) :ℝ) * (c * (cw (Pn d a e h) 0 u * fL d N xs u ^ 2)) := by
          rw [mul_assoc]
          apply mul_le_mul_of_nonneg_right _ (mul_nonneg hc0
            (mul_nonneg (qZ137 hp.P0 0 u) (sq_nonneg _)))
          rw [Nat.cast_sub (by omega)]
          have :(u.length :ℝ) ≤ L := by exact_mod_cast hlen
          linarith
      _ = ∑ _a' ∈ Finset.Icc 1 (n - u.length),c * (cw (Pn d a e h) 0 u * fL d N xs u ^ 2) := by
          rw [Finset.sum_const,Nat.card_Icc,nsmul_eq_mul]
          congr 2
      _ ≤ _ := Finset.sum_le_sum hterm
  calc ((n :ℝ) - L) * c * ∑ u ∈ U,cw (Pn d a e h) 0 u * fL d N xs u ^ 2 -
        ((d + 1 :ℝ) ^ (n + 1) * (h / a ^ d) * Xb d N xs) ^ 2
      ≤ ∑ u ∈ U,∑ a' ∈ Finset.Icc 1 (n - u.length),
          pw d a e h (emb n ⟨u,a'⟩) * fL d N xs (emb n ⟨u,a'⟩).dropLast ^ 2 -
        (∑ l ∈ Lst (d + 1) (n + 1),pw d a e h l * fL d N xs l.dropLast) ^ 2 := by
        rw [Finset.mul_sum]
        have := Finset.sum_le_sum hstep
        linarith
    _ = ∑ x ∈ V,pw d a e h (emb n x) * fL d N xs (emb n x).dropLast ^ 2 -
        (∑ l ∈ Lst (d + 1) (n + 1),pw d a e h l * fL d N xs l.dropLast) ^ 2 := by
        rw [hV,Finset.sum_sigma]
    _ = ∑ l ∈ V.image (emb n),pw d a e h l * fL d N xs l.dropLast ^ 2 -
        (∑ l ∈ Lst (d + 1) (n + 1),pw d a e h l * fL d N xs l.dropLast) ^ 2 := by
        rw [Finset.sum_image hinj]
    _ ≤ _ := by
        have : ∑ l ∈ V.image (emb n),pw d a e h l * fL d N xs l.dropLast ^ 2 ≤
            ∑ l ∈ Lst (d + 1) (n + 1),pw d a e h l * fL d N xs l.dropLast ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun l _ _ => mul_nonneg (pw_nonneg hp l) (sq_nonneg (fL d N xs l.dropLast)))
        linarith
end varen
end OM32
open scoped BigOperators
namespace OM32
def mt (d B :ℕ) :ℕ → Finset (List ℕ)
  | 0 => (Finset.Icc 1 B).image (fun c => List.replicate c d)
  | k + 1 => ((Finset.Icc 1 B ×ˢ mt d B k) ×ˢ Finset.Icc 1 B).image
      (fun x => List.replicate x.1.1 (d - (k + 1)) ++ x.1.2 ++ List.replicate x.2 (d - (k + 1)))
def pr (d B :ℕ) :ℕ → Finset (List ℕ)
  | 0 => (Finset.Icc 1 B).image (fun c => List.replicate c d)
  | k + 1 => (Finset.Icc 1 B ×ˢ pr d B k).image (fun x => List.replicate x.1 (d - (k + 1)) ++ x.2) ∪
      mt d B (k + 1)
section words
variable {d B :ℕ}
lemma getLast?_rep_append {i :ℕ} (h g :ℕ) (w :List ℕ) (hg :1 ≤ g) :
    (List.replicate h i ++ w ++ List.replicate g i).getLast? = some i := by
  obtain ⟨g',rfl⟩ : ∃ g',g = g' + 1 := ⟨g - 1,by omega⟩
  rw [List.replicate_succ',← List.append_assoc,List.getLast?_concat]
lemma head?_rep_append {i :ℕ} (h :ℕ) (w :List ℕ) (hh :1 ≤ h) :
    (List.replicate h i ++ w).head? = some i := by
  obtain ⟨h',rfl⟩ : ∃ h',h = h' + 1 := ⟨h - 1,by omega⟩
  rw [List.replicate_succ,List.cons_append,List.head?_cons]
lemma mt_props : ∀ k,k < d → ∀ u ∈ mt d B k,
    u ≠ [] ∧ (∀ y ∈ u,d - k ≤ y ∧ y ≤ d) ∧ u.head? = some (d - k) ∧
      u.getLast? = some (d - k) ∧ d ∈ u ∧ u.length ≤ (2 * k + 1) * B ∧ ∀ j,u.count j ≤ 2 * B
  | 0,_,u,hu => by
    simp only [mt,Finset.mem_image,Finset.mem_Icc] at hu
    obtain ⟨c,⟨hc1,hcB⟩,rfl⟩ := hu
    refine ⟨by simp; omega,fun y hy => ?_,?_,?_,?_,?_,fun j => ?_⟩
    · rw [List.mem_replicate] at hy; omega
    · rw [List.head?_replicate]; simp; omega
    · rw [List.getLast?_replicate]; simp; omega
    · rw [List.mem_replicate]; omega
    · simp; omega
    · have := List.count_le_length (a := j) (l := List.replicate c d)
      simp only [List.length_replicate] at this; omega
  | k + 1,hk,u,hu => by
    simp only [mt,Finset.mem_image,Finset.mem_product,Finset.mem_Icc] at hu
    obtain ⟨⟨⟨hh,w⟩,g⟩,⟨⟨⟨hh1,hhB⟩,hw⟩,hg1,hgB⟩,rfl⟩ := hu
    obtain ⟨hwne,hwl,hwh,hwt,hwd,hwlen,hwc⟩ := mt_props k (by omega) w hw
    dsimp only at hh1 hhB hg1 hgB ⊢
    refine ⟨?_,fun y hy => ?_,?_,?_,?_,?_,fun j => ?_⟩
    · intro h'; simp at h'; omega
    · simp only [List.mem_append,List.mem_replicate] at hy
      rcases hy with (⟨_,rfl⟩ | hy) | ⟨_,rfl⟩
      · omega
      · have := hwl y hy; omega
      · omega
    · rw [List.append_assoc]; exact head?_rep_append hh _ hh1
    · exact getLast?_rep_append hh g w hg1
    · simp [hwd]
    · simp only [List.length_append,List.length_replicate]
      have :(2 * (k + 1) + 1) * B = B + (2 * k + 1) * B + B := by ring
      rw [this]
      omega
    · simp only [List.count_append,List.count_replicate]
      by_cases hj :j = d - (k + 1)
      · subst hj
        have :List.count (d - (k + 1)) w = 0 := by
          rw [List.count_eq_zero]
          intro h'; have := hwl _ h'; omega
        simp [this]; omega
      · have h1 :(d - (k + 1) == j) = false := by simp; omega
        simp only [h1]
        have := hwc j
        simp; omega
lemma pr_ne_nil : ∀ k,k < d → ∀ u ∈ pr d B k,u ≠ []
  | 0,_,u,hu => by
    simp only [pr,Finset.mem_image,Finset.mem_Icc] at hu
    obtain ⟨c,⟨hc1,_⟩,rfl⟩ := hu
    simp; omega
  | k + 1,hk,u,hu => by
    simp only [pr,Finset.mem_union,Finset.mem_image,Finset.mem_product,Finset.mem_Icc] at hu
    rcases hu with ⟨⟨hh,w⟩,⟨⟨hh1,_⟩,hw⟩,rfl⟩ | hu
    · have := pr_ne_nil k (by omega) w hw
      simp [this]
    · exact (mt_props (k + 1) hk u hu).1
noncomputable def Gs (r :ℝ) (B :ℕ) :ℝ := ∑ j ∈ Finset.range B,r ^ j
lemma sum_Icc_pow (r :ℝ) (B :ℕ) : ∑ c ∈ Finset.Icc 1 B,r ^ (c - 1) = Gs r B := by
  rw [← Finset.Ico_add_one_right_eq_Icc,Finset.sum_Ico_eq_sum_range]
  unfold Gs
  refine Finset.sum_congr (by simp) (fun j _ => ?_)
  congr 1
  omega
lemma cw_block (Q :ℕ → ℕ → ℝ) (p x c :ℕ) (hc :1 ≤ c) :
    cw Q p (List.replicate c x) = Q p x * Q x x ^ (c - 1) := by
  obtain ⟨c',rfl⟩ : ∃ c',c = c' + 1 := ⟨c - 1,by omega⟩
  rw [cw_replicate]
  simp
lemma getLastD_rep {x :ℕ} (c p :ℕ) (hc :1 ≤ c) :(List.replicate c x).getLastD p = x := by
  rw [List.getLastD_eq_getLast?,List.getLast?_replicate,if_neg (by omega)]
  rfl
lemma getLastD_of_getLast? {u :List ℕ} {x :ℕ} (h :u.getLast? = some x) (p :ℕ) :
    u.getLastD p = x := by
  rw [List.getLastD_eq_getLast?,h]; rfl
lemma cw_mountain (Q :ℕ → ℕ → ℝ) (p i j :ℕ) (h g :ℕ) (w :List ℕ) (hh :1 ≤ h) (hg :1 ≤ g)
    (hw :w.getLast? = some j) :
    cw Q p (List.replicate h i ++ w ++ List.replicate g i) =
      Q p i * Q i i ^ (h - 1) * cw Q i w * (Q j i * Q i i ^ (g - 1)) := by
  have hwne :w ≠ [] := by intro h'; rw [h'] at hw; simp at hw
  rw [cw_append,cw_append,getLastD_rep h p hh,cw_block Q p i h hh,cw_block Q _ i g hg]
  have :(List.replicate h i ++ w).getLastD p = j := by
    rw [List.getLastD_eq_getLast?,List.getLast?_append_of_ne_nil _ hwne,hw]; rfl
  rw [this]
noncomputable def Mbar (Q :ℕ → ℕ → ℝ) (d B :ℕ) :ℕ → ℝ
  | 0 => Gs (Q d d) B
  | k + 1 => Q (d - k) (d - (k + 1)) * Q (d - (k + 1)) (d - k) *
      Gs (Q (d - (k + 1)) (d - (k + 1))) B ^ 2 * Mbar Q d B k
lemma rep_inj_on {x :ℕ} :Set.InjOn (fun c => List.replicate c x) (Finset.Icc 1 B :Set ℕ) := by
  intro c1 _ c2 _ h
  have := congrArg List.length h
  simpa using this
lemma mt_inj (k :ℕ) (hk :k + 1 < d) :
    Set.InjOn (fun x :(ℕ × List ℕ) × ℕ => List.replicate x.1.1 (d - (k + 1)) ++ x.1.2 ++
      List.replicate x.2 (d - (k + 1)))
      (((Finset.Icc 1 B ×ˢ mt d B k) ×ˢ Finset.Icc 1 B :Finset ((ℕ × List ℕ) × ℕ)) :
        Set ((ℕ × List ℕ) × ℕ)) := by
  rintro ⟨⟨h1,w1⟩,g1⟩ hx1 ⟨⟨h2,w2⟩,g2⟩ hx2 heq
  rw [Finset.mem_coe,Finset.mem_product,Finset.mem_product] at hx1 hx2
  obtain ⟨hw1ne,hw1l,hw1h,hw1t,-⟩ := mt_props k (by omega) w1 hx1.1.2
  obtain ⟨hw2ne,hw2l,hw2h,hw2t,-⟩ := mt_props k (by omega) w2 hx2.1.2
  simp only [List.append_assoc] at heq
  have hhd : ∀ (w :List ℕ) (s :List ℕ),w.head? = some (d - k) →
      (w ++ s).head? ≠ some (d - (k + 1)) := by
    intro w s hw h'
    cases w with
    | nil => simp at hw
    | cons y r =>
      simp only [List.head?_cons,Option.some.injEq] at hw
      simp only [List.cons_append,List.head?_cons,Option.some.injEq] at h'
      omega
  obtain ⟨hh,hrest⟩ := qZ105 (hhd w1 _ hw1h) (hhd w2 _ hw2h) heq
  have hrev := congrArg List.reverse hrest
  simp only [List.reverse_append,List.reverse_replicate] at hrev
  have hlt : ∀ (w :List ℕ),w.getLast? = some (d - k) → w.reverse.head? ≠ some (d - (k + 1)) := by
    intro w hw h'
    rw [List.head?_reverse,hw] at h'
    simp only [Option.some.injEq] at h'
    omega
  obtain ⟨hg,hw⟩ := qZ105 (hlt w1 hw1t) (hlt w2 hw2t) hrev
  rw [List.reverse_inj] at hw
  rw [hh,hw,hg]
lemma sum_mt (Q :ℕ → ℕ → ℝ) : ∀ k,k < d → ∀ p,
    ∑ u ∈ mt d B k,cw Q p u = Q p (d - k) * Mbar Q d B k
  | 0,_,p => by
    simp only [mt]
    rw [Finset.sum_image rep_inj_on]
    calc ∑ c ∈ Finset.Icc 1 B,cw Q p (List.replicate c d)
        = ∑ c ∈ Finset.Icc 1 B,Q p d * Q d d ^ (c - 1) :=
          Finset.sum_congr rfl (fun c hc => cw_block Q p d c (Finset.mem_Icc.mp hc).1)
      _ = Q p (d - 0) * Mbar Q d B 0 := by
          rw [← Finset.mul_sum,sum_Icc_pow,Nat.sub_zero]; rfl
  | k + 1,hk,p => by
    simp only [mt]
    rw [Finset.sum_image (mt_inj k hk),Finset.sum_product,Finset.sum_product]
    set i := d - (k + 1) with hi
    have hi1 :d - k = i + 1 := by omega
    have key : ∀ hh ∈ Finset.Icc 1 B,∀ w ∈ mt d B k,∀ g ∈ Finset.Icc 1 B,
        cw Q p (List.replicate hh i ++ w ++ List.replicate g i) =
          (Q p i * Q i i ^ (hh - 1)) * cw Q i w * (Q (d - k) i * Q i i ^ (g - 1)) := by
      intro hh hhm w hw g hgm
      rw [cw_mountain Q p i (d - k) hh g w (Finset.mem_Icc.mp hhm).1 (Finset.mem_Icc.mp hgm).1
        (mt_props k (by omega) w hw).2.2.2.1]
    have e1 : ∑ x ∈ Finset.Icc 1 B,Q p i * Q i i ^ (x - 1) = Q p i * Gs (Q i i) B := by
      rw [← Finset.mul_sum,sum_Icc_pow]
    have e2 : ∑ x ∈ Finset.Icc 1 B,Q (d - k) i * Q i i ^ (x - 1) = Q (d - k) i * Gs (Q i i) B := by
      rw [← Finset.mul_sum,sum_Icc_pow]
    calc ∑ x ∈ Finset.Icc 1 B,∑ y ∈ mt d B k,∑ z ∈ Finset.Icc 1 B,
          cw Q p (List.replicate x i ++ y ++ List.replicate z i)
        = ∑ x ∈ Finset.Icc 1 B,∑ y ∈ mt d B k,∑ z ∈ Finset.Icc 1 B,
          (Q p i * Q i i ^ (x - 1)) * cw Q i y * (Q (d - k) i * Q i i ^ (z - 1)) :=
          Finset.sum_congr rfl (fun hh hhm => Finset.sum_congr rfl (fun w hw =>
            Finset.sum_congr rfl (fun g hgm => key hh hhm w hw g hgm)))
      _ = (∑ x ∈ Finset.Icc 1 B,Q p i * Q i i ^ (x - 1)) * (∑ y ∈ mt d B k,cw Q i y) *
          (∑ z ∈ Finset.Icc 1 B,Q (d - k) i * Q i i ^ (z - 1)) := by
          simp only [← Finset.mul_sum,← Finset.sum_mul]
      _ = Q p i * Mbar Q d B (k + 1) := by
          rw [e1,e2,sum_mt Q k (by omega) i]
          show _ = Q p i * (Q (d - k) i * Q i (d - k) * Gs (Q i i) B ^ 2 * Mbar Q d B k)
          ring
noncomputable def kap (d :ℕ) (c0 :ℝ) (cl :ℕ → ℝ) (u :List ℕ) :ℝ :=
  if d ∈ u.dropLast then cl (u.getLastD 0) else c0
noncomputable def Pbar (Q :ℕ → ℕ → ℝ) (d B :ℕ) (c0 :ℝ) (cl :ℕ → ℝ) :ℕ → ℝ
  | 0 => c0 + cl d * (Q d d * Gs (Q d d) B)
  | k + 1 => Gs (Q (d - (k + 1)) (d - (k + 1))) B * Q (d - (k + 1)) (d - k) * Pbar Q d B c0 cl k +
      cl (d - (k + 1)) * Mbar Q d B (k + 1)
lemma kap_nonneg {c0 :ℝ} {cl :ℕ → ℝ} (hc0 :0 ≤ c0) (hcl : ∀ j,0 ≤ cl j) (u :List ℕ) :
    0 ≤ kap d c0 cl u := by
  unfold kap; split_ifs
  · exact hcl _
  · exact hc0
lemma kap_rep_append {c0 :ℝ} {cl :ℕ → ℝ} {i :ℕ} (hid :i ≠ d) (h :ℕ) {w :List ℕ}
    (hw :w ≠ []) :kap d c0 cl (List.replicate h i ++ w) = kap d c0 cl w := by
  unfold kap
  rw [List.dropLast_append_of_ne_nil hw]
  have h1 :d ∈ List.replicate h i ++ w.dropLast ↔ d ∈ w.dropLast := by
    rw [List.mem_append,List.mem_replicate]
    constructor
    · rintro (⟨_,h'⟩ | h')
      · exact absurd h'.symm hid
      · exact h'
    · exact fun h' => Or.inr h'
  have h2 :(List.replicate h i ++ w).getLastD 0 = w.getLastD 0 := by
    rw [List.getLastD_eq_getLast?,List.getLastD_eq_getLast?,List.getLast?_append_of_ne_nil _ hw]
  simp only [h1,h2]
lemma kap_rep (c0 :ℝ) (cl :ℕ → ℝ) (c :ℕ) (hc :2 ≤ c) :
    kap d c0 cl (List.replicate c d) = cl d := by
  unfold kap
  have :d ∈ (List.replicate c d).dropLast := by
    rw [List.dropLast_replicate,List.mem_replicate]; omega
  rw [if_pos this,getLastD_rep c 0 (by omega)]
lemma kap_single (c0 :ℝ) (cl :ℕ → ℝ) :kap d c0 cl (List.replicate 1 d) = c0 := by
  unfold kap; simp
lemma sum_Icc_split (f :ℕ → ℝ) (hB :1 ≤ B) :
    ∑ c ∈ Finset.Icc 1 B,f c = f 1 + ∑ c ∈ Finset.Icc 2 B,f c := by
  have :Finset.Icc 1 B = insert 1 (Finset.Icc 2 B) := by
    ext c; simp only [Finset.mem_insert,Finset.mem_Icc]; omega
  rw [this,Finset.sum_insert (by simp)]
lemma sum_Icc2_pow_le {r :ℝ} (hr :0 ≤ r) (B :ℕ) :
    ∑ c ∈ Finset.Icc 2 B,r ^ (c - 1) ≤ r * Gs r B := by
  unfold Gs
  rw [Finset.mul_sum]
  have : ∑ c ∈ Finset.Icc 2 B,r ^ (c - 1) = ∑ j ∈ Finset.range (B - 1),r * r ^ j := by
    rw [← Finset.Ico_add_one_right_eq_Icc,Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr (by congr 1) (fun j _ => ?_)
    rw [← pow_succ']
    congr 1
    omega
  rw [this]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro j; simp only [Finset.mem_range]; omega
  · intro j _ _; exact mul_nonneg hr (pow_nonneg hr j)
lemma sum_pr (Q :ℕ → ℕ → ℝ) (hQ : ∀ i j,0 ≤ Q i j) {c0 :ℝ} {cl :ℕ → ℝ} (hc0 :0 ≤ c0)
    (hcl : ∀ j,0 ≤ cl j) : ∀ k,k < d → ∀ p,
    ∑ u ∈ pr d B k,cw Q p u * kap d c0 cl u ≤ Q p (d - k) * Pbar Q d B c0 cl k
  | 0,_,p => by
    simp only [pr]
    rw [Finset.sum_image rep_inj_on]
    have hP0 :Pbar Q d B c0 cl 0 = c0 + cl d * (Q d d * Gs (Q d d) B) := rfl
    rw [hP0,Nat.sub_zero]
    rcases Nat.eq_zero_or_pos B with hB | hB
    · subst hB
      have hI :Finset.Icc 1 0 = (∅ :Finset ℕ) := by simp
      rw [hI,Finset.sum_empty]
      have :Gs (Q d d) 0 = 0 := by simp [Gs]
      rw [this,mul_zero,mul_zero,add_zero]
      exact mul_nonneg (hQ p d) hc0
    have h2 : ∑ c ∈ Finset.Icc 2 B,cw Q p (List.replicate c d) * kap d c0 cl (List.replicate c d) =
        Q p d * cl d * ∑ c ∈ Finset.Icc 2 B,Q d d ^ (c - 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun c hc => ?_)
      rw [Finset.mem_Icc] at hc
      rw [cw_block Q p d c (by omega),kap_rep c0 cl c hc.1]
      ring
    have h1 :cw Q p (List.replicate 1 d) * kap d c0 cl (List.replicate 1 d) = Q p d * c0 := by
      rw [kap_single,cw_block Q p d 1 le_rfl]; simp
    rw [sum_Icc_split _ hB,h1,h2]
    have := sum_Icc2_pow_le (hQ d d) B
    have h3 :0 ≤ Q p d * cl d := mul_nonneg (hQ p d) (hcl d)
    have h4 := mul_le_mul_of_nonneg_left this h3
    have e :Q p d * (c0 + cl d * (Q d d * Gs (Q d d) B)) =
        Q p d * c0 + Q p d * cl d * (Q d d * Gs (Q d d) B) := by ring
    rw [e]
    linarith
  | k + 1,hk,p => by
    set i := d - (k + 1) with hi
    have hF0 : ∀ u,0 ≤ cw Q p u * kap d c0 cl u :=
      fun u => mul_nonneg (qZ137 hQ p u) (kap_nonneg hc0 hcl u)
    have hG :0 ≤ Gs (Q i i) B := Finset.sum_nonneg (fun j _ => pow_nonneg (hQ i i) j)
    have hmt : ∑ u ∈ mt d B (k + 1),cw Q p u * kap d c0 cl u =
        cl i * (Q p i * Mbar Q d B (k + 1)) := by
      rw [← sum_mt Q (k + 1) hk p,Finset.mul_sum]
      refine Finset.sum_congr rfl (fun u hu => ?_)
      obtain ⟨-,-,-,hlast,-⟩ := mt_props (k + 1) hk u hu
      have hdu :d ∈ u.dropLast := by
        simp only [mt,Finset.mem_image,Finset.mem_product,Finset.mem_Icc] at hu
        obtain ⟨⟨⟨hh,w⟩,g⟩,⟨⟨_,hw⟩,hg1,_⟩,rfl⟩ := hu
        dsimp only at hg1 hw ⊢
        obtain ⟨g',rfl⟩ : ∃ g',g = g' + 1 := ⟨g - 1,by omega⟩
        rw [List.replicate_succ',← List.append_assoc,List.dropLast_concat]
        have := (mt_props k (by omega) w hw).2.2.2.2.1
        simp [this]
      unfold kap
      rw [if_pos hdu,getLastD_of_getLast? hlast]
      ring
    have himg : ∑ u ∈ (Finset.Icc 1 B ×ˢ pr d B k).image
          (fun x => List.replicate x.1 (d - (k + 1)) ++ x.2),cw Q p u * kap d c0 cl u ≤
        Q p i * Gs (Q i i) B * ∑ w ∈ pr d B k,cw Q i w * kap d c0 cl w := by
      refine (Finset.sum_image_le_of_nonneg (fun u _ => hF0 u)).trans (le_of_eq ?_)
      rw [Finset.sum_product]
      rw [show Q p i * Gs (Q i i) B = ∑ x ∈ Finset.Icc 1 B,Q p i * Q i i ^ (x - 1) by
        rw [← Finset.mul_sum,sum_Icc_pow],Finset.sum_mul]
      refine Finset.sum_congr rfl (fun hh hhm => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun w hw => ?_)
      have hwne := pr_ne_nil k (by omega) w hw
      dsimp only
      rw [kap_rep_append (by omega) hh hwne,cw_append,getLastD_rep hh p
        (Finset.mem_Icc.mp hhm).1,cw_block Q p i hh (Finset.mem_Icc.mp hhm).1]
      ring
    have hIH := sum_pr Q hQ hc0 hcl k (by omega) i
    have h0 :0 ≤ Q p i * Gs (Q i i) B := mul_nonneg (hQ p i) hG
    have hunion : ∑ u ∈ pr d B (k + 1),cw Q p u * kap d c0 cl u ≤
        ∑ u ∈ (Finset.Icc 1 B ×ˢ pr d B k).image
          (fun x => List.replicate x.1 (d - (k + 1)) ++ x.2),cw Q p u * kap d c0 cl u +
        ∑ u ∈ mt d B (k + 1),cw Q p u * kap d c0 cl u := by
      simp only [pr]
      rw [← Finset.sum_union_inter]
      have :0 ≤ ∑ u ∈ (Finset.Icc 1 B ×ˢ pr d B k).image
          (fun x => List.replicate x.1 (d - (k + 1)) ++ x.2) ∩ mt d B (k + 1),
          cw Q p u * kap d c0 cl u := Finset.sum_nonneg (fun u _ => hF0 u)
      linarith
    have hfin :Q p i * Gs (Q i i) B * ∑ w ∈ pr d B k,cw Q i w * kap d c0 cl w +
        cl i * (Q p i * Mbar Q d B (k + 1)) ≤ Q p i * Pbar Q d B c0 cl (k + 1) := by
      have e :Q p i * Pbar Q d B c0 cl (k + 1) = Q p i * Gs (Q i i) B *
          (Q i (d - k) * Pbar Q d B c0 cl k) + cl i * (Q p i * Mbar Q d B (k + 1)) := by
        show Q p i * (Gs (Q i i) B * Q i (d - k) * Pbar Q d B c0 cl k +
          cl i * Mbar Q d B (k + 1)) = _
        ring
      rw [e]
      have := mul_le_mul_of_nonneg_left hIH h0
      linarith
    linarith
end words
end OM32
open scoped BigOperators
namespace OM32
lemma vstep_stepOK : ∀ l :List ℕ,vstep l → stepOK l
  | [],_ => trivial
  | [_],_ => trivial
  | _ :: y :: r,h => ⟨h.1.1,vstep_stepOK (y :: r) h.2⟩
lemma vstep_right : ∀ (l1 l2 :List ℕ),vstep (l1 ++ l2) → vstep l2
  | [],_,h => h
  | [_],[],_ => trivial
  | [_],_ :: _,h => h.2
  | _ :: y :: r,l2,h => vstep_right (y :: r) l2 h.2
lemma vstep_left : ∀ (l1 l2 :List ℕ),vstep (l1 ++ l2) → vstep l1
  | [],_,_ => trivial
  | [_],_,_ => trivial
  | _ :: y :: r,l2,h => ⟨h.1,vstep_left (y :: r) l2 h.2⟩
lemma vstep_join : ∀ (l1 :List ℕ) (x :ℕ) (l2 :List ℕ),l1 ≠ [] → vstep (l1 ++ x :: l2) →
    x ≤ l1.getLastD 0 + 1 ∧ l1.getLastD 0 ≤ x + 1
  | [],_,_,h,_ => absurd rfl h
  | [y],x,l2,_,h => by
    have := h.1
    simpa using this
  | y :: z :: r,x,l2,_,h => by
    have := vstep_join (z :: r) x l2 (by simp) h.2
    have e :(y :: z :: r).getLastD 0 = (z :: r).getLastD 0 := by simp
    rw [e]; exact this
lemma ups_append_ge : ∀ (l1 l2 :List ℕ),ups l1 + ups l2 ≤ ups (l1 ++ l2)
  | [],l2 => by simp
  | [_],[] => by simp
  | [x],y :: r => by
    show 0 + ups (y :: r) ≤ ups (x :: y :: r)
    rw [qZ109]; omega
  | x :: y :: r,l2 => by
    have := ups_append_ge (y :: r) l2
    show ups (x :: y :: r) + ups l2 ≤ ups (x :: y :: (r ++ l2))
    rw [qZ109,qZ109]
    simp only [List.cons_append] at this
    omega
lemma ups_rep_append (x y :ℕ) (t :List ℕ) : ∀ h :ℕ,
    ups (List.replicate (h + 1) x ++ y :: t) = (if y = x + 1 then 1 else 0) + ups (y :: t)
  | 0 => by simp [qZ109]
  | h + 1 => by
    have e2 :List.replicate (h + 1 + 1) x ++ y :: t = x :: (List.replicate (h + 1) x ++ y :: t) := by
      rw [List.replicate_succ]; rfl
    have e3 :List.replicate (h + 1) x ++ y :: t = x :: (List.replicate h x ++ y :: t) := by
      rw [List.replicate_succ]; rfl
    rw [e2,e3,qZ109,← e3,ups_rep_append x y t h]
    simp
lemma split_head (x :ℕ) : ∀ u :List ℕ,u.head? = some x →
    ∃ h r,u = List.replicate (h + 1) x ++ r ∧ r.head? ≠ some x
  | [],hu => by simp at hu
  | y :: t,hu => by
    simp only [List.head?_cons,Option.some.injEq] at hu
    subst hu
    by_cases ht :t.head? = some y
    · obtain ⟨h,r,rfl,hr⟩ := split_head y t ht
      exact ⟨h + 1,r,by simp [List.replicate_succ],hr⟩
    · exact ⟨0,t,by simp,ht⟩
lemma first_split (x :ℕ) : ∀ r :List ℕ,x ∈ r → ∃ w t,r = w ++ x :: t ∧ x ∉ w
  | [],h => by simp at h
  | y :: s,h => by
    by_cases hy :y = x
    · exact ⟨[],s,by simp [hy],by simp⟩
    · have hs :x ∈ s := by
        rcases List.mem_cons.mp h with h' | h'
        · exact absurd h'.symm hy
        · exact h'
      obtain ⟨w,t,rfl,hw⟩ := first_split x s hs
      exact ⟨y :: w,t,by simp,by simp [hw,Ne.symm hy]⟩
lemma getLast?_eq_getLastD {w :List ℕ} (hw :w ≠ []) :w.getLast? = some (w.getLastD 0) := by
  rw [List.getLastD_eq_getLast?,List.getLast?_eq_some_getLast hw]; rfl
lemma getLastD_mem {w :List ℕ} (hw :w ≠ []) :w.getLastD 0 ∈ w :=
  List.mem_of_getLast? (getLast?_eq_getLastD hw)
theorem coverage {d B :ℕ} : ∀ k,k < d → ∀ u :List ℕ,u ≠ [] →
    (∀ y ∈ u,d - k ≤ y ∧ y ≤ d) → u.head? = some (d - k) → vstep u → d ∈ u → ups u ≤ k →
    u.length ≤ B → u ∈ pr d B k ∧ (u.getLast? = some (d - k) → u ∈ mt d B k)
  | 0,_,u,hne,hlet,_,_,_,_,hlen => by
    have hrep :u = List.replicate u.length d :=
      List.eq_replicate_iff.mpr ⟨rfl,fun y hy => by have := hlet y hy; omega⟩
    have hmem :u ∈ mt d B 0 := by
      simp only [mt,Finset.mem_image,Finset.mem_Icc]
      refine ⟨u.length,⟨?_,hlen⟩,hrep.symm⟩
      cases u with
      | nil => exact absurd rfl hne
      | cons _ _ => simp
    exact ⟨hmem,fun _ => hmem⟩
  | k + 1,hk,u,hne,hlet,hhead,hv,hdu,hups,hlen => by
    set i := d - (k + 1) with hi
    have hi1 :d - k = i + 1 := by omega
    obtain ⟨h,r,hur,hr⟩ := split_head i u hhead
    have hrne :r ≠ [] := by
      intro h'
      rw [h',List.append_nil] at hur
      rw [hur,List.mem_replicate] at hdu
      omega
    obtain ⟨y,t,rfl⟩ : ∃ y t,r = y :: t := by
      cases r with
      | nil => exact absurd rfl hrne
      | cons y t => exact ⟨y,t,rfl⟩
    have hrlet : ∀ z ∈ y :: t,z ∈ u := fun z hz => by rw [hur]; exact List.mem_append_right _ hz
    have hy1 := hlet y (hrlet y (by simp))
    have hyi :y ≠ i := fun h' => hr (by rw [h']; rfl)
    have hv' :vstep (List.replicate (h + 1) i ++ y :: t) := hur ▸ hv
    have hjoin := vstep_join (List.replicate (h + 1) i) y t (by simp) hv'
    rw [getLastD_rep (h + 1) 0 (by omega)] at hjoin
    have hy :y = i + 1 := by omega
    have hupsu :ups u = 1 + ups (y :: t) := by rw [hur,ups_rep_append,if_pos hy]
    have hvr :vstep (y :: t) := vstep_right _ _ hv'
    have hdr :d ∈ y :: t := by
      rw [hur,List.mem_append,List.mem_replicate] at hdu
      rcases hdu with ⟨_,h'⟩ | h'
      · omega
      · exact h'
    have hlu := congrArg List.length hur
    simp only [List.length_append,List.length_replicate,List.length_cons] at hlu
    have hhB :h + 1 ≤ B := by omega
    by_cases hir :i ∈ y :: t
    · obtain ⟨w,t',hwt,hiw⟩ := first_split i (y :: t) hir
      have hwne :w ≠ [] := by
        intro h'
        rw [h',List.nil_append] at hwt
        simp only [List.cons.injEq] at hwt
        omega
      have hlwt := congrArg List.length hwt
      simp only [List.length_append,List.length_cons] at hlwt
      have hwlet : ∀ z ∈ w,d - k ≤ z ∧ z ≤ d := by
        intro z hz
        have := hlet z (hrlet z (by rw [hwt]; exact List.mem_append_left _ hz))
        have hzi :z ≠ i := fun h' => hiw (h' ▸ hz)
        omega
      have hwhead :w.head? = some (d - k) := by
        cases w with
        | nil => exact absurd rfl hwne
        | cons w0 w' =>
          simp only [List.cons_append,List.cons.injEq] at hwt
          rw [List.head?_cons,← hwt.1,hy,hi1]
      have hvwt :vstep (w ++ i :: t') := hwt ▸ hvr
      have hvw :vstep w := vstep_left w (i :: t') hvwt
      have hwj := vstep_join w i t' hwne hvwt
      have hwlast :w.getLast? = some (d - k) := by
        rw [getLast?_eq_getLastD hwne]
        have := hwlet _ (getLastD_mem hwne)
        congr 1
        omega
      have hups_split :ups w + ups (i :: t') ≤ ups (y :: t) := by
        rw [hwt]; exact ups_append_ge w (i :: t')
      have hsit :stepOK (i :: t') := vstep_stepOK _ (vstep_right w _ hvwt)
      have hdw :d ∈ w := by
        by_contra hdw
        have hd2 :d ∈ i :: t' := by
          rw [hwt,List.mem_append] at hdr
          rcases hdr with h' | h'
          · exact absurd h' hdw
          · exact h'
        have := ups_ge_of_mem i t' hsit d hd2
        omega
      have hupsw :k ≤ ups w := by
        obtain ⟨w0,w',rfl⟩ : ∃ w0 w',w = w0 :: w' := by
          cases w with
          | nil => exact absurd rfl hwne
          | cons w0 w' => exact ⟨w0,w',rfl⟩
        have hw0 :w0 = d - k := by simpa using hwhead
        have := ups_ge_of_mem w0 w' (vstep_stepOK _ hvw) d hdw
        omega
      have ht' :t' = List.replicate t'.length i := by
        rw [List.eq_replicate_iff]
        refine ⟨rfl,fun z hz => ?_⟩
        have h1 := ups_ge_of_mem i t' hsit z (by simp [hz])
        have h2 := hlet z (hrlet z (by rw [hwt]; simp [hz]))
        omega
      have hIH := coverage (B := B) k (by omega) w hwne hwlet hwhead hvw hdw (by omega) (by omega)
      have hwm :w ∈ mt d B k := hIH.2 hwlast
      have hum :u ∈ mt d B (k + 1) := by
        simp only [mt,Finset.mem_image,Finset.mem_product,Finset.mem_Icc]
        refine ⟨⟨⟨h + 1,w⟩,t'.length + 1⟩,⟨⟨⟨show 1 ≤ h + 1 by omega,hhB⟩,hwm⟩,
          show 1 ≤ t'.length + 1 by omega,show t'.length + 1 ≤ B by omega⟩,?_⟩
        rw [← hi]
        conv_rhs => rw [hur,hwt,ht']
        simp [List.replicate_succ,List.append_assoc]
      exact ⟨by simp only [pr,Finset.mem_union]; exact Or.inr hum,fun _ => hum⟩
    · have hrlet' : ∀ z ∈ y :: t,d - k ≤ z ∧ z ≤ d := by
        intro z hz
        have := hlet z (hrlet z hz)
        have hzi :z ≠ i := fun h' => hir (h' ▸ hz)
        omega
      have hIH := coverage (B := B) k (by omega) (y :: t) (by simp) hrlet' (by simp [hy,hi1]) hvr hdr
        (by omega) (by simp only [List.length_cons]; omega)
      refine ⟨?_,fun hlast => ?_⟩
      · simp only [pr,Finset.mem_union,Finset.mem_image,Finset.mem_product,Finset.mem_Icc]
        refine Or.inl ⟨⟨h + 1,y :: t⟩,⟨⟨show 1 ≤ h + 1 by omega,hhB⟩,hIH.1⟩,?_⟩
        rw [← hi]; exact hur.symm
      · exfalso
        rw [hur,List.getLast?_append_of_ne_nil _ (by simp)] at hlast
        exact hir (List.mem_of_getLast? hlast)
theorem cover_S {d n :ℕ} (hd :1 ≤ d) (u :List ℕ) (hne :u ≠ []) (hlet : ∀ y ∈ u,y ≠ 0 ∧ y ≤ d)
    (hlen :u.length ≤ n) (hv :vstep (0 :: u)) (hdu :d ∈ u) (hups :ups (0 :: u) ≤ d) :
    u ∈ pr d n (d - 1) := by
  obtain ⟨y,t,rfl⟩ : ∃ y t,u = y :: t := by
    cases u with
    | nil => exact absurd rfl hne
    | cons y t => exact ⟨y,t,rfl⟩
  have hy1 :y = 1 := by
    have := hv.1.1
    have := (hlet y (by simp)).1
    omega
  subst hy1
  rw [qZ109,if_pos rfl] at hups
  exact (coverage (d - 1) (by omega) (1 :: t) (by simp)
    (fun z hz => by have := hlet z hz; omega) (by simp; omega) hv.2 hdu (by omega) hlen).1
end OM32
open scoped BigOperators
namespace OM32
open OMA.S_arxiv_2609_27836
def tk (P :ℕ → ℕ → ℝ) (φ :ℕ → ℝ) :ℕ → ℕ → ℝ := fun x y => P x y * φ y
lemma cw_tilt (P :ℕ → ℕ → ℝ) (φ :ℕ → ℝ) : ∀ (p :ℕ) (u :List ℕ),
    cw P p u * (u.map φ).prod = cw (tk P φ) p u
  | p,[] => by simp
  | p,y :: r => by
    rw [cw_cons,cw_cons,List.map_cons,List.prod_cons,← cw_tilt P φ y r]
    simp only [tk]
    ring
lemma prod_map_sq (xs :ℕ → ℝ) : ∀ u :List ℕ,
    (u.map (fun y => xs y ^ 2)).prod = (u.map xs).prod ^ 2
  | [] => by simp
  | y :: r => by
    rw [List.map_cons,List.prod_cons,prod_map_sq xs r,List.map_cons,List.prod_cons]; ring
lemma prod_map_smul (ϑ :ℝ) (φ :ℕ → ℝ) : ∀ u :List ℕ,
    (u.map (fun y => ϑ * φ y)).prod = ϑ ^ u.length * (u.map φ).prod
  | [] => by simp
  | y :: r => by
    rw [List.map_cons,List.prod_cons,prod_map_smul ϑ φ r,List.map_cons,List.prod_cons,
      List.length_cons,pow_succ]
    ring
section sums
variable {d N :ℕ} {a e h :ℝ} {xs :ℕ → ℝ}
noncomputable def clx (xs :ℕ → ℝ) (j :ℕ) :ℝ := (xs j - 1) ^ 2 / xs j ^ 2
lemma clx_nonneg (xs :ℕ → ℝ) (j :ℕ) :0 ≤ clx xs j := by unfold clx; positivity
lemma Dsq_le (hxs : ∀ i,1 ≤ xs i) {ϑ :ℝ} (hϑ :1 ≤ ϑ) {u :List ℕ} (hu :u ≠ []) :
    (fL d N xs u.dropLast - fL d N xs u) ^ 2 ≤
      kap d 1 (clx xs) u * (u.map (fun y => xs y ^ 2)).prod +
      (ϑ ^ (N + 1))⁻¹ * (u.map (fun y => ϑ * xs y ^ 2)).prod := by
  have hprod :(u.map xs).prod = (u.dropLast.map xs).prod * xs (u.getLastD 0) := prod_dropLast xs hu
  set u' := u.dropLast with hu'
  set j := u.getLastD 0 with hj
  have hX' :0 < (u'.map xs).prod := List.prod_pos (fun x hx => by
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx; linarith [hxs y])
  have hxj :1 ≤ xs j := hxs j
  set X := (u'.map xs).prod with hX
  have hz :(u.map (fun y => xs y ^ 2)).prod = (X * xs j) ^ 2 := by rw [prod_map_sq,hprod]
  have hϑ0 :0 < ϑ := by linarith
  have hθprod :(u.map (fun y => ϑ * xs y ^ 2)).prod = ϑ ^ u.length * (X * xs j) ^ 2 := by
    rw [prod_map_smul,hz]
  have hsecond :0 ≤ (ϑ ^ (N + 1))⁻¹ * (u.map (fun y => ϑ * xs y ^ 2)).prod := by
    rw [hθprod]; positivity
  have hfu :fL d N xs u = 0 ∨ fL d N xs u = X * xs j := by
    unfold fL; split_ifs
    · right; exact hprod
    · left; rfl
  by_cases hdu' :d ∈ u'
  · have hk :kap d 1 (clx xs) u = (xs j - 1) ^ 2 / xs j ^ 2 := by
      unfold kap clx; rw [if_pos hdu']
    rw [hk,hz]
    have hxj0 :0 < xs j := by linarith
    by_cases hbox : ∀ i ∈ Finset.Icc 1 d,u.count i ≤ N
    · have hbox' : ∀ i ∈ Finset.Icc 1 d,u'.count i ≤ N := fun i hi =>
        le_trans ((List.dropLast_sublist u).count_le i) (hbox i hi)
      have e1 :fL d N xs u = X * xs j := by
        unfold fL; rw [if_pos ⟨hbox,List.mem_of_mem_dropLast hdu'⟩,hprod]
      have e2 :fL d N xs u' = X := by unfold fL; rw [if_pos ⟨hbox',hdu'⟩]
      rw [e1,e2]
      have :(X - X * xs j) ^ 2 = (xs j - 1) ^ 2 / xs j ^ 2 * (X * xs j) ^ 2 := by
        field_simp; ring
      rw [this]; linarith
    · have e1 :fL d N xs u = 0 := by unfold fL; rw [if_neg (fun h' => hbox h'.1)]
      rw [e1,sub_zero]
      push_neg at hbox
      obtain ⟨i,_,hcnt⟩ := hbox
      have hlen :N + 1 ≤ u.length := le_trans hcnt List.count_le_length
      have hfu' :fL d N xs u' = 0 ∨ fL d N xs u' = X := by
        unfold fL; split_ifs
        · right; rfl
        · left; rfl
      have hfirst :0 ≤ (xs j - 1) ^ 2 / xs j ^ 2 * (X * xs j) ^ 2 := by positivity
      rcases hfu' with h0 | h1
      · rw [h0]
        have :(0 :ℝ) ^ 2 = 0 := by norm_num
        rw [this]; linarith
      · rw [h1,hθprod]
        have hϑ1 :1 ≤ (ϑ ^ (N + 1))⁻¹ * ϑ ^ u.length := by
          rw [inv_mul_eq_div,le_div_iff₀ (by positivity),one_mul]
          exact pow_le_pow_right₀ hϑ hlen
        have hx2 :X ^ 2 ≤ (X * xs j) ^ 2 := by
          have :X ^ 2 * 1 ≤ X ^ 2 * xs j ^ 2 :=
            mul_le_mul_of_nonneg_left (one_le_pow₀ hxj) (sq_nonneg X)
          nlinarith
        have :(X * xs j) ^ 2 ≤ (ϑ ^ (N + 1))⁻¹ * (ϑ ^ u.length * (X * xs j) ^ 2) := by
          rw [← mul_assoc]
          have := mul_le_mul_of_nonneg_right hϑ1 (sq_nonneg (X * xs j))
          linarith
        linarith
  · have hk :kap d 1 (clx xs) u = 1 := by unfold kap; rw [if_neg hdu']
    rw [hk,hz,qZ166 hdu',zero_sub,neg_sq,one_mul]
    rcases hfu with h0 | h1
    · rw [h0]
      have :(0 :ℝ) ^ 2 = 0 := by norm_num
      rw [this]; positivity
    · rw [h1]; linarith
lemma Pn_tk_nonneg (hp :Prm a e h) {φ :ℕ → ℝ} (hφ : ∀ i,0 ≤ φ i) (i j :ℕ) :
    0 ≤ tk (Pn d a e h) φ i j := mul_nonneg (hp.P0 i j) (hφ j)
theorem energy_main (hp :Prm a e h) (hd :1 ≤ d) (hxs : ∀ i,1 ≤ xs i) {ϑ :ℝ} (hϑ :1 ≤ ϑ)
    (n :ℕ) :
    ∑ u ∈ pr d n (d - 1),Gu d N a e h xs u ≤
      tk (Pn d a e h) (fun y => xs y ^ 2) 0 1 *
          Pbar (tk (Pn d a e h) (fun y => xs y ^ 2)) d n 1 (clx xs) (d - 1) +
        (ϑ ^ (N + 1))⁻¹ * (tk (Pn d a e h) (fun y => ϑ * xs y ^ 2) 0 1 *
          Pbar (tk (Pn d a e h) (fun y => ϑ * xs y ^ 2)) d n 1 (fun _ => 1) (d - 1)) := by
  set Q := tk (Pn d a e h) (fun y => xs y ^ 2) with hQ
  set Q' := tk (Pn d a e h) (fun y => ϑ * xs y ^ 2) with hQ'
  have hz0 : ∀ i,0 ≤ xs i ^ 2 := fun i => sq_nonneg _
  have hϑz0 : ∀ i,0 ≤ ϑ * xs i ^ 2 := fun i => mul_nonneg (by linarith) (sq_nonneg _)
  have hQ0 : ∀ i j,0 ≤ Q i j := Pn_tk_nonneg hp hz0
  have hQ'0 : ∀ i j,0 ≤ Q' i j := Pn_tk_nonneg hp hϑz0
  have hd1 :d - (d - 1) = 1 := by omega
  have hS1 := sum_pr (d := d) (B := n) Q hQ0 zero_le_one (clx_nonneg xs) (d - 1) (by omega) 0
  have hS2 := sum_pr (d := d) (B := n) Q' hQ'0 zero_le_one (fun _ => zero_le_one) (d - 1) (by omega) 0
  rw [hd1] at hS1 hS2
  have hk1 : ∀ u,kap d 1 (fun _ => (1 :ℝ)) u = 1 := by
    intro u; unfold kap; split_ifs <;> rfl
  simp only [hk1,mul_one] at hS2
  have hpt : ∀ u ∈ pr d n (d - 1),Gu d N a e h xs u ≤
      cw Q 0 u * kap d 1 (clx xs) u + (ϑ ^ (N + 1))⁻¹ * cw Q' 0 u := by
    intro u hu
    have hne := pr_ne_nil (d - 1) (by omega) u hu
    have hD := Dsq_le (d := d) (N := N) hxs hϑ hne
    have hc := qZ137 (hp.P0 (d := d) (a := a) (e := e) (h := h)) 0 u
    unfold Gu
    calc cw (Pn d a e h) 0 u * (fL d N xs u.dropLast - fL d N xs u) ^ 2
        ≤ cw (Pn d a e h) 0 u * (kap d 1 (clx xs) u * (u.map (fun y => xs y ^ 2)).prod +
            (ϑ ^ (N + 1))⁻¹ * (u.map (fun y => ϑ * xs y ^ 2)).prod) :=
          mul_le_mul_of_nonneg_left hD hc
      _ = (cw (Pn d a e h) 0 u * (u.map (fun y => xs y ^ 2)).prod) * kap d 1 (clx xs) u +
            (ϑ ^ (N + 1))⁻¹ * (cw (Pn d a e h) 0 u * (u.map (fun y => ϑ * xs y ^ 2)).prod) := by
          ring
      _ = cw Q 0 u * kap d 1 (clx xs) u + (ϑ ^ (N + 1))⁻¹ * cw Q' 0 u := by
          rw [cw_tilt,cw_tilt]
  calc ∑ u ∈ pr d n (d - 1),Gu d N a e h xs u
      ≤ ∑ u ∈ pr d n (d - 1),(cw Q 0 u * kap d 1 (clx xs) u + (ϑ ^ (N + 1))⁻¹ * cw Q' 0 u) :=
        Finset.sum_le_sum hpt
    _ = ∑ u ∈ pr d n (d - 1),cw Q 0 u * kap d 1 (clx xs) u +
          (ϑ ^ (N + 1))⁻¹ * ∑ u ∈ pr d n (d - 1),cw Q' 0 u := by
        rw [Finset.sum_add_distrib,Finset.mul_sum]
    _ ≤ _ := by
        have hinv :0 ≤ (ϑ ^ (N + 1))⁻¹ := by positivity
        have := mul_le_mul_of_nonneg_left hS2 hinv
        linarith
theorem var_main (hd :1 ≤ d) (hxs0 :xs 0 = 1) {B :ℕ} (hBN :2 * B ≤ N) :
    ∑ u ∈ mt d B (d - 1),cw (Pn d a e h) 0 u * fL d N xs u ^ 2 =
      tk (Pn d a e h) (fun y => xs y ^ 2) 0 1 * Mbar (tk (Pn d a e h) (fun y => xs y ^ 2)) d B (d - 1) := by
  have hd1 :d - (d - 1) = 1 := by omega
  have hs := sum_mt (d := d) (B := B) (tk (Pn d a e h) (fun y => xs y ^ 2)) (d - 1) (by omega) 0
  rw [hd1] at hs
  rw [← hs]
  refine Finset.sum_congr rfl (fun u hu => ?_)
  obtain ⟨_,_,_,_,hdu,_,hcnt⟩ := mt_props (d - 1) (by omega) u hu
  have hf :fL d N xs u = (u.map xs).prod := by
    unfold fL
    rw [if_pos ⟨fun i _ => le_trans (hcnt i) hBN,hdu⟩]
  rw [hf,← prod_map_sq,cw_tilt]
theorem ratio_le (hp :Prm a e h) (hd :1 ≤ d) {δ :ℝ} (hδ :0 < δ) (heδ :e = δ ^ 2)
    (hgap :0 < a - (d + 1) * δ) {n :ℕ} (f :Counts (d + 1) → ℝ) {Ve Ee :ℝ} (hV :0 < Ve)
    (hVle :Ve ≤ windowVariance n (PM d a e h) (piv d a e h) f)
    (hEle :windowEnergy n (PM d a e h) (piv d a e h) f ≤ Ee) :
    (n :ℝ) * projectedGap n (PM d a e h) (piv d a e h) / baseGap (PM d a e h) (piv d a e h) ≤
      n * Ee / (Ve * (a - (d + 1) * δ)) := by
  have hVpos :0 < windowVariance n (PM d a e h) (piv d a e h) f := lt_of_lt_of_le hV hVle
  have hpw : ∀ w :Fin (n + 1) → Fin (d + 1),0 ≤ pathWeight (PM d a e h) (piv d a e h) w := by
    intro w
    unfold pathWeight
    exact mul_nonneg (piv_pos hp.ha hp.he hp.hh _).le
      (Finset.prod_nonneg (fun i _ => hp.P0 _ _))
  have hEn : ∀ g :Counts (d + 1) → ℝ,0 ≤ windowEnergy n (PM d a e h) (piv d a e h) g := by
    intro g
    unfold windowEnergy
    exact div_nonneg (Finset.sum_nonneg (fun w _ => mul_nonneg (hpw w) (sq_nonneg _))) two_pos.le
  have hpg :projectedGap n (PM d a e h) (piv d a e h) ≤
      windowEnergy n (PM d a e h) (piv d a e h) f / windowVariance n (PM d a e h) (piv d a e h) f := by
    unfold projectedGap
    rw [if_pos ⟨f,hVpos⟩]
    apply csInf_le
    · refine ⟨0,fun r hr => ?_⟩
      obtain ⟨g,hg,rfl⟩ := hr
      exact div_nonneg (hEn g) hg.le
    · exact ⟨f,hVpos,rfl⟩
  have hpg0 :0 ≤ projectedGap n (PM d a e h) (piv d a e h) := by
    unfold projectedGap
    rw [if_pos ⟨f,hVpos⟩]
    refine le_csInf ?_ ?_
    · exact ⟨_,f,hVpos,rfl⟩
    rintro r ⟨g,hg,rfl⟩
    exact div_nonneg (hEn g) hg.le
  have hbg := baseGap_ge hd hp.ha hp.ha1 hp.he hp.hh hp.hh1 hp.hae δ hδ heδ hgap.le
  have hEe :0 ≤ Ee := le_trans (hEn f) hEle
  have hq :windowEnergy n (PM d a e h) (piv d a e h) f / windowVariance n (PM d a e h) (piv d a e h) f ≤
      Ee / Ve := div_le_div₀ hEe hEle hV hVle
  have hn0 :(0 :ℝ) ≤ n := Nat.cast_nonneg n
  calc (n :ℝ) * projectedGap n (PM d a e h) (piv d a e h) / baseGap (PM d a e h) (piv d a e h)
      ≤ (n :ℝ) * projectedGap n (PM d a e h) (piv d a e h) / (a - (d + 1) * δ) :=
        div_le_div_of_nonneg_left (mul_nonneg hn0 hpg0) hgap hbg
    _ ≤ (n :ℝ) * (Ee / Ve) / (a - (d + 1) * δ) := by
        apply div_le_div_of_nonneg_right _ hgap.le
        exact mul_le_mul_of_nonneg_left (hpg.trans hq) hn0
    _ = n * Ee / (Ve * (a - (d + 1) * δ)) := by
        field_simp
end sums
end OM32
open scoped BigOperators Topology
namespace OM32
open OMA.S_arxiv_2609_27836 Filter
noncomputable def MM (a :ℝ) (z G :ℕ → ℝ) (d :ℕ) :ℕ → ℝ
  | 0 => G d
  | k + 1 => a * z (d - (k + 1)) * z (d - k) * G (d - (k + 1)) ^ 2 * MM a z G d k
noncomputable def PP (a :ℝ) (z G cl :ℕ → ℝ) (d :ℕ) :ℕ → ℝ
  | 0 => 1 + cl d * ((1 - a) * z d * G d)
  | k + 1 => G (d - (k + 1)) * z (d - k) * PP a z G cl d k + cl (d - (k + 1)) * MM a z G d (k + 1)
noncomputable def Ge (a e :ℝ) (z :ℕ → ℝ) (d B :ℕ) (i :ℕ) :ℝ :=
  Gs ((1 - a - (if i = d then 0 else e)) * z i) B
noncomputable def Ginf (a :ℝ) (z :ℕ → ℝ) (i :ℕ) :ℝ := (1 - (1 - a) * z i)⁻¹
section rec
variable {d :ℕ} {a e h :ℝ}
lemma Mbar_eq (hd :1 ≤ d) (z :ℕ → ℝ) (B :ℕ) : ∀ k,k < d →
    Mbar (tk (Pn d a e h) z) d B k = e ^ k * MM a z (Ge a e z d B) d k
  | 0,_ => by
    rw [Mbar,MM]
    unfold Ge tk
    rw [if_pos rfl,Pn_diag_d hd,pow_zero,one_mul,sub_zero]
  | k + 1,hk => by
    have ih := Mbar_eq hd z B k (by omega)
    rw [Mbar,MM,ih]
    obtain ⟨i,hi⟩ : ∃ i,i = d - (k + 1) := ⟨_,rfl⟩
    have hdk :d - k = i + 1 := by omega
    have hi1 :1 ≤ i := by omega
    have hid :i < d := by omega
    have hne :i ≠ d := by omega
    rw [← hi,hdk]
    unfold tk Ge
    rw [if_neg hne,Pn_down,Pn_up hi1 hid,Pn_diag_lt hi1 hid]
    ring
lemma Pbar_eq (hd :1 ≤ d) (z cl :ℕ → ℝ) (B :ℕ) : ∀ k,k < d →
    Pbar (tk (Pn d a e h) z) d B 1 cl k = e ^ k * PP a z (Ge a e z d B) cl d k
  | 0,_ => by
    rw [Pbar,PP]
    unfold Ge tk
    rw [if_pos rfl,Pn_diag_d hd,pow_zero,one_mul,sub_zero]
  | k + 1,hk => by
    have ih := Pbar_eq hd z cl B k (by omega)
    have hm := Mbar_eq (a := a) (e := e) (h := h) hd z B (k + 1) hk
    rw [Pbar,PP,ih,hm]
    obtain ⟨i,hi⟩ : ∃ i,i = d - (k + 1) := ⟨_,rfl⟩
    have hdk :d - k = i + 1 := by omega
    have hi1 :1 ≤ i := by omega
    have hid :i < d := by omega
    have hne :i ≠ d := by omega
    rw [← hi,hdk]
    unfold tk Ge
    rw [if_neg hne,Pn_up hi1 hid,Pn_diag_lt hi1 hid]
    ring
end rec
section mono
variable {d :ℕ} {a :ℝ} {z G G' cl :ℕ → ℝ}
lemma MM_nonneg (ha :0 ≤ a) (hz : ∀ i,0 ≤ z i) (hG : ∀ i,0 ≤ G i) :
    ∀ k,0 ≤ MM a z G d k
  | 0 => hG d
  | k + 1 => by
    rw [MM]
    have := MM_nonneg ha hz hG k
    have := hz (d - (k + 1)); have := hz (d - k)
    positivity
lemma MM_pos (ha :0 < a) (hz : ∀ i,0 < z i) (hG : ∀ i,0 < G i) :
    ∀ k,0 < MM a z G d k
  | 0 => hG d
  | k + 1 => by
    rw [MM]
    have := MM_pos ha hz hG k
    have := hz (d - (k + 1)); have := hz (d - k); have := hG (d - (k + 1))
    positivity
lemma MM_mono (ha :0 ≤ a) (hz : ∀ i,0 ≤ z i) (hG : ∀ i,0 ≤ G i) (hGG : ∀ i,G i ≤ G' i) :
    ∀ k,MM a z G d k ≤ MM a z G' d k
  | 0 => hGG d
  | k + 1 => by
    rw [MM,MM]
    have ih := MM_mono ha hz hG hGG k
    have h0 := MM_nonneg (d := d) ha hz hG k
    have hc :0 ≤ a * z (d - (k + 1)) * z (d - k) :=
      mul_nonneg (mul_nonneg ha (hz _)) (hz _)
    have hsq :G (d - (k + 1)) ^ 2 ≤ G' (d - (k + 1)) ^ 2 :=
      pow_le_pow_left₀ (hG _) (hGG _) 2
    have h1 :a * z (d - (k + 1)) * z (d - k) * G (d - (k + 1)) ^ 2 ≤
        a * z (d - (k + 1)) * z (d - k) * G' (d - (k + 1)) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq hc
    exact mul_le_mul h1 ih h0 (le_trans (mul_nonneg hc (sq_nonneg _)) h1)
lemma PP_nonneg (ha :0 ≤ a) (ha1 :a ≤ 1) (hz : ∀ i,0 ≤ z i) (hG : ∀ i,0 ≤ G i)
    (hcl : ∀ i,0 ≤ cl i) : ∀ k,0 ≤ PP a z G cl d k
  | 0 => by
    rw [PP]
    have :0 ≤ cl d * ((1 - a) * z d * G d) :=
      mul_nonneg (hcl d) (mul_nonneg (mul_nonneg (by linarith) (hz d)) (hG d))
    linarith
  | k + 1 => by
    rw [PP]
    have := PP_nonneg ha ha1 hz hG hcl k
    have := MM_nonneg (d := d) ha hz hG (k + 1)
    have := hcl (d - (k + 1)); have := hz (d - k); have := hG (d - (k + 1))
    positivity
lemma PP_mono (ha :0 ≤ a) (ha1 :a ≤ 1) (hz : ∀ i,0 ≤ z i) (hG : ∀ i,0 ≤ G i)
    (hGG : ∀ i,G i ≤ G' i) (hcl : ∀ i,0 ≤ cl i) : ∀ k,PP a z G cl d k ≤ PP a z G' cl d k
  | 0 => by
    rw [PP,PP]
    have :0 ≤ cl d * ((1 - a) * z d) := mul_nonneg (hcl d) (mul_nonneg (by linarith) (hz d))
    have := mul_le_mul_of_nonneg_left (hGG d) this
    nlinarith
  | k + 1 => by
    rw [PP,PP]
    have ih := PP_mono ha ha1 hz hG hGG hcl k
    have hP0 := PP_nonneg (d := d) ha ha1 hz hG hcl k
    have hM := MM_mono (d := d) ha hz hG hGG (k + 1)
    have h1 :G (d - (k + 1)) * z (d - k) ≤ G' (d - (k + 1)) * z (d - k) :=
      mul_le_mul_of_nonneg_right (hGG _) (hz _)
    have h2 :G (d - (k + 1)) * z (d - k) * PP a z G cl d k ≤
        G' (d - (k + 1)) * z (d - k) * PP a z G' cl d k :=
      mul_le_mul h1 ih hP0 (le_trans (mul_nonneg (hG _) (hz _)) h1)
    have h3 := mul_le_mul_of_nonneg_left hM (hcl (d - (k + 1)))
    linarith
end mono
lemma Gs_nonneg {r :ℝ} (hr :0 ≤ r) (B :ℕ) :0 ≤ Gs r B :=
  Finset.sum_nonneg (fun j _ => pow_nonneg hr j)
lemma Gs_mono {r r' :ℝ} (hr :0 ≤ r) (hrr :r ≤ r') (B :ℕ) :Gs r B ≤ Gs r' B :=
  Finset.sum_le_sum (fun j _ => pow_le_pow_left₀ hr hrr j)
lemma Gs_le_inv {r :ℝ} (hr :0 ≤ r) (hr1 :r < 1) (B :ℕ) :Gs r B ≤ (1 - r)⁻¹ :=
  sum_le_hasSum (Finset.range B) (fun j _ => pow_nonneg hr j) (hasSum_geometric_of_lt_one hr hr1)
lemma Gs_tendsto {r :ℝ} (hr :0 ≤ r) (hr1 :r < 1) :
    Tendsto (fun B => Gs r B) atTop (𝓝 (1 - r)⁻¹) :=
  (hasSum_geometric_of_lt_one hr hr1).tendsto_sum_nat
lemma Gs_cont (B :ℕ) :Continuous (fun r :ℝ => Gs r B) := by
  unfold Gs
  exact continuous_finsetSum _ (fun j _ => continuous_pow j)
lemma Ge_nonneg {a e :ℝ} {z :ℕ → ℝ} (hz : ∀ i,0 ≤ z i) (hae :a + e ≤ 1) (he :0 ≤ e)
    (d B i :ℕ) :0 ≤ Ge a e z d B i := by
  unfold Ge
  apply Gs_nonneg
  apply mul_nonneg _ (hz i)
  split_ifs <;> linarith
lemma Ge_le_Ginf {a e :ℝ} {z :ℕ → ℝ} (hz : ∀ i,0 ≤ z i) (hae :a + e ≤ 1) (he :0 ≤ e)
    (hr : ∀ i,(1 - a) * z i < 1) (d B i :ℕ) :Ge a e z d B i ≤ Ginf a z i := by
  unfold Ge Ginf
  have h0 :0 ≤ (1 - a - (if i = d then 0 else e)) * z i := by
    apply mul_nonneg _ (hz i); split_ifs <;> linarith
  have h1 :(1 - a - (if i = d then 0 else e)) * z i ≤ (1 - a) * z i := by
    apply mul_le_mul_of_nonneg_right _ (hz i); split_ifs <;> linarith
  exact (Gs_mono h0 h1 B).trans (Gs_le_inv (h0.trans h1) (hr i) B)
lemma Ginf_pos {a :ℝ} {z :ℕ → ℝ} (hr : ∀ i,(1 - a) * z i < 1) (i :ℕ) :0 < Ginf a z i := by
  unfold Ginf; have := hr i; apply inv_pos.mpr; linarith
lemma Ge_tendsto {a :ℝ} {z :ℕ → ℝ} (hz : ∀ i,0 ≤ z i) (ha1 :a ≤ 1)
    (hr : ∀ i,(1 - a) * z i < 1) (d i :ℕ) :
    Tendsto (fun B => Ge a 0 z d B i) atTop (𝓝 (Ginf a z i)) := by
  unfold Ge Ginf
  have :(1 - a - (if i = d then (0 :ℝ) else 0)) = 1 - a := by split_ifs <;> ring
  rw [this]
  exact Gs_tendsto (mul_nonneg (by linarith) (hz i)) (hr i)
lemma Ge_cont {a :ℝ} {z :ℕ → ℝ} (d B i :ℕ) :
    Continuous (fun t :ℝ => Ge a (t ^ 2) z d B i) := by
  by_cases hi :i = d
  · simp only [Ge,if_pos hi]; exact continuous_const
  · simp only [Ge,if_neg hi]; exact (Gs_cont B).comp (by fun_prop)
section lim
variable {d :ℕ} {a :ℝ} {z :ℕ → ℝ}
lemma MM_tendsto {β :Type*} {l :Filter β} {G :β → ℕ → ℝ} {G0 :ℕ → ℝ}
    (hG : ∀ i,Tendsto (fun b => G b i) l (𝓝 (G0 i))) :
    ∀ k,Tendsto (fun b => MM a z (G b) d k) l (𝓝 (MM a z G0 d k))
  | 0 => hG d
  | k + 1 => by
    simp only [MM]
    exact (tendsto_const_nhds.mul ((hG _).pow 2)).mul (MM_tendsto hG k)
lemma MM_cont {G :ℝ → ℕ → ℝ} (hG : ∀ i,Continuous (fun t => G t i)) :
    ∀ k,Continuous (fun t => MM a z (G t) d k)
  | 0 => hG d
  | k + 1 => by
    simp only [MM]
    exact (continuous_const.mul ((hG _).pow 2)).mul (MM_cont hG k)
end lim
noncomputable def gg (ρ θ :ℝ) :ℕ → ℝ
  | 0 => 1 / (1 + ρ) ^ 2 + 2 * ρ ^ 2 * θ
  | k + 1 => (gg ρ θ k * (1 - 2 * ρ ^ 2 * upperBound k - ρ ^ 2 * (1 - ρ ^ 2) * upperBound k ^ 2) +
      upperBound k ^ 2) / (1 + (1 - ρ ^ 2) * upperBound k) ^ 2
lemma upperBound_succ (k :ℕ) :upperBound (k + 1) = upperBound k * (1 - upperBound k) := rfl
lemma qZ139 : ∀ k,0 ≤ upperBound k ∧ upperBound k ≤ 1 / 4
  | 0 => by
    have :upperBound 0 = 1 / 4 := rfl
    rw [this]; norm_num
  | k + 1 => by
    obtain ⟨h0,h1⟩ := qZ139 k
    rw [upperBound_succ]
    constructor
    · apply mul_nonneg h0; linarith
    · nlinarith [sq_nonneg (upperBound k - 1 / 2)]
noncomputable def xv (ρ θ :ℝ) (d i :ℕ) :ℝ :=
  if i = 0 then 1 else if i = d then 1 / ρ - θ * (1 - ρ ^ 2) ^ 2
  else 1 + (1 - ρ ^ 2) * upperBound (d - 1 - i)
lemma gg_cont (θ :ℝ) : ∀ k,ContinuousAt (fun ρ => gg ρ θ k) 1
  | 0 => by
    simp only [gg]
    have h1 :ContinuousAt (fun ρ :ℝ => (1 + ρ) ^ 2) 1 := by fun_prop
    have h2 :ContinuousAt (fun ρ :ℝ => 1 / (1 + ρ) ^ 2) 1 :=
      continuousAt_const.div h1 (by norm_num)
    exact h2.add (by fun_prop)
  | k + 1 => by
    simp only [gg]
    have ih := gg_cont θ k
    have hn :ContinuousAt (fun ρ :ℝ => gg ρ θ k * (1 - 2 * ρ ^ 2 * upperBound k -
        ρ ^ 2 * (1 - ρ ^ 2) * upperBound k ^ 2) + upperBound k ^ 2) 1 :=
      (ih.mul (by fun_prop)).add continuousAt_const
    have hd :ContinuousAt (fun ρ :ℝ => (1 + (1 - ρ ^ 2) * upperBound k) ^ 2) 1 := by fun_prop
    exact hn.div hd (by norm_num)
lemma gg_one {θ :ℝ} (hθ :0 ≤ θ) : ∀ k,gg 1 θ k ≤ upperBound k + 2 * θ
  | 0 => by
    have :upperBound 0 = 1 / 4 := rfl
    simp only [gg,this]; norm_num
  | k + 1 => by
    have ih := gg_one hθ k
    obtain ⟨h0,h1⟩ := qZ139 k
    have e :gg 1 θ (k + 1) = gg 1 θ k * (1 - 2 * upperBound k) + upperBound k ^ 2 := by
      simp only [gg]; ring
    rw [e,upperBound_succ]
    have hy :0 ≤ 1 - 2 * upperBound k := by linarith
    have := mul_le_mul_of_nonneg_right ih hy
    nlinarith
lemma exists_rho {θ :ℝ} (hθ :0 < θ) (k :ℕ) :
    ∃ ρ :ℝ,1 / 2 ≤ ρ ∧ ρ < 1 ∧ gg ρ θ k < upperBound k + 3 * θ := by
  have h1 := gg_one hθ.le k
  have hev : ∀ᶠ ρ in 𝓝 (1 :ℝ),gg ρ θ k < upperBound k + 3 * θ :=
    (gg_cont θ k).eventually (Iio_mem_nhds (by linarith))
  obtain ⟨ε,hε,hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨max (1 / 2) (1 - ε / 2),le_max_left _ _,?_,hball ?_⟩
  · apply max_lt (by norm_num); linarith
  · rw [Real.dist_eq,abs_lt]
    constructor
    · have := le_max_right (1 / 2 :ℝ) (1 - ε / 2); linarith
    · have :max (1 / 2 :ℝ) (1 - ε / 2) < 1 := max_lt (by norm_num) (by linarith)
      linarith
lemma exists_small {f :ℝ → ℝ} (hf :ContinuousAt f 0) (h0 :0 < f 0) {η :ℝ} (hη :0 < η) :
    ∃ t,0 < t ∧ t < η ∧ 0 < f t := by
  have hev : ∀ᶠ t in 𝓝 (0 :ℝ),0 < f t := hf.eventually (Ioi_mem_nhds h0)
  obtain ⟨ε,hε,hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨min η ε / 2,by positivity,?_,hball ?_⟩
  · have := min_le_left η ε; linarith
  · rw [Real.dist_eq,sub_zero,abs_of_pos (by positivity)]
    have := min_le_right η ε; linarith
section ident
variable {d :ℕ} {ρ θ :ℝ} {xs :ℕ → ℝ}
lemma PP_eq (hρ :0 < ρ) (hρ1 :ρ ≤ 1) (hd :1 ≤ d)
    (hxd :xs d = 1 / ρ - θ * (1 - ρ ^ 2) ^ 2)
    (hxi : ∀ i,1 ≤ i → i < d → xs i = 1 + (1 - ρ ^ 2) * upperBound (d - 1 - i))
    (hx0 : ∀ i,xs i ≠ 0) (hr : ∀ i,(1 - (1 - ρ ^ 2)) * xs i ^ 2 ≠ 1) :
    ∀ k,k < d →
      PP (1 - ρ ^ 2) (fun i => xs i ^ 2) (Ginf (1 - ρ ^ 2) (fun i => xs i ^ 2)) (clx xs) d k =
        (1 - ρ ^ 2) ^ 2 * gg ρ θ k * MM (1 - ρ ^ 2) (fun i => xs i ^ 2)
          (Ginf (1 - ρ ^ 2) (fun i => xs i ^ 2)) d k
  | 0,_ => by
    rw [PP,MM,gg]
    beta_reduce
    have hne :1 - (1 - (1 - ρ ^ 2)) * xs d ^ 2 ≠ 0 := fun h0 => hr d (by linarith)
    have hG :Ginf (1 - ρ ^ 2) (fun i => xs i ^ 2) d * (1 - (1 - (1 - ρ ^ 2)) * xs d ^ 2) = 1 :=
      inv_mul_cancel₀ hne
    have hcl :clx xs d * xs d ^ 2 = (xs d - 1) ^ 2 := by
      unfold clx; rw [div_mul_cancel₀ _ (pow_ne_zero 2 (hx0 d))]
    have key :1 - (1 - (1 - ρ ^ 2)) * xs d ^ 2 + (1 - (1 - ρ ^ 2)) * (xs d - 1) ^ 2 =
        (1 - ρ ^ 2) ^ 2 * (1 / (1 + ρ) ^ 2 + 2 * ρ ^ 2 * θ) := by
      rw [hxd]
      have h1 :(1 + ρ) ≠ 0 := by linarith
      have h2 :ρ ≠ 0 := hρ.ne'
      field_simp
      ring
    linear_combination (-1 :ℝ) * hG +
      (1 - (1 - ρ ^ 2)) * Ginf (1 - ρ ^ 2) (fun i => xs i ^ 2) d * hcl +
      Ginf (1 - ρ ^ 2) (fun i => xs i ^ 2) d * key
  | k + 1,hk => by
    have ih := PP_eq hρ hρ1 hd hxd hxi hx0 hr k (by omega)
    rw [PP,ih,MM,gg]
    beta_reduce
    obtain ⟨i,hi⟩ : ∃ i,i = d - (k + 1) := ⟨_,rfl⟩
    rw [← hi]
    have hi1 :1 ≤ i := by omega
    have hid :i < d := by omega
    have hdi :d - 1 - i = k := by omega
    obtain ⟨hy0,hy1⟩ := qZ139 k
    have hx :xs i = 1 + (1 - ρ ^ 2) * upperBound k := by rw [hxi i hi1 hid,hdi]
    have ha0 :0 ≤ 1 - ρ ^ 2 := by nlinarith
    have hpos :0 < 1 + (1 - ρ ^ 2) * upperBound k := by
      have := mul_nonneg ha0 hy0; linarith
    have hne :1 - (1 - (1 - ρ ^ 2)) * xs i ^ 2 ≠ 0 := fun h0 => hr i (by linarith)
    have hG :Ginf (1 - ρ ^ 2) (fun i => xs i ^ 2) i *
        (1 - (1 - (1 - ρ ^ 2)) * (1 + (1 - ρ ^ 2) * upperBound k) ^ 2) = 1 := by
      rw [← hx]; exact inv_mul_cancel₀ hne
    have hcl :clx xs i * (1 + (1 - ρ ^ 2) * upperBound k) ^ 2 =
        ((1 - ρ ^ 2) * upperBound k) ^ 2 := by
      unfold clx; rw [← hx,div_mul_cancel₀ _ (pow_ne_zero 2 (hx0 i)),hx]; ring
    have hg' :(gg ρ θ k * (1 - 2 * ρ ^ 2 * upperBound k - ρ ^ 2 * (1 - ρ ^ 2) * upperBound k ^ 2) +
        upperBound k ^ 2) / (1 + (1 - ρ ^ 2) * upperBound k) ^ 2 *
          (1 + (1 - ρ ^ 2) * upperBound k) ^ 2 =
        gg ρ θ k * (1 - 2 * ρ ^ 2 * upperBound k - ρ ^ 2 * (1 - ρ ^ 2) * upperBound k ^ 2) +
          upperBound k ^ 2 :=
      div_mul_cancel₀ _ (pow_ne_zero 2 hpos.ne')
    rw [hx]
    linear_combination (-(1 - ρ ^ 2) ^ 2 * xs (d - k) ^ 2 * Ginf (1 - ρ ^ 2) (fun i => xs i ^ 2) i *
        MM (1 - ρ ^ 2) (fun i => xs i ^ 2) (Ginf (1 - ρ ^ 2) (fun i => xs i ^ 2)) d k * gg ρ θ k) * hG +
      ((1 - ρ ^ 2) * xs (d - k) ^ 2 * Ginf (1 - ρ ^ 2) (fun i => xs i ^ 2) i ^ 2 *
        MM (1 - ρ ^ 2) (fun i => xs i ^ 2) (Ginf (1 - ρ ^ 2) (fun i => xs i ^ 2)) d k) * hcl -
      ((1 - ρ ^ 2) ^ 3 * xs (d - k) ^ 2 * Ginf (1 - ρ ^ 2) (fun i => xs i ^ 2) i ^ 2 *
        MM (1 - ρ ^ 2) (fun i => xs i ^ 2) (Ginf (1 - ρ ^ 2) (fun i => xs i ^ 2)) d k) * hg'
end ident
end OM32
open scoped BigOperators Topology
namespace OM32
open OMA.S_arxiv_2609_27836 Filter
section cert
variable {d :ℕ} {a e h :ℝ}
lemma Zs_le (hp :Prm a e h) :Zs d a e h ≤ 1 + d * (h / a ^ d) := by
  unfold Zs
  rw [Fin.sum_univ_succ]
  have h1 : ∀ i :Fin d,nu a e h ((i.succ :Fin (d + 1)) :ℕ) ≤ h / a ^ d := fun i =>
    nu_le hp (by simp) (by simp [Fin.val_succ])
  have h2 := Finset.sum_le_sum (fun i (_ :i ∈ Finset.univ) => h1 i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h2
  have h0 :nu a e h ((0 :Fin (d + 1)) :ℕ) = 1 := by simp [nu]
  rw [h0]
  linarith
lemma inv_Zs_ge (hp :Prm a e h) :1 - d * (h / a ^ d) ≤ 1 / Zs d a e h := by
  have hZ := Zs_le (d := d) hp
  have hZ1 := Zs_ge_one (d := d) hp
  have hx :0 ≤ (d :ℝ) * (h / a ^ d) := by
    have := hp.hh.le; have := hp.ha.le; positivity
  rw [le_div_iff₀ (by linarith)]
  rcases le_or_gt 0 (1 - d * (h / a ^ d)) with h1 | h1
  · have := mul_le_mul_of_nonneg_left hZ h1
    nlinarith [sq_nonneg ((d :ℝ) * (h / a ^ d))]
  · have := mul_neg_of_neg_of_pos h1 (by linarith :(0 :ℝ) < Zs d a e h)
    linarith
noncomputable def Vb (d :ℕ) (a e h :ℝ) (xs :ℕ → ℝ) (B n :ℕ) :ℝ :=
  ((n :ℝ) - (((2 * d - 1) * B :ℕ) :ℝ)) * ((1 - h) ^ n * a * (1 - d * (h / a ^ d))) *
      (h * xs 1 ^ 2 * (e ^ (d - 1) * MM a (fun i => xs i ^ 2) (Ge a e (fun i => xs i ^ 2) d B) d (d - 1))) -
    ((d + 1 :ℝ) ^ (n + 1) * (h / a ^ d) * Xb d (2 * B) xs) ^ 2
noncomputable def CB (d :ℕ) (a :ℝ) (xs :ℕ → ℝ) (ϑ :ℝ) (B :ℕ) :ℝ :=
  PP a (fun i => xs i ^ 2) (Ginf a (fun i => xs i ^ 2)) (clx xs) d (d - 1) +
    (ϑ ^ (2 * B + 1))⁻¹ * ϑ *
      PP a (fun i => ϑ * xs i ^ 2) (Ginf a (fun i => ϑ * xs i ^ 2)) (fun _ => 1) d (d - 1)
noncomputable def Eb (d :ℕ) (a e h :ℝ) (xs :ℕ → ℝ) (ϑ :ℝ) (B n :ℕ) :ℝ :=
  h * xs 1 ^ 2 * (e ^ (d - 1) * CB d a xs ϑ B) +
    (d + 1 :ℝ) ^ (n + 1) * (h ^ 2 + h * e ^ d + h ^ 2 / a ^ d) * Xb d (2 * B) xs ^ 2
theorem ratio_cert (hp :Prm a e h) (hd :1 ≤ d) {δ :ℝ} (hδ :0 < δ) (heδ :e = δ ^ 2)
    (hgap :0 < a - (d + 1) * δ) {B n :ℕ} (hLn :(2 * d - 1) * B ≤ n) (hdN :d * (2 * B) < n)
    {xs :ℕ → ℝ} (hxs0 :xs 0 = 1) (hxs : ∀ i,1 ≤ xs i) {ϑ :ℝ} (hϑ :1 ≤ ϑ)
    (hr : ∀ i,(1 - a) * xs i ^ 2 < 1) (hr' : ∀ i,(1 - a) * (ϑ * xs i ^ 2) < 1)
    (hV :0 < Vb d a e h xs B n) :
    (n :ℝ) * projectedGap n (PM d a e h) (piv d a e h) / baseGap (PM d a e h) (piv d a e h) ≤
      n * Eb d a e h xs ϑ B n / (Vb d a e h xs B n * (a - (d + 1) * δ)) := by
  have hz0 : ∀ i,0 ≤ xs i ^ 2 := fun i => sq_nonneg _
  have hϑz0 : ∀ i,0 ≤ ϑ * xs i ^ 2 := fun i => mul_nonneg (by linarith) (sq_nonneg _)
  have he0 :0 ≤ e := hp.he.le
  have ha0 :0 ≤ a := hp.ha.le
  refine ratio_le hp hd hδ heδ hgap (fC d (2 * B) xs) hV ?_ ?_
  · rw [wvar_eq]
    have hU : ∀ u ∈ mt d B (d - 1),u ≠ [] ∧ (∀ y ∈ u,y ≠ 0 ∧ y ≤ d) ∧ u.getLastD 0 = 1 ∧
        u.length ≤ (2 * d - 1) * B := by
      intro u hu
      obtain ⟨hne,hlet,_,hlast,_,hlen,_⟩ := mt_props (d - 1) (by omega) u hu
      have h1 :d - (d - 1) = 1 := by omega
      rw [h1] at hlet hlast
      refine ⟨hne,fun y hy => ⟨by have := (hlet y hy).1; omega,(hlet y hy).2⟩,
        getLastD_of_getLast? hlast 0,?_⟩
      have h2 :2 * (d - 1) + 1 = 2 * d - 1 := by omega
      rw [h2] at hlen; exact hlen
    have hvl := variance_lower (N := 2 * B) hp hd hLn hxs0 hxs (mt d B (d - 1)) hU
    rw [var_main hd hxs0 (le_refl _),Mbar_eq hd _ B (d - 1) (by omega)] at hvl
    refine le_trans ?_ hvl
    have htk :tk (Pn d a e h) (fun y => xs y ^ 2) 0 1 = h * xs 1 ^ 2 := by
      unfold tk; rw [qZ231]
    rw [htk]
    unfold Vb
    have hM :0 ≤ h * xs 1 ^ 2 *
        (e ^ (d - 1) * MM a (fun i => xs i ^ 2) (Ge a e (fun i => xs i ^ 2) d B) d (d - 1)) := by
      have := MM_nonneg (d := d) ha0 hz0 (Ge_nonneg hz0 hp.hae he0 d B) (d - 1)
      have := hp.hh.le
      positivity
    have hL0 :(0 :ℝ) ≤ (n :ℝ) - (((2 * d - 1) * B :ℕ) :ℝ) := by
      have :(((2 * d - 1) * B :ℕ) :ℝ) ≤ n := by exact_mod_cast hLn
      linarith
    have hfac :(1 - h) ^ n * a * (1 - d * (h / a ^ d)) ≤ (1 - h) ^ n * a / Zs d a e h := by
      rw [div_eq_mul_one_div ((1 - h) ^ n * a)]
      apply mul_le_mul_of_nonneg_left (inv_Zs_ge (d := d) hp)
      exact mul_nonneg (pow_nonneg (by linarith [hp.hh1]) n) ha0
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac hL0) hM
    linarith
  · rw [wen_eq]
    have hE := energy_upper (N := 2 * B) hp hd hdN hxs0 hxs (pr d n (d - 1))
      (fun u hne hlet hlen hv hdu hups => cover_S hd u hne hlet hlen hv hdu hups)
    have hM := energy_main (N := 2 * B) hp hd hxs hϑ n
    rw [Pbar_eq hd _ _ n (d - 1) (by omega),Pbar_eq hd _ _ n (d - 1) (by omega)] at hM
    have htk :tk (Pn d a e h) (fun y => xs y ^ 2) 0 1 = h * xs 1 ^ 2 := by
      unfold tk; rw [qZ231]
    have htk' :tk (Pn d a e h) (fun y => ϑ * xs y ^ 2) 0 1 = h * (ϑ * xs 1 ^ 2) := by
      unfold tk; rw [qZ231]
    rw [htk,htk'] at hM
    have hP1 :PP a (fun y => xs y ^ 2) (Ge a e (fun y => xs y ^ 2) d n) (clx xs) d (d - 1) ≤
        PP a (fun i => xs i ^ 2) (Ginf a (fun i => xs i ^ 2)) (clx xs) d (d - 1) :=
      PP_mono ha0 hp.ha1 hz0 (Ge_nonneg hz0 hp.hae he0 d n) (Ge_le_Ginf hz0 hp.hae he0 hr d n)
        (clx_nonneg xs) _
    have hP2 :PP a (fun y => ϑ * xs y ^ 2) (Ge a e (fun y => ϑ * xs y ^ 2) d n) (fun _ => 1) d (d - 1) ≤
        PP a (fun i => ϑ * xs i ^ 2) (Ginf a (fun i => ϑ * xs i ^ 2)) (fun _ => 1) d (d - 1) :=
      PP_mono ha0 hp.ha1 hϑz0 (Ge_nonneg hϑz0 hp.hae he0 d n)
        (Ge_le_Ginf hϑz0 hp.hae he0 hr' d n) (fun _ => zero_le_one) _
    unfold Eb CB
    have hc1 :0 ≤ h * xs 1 ^ 2 * e ^ (d - 1) := by have := hp.hh.le; positivity
    have hϑ0 :0 < ϑ := by linarith
    have hinv :0 ≤ (ϑ ^ (2 * B + 1))⁻¹ := by positivity
    have k1 := mul_le_mul_of_nonneg_left hP1 hc1
    have k2 := mul_le_mul_of_nonneg_left hP2 (mul_nonneg (mul_nonneg hinv hϑ0.le) hc1)
    linarith
end cert
lemma r1_lt {ρ :ℝ} (hρ :1 / 2 ≤ ρ) (hρ1 :ρ < 1) :ρ ^ 2 * (1 + (1 - ρ ^ 2) / 4) ^ 2 < 1 := by
  have h0 :0 < ρ := by linarith
  have hw :ρ * (1 + (1 - ρ ^ 2) / 4) < 1 := by
    have :0 < (1 - ρ) * (4 - ρ - ρ ^ 2) := mul_pos (by linarith) (by nlinarith)
    nlinarith
  have hw0 :0 ≤ ρ * (1 + (1 - ρ ^ 2) / 4) := mul_nonneg h0.le (by nlinarith)
  calc ρ ^ 2 * (1 + (1 - ρ ^ 2) / 4) ^ 2 = (ρ * (1 + (1 - ρ ^ 2) / 4)) ^ 2 := by ring
    _ < 1 := by nlinarith
lemma r2_lt {ρ θ :ℝ} (hρ :1 / 2 ≤ ρ) (hρ1 :ρ < 1) (hθ0 :0 < θ) (hθ :θ ≤ 1 / 4) :
    (1 - ρ * θ * (1 - ρ ^ 2) ^ 2) ^ 2 < 1 := by
  have ha :0 < 1 - ρ ^ 2 := by nlinarith
  have ht0 :0 < ρ * θ * (1 - ρ ^ 2) ^ 2 := mul_pos (mul_pos (by linarith) hθ0) (pow_pos ha 2)
  have ht1 :ρ * θ * (1 - ρ ^ 2) ^ 2 < 2 := by
    have h1 :(1 - ρ ^ 2) ^ 2 ≤ 1 := by nlinarith
    have h2 :ρ * θ ≤ 1 := by nlinarith
    calc ρ * θ * (1 - ρ ^ 2) ^ 2 ≤ 1 * 1 := mul_le_mul h2 h1 (by positivity) (by norm_num)
      _ < 2 := by norm_num
  nlinarith
lemma xv_props {ρ θ :ℝ} (hρ :1 / 2 ≤ ρ) (hρ1 :ρ < 1) (hθ0 :0 < θ) (hθ :θ ≤ 1 / 4) (d i :ℕ) :
    1 ≤ xv ρ θ d i ∧ ρ ^ 2 * xv ρ θ d i ^ 2 ≤
      max (ρ ^ 2 * (1 + (1 - ρ ^ 2) / 4) ^ 2) ((1 - ρ * θ * (1 - ρ ^ 2) ^ 2) ^ 2) := by
  have hρ0 :0 < ρ := by linarith
  have ha0 :0 ≤ 1 - ρ ^ 2 := by nlinarith
  unfold xv
  split_ifs with h0 hdd
  · refine ⟨le_refl _,le_max_of_le_left ?_⟩
    have :1 ≤ (1 + (1 - ρ ^ 2) / 4) ^ 2 := one_le_pow₀ (by linarith)
    nlinarith
  · constructor
    · have h1 :θ * (1 - ρ) ≤ 1 / 8 := by nlinarith
      have h2 :(1 + ρ) ^ 2 * ρ ≤ 4 := by nlinarith
      have h3 :θ * (1 - ρ) * ((1 + ρ) ^ 2 * ρ) ≤ 1 / 2 := by
        have := mul_le_mul h1 h2 (by positivity) (by norm_num)
        linarith
      rw [le_sub_iff_add_le,le_div_iff₀ hρ0]
      have e1 :θ * (1 - ρ ^ 2) ^ 2 * ρ = (1 - ρ) * (θ * (1 - ρ) * ((1 + ρ) ^ 2 * ρ)) := by ring
      have := mul_le_mul_of_nonneg_left h3 (by linarith :(0 :ℝ) ≤ 1 - ρ)
      nlinarith
    · apply le_max_of_le_right
      have :ρ ^ 2 * (1 / ρ - θ * (1 - ρ ^ 2) ^ 2) ^ 2 = (1 - ρ * θ * (1 - ρ ^ 2) ^ 2) ^ 2 := by
        field_simp
      rw [this]
  · have hy := qZ139 (d - 1 - i)
    constructor
    · have := mul_nonneg ha0 hy.1; linarith
    · apply le_max_of_le_left
      have h1 :1 + (1 - ρ ^ 2) * upperBound (d - 1 - i) ≤ 1 + (1 - ρ ^ 2) / 4 := by
        have := mul_le_mul_of_nonneg_left hy.2 ha0; linarith
      have h0 :0 ≤ 1 + (1 - ρ ^ 2) * upperBound (d - 1 - i) := by
        have := mul_nonneg ha0 hy.1; linarith
      have := pow_le_pow_left₀ h0 h1 2
      exact mul_le_mul_of_nonneg_left this (sq_nonneg ρ)
lemma PP_eq' {d :ℕ} {ρ θ a :ℝ} {xs :ℕ → ℝ} (ha :a = 1 - ρ ^ 2) (hρ :0 < ρ) (hρ1 :ρ ≤ 1)
    (hd :1 ≤ d) (hxd :xs d = 1 / ρ - θ * a ^ 2)
    (hxi : ∀ i,1 ≤ i → i < d → xs i = 1 + a * upperBound (d - 1 - i))
    (hx0 : ∀ i,xs i ≠ 0) (hr : ∀ i,(1 - a) * xs i ^ 2 < 1) :
    PP a (fun i => xs i ^ 2) (Ginf a (fun i => xs i ^ 2)) (clx xs) d (d - 1) =
      a ^ 2 * gg ρ θ (d - 1) * MM a (fun i => xs i ^ 2) (Ginf a (fun i => xs i ^ 2)) d (d - 1) := by
  subst ha
  exact PP_eq hρ hρ1 hd hxd hxi hx0 (fun i => (hr i).ne) (d - 1) (by omega)
lemma h_step {n d :ℕ} (hd :1 ≤ d) {T g LR a e x1 Me C K X :ℝ}
    (ha :0 < a) (he :0 < e) (hg :0 < g) (hT :0 < T) (hC :0 ≤ C) (hx1 :0 ≤ x1) (hK :0 ≤ K)
    (_hX :0 ≤ X)
    (hF :0 < T * ((n :ℝ) - LR) * a * x1 * Me * g - n * (x1 * C + K * X ^ 2 * e)) :
    ∃ h :ℝ,0 < h ∧ h < 1 / 2 ∧
      0 < ((n :ℝ) - LR) * ((1 - h) ^ n * a * (1 - d * (h / a ^ d))) * (h * x1 * (e ^ (d - 1) * Me)) -
        (K * (h / a ^ d) * X) ^ 2 ∧
      n * (h * x1 * (e ^ (d - 1) * C) + K * (h ^ 2 + h * e ^ d + h ^ 2 / a ^ d) * X ^ 2) <
        T * ((((n :ℝ) - LR) * ((1 - h) ^ n * a * (1 - d * (h / a ^ d))) *
          (h * x1 * (e ^ (d - 1) * Me)) - (K * (h / a ^ d) * X) ^ 2) * g) := by
  have hc :ContinuousAt (fun t :ℝ => T * g * (((n :ℝ) - LR) * ((1 - t) ^ n * a *
      (1 - d * (t / a ^ d))) * (x1 * Me) - K ^ 2 * t * X ^ 2 / ((a ^ d) ^ 2 * e ^ (d - 1))) -
      n * (x1 * C + K * (t / e ^ (d - 1) + e + t / (a ^ d * e ^ (d - 1))) * X ^ 2)) 0 := by
    fun_prop
  have h0 :0 < (fun t :ℝ => T * g * (((n :ℝ) - LR) * ((1 - t) ^ n * a *
      (1 - d * (t / a ^ d))) * (x1 * Me) - K ^ 2 * t * X ^ 2 / ((a ^ d) ^ 2 * e ^ (d - 1))) -
      n * (x1 * C + K * (t / e ^ (d - 1) + e + t / (a ^ d * e ^ (d - 1))) * X ^ 2)) 0 := by
    beta_reduce
    convert hF using 1
    simp only [sub_zero,one_pow,zero_div,mul_zero,zero_mul,add_zero,zero_add,mul_one]
    ring
  obtain ⟨h,hh0,hh1,hH⟩ := exists_small hc h0 (by norm_num :(0 :ℝ) < 1 / 2)
  beta_reduce at hH
  set v := ((n :ℝ) - LR) * ((1 - h) ^ n * a * (1 - d * (h / a ^ d))) * (x1 * Me) -
    K ^ 2 * h * X ^ 2 / ((a ^ d) ^ 2 * e ^ (d - 1)) with hv
  set w := x1 * C + K * (h / e ^ (d - 1) + e + h / (a ^ d * e ^ (d - 1))) * X ^ 2 with hw
  have hw0 :0 ≤ w := by positivity
  have hv0 :0 < v := by
    by_contra hcon
    push_neg at hcon
    have :T * g * v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hcon
    have :0 ≤ (n :ℝ) * w := mul_nonneg (Nat.cast_nonneg _) hw0
    linarith
  have hed :0 < e ^ (d - 1) := pow_pos he _
  have had :0 < a ^ d := pow_pos ha _
  have hVeq :((n :ℝ) - LR) * ((1 - h) ^ n * a * (1 - d * (h / a ^ d))) *
      (h * x1 * (e ^ (d - 1) * Me)) - (K * (h / a ^ d) * X) ^ 2 = h * e ^ (d - 1) * v := by
    rw [hv]; field_simp
  have hEeq :h * x1 * (e ^ (d - 1) * C) + K * (h ^ 2 + h * e ^ d + h ^ 2 / a ^ d) * X ^ 2 =
      h * e ^ (d - 1) * w := by
    rw [hw]
    have hpow :e ^ d = e ^ (d - 1) * e := by rw [← pow_succ]; congr 1; omega
    rw [hpow]; field_simp
  refine ⟨h,hh0,hh1,?_,?_⟩
  · rw [hVeq]; positivity
  · rw [hVeq,hEeq]
    have hhe :0 < h * e ^ (d - 1) := by positivity
    have :(n :ℝ) * w < T * g * v := by linarith
    have := mul_lt_mul_of_pos_left this hhe
    nlinarith
theorem H2_main : ∀ m :ℕ,2 ≤ m → ∀ ε :ℝ,0 < ε →
    ∃ x ∈ normalizedRatios m,x < upperBound (m - 2) + ε := by
  intro m hm ε hε
  obtain ⟨d,rfl⟩ : ∃ d,m = d + 1 := ⟨m - 1,by omega⟩
  have hd :1 ≤ d := by omega
  rw [show d + 1 - 2 = d - 1 by omega]
  obtain ⟨hq0,hq1⟩ := qZ139 (d - 1)
  obtain ⟨T,hT⟩ : ∃ T :ℝ,T = upperBound (d - 1) + ε := ⟨_,rfl⟩
  have hT0 :0 < T := by linarith
  obtain ⟨θ,hθdef⟩ : ∃ θ :ℝ,θ = min (ε / 8) (1 / 4) := ⟨_,rfl⟩
  have hθ0 :0 < θ := by rw [hθdef]; positivity
  have hθ8 :θ ≤ ε / 8 := by rw [hθdef]; exact min_le_left _ _
  have hθ4 :θ ≤ 1 / 4 := by rw [hθdef]; exact min_le_right _ _
  obtain ⟨ρ,hρ2,hρ1,hgg⟩ := exists_rho hθ0 (d - 1)
  have hρ0 :0 < ρ := by linarith
  obtain ⟨a,ha⟩ : ∃ a :ℝ,a = 1 - ρ ^ 2 := ⟨_,rfl⟩
  have ha0 :0 < a := by rw [ha]; nlinarith
  have ha1 :a ≤ 1 := by rw [ha]; nlinarith
  have h1a :1 - a = ρ ^ 2 := by rw [ha]; ring
  obtain ⟨xs,hxsdef⟩ : ∃ xs :ℕ → ℝ,xs = xv ρ θ d := ⟨_,rfl⟩
  have hxp : ∀ i,1 ≤ xs i ∧ ρ ^ 2 * xs i ^ 2 ≤
      max (ρ ^ 2 * (1 + (1 - ρ ^ 2) / 4) ^ 2) ((1 - ρ * θ * (1 - ρ ^ 2) ^ 2) ^ 2) := fun i => by
    rw [hxsdef]; exact xv_props hρ2 hρ1 hθ0 hθ4 d i
  have hxs : ∀ i,1 ≤ xs i := fun i => (hxp i).1
  have hxs0 :xs 0 = 1 := by rw [hxsdef]; simp [xv]
  have hxsd :xs d = 1 / ρ - θ * a ^ 2 := by
    rw [hxsdef,ha]; simp [xv,show d ≠ 0 by omega]
  have hxsi : ∀ i,1 ≤ i → i < d → xs i = 1 + a * upperBound (d - 1 - i) := by
    intro i hi1 hid
    rw [hxsdef,ha]; simp [xv,show i ≠ 0 by omega,show i ≠ d by omega]
  have hx0 : ∀ i,xs i ≠ 0 := fun i => (lt_of_lt_of_le one_pos (hxs i)).ne'
  have hz0 : ∀ i,0 ≤ xs i ^ 2 := fun i => sq_nonneg _
  have hzp : ∀ i,0 < xs i ^ 2 := fun i => pow_pos (lt_of_lt_of_le one_pos (hxs i)) 2
  obtain ⟨rs,hrsdef⟩ : ∃ rs :ℝ,
      rs = max (ρ ^ 2 * (1 + (1 - ρ ^ 2) / 4) ^ 2) ((1 - ρ * θ * (1 - ρ ^ 2) ^ 2) ^ 2) := ⟨_,rfl⟩
  have hrs1 :rs < 1 := by rw [hrsdef]; exact max_lt (r1_lt hρ2 hρ1) (r2_lt hρ2 hρ1 hθ0 hθ4)
  have hrs0 :0 ≤ rs := by rw [hrsdef]; exact le_max_of_le_right (sq_nonneg _)
  have hsz : ∀ i,(1 - a) * xs i ^ 2 ≤ rs := fun i => by rw [h1a,hrsdef]; exact (hxp i).2
  obtain ⟨ϑ,hϑdef⟩ : ∃ ϑ :ℝ,ϑ = 2 / (1 + rs) := ⟨_,rfl⟩
  have hϑ1 :1 < ϑ := by rw [hϑdef,lt_div_iff₀ (by linarith)]; linarith
  have hϑ0 :0 < ϑ := by linarith
  have hϑr :ϑ * rs < 1 := by
    rw [hϑdef,div_mul_eq_mul_div,div_lt_one (by linarith)]; linarith
  have hr : ∀ i,(1 - a) * xs i ^ 2 < 1 := fun i => lt_of_le_of_lt (hsz i) hrs1
  have hr' : ∀ i,(1 - a) * (ϑ * xs i ^ 2) < 1 := fun i => by
    have := mul_le_mul_of_nonneg_left (hsz i) hϑ0.le
    calc (1 - a) * (ϑ * xs i ^ 2) = ϑ * ((1 - a) * xs i ^ 2) := by ring
      _ ≤ ϑ * rs := this
      _ < 1 := hϑr
  have hϑz0 : ∀ i,0 ≤ ϑ * xs i ^ 2 := fun i => mul_nonneg hϑ0.le (sq_nonneg _)
  have hPI := PP_eq' ha hρ0 hρ1.le hd hxsd hxsi hx0 hr
  have hMIpos :0 < MM a (fun i => xs i ^ 2) (Ginf a (fun i => xs i ^ 2)) d (d - 1) :=
    MM_pos ha0 hzp (Ginf_pos hr) _
  have hgT :gg ρ θ (d - 1) < T - θ := by linarith
  have hPIlt :PP a (fun i => xs i ^ 2) (Ginf a (fun i => xs i ^ 2)) (clx xs) d (d - 1) <
      (T - θ) * a ^ 2 * MM a (fun i => xs i ^ 2) (Ginf a (fun i => xs i ^ 2)) d (d - 1) := by
    rw [hPI]
    have := mul_lt_mul_of_pos_right hgT (mul_pos (pow_pos ha0 2) hMIpos)
    linarith
  have hlimB :Tendsto (fun B :ℕ => CB d a xs ϑ B) atTop
      (𝓝 (PP a (fun i => xs i ^ 2) (Ginf a (fun i => xs i ^ 2)) (clx xs) d (d - 1))) := by
    have h1 :Tendsto (fun B :ℕ => (ϑ ^ (2 * B + 1))⁻¹) atTop (𝓝 0) := by
      have hlt :ϑ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hϑ1
      have h0 :0 ≤ ϑ⁻¹ := inv_nonneg.mpr hϑ0.le
      have hg :Tendsto (fun B :ℕ => 2 * B + 1) atTop atTop :=
        tendsto_atTop_mono (fun B => by show B ≤ 2 * B + 1; omega) tendsto_id
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one h0 hlt).comp hg
      refine this.congr (fun B => ?_)
      simp [Function.comp_apply,inv_pow]
    have h2 := tendsto_const_nhds (x := PP a (fun i => xs i ^ 2) (Ginf a (fun i => xs i ^ 2))
      (clx xs) d (d - 1)) |>.add ((h1.mul_const ϑ).mul_const (PP a (fun i => ϑ * xs i ^ 2)
        (Ginf a (fun i => ϑ * xs i ^ 2)) (fun _ => 1) d (d - 1)))
    rw [zero_mul,zero_mul,add_zero] at h2
    exact h2
  have hlimM :Tendsto (fun B :ℕ => (T - θ) * a ^ 2 *
      MM a (fun i => xs i ^ 2) (Ge a 0 (fun i => xs i ^ 2) d B) d (d - 1)) atTop
      (𝓝 ((T - θ) * a ^ 2 * MM a (fun i => xs i ^ 2) (Ginf a (fun i => xs i ^ 2)) d (d - 1))) :=
    (MM_tendsto (G := fun B => Ge a 0 (fun i => xs i ^ 2) d B)
      (fun i => Ge_tendsto hz0 ha1 hr d i) (d - 1)).const_mul _
  obtain ⟨B,hBlt,hB1⟩ := ((hlimB.eventually_lt hlimM hPIlt).and (eventually_ge_atTop 1)).exists
  beta_reduce at hBlt
  obtain ⟨c,hc⟩ : ∃ c :ℕ,c = ⌈T / θ⌉₊ := ⟨_,rfl⟩
  obtain ⟨K,hK⟩ : ∃ K :ℕ,K = 2 * d * B + 1 := ⟨_,rfl⟩
  obtain ⟨n,hn⟩ : ∃ n :ℕ,n = K * (c + 1) := ⟨_,rfl⟩
  have hLK :(2 * d - 1) * B ≤ K := by
    have :(2 * d - 1) * B ≤ 2 * d * B := Nat.mul_le_mul_right B (by omega)
    omega
  have hKn :K ≤ n := by rw [hn]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hLn :(2 * d - 1) * B ≤ n := le_trans hLK hKn
  have hdN :d * (2 * B) < n := by
    have :d * (2 * B) = 2 * d * B := by ring
    omega
  have hn2 :2 ≤ n := by
    have :1 ≤ d * B := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    have :2 * d * B = 2 * (d * B) := by ring
    omega
  have hnL :(n :ℝ) * (T - θ) ≤ T * ((n :ℝ) - (((2 * d - 1) * B :ℕ) :ℝ)) := by
    have hTθ :T ≤ θ * c := by
      have := Nat.le_ceil (T / θ)
      rw [← hc,div_le_iff₀ hθ0] at this
      linarith
    have hLK' :(((2 * d - 1) * B :ℕ) :ℝ) ≤ (K :ℝ) := by exact_mod_cast hLK
    have hnc :(n :ℝ) = (K :ℝ) * ((c :ℝ) + 1) := by rw [hn]; push_cast; ring
    have hK0 :(0 :ℝ) ≤ K := Nat.cast_nonneg _
    have h1 :T * (((2 * d - 1) * B :ℕ) :ℝ) ≤ T * K := mul_le_mul_of_nonneg_left hLK' hT0.le
    have h2 :T * K ≤ θ * c * K := mul_le_mul_of_nonneg_right hTθ hK0
    have h3 :0 ≤ θ * K := mul_nonneg hθ0.le hK0
    rw [hnc]
    linarith
  have hCB0 :0 ≤ CB d a xs ϑ B := by
    unfold CB
    have := PP_nonneg (d := d) ha0.le ha1 hz0 (fun i => (Ginf_pos hr i).le) (clx_nonneg xs) (d - 1)
    have := PP_nonneg (d := d) ha0.le ha1 hϑz0 (fun i => (Ginf_pos hr' i).le)
      (fun _ => zero_le_one) (d - 1)
    positivity
  have hFc :ContinuousAt (fun t :ℝ => T * ((n :ℝ) - (((2 * d - 1) * B :ℕ) :ℝ)) * a * xs 1 ^ 2 *
      MM a (fun i => xs i ^ 2) (Ge a (t ^ 2) (fun i => xs i ^ 2) d B) d (d - 1) *
        (a - (d + 1) * t) -
      n * (xs 1 ^ 2 * CB d a xs ϑ B + (d + 1 :ℝ) ^ (n + 1) * Xb d (2 * B) xs ^ 2 * t ^ 2)) 0 := by
    have hM :Continuous (fun t :ℝ =>
        MM a (fun i => xs i ^ 2) (Ge a (t ^ 2) (fun i => xs i ^ 2) d B) d (d - 1)) :=
      MM_cont (G := fun t => Ge a (t ^ 2) (fun i => xs i ^ 2) d B) (fun i => Ge_cont d B i) (d - 1)
    apply Continuous.continuousAt
    exact ((continuous_const.mul hM).mul (by fun_prop)).sub (by fun_prop)
  have hF0 :0 < (fun t :ℝ => T * ((n :ℝ) - (((2 * d - 1) * B :ℕ) :ℝ)) * a * xs 1 ^ 2 *
      MM a (fun i => xs i ^ 2) (Ge a (t ^ 2) (fun i => xs i ^ 2) d B) d (d - 1) *
        (a - (d + 1) * t) -
      n * (xs 1 ^ 2 * CB d a xs ϑ B + (d + 1 :ℝ) ^ (n + 1) * Xb d (2 * B) xs ^ 2 * t ^ 2)) 0 := by
    have e0 :(0 :ℝ) ^ 2 = 0 := by norm_num
    simp only [e0,mul_zero,sub_zero,add_zero]
    have hMB0 :0 ≤ MM a (fun i => xs i ^ 2) (Ge a 0 (fun i => xs i ^ 2) d B) d (d - 1) :=
      MM_nonneg ha0.le hz0 (Ge_nonneg hz0 (by linarith :a + 0 ≤ 1) le_rfl d B) _
    have hn0 :(0 :ℝ) < n := by exact_mod_cast (by omega :0 < n)
    have h1 := mul_lt_mul_of_pos_left hBlt (mul_pos hn0 (hzp 1))
    have h2 := mul_le_mul_of_nonneg_right hnL
      (by positivity :(0 :ℝ) ≤ xs 1 ^ 2 * a ^ 2 *
        MM a (fun i => xs i ^ 2) (Ge a 0 (fun i => xs i ^ 2) d B) d (d - 1))
    linarith
  have hη :0 < min (a / (2 * (d + 1))) (ρ / 2) := by positivity
  obtain ⟨δ,hδ0,hδη,hFδ⟩ := exists_small hFc hF0 hη
  beta_reduce at hFδ
  have hδa :(d + 1) * δ < a / 2 := by
    have := lt_of_lt_of_le hδη (min_le_left _ _)
    rw [lt_div_iff₀ (by positivity)] at this
    linarith
  have hgap :0 < a - (d + 1) * δ := by linarith
  have hδρ :δ < ρ / 2 := lt_of_lt_of_le hδη (min_le_right _ _)
  have hae :a + δ ^ 2 ≤ 1 := by
    have :δ ^ 2 < ρ ^ 2 := pow_lt_pow_left₀ (by linarith) hδ0.le two_ne_zero
    linarith
  obtain ⟨h,hh0,hh1,hVpos,hlt⟩ := h_step (n := n) hd ha0 (by positivity) hgap hT0 hCB0 (hz0 1)
    (by positivity) (Xb_nonneg hxs) hFδ
  have hp :Prm a (δ ^ 2) h := ⟨ha0,by positivity,hh0,by linarith,hae⟩
  have hcert := ratio_cert hp hd hδ0 rfl hgap hLn hdN hxs0 hxs hϑ1.le hr hr' hVpos
  refine ⟨_,⟨n,PM d a (δ ^ 2) h,piv d a (δ ^ 2) h,hn2,
    reversible hd ha0 (by positivity) hh0 (by linarith) hae,rfl⟩,?_⟩
  rw [← hT]
  refine lt_of_le_of_lt hcert ?_
  have hVb :0 < Vb d a (δ ^ 2) h xs B n := hVpos
  rw [div_lt_iff₀ (mul_pos hVb hgap)]
  exact hlt
end OM32
private theorem composedChild1 :OMA.R_arxiv_2609_27836_R1_H1_R1.H2 := OM32.H2_main
theorem OMA.solution :OMA.R_arxiv_2609_27836_R1.H1 :=
  OMA.R_arxiv_2609_27836_R1_H1_R1.main composedChild0 composedChild1
