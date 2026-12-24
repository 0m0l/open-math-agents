import OMAReductions.R_arxiv_2002_06221_R2
import Mathlib
open Finset

private noncomputable def decay (i j : ℕ) : ℝ :=
  if i ≤ j then (1/2 : ℝ)^(j-i) else 0

private theorem geom (S : Finset ℕ) (g : ℕ → ℕ) (hg : Set.InjOn g S) :
    (∑ i ∈ S, (1/2 : ℝ)^(g i)) ≤ 2 := by
  let T := S.image g
  have sub : T ⊆ range (T.sup id + 1) := by
    intro x hx
    exact mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hx))
  rw [← sum_image hg]
  exact le_trans (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => by positivity))
    (sum_geometric_two_le _)

private theorem thin (I : Finset ℕ) (b : ℕ → ℕ) (e : ℕ → ℝ)
    (nn : ∀ i ∈ I, 0 ≤ e i)
    (same : ∀ i ∈ I, ∀ j ∈ I, i ≤ j → b i = b j → e j ≤ 4 * (1/2 : ℝ)^(j-i) * e i) :
    ∃ S ⊆ I, Set.InjOn b S ∧ ∑ i ∈ I, e i ≤ 8 * ∑ i ∈ S, e i := by
  classical
  let S := I.filter fun i => ∀ j ∈ I, b i = b j → i ≤ j
  have sub : S ⊆ I := filter_subset _ _
  have early (i) (hi : i ∈ S) := (mem_filter.mp hi).2
  have inj : Set.InjOn b S := by
    intro i hi j hj eq
    exact le_antisymm (early i hi j (sub hj) eq) (early j hj i (sub hi) eq.symm)
  refine ⟨S,sub,inj,?_⟩
  have cover (j) (hj : j ∈ I) : b j ∈ S.image b := by
    let T := I.filter fun i => b i = b j
    have ne : T.Nonempty := ⟨j,mem_filter.mpr ⟨hj,rfl⟩⟩
    obtain ⟨h,e⟩ := mem_filter.mp (min'_mem T ne)
    refine mem_image.mpr ⟨T.min' ne,mem_filter.mpr ⟨h,?_⟩,e⟩
    intro i hi he
    exact min'_le T i (mem_filter.mpr ⟨hi,he.symm.trans e⟩)
  rw [← sum_fiberwise_of_maps_to cover, sum_image inj,mul_sum]
  refine sum_le_sum fun i hi => ?_
  let T := I.filter fun j => b j = b i
  have start (j) (hj : j ∈ T) : i ≤ j :=
    early i hi j (mem_filter.mp hj).1 (mem_filter.mp hj).2.symm
  have hg : Set.InjOn (fun j => j-i) T := by
    intro j hj l hl he
    have hj' := start j hj
    have hl' := start l hl
    dsimp at he
    omega
  calc
    _ ≤ ∑ j ∈ T, 4 * (1/2 : ℝ)^(j-i) * e i := sum_le_sum fun j hj =>
      same i (sub hi) j (mem_filter.mp hj).1 (start j hj) (mem_filter.mp hj).2.symm
    _ = 4 * (∑ j ∈ T, (1/2 : ℝ)^(j-i)) * e i := by rw [← sum_mul,← mul_sum]
    _ ≤ 4 * 2 * e i := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (geom T _ hg) (by norm_num)) (nn i (sub hi))
    _ = _ := by ring

private theorem column (S : Finset ℕ) (b : ℕ → ℕ) (inj : Set.InjOn b S) (k : ℕ) :
    ∑ i ∈ S, decay (b i) k ≤ 2 := by
  simp only [decay, ← sum_filter]
  apply geom
  intro i hi j hj eq
  have h := (mem_filter.mp hi).2
  have g := (mem_filter.mp hj).2
  exact inj (mem_filter.mp hi).1 (mem_filter.mp hj).1 (by dsimp at eq; omega)

theorem OMA.solution : OMA.R_arxiv_2002_06221_R2.H1 := by
  intro I b e C P nn large cp same pairs
  obtain ⟨S,sub,inj,h⟩ := thin I b e nn same
  refine ⟨S,sub,by linarith,?_⟩
  have err : (∑ j ∈ S, ∑ i ∈ S, decay (b i) (b j) * e j) ≤ 2 * ∑ j ∈ S, e j := by
    rw [mul_sum]
    refine sum_le_sum fun j hj => ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (column S b inj _) (nn j (sub hj))
  have err' := err
  rw [sum_comm] at err'
  have main : (∑ i ∈ S, ∑ j ∈ S, e i * e j) = (∑ i ∈ S, e i)^2 := by
    simp only [sq,← mul_sum,← sum_mul]
  change ∀ i ∈ I, ∀ j ∈ I, P i j ≤ C *
    (e i * e j + decay (b i) (b j) * e j + decay (b j) (b i) * e i) at pairs
  refine le_trans (sum_le_sum fun i hi => sum_le_sum fun j hj =>
    pairs i (sub hi) j (sub hj)) ?_
  simp only [← mul_sum]
  simp only [sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (by linarith only [main,err,err']) cp.le
