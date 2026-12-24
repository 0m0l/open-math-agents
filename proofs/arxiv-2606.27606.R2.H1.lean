import OMAReductions.R_arxiv_2606_27606_R2

-- Step arxiv-2606.27606.R2.H1: hypothesis H1 of reduction arxiv-2606.27606.R2
-- Credit: @minimumnz


namespace PengRow
open Finset OMA.S_arxiv_2606_27606

lemma diagonal {N i : ℕ} (hi : i ∈ Icc 1 N) (f : ℕ → ℕ → ℝ) :
    (∑ j ∈ Icc 1 N, ∑ k ∈ Icc 1 N, if j+k=i then f j k else 0) =
    ∑ j ∈ Icc 1 (i-1), f j (i-j) := by
  obtain ⟨h1,hN⟩ := mem_Icc.mp hi
  have he : Icc 1 (i-1) = (Icc 1 N).filter (· < i) := by
    ext j
    simp only [mem_filter,mem_Icc]
    omega
  rw [he,sum_filter]
  refine sum_congr rfl fun j hj => ?_
  by_cases h : j < i
  · rw [if_pos h,sum_eq_single_of_mem (i-j) (mem_Icc.mpr (by omega))]
    · rw [if_pos (by omega)]
    · intro k _ hk
      rw [if_neg (by omega)]
  · rw [if_neg h]
    exact sum_eq_zero fun k hk => if_neg (by have := mem_Icc.mp hk;omega)

/-- Expand the polarization at a single addition triple. The four parity
cases annihilate every cubic term involving just v and d. -/
lemma point (e v d : ℕ → ℝ) (he : ∀ j, j%2=1 → e j = 0)
    (hv : ∀ j, j%2=0 → v j = 0) (hd : ∀ j, j%2=0 → d j = 0) (j k : ℕ)
    (K : ℕ → ℕ → ℝ) (hs : K k j = K j k) :
    let c := fun z : ℕ → ℝ => K j k * z j * z k * z (j+k)
    let F := fun j k : ℕ => K j k * (d j * (e k * v (j+k) + v k * e (j+k)) +
        e j * v k * d (j+k))
    c (fun t => e t + (v t + d t)) - c (fun t => e t + v t) -
      c (fun t => e t + d t) + c e = F j k + F k j := by
  dsimp only
  rw [hs,Nat.add_comm k j]
  rcases Nat.mod_two_eq_zero_or_one j with hj | hj <;>
    rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · rw [hv j hj,hd j hj,hv k hk,hd k hk]
    ring
  · rw [hv j hj,hd j hj,he k hk,he (j+k) (by omega)]
    ring
  · rw [he j hj,hv k hk,hd k hk,he (j+k) (by omega)]
    ring
  · rw [he j hj,he k hk,hv (j+k) (by omega),hd (j+k) (by omega)]
    ring
end PengRow
namespace PengRow
open Finset OMA.S_arxiv_2606_27606

lemma collapse {N i : ℕ} (hi : i ∈ Icc 1 N) (e v : ℕ → ℝ)
    (K : ℕ → ℕ → ℝ) :
    let d := fun j : ℕ => if j=i then (1:ℝ) else 0
    let F := fun j k : ℕ => K j k * (d j * (e k * v (j+k) + v k * e (j+k)) +
        e j * v k * d (j+k))
    (∑ j ∈ Icc 1 N, ∑ k ∈ Icc 1 N, (F j k + F k j)) =
      2 * ((∑ j ∈ Icc 1 N, K i j * (e j * v (i+j) + v j * e (i+j))) +
        (∑ j ∈ Icc 1 (i-1), K j (i-j) * e j * v (i-j))) := by
  intro d F
  let A (j k : ℕ) := K j k * (e k * v (j+k) + v k * e (j+k))
  let B (j k : ℕ) := K j k * e j * v k
  have h (j k : ℕ) : F j k = (if j=i then A j k else 0) +
      (if j+k=i then B j k else 0) := by
    simp only [F,d,A,B]
    split_ifs <;> ring
  have hsum : (∑ j ∈ Icc 1 N, ∑ k ∈ Icc 1 N, F k j) =
       ∑ j ∈ Icc 1 N, ∑ k ∈ Icc 1 N, F j k := sum_comm
  simp_rw [sum_add_distrib]
  rw [hsum,← two_mul]
  simp_rw [h,sum_add_distrib]
  rw [diagonal hi B,sum_comm (f:=fun j k => if j=i then A j k else 0)]
  simp [hi,A,B]

lemma energy_delta {N i : ℕ} (hi : i ∈ Icc 1 N) (v : ℕ → ℝ) :
    let d := fun j : ℕ => if j=i then (1:ℝ) else 0
    E3 N (fun j => v j + d j) - E3 N v - E3 N d = 2 * (i:ℝ)^3 * v i := by
  intro d
  unfold E3
  rw [← sum_sub_distrib,← sum_sub_distrib,sum_eq_single_of_mem i hi]
  · simp [d]
    ring
  · intro j _ hj
    simp [d,hj]
end PengRow
open Finset OMA.S_arxiv_2606_27606 PengRow

theorem OMA.solution : OMA.R_arxiv_2606_27606_R2.H1 := by
  intro N e v a he hv Q K L i hi hodd d
  have hd (j : ℕ) (hj : j%2=0) : d j = 0 := if_neg (by omega)
  let F := fun j k : ℕ => K j k * (d j * (e k * v (j+k) + v k * e (j+k)) +
        e j * v k * d (j+k))
  have hc : C N (fun t => e t + (v t + d t)) - C N (fun t => e t + v t) -
      C N (fun t => e t + d t) + C N e =
      ∑ j ∈ Icc 1 N, ∑ k ∈ Icc 1 N, (F j k + F k j) := by
    unfold C
    rw [← sum_sub_distrib,← sum_sub_distrib,← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_sub_distrib,← sum_sub_distrib,← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    exact point e v d (fun r hr => he r (.inl hr)) (fun r hr => hv r (.inl hr))
      hd j k K (by dsimp [K];ring)
  have hrow := hc.trans (collapse hi e v K)
  have hE : E3 N (fun j => v j + d j) - E3 N v - E3 N d =
      2 * (i:ℝ)^3 * v i := energy_delta hi v
  dsimp only [Q,L]
  linear_combination hrow - 2 * a * hE
