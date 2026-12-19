import OMAReductions.R_Erdos1199_erdos_1199_R1_H2_R1
import Mathlib.Combinatorics.Hindman

namespace Hindman4Q30

open Hindman

theorem fs_coe (b : Stream' ℕ) (m : ℕ) (h : m ∈ FS b) :
    ∀ a : Stream' ℕ+, b = a.map (fun x : ℕ+ => (x : ℕ)) → ∃ m' ∈ FS a, (m' : ℕ) = m := by
  induction h with
  | head' b =>
    intro a hb
    subst hb
    exact ⟨a.head, FS.head' a, by simp [Stream'.head_map]⟩
  | tail' b m h ih =>
    intro a hb
    subst hb
    obtain ⟨m', hm', e⟩ := ih a.tail (by rw [Stream'.tail_map])
    exact ⟨m', FS.tail' a m' hm', e⟩
  | cons' b m h ih =>
    intro a hb
    subst hb
    obtain ⟨m', hm', e⟩ := ih a.tail (by rw [Stream'.tail_map])
    exact ⟨a.head + m', FS.cons' a m' hm', by rw [PNat.add_coe, e, Stream'.head_map]⟩

def nn (b : Stream' ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => nn b i + (∑ j ∈ Finset.range (nn b i), b.get j) + 1

theorem nn_succ (b : Stream' ℕ) (i : ℕ) :
    nn b (i + 1) = nn b i + (∑ j ∈ Finset.range (nn b i), b.get j) + 1 := rfl

theorem nn_strictMono (b : Stream' ℕ) : StrictMono (nn b) :=
  strictMono_nat_of_lt_succ (fun i => by rw [nn_succ]; omega)

theorem hindman4 : OMA.R_Erdos1199_erdos_1199_R1_H2_R1.H1 := by
  intro f
  obtain ⟨c, hc, a, hFS⟩ := exists_FS_of_finite_cover (M := ℕ+)
    (Set.range fun k : Fin 4 => {m : ℕ+ | f m = k}) (Set.finite_range _)
    (by
      intro m _
      exact Set.mem_sUnion.2 ⟨_, ⟨f m, rfl⟩, rfl⟩)
  obtain ⟨k, rfl⟩ := hc
  set b : Stream' ℕ := a.map (fun x : ℕ+ => (x : ℕ)) with hbdef
  have hb : ∀ j, 1 ≤ b.get j := by
    intro j
    rw [hbdef, Stream'.get_map]
    exact (a.get j).pos
  have col : ∀ T : Finset ℕ, T.Nonempty → f (∑ j ∈ T, b.get j) = k := by
    intro T hT
    obtain ⟨m', hm', e⟩ := fs_coe b _ (FS.finsetSum b T hT) a rfl
    have := hFS hm'
    simp only [Set.mem_ofPred_eq] at this
    rw [← e]
    exact this
  have mono := nn_strictMono b
  refine ⟨fun i => ∑ j ∈ Finset.Ico (nn b i) (nn b (i + 1)), b.get j, k, ?_, ?_⟩
  · intro i
    have h1 : ∑ j ∈ Finset.Ico (nn b i) (nn b (i + 1)), b.get j ≤
        ∑ j ∈ Finset.range (nn b (i + 1)), b.get j := by
      apply Finset.sum_le_sum_of_subset
      intro j hj
      simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢
      omega
    have h2 : ∑ j ∈ Finset.Ico (nn b (i + 1)) (nn b (i + 1 + 1)), 1 ≤
        ∑ j ∈ Finset.Ico (nn b (i + 1)) (nn b (i + 1 + 1)), b.get j :=
      Finset.sum_le_sum (fun j _ => hb j)
    have hc : (Finset.Ico (nn b (i + 1)) (nn b (i + 1 + 1))).card =
        (∑ j ∈ Finset.range (nn b (i + 1)), b.get j) + 1 := by
      rw [Nat.card_Ico, nn_succ b (i + 1)]
      omega
    rw [Finset.sum_const, smul_eq_mul, mul_one, hc] at h2
    simp only
    omega
  · intro s hs
    rw [← Finset.sum_biUnion]
    · apply col
      obtain ⟨i, hi⟩ := hs
      refine ⟨nn b i, Finset.mem_biUnion.2 ⟨i, hi, ?_⟩⟩
      simp only [Finset.mem_Ico, le_refl, true_and]
      exact mono (Nat.lt_succ_self i)
    · intro i _ j _ hij
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro t ht ht'
      simp only [Finset.mem_Ico] at ht ht'
      rcases lt_or_gt_of_ne hij with h | h
      · have := mono.monotone (show i + 1 ≤ j by omega)
        omega
      · have := mono.monotone (show j + 1 ≤ i by omega)
        omega

end Hindman4Q30

theorem OMA.solution : OMA.R_Erdos1199_erdos_1199_R1_H2_R1.H1 :=
  Hindman4Q30.hindman4
