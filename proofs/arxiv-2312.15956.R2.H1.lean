import OMAReductions.R_arxiv_2312_15956_R2
/-!
# Simultaneous sampling in a rainbow-free graph system

Credit: @Deldor14. Source: arXiv:2312.15956, §1.1 and OMA's loopless multigraph convention.
We use the one-vertex viewpoint of Mathlib's SimpleGraph.Extremal.TuranDensity.
To preserve all colours, choose a vertex where the first variation of the sum
of squared deviations from the initial density vector is nonpositive.
The quadratic remainder telescopes, without averaging the minimum (desk #1809546).
-/
namespace RainbowSampling
def contains {v m k n : ℕ} (left right : Fin m → Fin v)
    (G : Fin k → SimpleGraph (Fin n)) : Prop :=
  ∃ (place : Fin v ↪ Fin n) (color : Fin m ↪ Fin k),
    ∀ e, (G (color e)).Adj (place (left e)) (place (right e))

noncomputable def extremal {v m : ℕ} (left right : Fin m → Fin v) (k n : ℕ) : ℕ :=
  sSup {d : ℕ | ∃ G : Fin k → SimpleGraph (Fin n),
    ¬ contains left right G ∧ ∀ i, d ≤ (G i).edgeSet.ncard}

noncomputable def density {v m : ℕ} (left right : Fin m → Fin v) (k n : ℕ) : ℝ :=
  (extremal left right k n : ℝ) / n.choose 2

end RainbowSampling
open Finset
namespace RainbowSampling

/-- Select a deletion with nonpositive first variation at the present error vector. -/
lemma descent {k n : ℕ} (a b : Fin k → ℝ) (u : Fin (n+1) → Fin k → ℝ)
    (center : ∀ i, ∑ x, (u x i - b i) = 0)
    (bound : ∀ x i, (u x i - b i)^2 ≤ 4 / (n:ℝ) - 4 / ((n:ℝ)+1)) :
    ∃ x, ∑ i, (u x i - a i)^2 ≤ (∑ i, (b i - a i)^2) +
      (4 * (k:ℝ) / n - 4 * (k:ℝ) / ((n:ℝ)+1)) := by
  let L := fun x => ∑ i, 2 * (b i - a i) * (u x i - b i)
  have zero : ∑ x, L x = 0 := by
    unfold L
    rw [sum_comm]
    simp_rw [← mul_sum,center,mul_zero,sum_const_zero]
  obtain ⟨x,hx⟩ : ∃ x, L x ≤ 0 := by
    by_contra! h
    exact (sum_pos (fun y _ => h y) univ_nonempty).ne' zero
  refine ⟨x,?_⟩
  have B : (∑ i, (u x i - b i)^2) ≤ 4 * (k:ℝ) / n - 4 * (k:ℝ) / ((n:ℝ)+1) := by
    refine (sum_le_sum (fun i _ => bound x i)).trans ?_
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact le_of_eq (by ring)
  have E : (∑ i, (u x i - a i)^2) =
      (∑ i, (b i - a i)^2) + L x + (∑ i, (u x i - b i)^2) := by
    unfold L
    rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  linarith

lemma change_sq {n e f t : ℝ} (hn : 2 ≤ n) (hf : 0 ≤ f) (ht : 0 ≤ t) (ht' : t ≤ n)
    (hmax : f ≤ n * (n-1) / 2) (he : e = f + t) :
    (f / (n * (n-1)/2) - e / ((n+1)*n/2))^2 ≤ 4 / n - 4 / (n+1) := by
  have hn0 : 0 < n := by linarith
  have hm : 0 < n-1 := by linarith
  have r : 0 ≤ f / (n*(n-1)/2) := by positivity
  have r' : f / (n*(n-1)/2) ≤ 1 := (div_le_one (by positivity)).mpr hmax
  have s : 0 ≤ t/n := by positivity
  have s' : t/n ≤ 1 := (div_le_one hn0).mpr ht'
  have eq : f / (n * (n-1)/2) - e / ((n+1)*n/2) =
      2 / (n+1) * (f / (n*(n-1)/2) - t/n) := by
    rw [he]
    field_simp
    ring
  rw [eq,mul_pow]
  calc
    _ ≤ (2/(n+1))^2 * 1 := mul_le_mul_of_nonneg_left
      (by rw [sq_le_one_iff_abs_le_one, abs_le]; constructor <;> linarith) (sq_nonneg _)
    _ ≤ _ := by field_simp; linarith
end RainbowSampling

open Finset SimpleGraph
namespace RainbowSampling
noncomputable section
variable {n : ℕ}

def cut (G : SimpleGraph (Fin (n+1))) (x : Fin (n+1)) : SimpleGraph (Fin n) :=
  G.comap x.succAbove

def rate (G : SimpleGraph (Fin n)) : ℝ := (G.edgeSet.ncard : ℝ) / n.choose 2

lemma size_le (G : SimpleGraph (Fin n)) : G.edgeSet.ncard ≤ n.choose 2 := by
  classical
  rw [← coe_edgeFinset, Set.ncard_coe_finset]
  simpa only [Fintype.card_fin] using G.card_edgeFinset_le_card_choose_two

lemma cut_size (G : SimpleGraph (Fin (n+1))) [DecidableRel G.Adj] (x : Fin (n+1)) :
    ((cut G x).edgeSet.ncard : ℝ) = (G.edgeSet.ncard : ℝ) - G.degree x := by
  classical
  let f : Fin n ≃ (↑({x}ᶜ : Set (Fin (n+1)))) := finSuccAboveEquiv x
  have iso : cut G x ≃g G.induce {x}ᶜ := SimpleGraph.Iso.comap f (G.induce {x}ᶜ)
  rw [← coe_edgeFinset,Set.ncard_coe_finset,← coe_edgeFinset,Set.ncard_coe_finset,
      iso.card_edgeFinset_eq,card_edgeFinset_induce_compl_singleton,
      card_edgeFinset_deleteIncidenceSet,Nat.cast_sub (G.degree_le_card_edgeFinset x)]

lemma cut_center (hn : 2 ≤ n) (G : SimpleGraph (Fin (n+1))) :
    ∑ x, (rate (cut G x) - rate G) = 0 := by
  classical
  have hdeg : ∑ x, (G.degree x : ℝ) = 2 * (G.edgeSet.ncard : ℝ) := by
    rw [← coe_edgeFinset, Set.ncard_coe_finset]
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hm : 0 < (n : ℝ)-1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < n))
  simp_rw [rate,cut_size]
  rw [sum_sub_distrib,← sum_div,sum_sub_distrib,hdeg,sum_const,sum_const,
      card_univ,Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul,Nat.cast_choose_two,
      Nat.cast_choose_two,Nat.cast_add_one,add_sub_cancel_right]
  field_simp
  ring

lemma cut_bound (hn : 2 ≤ n) (G : SimpleGraph (Fin (n+1))) (x : Fin (n+1)) :
    (rate (cut G x) - rate G)^2 ≤ 4 / (n:ℝ) - 4 / ((n:ℝ)+1) := by
  classical
  have ht := G.degree_lt_card_verts x
  rw [Fintype.card_fin] at ht
  have hf : ((cut G x).edgeSet.ncard : ℝ) ≤ (n.choose 2 : ℝ) := by
    exact_mod_cast size_le (cut G x)
  rw [Nat.cast_choose_two] at hf
  unfold rate
  rw [Nat.cast_choose_two,Nat.cast_choose_two,Nat.cast_add_one,add_sub_cancel_right]
  apply change_sq (t := (G.degree x : ℝ)) (by exact_mod_cast hn) (by positivity)
    (by positivity) (by exact_mod_cast Nat.le_of_lt_succ ht) hf
  rw [cut_size,sub_add_cancel]

end
end RainbowSampling

open OMA.R_arxiv_2312_15956_R2
open Finset
namespace RainbowSampling
variable {v m k n : ℕ} {left right : Fin m → Fin v}

lemma cut_free {G : Fin k → SimpleGraph (Fin (n+1))} (free : ¬ contains left right G)
    (x : Fin (n+1)) : ¬ contains left right (fun i => cut (G i) x) := by
  rintro ⟨p,c,h⟩
  let f : Fin n ↪ Fin (n+1) := x.succAboveEmb
  exact free ⟨p.trans f,c,h⟩

lemma sample (a : Fin k → ℝ) (hn : 2 ≤ n) (N : ℕ) (hN : n ≤ N)
    (G : Fin k → SimpleGraph (Fin N)) (free : ¬ contains left right G) :
    ∃ F : Fin k → SimpleGraph (Fin n), ¬ contains left right F ∧
      ∑ i, (rate (F i) - a i)^2 ≤ (∑ i, (rate (G i) - a i)^2) +
        (4 * (k:ℝ) / n - 4 * (k:ℝ) / N) := by
  induction N, hN using Nat.le_induction with
  | base => exact ⟨G,free,by simp⟩
  | succ N hN ih =>
    have h := hn.trans hN
    obtain ⟨x,hx⟩ := descent a (fun i => rate (G i)) (fun x i => rate (cut (G i) x))
      (fun i => cut_center h (G i)) (fun x i => cut_bound h (G i) x)
    obtain ⟨F,hF,hb⟩ := ih _ (cut_free free x)
    refine ⟨F,hF,?_⟩
    rw [Nat.cast_add_one]
    linarith

lemma finite_comparison (hn : 2 ≤ n) (N : ℕ) (hN : n ≤ N)
    (G : Fin k → SimpleGraph (Fin N)) (free : ¬ contains left right G) :
    ∃ F : Fin k → SimpleGraph (Fin n), ¬ contains left right F ∧
      ∀ i, rate (G i) ≤ rate (F i) + Real.sqrt (4 * (k:ℝ) / n) := by
  obtain ⟨F,hF,h⟩ := sample (fun i => rate (G i)) hn N hN G free
  simp only [sub_self,zero_pow (by decide : 2 ≠ 0),sum_const_zero,zero_add] at h
  refine ⟨F,hF,?_⟩
  intro i
  have hh : (rate (F i) - rate (G i))^2 ≤ 4 * (k:ℝ) / n :=
    (single_le_sum (f := fun j => (rate (F j) - rate (G j))^2)
      (fun _ _ => sq_nonneg _) (mem_univ i)).trans
        (h.trans (sub_le_self _ (by positivity)))
  have hsq : (rate (G i) - rate (F i))^2 ≤ 4 * (k:ℝ) / n := by rwa [sub_sq_comm]
  linarith [Real.le_sqrt_of_sq_le hsq]

end RainbowSampling

open OMA.R_arxiv_2312_15956_R2
open Finset
namespace RainbowSampling
variable {v m k n : ℕ}

lemma bounded (left right : Fin m → Fin v) (hk : 0 < k) (n : ℕ) :
    BddAbove {d : ℕ | ∃ G : Fin k → SimpleGraph (Fin n),
      ¬ contains left right G ∧ ∀ i, d ≤ (G i).edgeSet.ncard} := by
  refine ⟨n.choose 2,?_⟩
  rintro d ⟨G,_,hd⟩
  exact (hd ⟨0,hk⟩).trans (size_le _)

lemma attained (left right : Fin m → Fin v) (hm : 0 < m) (hk : 0 < k) (n : ℕ) :
    ∃ G : Fin k → SimpleGraph (Fin n), ¬ contains left right G ∧
      ∀ i, extremal left right k n ≤ (G i).edgeSet.ncard := by
  apply Nat.sSup_mem _ (bounded left right hk n)
  refine ⟨0,fun _ => ⊥,?_,fun _ => Nat.zero_le _⟩
  rintro ⟨_,_,h⟩
  exact h ⟨0,hm⟩

end RainbowSampling
open RainbowSampling

theorem OMA.solution : OMA.R_arxiv_2312_15956_R2.H1 := by
  intro v m left right hm _ k hk _ n N hn hN
  obtain ⟨G,free,lower⟩ := attained left right hm hk N
  obtain ⟨F,hF,h⟩ := finite_comparison hn N hN G free
  let i₀ : Fin k := ⟨0,hk⟩
  obtain ⟨j,_,hj⟩ := exists_min_image univ (fun i => (F i).edgeSet.ncard) ⟨i₀,mem_univ _⟩
  have high : (F j).edgeSet.ncard ≤ extremal left right k n :=
    le_csSup (bounded left right hk n) ⟨F,hF,fun i => hj i (mem_univ _)⟩
  have h₁ : density left right k N ≤ rate (G j) :=
    div_le_div_of_nonneg_right (by exact_mod_cast lower j) (by positivity)
  have h₂ : rate (F j) ≤ density left right k n :=
    div_le_div_of_nonneg_right (by exact_mod_cast high) (by positivity)
  exact h₁.trans ((h j).trans (add_le_add h₂ le_rfl))
