import OMAReductions.R_Erdos559_erdos_559_variants_draganic_petrova_R2_H2_R2
import Mathlib

-- Step Erdos559.erdos_559.variants.draganic_petrova.R2.H2.R2.H1: the random host graph is good (Draganic-Petrova, host_good2).
-- Credit: @fufufuyangyang-stack

namespace DPSparseRegular
open Finset
variable {α : Type*} (G : SimpleGraph α) [DecidableRel G.Adj]
def SparseRegular (ε p : ℝ) (s t : Finset α) : Prop :=
 ∀ s' ⊆ s, ∀ t' ⊆ t, ε * #s ≤ #s' → ε * #t ≤ #t' →
  |(G.edgeDensity s' t' : ℝ) - G.edgeDensity s t| ≤ ε * p
variable {G}
theorem card_interedges_eq_sum (s t : Finset α) :
  #(G.interedges s t) = ∑ v ∈ s, #(t.filter (G.Adj v)) := by
 rw [SimpleGraph.interedges_def, card_filter, sum_product]
 refine sum_congr rfl fun v _ => ?_
 rw [card_filter]
theorem SparseRegular.card_lowDegree_lt {ε p : ℝ} {s t : Finset α}
  (h : SparseRegular G ε p s t) (hε1 : ε ≤ 1)
  (hB : (s.filter fun v => (#(t.filter (G.Adj v)) : ℝ) <
    ((G.edgeDensity s t : ℝ) - ε * p) * #t).Nonempty) :
  (#(s.filter fun v => (#(t.filter (G.Adj v)) : ℝ) <
    ((G.edgeDensity s t : ℝ) - ε * p) * #t) : ℝ) < ε * #s := by
 set B := s.filter fun v => (#(t.filter (G.Adj v)) : ℝ) <
    ((G.edgeDensity s t : ℝ) - ε * p) * #t with hBdef
 by_contra hcon
 rw [not_lt] at hcon
 have hreg := h B (filter_subset _ _) t subset_rfl hcon (by
  have : (0:ℝ) ≤ #t := Nat.cast_nonneg _
  nlinarith)
 have hsum : (#(G.interedges B t) : ℝ) < #B * (((G.edgeDensity s t : ℝ) - ε * p) * #t) := by
  rw [card_interedges_eq_sum, Nat.cast_sum]
  have := Finset.sum_lt_sum_of_nonempty hB (f := fun v => (#(t.filter (G.Adj v)) : ℝ))
   (g := fun _ => ((G.edgeDensity s t : ℝ) - ε * p) * #t) (fun v hv => (mem_filter.mp hv).2)
  simpa [sum_const, nsmul_eq_mul] using this
 have hBpos : (0 : ℝ) < #B := by exact_mod_cast hB.card_pos
 have htpos : (0 : ℝ) < #t := by
  obtain ⟨v, hv⟩ := hB
  have hv' := (mem_filter.mp hv).2
  by_contra h0
  have : (#t : ℝ) = 0 := le_antisymm (not_lt.mp h0) (Nat.cast_nonneg _)
  rw [this, mul_zero] at hv'
  exact absurd hv' (not_lt.mpr (Nat.cast_nonneg _))
 have hdens : (G.edgeDensity B t : ℝ) = #(G.interedges B t) / (#B * #t) := by
  rw [SimpleGraph.edgeDensity_def]; push_cast; ring
 have hlt : (G.edgeDensity B t : ℝ) < (G.edgeDensity s t : ℝ) - ε * p := by
  rw [hdens, div_lt_iff₀ (mul_pos hBpos htpos)]
  nlinarith
 have := (abs_le.mp hreg).1
 linarith
end DPSparseRegular
open SimpleGraph
open scoped Classical
namespace OMA
section Basics
variable {V : Type*} [Fintype V] [DecidableEq V]
end Basics
section Embed
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {β : Type*} [Fintype β] [DecidableEq β]
end Embed
section Bridge
variable {α : Type*} [Fintype α] [DecidableEq α]
variable {β : Type*} [Fintype β] [DecidableEq β]
end Bridge
section Sparse
end Sparse
section Count
end Count
end OMA
namespace DPBlowup
open Finset
variable {β V : Type*} [Fintype β] [DecidableEq β] [DecidableEq V]
 (F : SimpleGraph β) [DecidableRel F.Adj] (H : SimpleGraph V) [DecidableRel H.Adj]
 (I : β → Finset V) (t b : ℕ)
end DPBlowup
namespace DPTruncation
open Finset
section Slots
variable {α ι V : Type*} [Fintype α] [DecidableEq α] [DecidableEq ι] [DecidableEq V]
end Slots
section Tree
variable {β : Type*} [Fintype β] [DecidableEq β] (r : β) (par : β → β) (dep : β → ℕ)
variable {r par dep}
variable {V ι : Type*} [DecidableEq V] [DecidableEq ι]
end Tree
section Rooting
variable {β : Type*} {T : SimpleGraph β} (hT : T.IsTree) (r : β)
end Rooting
end DPTruncation
namespace DPKST
open Finset
variable {α β : Type*} (r : α → β → Prop)
 [∀ a b, Decidable (r a b)] (A : Finset α) (B : Finset β)
end DPKST
namespace DPBlue
open Finset DPTruncation
section Truncated
variable {β : Type*} [Fintype β] [DecidableEq β] {T : SimpleGraph β} (hT : T.IsTree) (r : β)
variable {hT r}
variable (hT r)
variable {hT r}
end Truncated
end DPBlue
namespace DPClean
open Finset DPSparseRegular
variable {α ι : Type*} [DecidableEq α] [Fintype ι] [DecidableEq ι]
 (F : SimpleGraph α) [DecidableRel F.Adj] (P : ι → Finset α) (ε p : ℝ)
noncomputable def bad (i : ι) : Finset α :=
 (univ.filter (· ≠ i)).biUnion fun j => (P i).filter fun v =>
  (#((P j).filter (F.Adj v)) : ℝ) < ((F.edgeDensity (P i) (P j) : ℝ) - ε * p) * #(P j)
variable {F P ε p}
lemma bad_subset (i : ι) : bad F P ε p i ⊆ P i := by
 intro v hv
 obtain ⟨j, -, hj⟩ := mem_biUnion.mp hv
 exact (mem_filter.mp hj).1
lemma card_bad_le (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
  (hreg : ∀ i j, i ≠ j → SparseRegular F ε p (P i) (P j)) (i : ι) :
  (#(bad F P ε p i) : ℝ) ≤ Fintype.card ι * ε * #(P i) := by
 calc (#(bad F P ε p i) : ℝ)
     ≤ ∑ j ∈ univ.filter (· ≠ i), (#((P i).filter fun v =>
         (#((P j).filter (F.Adj v)) : ℝ) < ((F.edgeDensity (P i) (P j) : ℝ) - ε * p) * #(P j)) : ℝ) := by
       exact_mod_cast card_biUnion_le
   _ ≤ ∑ _j ∈ univ.filter (· ≠ i), ε * #(P i) := by
       refine sum_le_sum fun j hj => ?_
       set B := (P i).filter fun v =>
         (#((P j).filter (F.Adj v)) : ℝ) < ((F.edgeDensity (P i) (P j) : ℝ) - ε * p) * #(P j)
       rcases B.eq_empty_or_nonempty with h | h
       · rw [h, card_empty, Nat.cast_zero]; positivity
       · exact (SparseRegular.card_lowDegree_lt (hreg i j (mem_filter.mp hj).2.symm) hε1 h).le
   _ = #(univ.filter (· ≠ i)) * (ε * #(P i)) := by rw [sum_const, nsmul_eq_mul]
   _ ≤ Fintype.card ι * (ε * #(P i)) := by
       gcongr
       exact_mod_cast (card_le_card (filter_subset _ _)).trans (card_univ.le)
   _ = Fintype.card ι * ε * #(P i) := by ring
end DPClean
namespace DPUpper
open Finset
variable {N : ℕ}
def Epairs (N : ℕ) : Finset (Sym2 (Fin N)) := (univ : Finset (Fin N)).sym2.filter fun e => ¬ e.IsDiag
def Qpairs (U W : Finset (Fin N)) : Finset (Sym2 (Fin N)) := (U ×ˢ W).image fun p => s(p.1, p.2)
lemma Qpairs_subset {U W : Finset (Fin N)} (h : Disjoint U W) : Qpairs U W ⊆ Epairs N := by
 intro e he
 obtain ⟨⟨u, w⟩, hp, rfl⟩ := mem_image.mp he
 obtain ⟨hu, hw⟩ := mem_product.mp hp
 refine mem_filter.mpr ⟨Finset.mk_mem_sym2_iff.mpr ⟨mem_univ _, mem_univ _⟩, ?_⟩
 rw [Sym2.mk_isDiag_iff]
 intro e
 exact Finset.disjoint_left.mp h hu (by rw [e]; exact hw)
end DPUpper
namespace DPUpper
open Finset
variable {N : ℕ}
lemma card_Qpairs {X Y : Finset (Fin N)} (h : Disjoint X Y) : #(Qpairs X Y) = #X * #Y := by
 rw [Qpairs, card_image_of_injOn, card_product]
 intro p hp p' hp' e
 obtain ⟨h1, h2⟩ := mem_product.mp (mem_coe.mp hp)
 obtain ⟨h1', h2'⟩ := mem_product.mp (mem_coe.mp hp')
 rcases Sym2.eq_iff.mp e with ⟨e1, e2⟩ | ⟨e1, e2⟩
 · exact Prod.ext e1 e2
 · exact absurd (e1 ▸ h1) (Finset.disjoint_left.mp h · h2')
end DPUpper
namespace DPEnergy
open Finset
variable {α : Type*} [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
def Bounded (q m₀ : ℝ) : Prop :=
 ∀ X Y : Finset α, Disjoint X Y → m₀ ≤ #X → m₀ ≤ #Y → (#(G.interedges X Y) : ℝ) ≤ q * #X * #Y
variable {G}
end DPEnergy
namespace DPEnergy
open Finset
variable {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
def Reg (G : SimpleGraph α) [DecidableRel G.Adj] (ε p : ℝ) (x y : Finset α) : Prop :=
 ¬ ∃ U ⊆ x, ∃ W ⊆ y, ε * #x ≤ #U ∧ ε * #y ≤ #W ∧
  ε * p ≤ |(G.edgeDensity U W : ℝ) - G.edgeDensity x y|
end DPEnergy
namespace DPChernoff
open Finset
variable {β : Type*} [DecidableEq β]
def wt (E : Finset β) (p : ℝ) (S : Finset β) : ℝ := p ^ #S * (1 - p) ^ #(E \ S)
lemma wt_nonneg {E : Finset β} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S : Finset β) : 0 ≤ wt E p S := by
 unfold wt; have : 0 ≤ 1 - p := by linarith
 positivity
theorem mgf (E Q : Finset β) (hQ : Q ⊆ E) (p l : ℝ) :
  ∑ S ∈ E.powerset, wt E p S * l ^ #(S ∩ Q) = (1 - p + p * l) ^ #Q := by
 classical
 have hterm (S : Finset β) (hS : S ∈ E.powerset) : wt E p S * l ^ #(S ∩ Q) =
   (∏ e ∈ S, (p * (if e ∈ Q then l else 1))) * ∏ e ∈ E \ S, (1 - p) := by
  rw [prod_mul_distrib, prod_const, prod_const, prod_ite, prod_const, prod_const_one, mul_one,
   filter_mem_eq_inter]
  unfold wt; ring
 rw [sum_congr rfl hterm, ← prod_add]
 have hfac (e : β) (he : e ∈ E) : p * (if e ∈ Q then l else 1) + (1 - p) =
   if e ∈ Q then 1 - p + p * l else 1 := by
  split_ifs <;> ring
 rw [prod_congr rfl hfac, prod_ite, prod_const, prod_const_one, mul_one, filter_mem_eq_inter,
  inter_eq_right.mpr hQ]
theorem total_wt (E : Finset β) (p : ℝ) : ∑ S ∈ E.powerset, wt E p S = 1 := by
 have := mgf E ∅ (empty_subset _) p 1
 simpa using this
theorem markov_upper (E Q : Finset β) (hQ : Q ⊆ E) {p l : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
  (hl : 1 ≤ l) (k : ℕ) :
  ∑ S ∈ E.powerset.filter (fun S => k ≤ #(S ∩ Q)), wt E p S ≤ (1 - p + p * l) ^ #Q / l ^ k := by
 have hlk : 0 < l ^ k := pow_pos (by linarith) k
 rw [le_div_iff₀ hlk, sum_mul]
 calc ∑ S ∈ E.powerset.filter (fun S => k ≤ #(S ∩ Q)), wt E p S * l ^ k
     ≤ ∑ S ∈ E.powerset.filter (fun S => k ≤ #(S ∩ Q)), wt E p S * l ^ #(S ∩ Q) :=
       sum_le_sum fun S hS => mul_le_mul_of_nonneg_left
         (pow_le_pow_right₀ hl (mem_filter.mp hS).2) (wt_nonneg hp0 hp1 S)
   _ ≤ ∑ S ∈ E.powerset, wt E p S * l ^ #(S ∩ Q) :=
       sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun S _ _ =>
         mul_nonneg (wt_nonneg hp0 hp1 S) (pow_nonneg (by linarith) _)
   _ = (1 - p + p * l) ^ #Q := mgf E Q hQ p l
theorem markov_lower (E Q : Finset β) (hQ : Q ⊆ E) {p l : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
  (hl0 : 0 < l) (hl1 : l ≤ 1) (k : ℕ) :
  ∑ S ∈ E.powerset.filter (fun S => #(S ∩ Q) ≤ k), wt E p S ≤ (1 - p + p * l) ^ #Q / l ^ k := by
 have hlk : 0 < l ^ k := pow_pos hl0 k
 rw [le_div_iff₀ hlk, sum_mul]
 calc ∑ S ∈ E.powerset.filter (fun S => #(S ∩ Q) ≤ k), wt E p S * l ^ k
     ≤ ∑ S ∈ E.powerset.filter (fun S => #(S ∩ Q) ≤ k), wt E p S * l ^ #(S ∩ Q) :=
       sum_le_sum fun S hS => mul_le_mul_of_nonneg_left
         (pow_le_pow_of_le_one hl0.le hl1 (mem_filter.mp hS).2) (wt_nonneg hp0 hp1 S)
   _ ≤ ∑ S ∈ E.powerset, wt E p S * l ^ #(S ∩ Q) :=
       sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun S _ _ =>
         mul_nonneg (wt_nonneg hp0 hp1 S) (pow_nonneg hl0.le _)
   _ = (1 - p + p * l) ^ #Q := mgf E Q hQ p l
theorem exists_avoid_wt {ι : Type*} (E : Finset β) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
  (I : Finset ι) (Bad : ι → Finset (Finset β))
  (hsum : ∑ i ∈ I, ∑ S ∈ Bad i, wt E p S < 1) :
  ∃ S ∈ E.powerset, ∀ i ∈ I, S ∉ Bad i := by
 classical
 by_contra hno
 push_neg at hno
 have hsub : E.powerset ⊆ I.biUnion Bad := fun S hS => by
  obtain ⟨i, hi, hSi⟩ := hno S hS
  exact mem_biUnion.mpr ⟨i, hi, hSi⟩
 have h1 : (1 : ℝ) ≤ ∑ S ∈ I.biUnion Bad, wt E p S := by
  rw [← total_wt E p]
  exact sum_le_sum_of_subset_of_nonneg hsub fun S _ _ => wt_nonneg hp0 hp1 S
 have h2 := sum_biUnion_le' I Bad (wt E p) (wt_nonneg hp0 hp1)
 linarith
end DPChernoff
namespace DPChernoff
theorem tail_upper (p γ : ℝ) (q k : ℕ) (hp0 : 0 ≤ p) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
  (hk : (1 + γ) * p * q ≤ k) :
  (1 - p + p * (1 + γ / 2)) ^ q / (1 + γ / 2) ^ k ≤ Real.exp (-(γ ^ 2 * p * q / 6)) := by
 have hl : (0 : ℝ) < 1 + γ / 2 := by linarith
 have h1 : (1 - p + p * (1 + γ / 2)) ^ q ≤ Real.exp (p * γ / 2 * q) := by
  have : 1 - p + p * (1 + γ / 2) = p * γ / 2 + 1 := by ring
  rw [this]
  calc (p * γ / 2 + 1) ^ q ≤ (Real.exp (p * γ / 2)) ^ q :=
        pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) q
    _ = Real.exp (p * γ / 2 * q) := by rw [← Real.exp_nat_mul]; ring_nf
 have hlog : γ / (2 + γ) ≤ Real.log (1 + γ / 2) := by
  have := Real.one_sub_inv_le_log_of_pos hl
  have e : 1 - (1 + γ / 2)⁻¹ = γ / (2 + γ) := by field_simp; ring
  linarith
 have h2 : Real.exp (γ / (2 + γ) * k) ≤ (1 + γ / 2) ^ k := by
  calc Real.exp (γ / (2 + γ) * k) ≤ Real.exp (Real.log (1 + γ / 2) * k) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg _))
    _ = (1 + γ / 2) ^ k := by rw [mul_comm, Real.exp_nat_mul, Real.exp_log hl]
 have hpos : (0 : ℝ) < (1 + γ / 2) ^ k := pow_pos hl k
 calc (1 - p + p * (1 + γ / 2)) ^ q / (1 + γ / 2) ^ k
     ≤ Real.exp (p * γ / 2 * q) / Real.exp (γ / (2 + γ) * k) :=
       div_le_div₀ (by positivity) h1 (Real.exp_pos _) h2
   _ = Real.exp (p * γ / 2 * q - γ / (2 + γ) * k) := by rw [← Real.exp_sub]
   _ ≤ Real.exp (-(γ ^ 2 * p * q / 6)) := by
       apply Real.exp_le_exp.mpr
       have h3 : γ / (2 + γ) * ((1 + γ) * p * q) ≤ γ / (2 + γ) * k :=
         mul_le_mul_of_nonneg_left hk (by positivity)
       have h2g : (2 + γ) ≠ 0 := by linarith
       have h4 : p * γ / 2 * q - γ / (2 + γ) * ((1 + γ) * p * q) = -(γ ^ 2 * p * q / (2 * (2 + γ))) := by
         field_simp; ring
       have h5 : γ ^ 2 * p * q / 6 ≤ γ ^ 2 * p * q / (2 * (2 + γ)) :=
         div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
       linarith
theorem tail_lower (p γ : ℝ) (q k : ℕ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
  (hk : (k : ℝ) ≤ (1 - γ) * p * q) :
  (1 - p + p * (1 - γ / 2)) ^ q / (1 - γ / 2) ^ k ≤ Real.exp (-(γ ^ 2 * p * q / 4)) := by
 have hl : (0 : ℝ) < 1 - γ / 2 := by linarith
 have h1 : (1 - p + p * (1 - γ / 2)) ^ q ≤ Real.exp (-(p * γ / 2) * q) := by
  have : 1 - p + p * (1 - γ / 2) = -(p * γ / 2) + 1 := by ring
  rw [this]
  have hb : 0 ≤ -(p * γ / 2) + 1 := by nlinarith [mul_le_mul hp1 hγ1 hγ0 zero_le_one]
  calc (-(p * γ / 2) + 1) ^ q ≤ (Real.exp (-(p * γ / 2))) ^ q :=
        pow_le_pow_left₀ hb (Real.add_one_le_exp _) q
    _ = Real.exp (-(p * γ / 2) * q) := by rw [← Real.exp_nat_mul]; ring_nf
 have hlog : -(γ / (2 - γ)) ≤ Real.log (1 - γ / 2) := by
  have := Real.one_sub_inv_le_log_of_pos hl
  have h2g : (2 - γ) ≠ 0 := by linarith
  have e : 1 - (1 - γ / 2)⁻¹ = -(γ / (2 - γ)) := by
   have : (1 - γ / 2) = (2 - γ) / 2 := by ring
   rw [this, inv_div]
   field_simp
   ring
  linarith
 have h2 : Real.exp (-(γ / (2 - γ)) * k) ≤ (1 - γ / 2) ^ k := by
  calc Real.exp (-(γ / (2 - γ)) * k) ≤ Real.exp (Real.log (1 - γ / 2) * k) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg _))
    _ = (1 - γ / 2) ^ k := by rw [mul_comm, Real.exp_nat_mul, Real.exp_log hl]
 have hpos : (0 : ℝ) < (1 - γ / 2) ^ k := pow_pos hl k
 calc (1 - p + p * (1 - γ / 2)) ^ q / (1 - γ / 2) ^ k
     ≤ Real.exp (-(p * γ / 2) * q) / Real.exp (-(γ / (2 - γ)) * k) :=
       div_le_div₀ (Real.exp_pos _).le h1 (Real.exp_pos _) h2
   _ = Real.exp (-(p * γ / 2) * q - -(γ / (2 - γ)) * k) := by rw [← Real.exp_sub]
   _ ≤ Real.exp (-(γ ^ 2 * p * q / 4)) := by
       apply Real.exp_le_exp.mpr
       have h3 : γ / (2 - γ) * k ≤ γ / (2 - γ) * ((1 - γ) * p * q) :=
         mul_le_mul_of_nonneg_left hk (div_nonneg hγ0 (by linarith))
       have h2g : (2 - γ) ≠ 0 := by linarith
       have h4 : -(p * γ / 2) * q + γ / (2 - γ) * ((1 - γ) * p * q) =
           -(γ ^ 2 * p * q / (2 * (2 - γ))) := by
         field_simp; ring
       have h5 : γ ^ 2 * p * q / 4 ≤ γ ^ 2 * p * q / (2 * (2 - γ)) :=
         div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
       linarith
end DPChernoff
namespace GKRS
open Finset
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
section
variable (E : α → β → Prop) [DecidableRel E]
def eC (A : Finset α) (B : Finset β) : ℕ := #((A ×ˢ B).filter fun xy => E xy.1 xy.2)
def LReg (ε p : ℝ) (V1 : Finset α) (V2 : Finset β) : Prop :=
 ∀ A ⊆ V1, ∀ B ⊆ V2, ε * #V1 ≤ #A → ε * #V2 ≤ #B → (1 - ε) * p * #A * #B ≤ (eC E A B : ℝ)
lemma eC_eq_sum (A : Finset α) (B : Finset β) : eC E A B = ∑ v ∈ A, #(B.filter (E v)) := by
 unfold eC
 rw [card_filter, sum_product]
 refine sum_congr rfl fun v _ => ?_
 rw [card_filter]
lemma eC_eq_sum' (A : Finset α) (B : Finset β) : eC E A B = ∑ y ∈ B, #(A.filter (E · y)) := by
 unfold eC
 rw [card_filter, sum_product_right]
 refine sum_congr rfl fun y _ => ?_
 rw [card_filter]
lemma lowdeg_left {ε p : ℝ} (hε : 0 ≤ ε) {V1 : Finset α} {V2 : Finset β} (h : LReg E ε p V1 V2)
  (B : Finset β) (hB : B ⊆ V2) (hBs : ε * #V2 ≤ #B) :
  (#(V1.filter fun v => (#(B.filter (E v)) : ℝ) < (1 - ε) * p * #B) : ℝ) ≤ ε * #V1 := by
 set A := V1.filter fun v => (#(B.filter (E v)) : ℝ) < (1 - ε) * p * #B
 by_contra hA
 push_neg at hA
 have hne : A.Nonempty := by
  rw [← card_pos]
  have : (0 : ℝ) < #A := lt_of_le_of_lt (by positivity) hA
  exact_mod_cast this
 have h1 := h A (filter_subset _ _) B hB hA.le hBs
 rw [eC_eq_sum] at h1
 push_cast at h1
 have h2 : ∑ v ∈ A, (#(B.filter (E v)) : ℝ) < ∑ v ∈ A, (1 - ε) * p * #B :=
  sum_lt_sum_of_nonempty hne fun v hv => (mem_filter.mp hv).2
 rw [sum_const, nsmul_eq_mul] at h2
 have e : (#A : ℝ) * ((1 - ε) * p * #B) = (1 - ε) * p * #A * #B := by ring
 linarith
lemma lowdeg_right {ε p : ℝ} (hε : 0 ≤ ε) {V1 : Finset α} {V2 : Finset β} (h : LReg E ε p V1 V2)
  (A : Finset α) (hA : A ⊆ V1) (hAs : ε * #V1 ≤ #A) :
  (#(V2.filter fun y => (#(A.filter (E · y)) : ℝ) < (1 - ε) * p * #A) : ℝ) ≤ ε * #V2 := by
 set B := V2.filter fun y => (#(A.filter (E · y)) : ℝ) < (1 - ε) * p * #A
 by_contra hB
 push_neg at hB
 have hne : B.Nonempty := by
  rw [← card_pos]
  have : (0 : ℝ) < #B := lt_of_le_of_lt (by positivity) hB
  exact_mod_cast this
 have h1 := h A hA B (filter_subset _ _) hAs hB.le
 rw [eC_eq_sum'] at h1
 push_cast at h1
 have h2 : ∑ y ∈ B, (#(A.filter (E · y)) : ℝ) < ∑ y ∈ B, (1 - ε) * p * #A :=
  sum_lt_sum_of_nonempty hne fun y hy => (mem_filter.mp hy).2
 rw [sum_const, nsmul_eq_mul] at h2
 have e : (#B : ℝ) * ((1 - ε) * p * #A) = (1 - ε) * p * #A * #B := by ring
 linarith
def degL (l : List α) (y : β) : ℕ := l.countP fun v => decide (E v y)
lemma degL_cons (v : α) (l : List α) (y : β) :
  degL E (v :: l) y = degL E l y + if E v y then 1 else 0 := by
 simp [degL, List.countP_cons]
lemma degL_eq_card (l : List α) (hl : l.Nodup) (y : β) :
  degL E l y = #(l.toFinset.filter (E · y)) := by
 induction l with
 | nil => simp [degL]
 | cons v l ih =>
  rw [List.nodup_cons] at hl
  rw [degL_cons, ih hl.2, List.toFinset_cons, filter_insert]
  by_cases hE : E v y
  · rw [if_pos hE, if_pos hE, card_insert_of_notMem]
    exact fun hm => hl.1 (List.mem_toFinset.mp (mem_filter.mp hm).1)
  · rw [if_neg hE, if_neg hE, add_zero]
def cls (V2 : Finset β) (l : List α) (i : ℕ) : Finset β := V2.filter fun y => degL E l y = i
def Hc (V2 : Finset β) (l : List α) (i : ℕ) : ℕ := #(V2.filter fun y => i ≤ degL E l y)
lemma Hc_zero (V2 : Finset β) (l : List α) : Hc E V2 l 0 = #V2 := by simp [Hc]
lemma Hc_split (V2 : Finset β) (l : List α) (i : ℕ) :
  Hc E V2 l i = Hc E V2 l (i + 1) + #(cls E V2 l i) := by
 unfold Hc cls
 rw [← card_union_of_disjoint]
 · congr 1; ext y; simp only [mem_union, mem_filter]; constructor
   · rintro ⟨hy, h⟩
     by_cases h' : degL E l y = i
     · exact Or.inr ⟨hy, h'⟩
     · exact Or.inl ⟨hy, by omega⟩
   · rintro (⟨hy, h⟩ | ⟨hy, h⟩)
     · exact ⟨hy, by omega⟩
     · exact ⟨hy, by omega⟩
 · rw [disjoint_filter]; intro y _ h1 h2; omega
lemma Hc_cons (V2 : Finset β) (v : α) (l : List α) (i : ℕ) :
  Hc E V2 (v :: l) (i + 1) = Hc E V2 l (i + 1) + #((cls E V2 l i).filter (E v)) := by
 unfold Hc cls
 rw [filter_filter, ← card_union_of_disjoint]
 · congr 1; ext y; simp only [mem_union, mem_filter, degL_cons]; constructor
   · rintro ⟨hy, h⟩
     by_cases hE : E v y
     · rw [if_pos hE] at h
       by_cases h' : degL E l y = i
       · exact Or.inr ⟨hy, h', hE⟩
       · exact Or.inl ⟨hy, by omega⟩
     · rw [if_neg hE] at h; exact Or.inl ⟨hy, by omega⟩
   · rintro (⟨hy, h⟩ | ⟨hy, h, hE⟩)
     · exact ⟨hy, by split_ifs <;> omega⟩
     · exact ⟨hy, by rw [if_pos hE]; omega⟩
 · rw [disjoint_filter]; rintro y _ h1 ⟨h2, _⟩; omega
lemma Hc_mono_cons (V2 : Finset β) (v : α) (l : List α) (i : ℕ) :
  Hc E V2 l i ≤ Hc E V2 (v :: l) i := by
 unfold Hc
 refine card_le_card fun y hy => ?_
 simp only [mem_filter, degL_cons] at hy ⊢
 exact ⟨hy.1, by split_ifs <;> omega⟩
def Useful (ε p : ℝ) (V2 : Finset β) (I : ℕ) (l : List α) (v : α) : Prop :=
 ∀ i < I, ε * #V2 ≤ #(cls E V2 l i) →
  (1 - ε) * p * #(cls E V2 l i) ≤ (#((cls E V2 l i).filter (E v)) : ℝ)
lemma Hc_step {ε p : ℝ} (hε : 0 ≤ ε) (hq : 0 ≤ (1 - ε) * p) (V2 : Finset β) (I : ℕ)
  (l : List α) (v : α) (hu : Useful E ε p V2 I l v) (i : ℕ) (hi : i < I) :
  (1 - (1 - ε) * p) * Hc E V2 l (i + 1) + (1 - ε) * p * Hc E V2 l i - (1 - ε) * p * ε * #V2
   ≤ (Hc E V2 (v :: l) (i + 1) : ℝ) := by
 rw [Hc_cons, Hc_split E V2 l i]
 push_cast
 have hf : (1 - ε) * p * #(cls E V2 l i) - (1 - ε) * p * ε * #V2 ≤
   (#((cls E V2 l i).filter (E v)) : ℝ) := by
  by_cases hc : ε * #V2 ≤ #(cls E V2 l i)
  · have := hu i hi hc
    have : 0 ≤ (1 - ε) * p * ε * #V2 := by positivity
    linarith
  · push_neg at hc
    have : (1 - ε) * p * #(cls E V2 l i) ≤ (1 - ε) * p * (ε * #V2) :=
     mul_le_mul_of_nonneg_left hc.le hq
    have : (0 : ℝ) ≤ #((cls E V2 l i).filter (E v)) := by positivity
    linarith
 linarith
def U (q : ℝ) : ℕ → ℕ → ℝ
 | _, 0 => 0
 | 0, _ + 1 => 1
 | g + 1, i + 1 => (1 - q) * U q g (i + 1) + q * U q g i
lemma U_zero_right (q : ℝ) (g : ℕ) : U q g 0 = 0 := by cases g <;> rfl
theorem U_le (q t : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (ht0 : 0 < t) (ht1 : t ≤ 1) :
  ∀ g i, U q g (i + 1) ≤ (1 - q + q * t) ^ g / t ^ i := by
 intro g
 induction g with
 | zero =>
  intro i
  show (1 : ℝ) ≤ _
  rw [pow_zero, le_div_iff₀ (pow_pos ht0 i), one_mul]
  exact pow_le_one₀ ht0.le ht1
 | succ g ih =>
  intro i
  have hM : 0 ≤ 1 - q + q * t := by nlinarith
  have hq' : 0 ≤ 1 - q := by linarith
  cases i with
  | zero =>
   show (1 - q) * U q g 1 + q * U q g 0 ≤ _
   rw [U_zero_right, mul_zero, add_zero, pow_zero, div_one]
   have h1 := mul_le_mul_of_nonneg_left (ih 0) hq'
   rw [pow_zero, div_one] at h1
   have h2 : (1 - q) * (1 - q + q * t) ^ g ≤ (1 - q + q * t) ^ (g + 1) := by
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_right (by nlinarith) (pow_nonneg hM g)
   linarith
  | succ j =>
   show (1 - q) * U q g (j + 2) + q * U q g (j + 1) ≤ _
   have h1 := mul_le_mul_of_nonneg_left (ih (j + 1)) hq'
   have h2 := mul_le_mul_of_nonneg_left (ih j) hq0
   have key : (1 - q) * ((1 - q + q * t) ^ g / t ^ (j + 1)) + q * ((1 - q + q * t) ^ g / t ^ j)
     = (1 - q + q * t) ^ (g + 1) / t ^ (j + 1) := by
    field_simp
    ring
   linarith
theorem U_chernoff (q γ : ℝ) (g k : ℕ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
  (hk : (k : ℝ) ≤ (1 - γ) * q * g) :
  U q g (k + 1) ≤ Real.exp (-(γ ^ 2 * q * g / 4)) :=
 (U_le q (1 - γ / 2) hq0 hq1 (by linarith) (by linarith) g k).trans
  (DPChernoff.tail_lower q γ g k hq0 hq1 hγ0 hγ1 hk)
open Classical in
noncomputable def good (ε p : ℝ) (V2 : Finset β) (I : ℕ) : List α → ℕ
 | [] => 0
 | v :: l => good ε p V2 I l + if Useful E ε p V2 I l v then 1 else 0
open Classical in
noncomputable def badc (ε p : ℝ) (V2 : Finset β) (I : ℕ) : List α → ℕ
 | [] => 0
 | v :: l => badc ε p V2 I l + if Useful E ε p V2 I l v then 0 else 1
lemma good_add_badc (ε p : ℝ) (V2 : Finset β) (I : ℕ) (l : List α) :
  good E ε p V2 I l + badc E ε p V2 I l = l.length := by
 induction l with
 | nil => rfl
 | cons v l ih =>
  simp only [good, badc, List.length_cons]
  split_ifs <;> omega
theorem Hc_ge {ε p : ℝ} (hε : 0 ≤ ε) (hq : 0 ≤ (1 - ε) * p) (hq1 : (1 - ε) * p ≤ 1)
  (V2 : Finset β) (I : ℕ) (l : List α) : ∀ i ≤ I,
  (#V2 : ℝ) * (1 - U ((1 - ε) * p) (good E ε p V2 I l) i)
   - good E ε p V2 I l * ((1 - ε) * p) * ε * #V2 ≤ Hc E V2 l i := by
 set q := (1 - ε) * p with hq_def
 have hn : (0 : ℝ) ≤ #V2 := by positivity
 induction l with
 | nil =>
  intro i _
  simp only [good, CharP.cast_eq_zero, zero_mul, sub_zero]
  cases i with
  | zero => rw [U_zero_right, Hc_zero]; simp
  | succ j =>
   show (#V2 : ℝ) * (1 - 1) ≤ _
   simp
 | cons v l ih =>
  intro i hi
  by_cases hu : Useful E ε p V2 I l v
  · have hg : good E ε p V2 I (v :: l) = good E ε p V2 I l + 1 := by
     simp [good, hu]
    rw [hg]
    set g := good E ε p V2 I l
    cases i with
    | zero =>
     rw [U_zero_right, Hc_zero]
     have : 0 ≤ ((g + 1 : ℕ) : ℝ) * q * ε * #V2 := by
      have : 0 ≤ q * ε := mul_nonneg hq hε
      positivity
     linarith
    | succ j =>
     have hstep := Hc_step E hε hq V2 I l v hu j (by omega)
     have h1 := ih (j + 1) hi
     have h0 := ih j (by omega)
     show (#V2 : ℝ) * (1 - ((1 - q) * U q g (j + 1) + q * U q g j)) -
      ((g + 1 : ℕ) : ℝ) * q * ε * #V2 ≤ _
     have hq' : 0 ≤ 1 - q := by linarith
     have a1 := mul_le_mul_of_nonneg_left h1 hq'
     have a0 := mul_le_mul_of_nonneg_left h0 hq
     push_cast
     nlinarith
  · have hg : good E ε p V2 I (v :: l) = good E ε p V2 I l := by
     simp [good, hu]
    rw [hg]
    exact (ih i hi).trans (by exact_mod_cast Hc_mono_cons E V2 v l i)
def seqs (V1 : Finset α) : ℕ → Finset (List α)
 | 0 => {[]}
 | c + 1 => (V1 ×ˢ seqs V1 c).image fun x => x.1 :: x.2
lemma mem_seqs (V1 : Finset α) : ∀ (c : ℕ) (l : List α),
  l ∈ seqs V1 c ↔ l.length = c ∧ ∀ v ∈ l, v ∈ V1 := by
 intro c
 induction c with
 | zero =>
  intro l
  simp only [seqs, mem_singleton]
  constructor
  · rintro rfl; simp
  · rintro ⟨h, -⟩; exact List.length_eq_zero_iff.mp h
 | succ c ih =>
  intro l
  simp only [seqs, mem_image, mem_product]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
    obtain ⟨hl, hv⟩ := (ih b).mp hb
    refine ⟨by simp [hl], fun v hv' => ?_⟩
    rcases List.mem_cons.mp hv' with rfl | h
    · exact ha
    · exact hv v h
  · rintro ⟨hl, hv⟩
    cases l with
    | nil => simp at hl
    | cons a b =>
     refine ⟨⟨a, b⟩, ⟨hv a (by simp), (ih b).mpr ⟨by simpa using hl, fun v h => hv v (by simp [h])⟩⟩, rfl⟩
lemma sum_seqs_succ (V1 : Finset α) (c : ℕ) (f : List α → ℝ) :
  ∑ l ∈ seqs V1 (c + 1), f l = ∑ v ∈ V1, ∑ l ∈ seqs V1 c, f (v :: l) := by
 rw [seqs, sum_image, sum_product]
 rintro ⟨a, b⟩ _ ⟨a', b'⟩ _ h
 simp only [List.cons.injEq] at h
 exact Prod.ext h.1 h.2
open Classical in
theorem gen_bound (ε p : ℝ) (V1 : Finset α) (V2 : Finset β) (I : ℕ) (x b : ℝ) (hx : 1 ≤ x)
  (hb : ∀ l : List α, (#(V1.filter fun v => ¬ Useful E ε p V2 I l v) : ℝ) ≤ b) :
  ∀ c, ∑ l ∈ seqs V1 c, x ^ badc E ε p V2 I l ≤ (#V1 + (x - 1) * b) ^ c := by
 have hb0 : 0 ≤ b := le_trans (by positivity) (hb [])
 have hB0 : 0 ≤ (#V1 : ℝ) + (x - 1) * b := by
  have : 0 ≤ (x - 1) * b := mul_nonneg (by linarith) hb0
  positivity
 intro c
 induction c with
 | zero => simp [seqs, badc]
 | succ c ih =>
  rw [sum_seqs_succ, sum_comm]
  have hin (l : List α) : ∑ v ∈ V1, x ^ badc E ε p V2 I (v :: l) =
    x ^ badc E ε p V2 I l * (#V1 + (x - 1) * #(V1.filter fun v => ¬ Useful E ε p V2 I l v)) := by
   have : ∀ v ∈ V1, x ^ badc E ε p V2 I (v :: l) = x ^ badc E ε p V2 I l *
     (1 + (x - 1) * (if ¬ Useful E ε p V2 I l v then 1 else 0)) := by
    intro v _
    by_cases hu : Useful E ε p V2 I l v
    · simp [badc, hu]
    · simp [badc, hu, pow_succ]
   rw [sum_congr rfl this, ← mul_sum, sum_add_distrib, ← mul_sum, sum_boole]
   simp
  rw [sum_congr rfl fun l _ => hin l, pow_succ]
  calc ∑ l ∈ seqs V1 c, x ^ badc E ε p V2 I l *
        (#V1 + (x - 1) * #(V1.filter fun v => ¬ Useful E ε p V2 I l v))
      ≤ ∑ l ∈ seqs V1 c, x ^ badc E ε p V2 I l * (#V1 + (x - 1) * b) := by
        refine sum_le_sum fun l _ => mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by linarith) _)
        have := hb l
        have : (x - 1) * (#(V1.filter fun v => ¬ Useful E ε p V2 I l v) : ℝ) ≤ (x - 1) * b :=
          mul_le_mul_of_nonneg_left this (by linarith)
        linarith
    _ = (∑ l ∈ seqs V1 c, x ^ badc E ε p V2 I l) * (#V1 + (x - 1) * b) := by rw [sum_mul]
    _ ≤ (#V1 + (x - 1) * b) ^ c * (#V1 + (x - 1) * b) := mul_le_mul_of_nonneg_right ih hB0
open Classical in
theorem card_notUseful {ε p : ℝ} (hε : 0 ≤ ε) {V1 : Finset α} {V2 : Finset β}
  (hreg : LReg E ε p V1 V2) (I : ℕ) (l : List α) :
  (#(V1.filter fun v => ¬ Useful E ε p V2 I l v) : ℝ) ≤ I * ε * #V1 := by
 have hsub : V1.filter (fun v => ¬ Useful E ε p V2 I l v) ⊆ (range I).biUnion fun i =>
   V1.filter fun v => ε * #V2 ≤ #(cls E V2 l i) ∧
    (#((cls E V2 l i).filter (E v)) : ℝ) < (1 - ε) * p * #(cls E V2 l i) := by
  intro v hv
  obtain ⟨hv1, hnu⟩ := mem_filter.mp hv
  simp only [Useful, not_forall, not_le] at hnu
  obtain ⟨i, hi, hc, hlt⟩ := hnu
  exact mem_biUnion.mpr ⟨i, mem_range.mpr hi, mem_filter.mpr ⟨hv1, hc, hlt⟩⟩
 have hcard := (card_le_card hsub).trans card_biUnion_le
 have heach : ∀ i ∈ range I, (#(V1.filter fun v => ε * #V2 ≤ #(cls E V2 l i) ∧
   (#((cls E V2 l i).filter (E v)) : ℝ) < (1 - ε) * p * #(cls E V2 l i)) : ℝ) ≤ ε * #V1 := by
  intro i _
  by_cases hc : ε * #V2 ≤ #(cls E V2 l i)
  · refine le_trans ?_ (lowdeg_left E hε hreg (cls E V2 l i) (filter_subset _ _) hc)
    exact_mod_cast card_le_card fun v hv => by
     obtain ⟨h1, -, h3⟩ := mem_filter.mp hv; exact mem_filter.mpr ⟨h1, h3⟩
  · have : V1.filter (fun v => ε * #V2 ≤ #(cls E V2 l i) ∧
      (#((cls E V2 l i).filter (E v)) : ℝ) < (1 - ε) * p * #(cls E V2 l i)) = ∅ := by
     rw [filter_eq_empty_iff]; intro v _ h; exact hc h.1
    rw [this]; simp; positivity
 calc (#(V1.filter fun v => ¬ Useful E ε p V2 I l v) : ℝ)
     ≤ ∑ i ∈ range I, (#(V1.filter fun v => ε * #V2 ≤ #(cls E V2 l i) ∧
         (#((cls E V2 l i).filter (E v)) : ℝ) < (1 - ε) * p * #(cls E V2 l i)) : ℝ) := by
       exact_mod_cast hcard
   _ ≤ ∑ i ∈ range I, ε * #V1 := sum_le_sum heach
   _ = I * ε * #V1 := by rw [sum_const, card_range, nsmul_eq_mul]; ring
def Cover (ν Dd : ℝ) (V2 : Finset β) (C : Finset α) : Prop :=
 (1 - ν) * #V2 ≤ (#(V2.filter fun y => (1 - ν) * Dd ≤ (#(C.filter (E · y)) : ℝ)) : ℝ)
theorem cover_of_good {ε p ν : ℝ} (hε : 0 ≤ ε) (hq : 0 ≤ (1 - ε) * p) (hq1 : (1 - ε) * p ≤ 1)
  (V2 : Finset β) (I : ℕ) (Dd : ℝ) (hI : (1 - ν) * Dd ≤ I) (l : List α) (hl : l.Nodup)
  (hU : U ((1 - ε) * p) (good E ε p V2 I l) I
   + good E ε p V2 I l * ((1 - ε) * p) * ε ≤ ν) :
  Cover E ν Dd V2 l.toFinset := by
 have h := Hc_ge E hε hq hq1 V2 I l I le_rfl
 unfold Cover
 refine le_trans ?_ (le_trans h ?_)
 · have hn : (0 : ℝ) ≤ #V2 := by positivity
   nlinarith
 · unfold Hc
   exact_mod_cast card_le_card fun y hy => by
    obtain ⟨hy, hd⟩ := mem_filter.mp hy
    refine mem_filter.mpr ⟨hy, hI.trans ?_⟩
    rw [← degL_eq_card E l hl]
    exact_mod_cast hd
open Classical in
theorem cover_count {ε p ν b : ℝ} (hε : 0 ≤ ε) (hq : 0 ≤ (1 - ε) * p) (hq1 : (1 - ε) * p ≤ 1)
  (hβ : 0 ≤ b) {V1 : Finset α} {V2 : Finset β} (hreg : LReg E ε p V1 V2) (c k I : ℕ)
  (hI : (1 - ν) * (c * p) ≤ I)
  (hU : ∀ g : ℕ, c < g + k → g ≤ c → U ((1 - ε) * p) g I + g * ((1 - ε) * p) * ε ≤ ν)
  (x : ℝ) (hx : 1 ≤ x)
  (hcount : (#V1 + (x - 1) * (I * ε * #V1)) ^ c / x ^ k ≤ b ^ c * ((#V1 + 1 - c : ℕ) : ℝ) ^ c) :
  (#((V1.powersetCard c).filter fun C => ¬ Cover E ν (c * p) V2 C) : ℝ)
   ≤ b ^ c * (#V1).choose c := by
 set Bad := (V1.powersetCard c).filter fun C => ¬ Cover E ν (c * p) V2 C
 set perms : Finset α → Finset (List α) := fun C => C.toList.permutations.toFinset
 have hperm_mem (C : Finset α) (l : List α) (hl : l ∈ perms C) :
   l.Perm C.toList := List.mem_permutations.mp (List.mem_toFinset.mp hl)
 have hbadseq : Bad.biUnion perms ⊆ (seqs V1 c).filter fun l => k ≤ badc E ε p V2 I l := by
  intro l hl
  obtain ⟨C, hC, hlC⟩ := mem_biUnion.mp hl
  obtain ⟨hC1, hC2⟩ := mem_filter.mp hC
  obtain ⟨hCV, hCc⟩ := mem_powersetCard.mp hC1
  have hp := hperm_mem C l hlC
  have hnd : l.Nodup := hp.nodup_iff.mpr C.nodup_toList
  have hlen : l.length = c := by rw [hp.length_eq, length_toList, hCc]
  have hfin : l.toFinset = C := by
   rw [List.toFinset_eq_of_perm l C.toList hp, toList_toFinset]
  refine mem_filter.mpr ⟨(mem_seqs V1 c l).mpr ⟨hlen, fun v hv => hCV ?_⟩, ?_⟩
  · rw [← hfin]; exact List.mem_toFinset.mpr hv
  · by_contra hk
    push_neg at hk
    have hgb := good_add_badc E ε p V2 I l
    apply hC2
    rw [← hfin]
    exact cover_of_good E hε hq hq1 V2 I (c * p) hI l hnd (hU _ (by omega) (by omega))
 have hcardperm : ∀ C ∈ Bad, #(perms C) = c.factorial := by
  intro C hC
  have hCc := (mem_powersetCard.mp (mem_filter.mp hC).1).2
  rw [List.toFinset_card_of_nodup (List.nodup_permutations _ C.nodup_toList),
   List.length_permutations, length_toList, hCc]
 have hdisj : ∀ C ∈ Bad, ∀ C' ∈ Bad, C ≠ C' → Disjoint (perms C) (perms C') := by
  intro C _ C' _ hne
  rw [Finset.disjoint_left]
  intro l h1 h2
  apply hne
  rw [← toList_toFinset C, ← toList_toFinset C', ← List.toFinset_eq_of_perm _ _ (hperm_mem C l h1),
   ← List.toFinset_eq_of_perm _ _ (hperm_mem C' l h2)]
 have hbiU : #(Bad.biUnion perms) = #Bad * c.factorial := by
  rw [card_biUnion hdisj, sum_congr rfl hcardperm, sum_const, smul_eq_mul]
 have hx0 : 0 < x ^ k := pow_pos (by linarith) k
 have hmark : (#((seqs V1 c).filter fun l => k ≤ badc E ε p V2 I l) : ℝ) * x ^ k ≤
   (#V1 + (x - 1) * (I * ε * #V1)) ^ c := by
  refine le_trans ?_ (gen_bound E ε p V1 V2 I x _ hx (card_notUseful E hε hreg I) c)
  rw [← nsmul_eq_mul, ← sum_const]
  refine le_trans (sum_le_sum fun l hl => pow_le_pow_right₀ hx (mem_filter.mp hl).2) ?_
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => pow_nonneg (by linarith) _
 have hseq : (#((seqs V1 c).filter fun l => k ≤ badc E ε p V2 I l) : ℝ)
   ≤ b ^ c * ((#V1 + 1 - c : ℕ) : ℝ) ^ c := by
  rw [← le_div_iff₀ hx0] at hmark
  exact hmark.trans hcount
 have hdesc : ((#V1 + 1 - c : ℕ) : ℝ) ^ c ≤ c.factorial * (#V1).choose c := by
  have := Nat.pow_sub_le_descFactorial (#V1) c
  rw [Nat.descFactorial_eq_factorial_mul_choose] at this
  exact_mod_cast this
 have hfac : (0 : ℝ) < c.factorial := by exact_mod_cast Nat.factorial_pos c
 have hmain : (#Bad : ℝ) * c.factorial ≤ b ^ c * (c.factorial * (#V1).choose c) := by
  have h1 : ((#Bad * c.factorial : ℕ) : ℝ) ≤ #((seqs V1 c).filter fun l => k ≤ badc E ε p V2 I l) := by
   rw [← hbiU]; exact_mod_cast card_le_card hbadseq
  push_cast at h1
  exact h1.trans (hseq.trans (mul_le_mul_of_nonneg_left hdesc (pow_nonneg hβ c)))
 have : (#Bad : ℝ) * c.factorial ≤ b ^ c * (#V1).choose c * c.factorial := by
  nlinarith
 exact le_of_mul_le_mul_right this hfac
open Classical in
theorem cover_of_large {ε p ν : ℝ} (hε : 0 ≤ ε) (hεν : ε ≤ ν) {V1 : Finset α} {V2 : Finset β}
  (hreg : LReg E ε p V1 V2) (C : Finset α) (hC : C ⊆ V1) (hCs : ε * #V1 ≤ #C) (hp : 0 ≤ p) :
  Cover E ν (#C * p) V2 C := by
 have h := lowdeg_right E hε hreg C hC hCs
 have hsplit := card_filter_add_card_filter_not (s := V2)
  (fun y => (#(C.filter (E · y)) : ℝ) < (1 - ε) * p * #C)
 unfold Cover
 have hsub : V2.filter (fun y => ¬ (#(C.filter (E · y)) : ℝ) < (1 - ε) * p * #C) ⊆
   V2.filter fun y => (1 - ν) * (#C * p) ≤ (#(C.filter (E · y)) : ℝ) := by
  intro y hy
  obtain ⟨hy, hn⟩ := mem_filter.mp hy
  refine mem_filter.mpr ⟨hy, le_trans ?_ (not_lt.mp hn)⟩
  have : (0 : ℝ) ≤ #C * p := by positivity
  nlinarith
 have h2 : ((#(V2.filter fun y => ¬ (#(C.filter (E · y)) : ℝ) < (1 - ε) * p * #C) : ℕ) : ℝ) ≤
   #(V2.filter fun y => (1 - ν) * (#C * p) ≤ (#(C.filter (E · y)) : ℝ)) := by
  exact_mod_cast card_le_card hsub
 have h3 : ((#(V2.filter fun y => (#(C.filter (E · y)) : ℝ) < (1 - ε) * p * #C) : ℕ) : ℝ) +
   #(V2.filter fun y => ¬ (#(C.filter (E · y)) : ℝ) < (1 - ε) * p * #C) = #V2 := by
  exact_mod_cast hsplit
 have : (0 : ℝ) ≤ #V2 := by positivity
 nlinarith
set_option maxHeartbeats 2000000 in
open Classical in
theorem cover_lemma {ν b D ε p : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1 / 2) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
  (hD : 256 / ν ^ 3 ≤ D) (N0 : ℕ) (hN0 : 2 ≤ ν * N0) (hε0 : 0 < ε) (hεν : ε ≤ ν / 4)
  (hεD : ε * (D + 1) ≤ ν / 2) (hθ : (D + 2) * ε ≤ (b / 4) ^ N0) (hp0 : 0 < p) (hp1 : p ≤ 1)
  {V1 : Finset α} {V2 : Finset β} (hreg : LReg E ε p V1 V2) (c : ℕ) (hc : c = ⌈D / p⌉₊) :
  (#((V1.powersetCard c).filter fun C => ¬ Cover E ν (c * p) V2 C) : ℝ)
   ≤ b ^ c * (#V1).choose c := by
 have hDpos : 0 < D := lt_of_lt_of_le (by positivity) hD
 have hcp1 : D ≤ c * p := by
  have h1 : D / p ≤ c := by rw [hc]; exact Nat.le_ceil _
  rwa [div_le_iff₀ hp0] at h1
 have hcp2 : c * p < D + 1 := by
  have h1 : (c : ℝ) < D / p + 1 := by rw [hc]; exact Nat.ceil_lt_add_one (div_pos hDpos hp0).le
  have h2 : (c : ℝ) * p < (D / p + 1) * p := mul_lt_mul_of_pos_right h1 hp0
  have h3 : (D / p + 1) * p = D + p := by field_simp
  linarith
 have hcpos : (0 : ℝ) < c := by
  by_contra h; push_neg at h
  have : (c : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg _)
  rw [this, zero_mul] at hcp1; linarith
 by_cases hlarge : (#V1 : ℝ) < 2 * c
 ·
  have : (V1.powersetCard c).filter (fun C => ¬ Cover E ν (c * p) V2 C) = ∅ := by
   rw [filter_eq_empty_iff]
   intro C hC hnc
   obtain ⟨hCV, hCc⟩ := mem_powersetCard.mp hC
   apply hnc
   have hCs : ε * #V1 ≤ #C := by
    rw [hCc]
    have : ε * #V1 ≤ (1 / 8) * #V1 :=
     mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    linarith
   have := cover_of_large E (ν := ν) hε0.le (by linarith) hreg C hCV hCs hp0.le
   rwa [hCc] at this
  rw [this, card_empty, Nat.cast_zero]
  positivity
 push_neg at hlarge
 set q := (1 - ε) * p with hq
 have hq0 : 0 ≤ q := mul_nonneg (by linarith) hp0.le
 have hq1 : q ≤ 1 := by nlinarith
 have hqp : (7 / 8) * p ≤ q := by nlinarith
 set k := ⌈ν * c / 2⌉₊ with hk
 set I := ⌈(1 - ν) * (c * p)⌉₊ with hI
 have hk1 : ν * c / 2 ≤ k := Nat.le_ceil _
 have hk2 : (k : ℝ) < ν * c / 2 + 1 := Nat.ceil_lt_add_one (by positivity)
 have hI1 : (1 - ν) * (c * p) ≤ I := Nat.le_ceil _
 have hI2 : (I : ℝ) < (1 - ν) * (c * p) + 1 := Nat.ceil_lt_add_one (by nlinarith)
 have hIpos : 1 ≤ I := by
  have : (0 : ℝ) < I := lt_of_lt_of_le (by nlinarith) hI1
  exact_mod_cast this
 obtain ⟨I', hI'⟩ : ∃ I', I = I' + 1 := ⟨I - 1, by omega⟩
 refine cover_count E hε0.le hq0 hq1 hb0 hreg c k I hI1 ?_ ((I : ℝ) * ε)⁻¹ ?_ ?_
 ·
  intro g hg hgc
  have hgR : (1 - ν / 2) * c ≤ g := by
   have : (c : ℝ) + 1 ≤ g + k := by exact_mod_cast (show c + 1 ≤ g + k by omega)
   linarith
  have hgc' : (g : ℝ) ≤ c := by exact_mod_cast hgc
  have hqg : D / 2 ≤ q * g := by
   have h1 : (7 / 8) * p * ((1 - ν / 2) * c) ≤ q * g :=
    mul_le_mul hqp hgR (mul_nonneg (by linarith) (Nat.cast_nonneg _)) hq0
   have e : (7 / 8) * p * ((1 - ν / 2) * c) = (7 / 8) * (1 - ν / 2) * (c * p) := by ring
   have h2 : (1 / 2) * (c * p) ≤ (7 / 8) * (1 - ν / 2) * (c * p) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
   linarith
  have hU := U_chernoff q (ν / 4) g I' hq0 hq1 (by positivity) (by linarith) (by
   have e : (I' : ℝ) = I - 1 := by rw [hI']; push_cast; ring
   rw [e]
   have h1 : (1 - ν) * (c * p) ≤ (1 - ν / 4) * q * ((1 - ν / 2) * c) := by
    rw [hq]
    have hc0 : 0 ≤ (c : ℝ) * p := by positivity
    have : (1 - ν) ≤ (1 - ν / 4) * (1 - ε) * (1 - ν / 2) := by
     have ha : 1 - ν / 2 ≤ (1 - ν / 4) * (1 - ε) := by
      nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ ν / 4) hε0.le]
     have hb : (1 - ν / 2) * (1 - ν / 2) ≤ (1 - ν / 4) * (1 - ε) * (1 - ν / 2) :=
      mul_le_mul_of_nonneg_right ha (by linarith)
     nlinarith
    nlinarith
   have h2 : (1 - ν / 4) * q * ((1 - ν / 2) * c) ≤ (1 - ν / 4) * q * g :=
    mul_le_mul_of_nonneg_left hgR (mul_nonneg (by linarith) hq0)
   linarith)
  rw [← hI'] at hU
  have hy : 2 / ν ≤ (ν / 4) ^ 2 * q * g / 4 := by
   have : (ν / 4) ^ 2 * q * g / 4 = ν ^ 2 / 64 * (q * g) := by ring
   rw [this]
   have h1 : ν ^ 2 / 64 * (D / 2) ≤ ν ^ 2 / 64 * (q * g) :=
    mul_le_mul_of_nonneg_left hqg (by positivity)
   have h2 : 2 / ν ≤ ν ^ 2 / 64 * (D / 2) := by
    have h3 : 256 ≤ D * ν ^ 3 := (div_le_iff₀ (by positivity)).mp hD
    have e : ν ^ 2 / 64 * (D / 2) = (D * ν ^ 3) / (128 * ν) := by field_simp; ring
    have e2 : 2 / ν = 256 / (128 * ν) := by field_simp; ring
    rw [e, e2]
    gcongr
   linarith
  have hexp : Real.exp (-((ν / 4) ^ 2 * q * g / 4)) ≤ ν / 2 := by
   set y := (ν / 4) ^ 2 * q * g / 4
   have hy0 : 0 < y := lt_of_lt_of_le (by positivity) hy
   rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
   have := Real.add_one_le_exp y
   have : 2 / ν ≤ y := hy
   have e : (ν / 2)⁻¹ = 2 / ν := by field_simp
   linarith
  have herr : g * q * ε ≤ ν / 2 := by
   have hqp' : q ≤ p := by rw [hq]; nlinarith [mul_nonneg hε0.le hp0.le]
   have h1 : (g : ℝ) * q ≤ c * p :=
    mul_le_mul hgc' hqp' hq0 (Nat.cast_nonneg _)
   have h2 : (g : ℝ) * q * ε ≤ c * p * ε := mul_le_mul_of_nonneg_right h1 hε0.le
   have h3 : (c : ℝ) * p * ε ≤ (D + 1) * ε := mul_le_mul_of_nonneg_right hcp2.le hε0.le
   linarith
  linarith
 ·
  have hIR : (I : ℝ) < D + 2 := by nlinarith
  have hIe : (I : ℝ) * ε ≤ 1 := by
   have : (b / 4) ^ N0 ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
   have : (I : ℝ) * ε ≤ (D + 2) * ε := mul_le_mul_of_nonneg_right hIR.le hε0.le
   linarith
  have hIe0 : 0 < (I : ℝ) * ε := mul_pos (by exact_mod_cast hIpos) hε0
  exact one_le_inv₀ hIe0 |>.mpr hIe
 ·
  set m : ℝ := (#V1 : ℝ)
  have hIR : (I : ℝ) < D + 2 := by nlinarith
  have hIe0 : 0 < (I : ℝ) * ε := mul_pos (by exact_mod_cast hIpos) hε0
  have hθ' : (I : ℝ) * ε ≤ (b / 4) ^ N0 :=
   le_trans (mul_le_mul_of_nonneg_right hIR.le hε0.le) hθ
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  have hbase : m + ((I * ε)⁻¹ - 1) * (I * ε * m) ≤ 2 * m := by
   have : ((I : ℝ) * ε)⁻¹ * (I * ε * m) = m := by field_simp
   nlinarith
  have hpowk : ((I : ℝ) * ε) ^ k ≤ (b / 4) ^ c := by
   have h1 : ((I : ℝ) * ε) ^ k ≤ ((b / 4) ^ N0) ^ k := pow_le_pow_left₀ hIe0.le hθ' k
   rw [← pow_mul] at h1
   have hNk : c ≤ N0 * k := by
    have : (c : ℝ) ≤ N0 * k := by
     have h2 : (N0 : ℝ) * (ν * c / 2) ≤ N0 * k := mul_le_mul_of_nonneg_left hk1 (by positivity)
     nlinarith
    exact_mod_cast this
   exact h1.trans (pow_le_pow_of_le_one (by positivity) (by linarith) hNk)
  have hcm : ((#V1 + 1 - c : ℕ) : ℝ) ≥ m / 2 := by
   have hcV : c ≤ #V1 := by
    have : (c : ℝ) ≤ #V1 := by linarith
    exact_mod_cast this
   rw [Nat.cast_sub (by omega)]; push_cast; linarith
  rw [inv_pow, div_inv_eq_mul]
  calc (m + ((I * ε)⁻¹ - 1) * (I * ε * m)) ^ c * ((I : ℝ) * ε) ^ k
      ≤ (2 * m) ^ c * (b / 4) ^ c := by
        refine mul_le_mul (pow_le_pow_left₀ ?_ hbase c) hpowk (by positivity) (by positivity)
        have : 0 ≤ ((I : ℝ) * ε)⁻¹ - 1 := by
          have : (I : ℝ) * ε ≤ 1 := hθ'.trans (pow_le_one₀ (by positivity) (by linarith))
          have := one_le_inv₀ hIe0 |>.mpr this
          linarith
        positivity
    _ = b ^ c * (m / 2) ^ c := by rw [← mul_pow, ← mul_pow]; ring_nf
    _ ≤ b ^ c * ((#V1 + 1 - c : ℕ) : ℝ) ^ c :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hcm c) (pow_nonneg hb0 c)
end
end GKRS
namespace GKRS
open Finset
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
section
variable (E : α → β → Prop) [DecidableRel E]
def Supercover (ν Dd : ℝ) (c : ℕ) (V2 : Finset β) (S : Finset α) : Prop :=
 ∀ C ⊆ S, #C = c → Cover E ν Dd V2 C
open Classical in
theorem supercover_count (ν Dd : ℝ) (V1 : Finset α) (V2 : Finset β) (c s : ℕ) (hcs : c ≤ s) :
  #((V1.powersetCard s).filter fun S => ¬ Supercover E ν Dd c V2 S) ≤
   #((V1.powersetCard c).filter fun C => ¬ Cover E ν Dd V2 C) * (#V1 - c).choose (s - c) := by
 set BadC := (V1.powersetCard c).filter fun C => ¬ Cover E ν Dd V2 C
 have hsub : (V1.powersetCard s).filter (fun S => ¬ Supercover E ν Dd c V2 S) ⊆
   BadC.biUnion fun C => ((V1 \ C).powersetCard (s - c)).image fun T => C ∪ T := by
  intro S hS
  obtain ⟨hS1, hS2⟩ := mem_filter.mp hS
  obtain ⟨hSV, hSs⟩ := mem_powersetCard.mp hS1
  simp only [Supercover, not_forall] at hS2
  obtain ⟨C, hCS, hCc, hnc⟩ := hS2
  refine mem_biUnion.mpr ⟨C, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hCS.trans hSV, hCc⟩, hnc⟩, ?_⟩
  refine mem_image.mpr ⟨S \ C, mem_powersetCard.mpr ⟨sdiff_subset_sdiff hSV le_rfl, ?_⟩, ?_⟩
  · rw [card_sdiff_of_subset hCS, hSs, hCc]
  · exact union_sdiff_of_subset hCS
 refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
 rw [← smul_eq_mul, ← sum_const]
 refine sum_le_sum fun C hC => card_image_le.trans ?_
 have hCV := (mem_powersetCard.mp (mem_filter.mp hC).1)
 rw [card_powersetCard, card_sdiff_of_subset hCV.1, hCV.2]
lemma eC_union (A A' : Finset α) (B : Finset β) (h : Disjoint A A') :
  eC E (A ∪ A') B = eC E A B + eC E A' B := by
 rw [eC_eq_sum, eC_eq_sum, eC_eq_sum, sum_union h]
lemma eC_mono (A A' : Finset α) (B : Finset β) (h : A ⊆ A') : eC E A B ≤ eC E A' B := by
 rw [eC_eq_sum, eC_eq_sum]
 exact sum_le_sum_of_subset_of_nonneg h fun _ _ _ => Nat.zero_le _
lemma eC_of_cover {ν Dd : ℝ} (hν : ν ≤ 1) (hD : 0 ≤ Dd) (V2 : Finset β) (C : Finset α)
  (hC : Cover E ν Dd V2 C) (B : Finset β) (hB : B ⊆ V2) :
  (#B - ν * #V2) * ((1 - ν) * Dd) ≤ (eC E C B : ℝ) := by
 set G := V2.filter fun y => (1 - ν) * Dd ≤ (#(C.filter (E · y)) : ℝ)
 have hK : 0 ≤ (1 - ν) * Dd := mul_nonneg (by linarith) hD
 have hBG : (#B : ℝ) - ν * #V2 ≤ #(B ∩ G) := by
  have h1 := card_union_add_card_inter B G
  have h2 : #(B ∪ G) ≤ #V2 := card_le_card (union_subset hB (filter_subset _ _))
  have h3 : ((#(B ∪ G) : ℕ) : ℝ) + #(B ∩ G) = #B + #G := by exact_mod_cast h1
  have h4 : ((#(B ∪ G) : ℕ) : ℝ) ≤ #V2 := by exact_mod_cast h2
  unfold Cover at hC
  linarith
 have he : ((#(B ∩ G) : ℕ) : ℝ) * ((1 - ν) * Dd) ≤ eC E C B := by
  rw [eC_eq_sum']
  push_cast
  calc ((#(B ∩ G) : ℕ) : ℝ) * ((1 - ν) * Dd) = ∑ y ∈ B ∩ G, (1 - ν) * Dd := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ y ∈ B ∩ G, (#(C.filter (E · y)) : ℝ) :=
        sum_le_sum fun y hy => (mem_filter.mp (mem_inter.mp hy).2).2
    _ ≤ ∑ y ∈ B, (#(C.filter (E · y)) : ℝ) :=
        sum_le_sum_of_subset_of_nonneg inter_subset_left fun _ _ _ => by positivity
 have := mul_le_mul_of_nonneg_right hBG hK
 linarith
theorem eC_of_supercover {ν Dd : ℝ} (hν : ν ≤ 1) (hD : 0 ≤ Dd) (c : ℕ) (V2 : Finset β)
  (S : Finset α) (hS : Supercover E ν Dd c V2 S) (B : Finset β) (hB : B ⊆ V2)
  (hBs : ν * #V2 ≤ #B) :
  ∀ n (A : Finset α), #A / c = n → A ⊆ S →
   (n : ℝ) * ((#B - ν * #V2) * ((1 - ν) * Dd)) ≤ eC E A B := by
 intro n
 induction n with
 | zero => intro A _ _; simp
 | succ n ih =>
  intro A hA hAS
  have hc : 0 < c := by
   rcases Nat.eq_zero_or_pos c with h | h
   · rw [h, Nat.div_zero] at hA; omega
   · exact h
  have hcA : c ≤ #A := by
   by_contra h; push_neg at h
   rw [Nat.div_eq_of_lt h] at hA; omega
  obtain ⟨C, hCA, hCc⟩ := exists_subset_card_eq hcA
  have hrest : #(A \ C) / c = n := by
   have e : #A = #(A \ C) + c := by rw [card_sdiff_of_subset hCA, hCc]; omega
   rw [e, Nat.add_div_right _ hc] at hA; omega
  have h1 := ih (A \ C) hrest (sdiff_subset.trans hAS)
  have h2 := eC_of_cover E hν hD V2 C (hS C (hCA.trans hAS) hCc) B hB
  have hsplit : eC E A B = eC E C B + eC E (A \ C) B := by
   rw [← eC_union E C (A \ C) B disjoint_sdiff, union_sdiff_of_subset hCA]
  rw [hsplit]; push_cast
  linarith
lemma nat_div_ge' (x c : ℕ) (hc : 0 < c) : (x : ℝ) / c - 1 ≤ ((x / c : ℕ) : ℝ) := by
 have h1 := Nat.div_add_mod x c
 have h2 := Nat.mod_lt x hc
 have hcR : (0 : ℝ) < c := by exact_mod_cast hc
 rw [div_sub_one hcR.ne', div_le_iff₀ hcR]
 have : (x : ℝ) = c * (x / c : ℕ) + (x % c : ℕ) := by exact_mod_cast h1.symm
 have : ((x % c : ℕ) : ℝ) < c := by exact_mod_cast h2
 nlinarith
theorem eC_of_blocks {ν p : ℝ} (hν : ν ≤ 1) (hp : 0 ≤ p) (c : ℕ) (hc : 0 < c) (V2 : Finset β)
  (Q : Finset α) {ι : Type*} [DecidableEq ι] (J : Finset ι) (S : ι → Finset α)
  (hdisj : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (S i) (S j)) (hSQ : ∀ j ∈ J, S j ⊆ Q)
  (hsc : ∀ j ∈ J, Supercover E ν (c * p) c V2 (S j)) (R0 : ℝ)
  (hR : (#Q : ℝ) ≤ #(J.biUnion S) + R0) (A : Finset α) (hA : A ⊆ Q) (B : Finset β)
  (hB : B ⊆ V2) (hBs : ν * #V2 ≤ #B) :
  ((#A - R0) / c - #J) * ((#B - ν * #V2) * ((1 - ν) * (c * p))) ≤ (eC E A B : ℝ) := by
 set K := (#B - ν * #V2) * ((1 - ν) * (c * p))
 have hK : 0 ≤ K := mul_nonneg (by linarith) (mul_nonneg (by linarith) (by positivity))
 have hcR : (0 : ℝ) < c := by exact_mod_cast hc
 set U := J.biUnion S
 have hsum : ∑ j ∈ J, eC E (A ∩ S j) B ≤ eC E A B := by
  have : eC E (J.biUnion fun j => A ∩ S j) B = ∑ j ∈ J, eC E (A ∩ S j) B := by
   rw [eC_eq_sum, sum_biUnion]
   · exact sum_congr rfl fun j _ => (eC_eq_sum E _ _).symm
   · intro i hi j hj hij
     exact disjoint_of_subset_left inter_subset_right
      (disjoint_of_subset_right inter_subset_right (hdisj i hi j hj hij))
  rw [← this]
  exact eC_mono E _ _ _ (biUnion_subset.mpr fun j _ => inter_subset_left)
 have hblock : ∀ j ∈ J, ((#(A ∩ S j) : ℝ) / c - 1) * K ≤ eC E (A ∩ S j) B := by
  intro j hj
  have h := eC_of_supercover E hν (by positivity) c V2 (S j) (hsc j hj) B hB hBs _ (A ∩ S j) rfl
   inter_subset_right
  exact le_trans (mul_le_mul_of_nonneg_right (nat_div_ge' _ c hc) hK) h
 have hcardU : (#A : ℝ) - R0 ≤ ∑ j ∈ J, (#(A ∩ S j) : ℝ) := by
  have e1 : ∑ j ∈ J, #(A ∩ S j) = #(A ∩ U) := by
   rw [inter_biUnion, card_biUnion]
   intro i hi j hj hij
   exact disjoint_of_subset_left inter_subset_right
    (disjoint_of_subset_right inter_subset_right (hdisj i hi j hj hij))
  have e2 : #(A \ U) + #(A ∩ U) = #A := card_sdiff_add_card_inter A U
  have e3 : #(A \ U) ≤ #(Q \ U) := card_le_card (sdiff_subset_sdiff hA le_rfl)
  have hUQ : U ⊆ Q := biUnion_subset.mpr hSQ
  have e4 : #(Q \ U) + #U = #Q := card_sdiff_add_card_eq_card hUQ
  have : ((∑ j ∈ J, #(A ∩ S j) : ℕ) : ℝ) = #(A ∩ U) := by exact_mod_cast e1
  push_cast at this
  rw [this]
  have e2' : ((#(A \ U) : ℕ) : ℝ) + #(A ∩ U) = #A := by exact_mod_cast e2
  have e3' : ((#(A \ U) : ℕ) : ℝ) ≤ #(Q \ U) := by exact_mod_cast e3
  have e4' : ((#(Q \ U) : ℕ) : ℝ) + #U = #Q := by exact_mod_cast e4
  linarith
 calc ((#A - R0) / c - #J) * K
     ≤ (∑ j ∈ J, ((#(A ∩ S j) : ℝ) / c - 1)) * K := by
       refine mul_le_mul_of_nonneg_right ?_ hK
       rw [sum_sub_distrib, ← sum_div, sum_const, nsmul_eq_mul, mul_one]
       have := div_le_div_of_nonneg_right hcardU hcR.le
       linarith
   _ = ∑ j ∈ J, ((#(A ∩ S j) : ℝ) / c - 1) * K := by rw [sum_mul]
   _ ≤ ∑ j ∈ J, (eC E (A ∩ S j) B : ℝ) := sum_le_sum hblock
   _ ≤ eC E A B := by exact_mod_cast hsum
theorem lreg_of_blocks {ν p ε' : ℝ} (hν0 : 0 ≤ ν) (hν : ν ≤ 1) (hp : 0 ≤ p) (hε' : 0 < ε')
  (c : ℕ) (hc : 0 < c) (V2 : Finset β) (Q : Finset α) {ι : Type*} [DecidableEq ι] (J : Finset ι) (S : ι → Finset α)
  (hdisj : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (S i) (S j)) (hSQ : ∀ j ∈ J, S j ⊆ Q)
  (hsc : ∀ j ∈ J, Supercover E ν (c * p) c V2 (S j)) (R0 : ℝ)
  (hR : (#Q : ℝ) ≤ #(J.biUnion S) + R0)
  (hsmall : R0 + #J * c ≤ 5 * ν * #Q) (hν' : 7 * ν ≤ ε' ^ 2) (hε1 : ε' ≤ 1) :
  LReg E ε' p Q V2 := by
 intro A hA B hB hAs hBs
 have hνε : ν ≤ ε' := by nlinarith
 have hBs' : ν * #V2 ≤ #B := le_trans (mul_le_mul_of_nonneg_right hνε (by positivity)) hBs
 have h := eC_of_blocks E hν hp c hc V2 Q J S hdisj hSQ hsc R0 hR A hA B hB hBs'
 refine le_trans ?_ h
 have hcR : (0 : ℝ) < c := by exact_mod_cast hc
 have hQA : ε' * #Q ≤ #A := hAs
 have h1 : R0 + #J * c ≤ (5 * ν / ε') * #A := by
  have : 5 * ν * #Q ≤ (5 * ν / ε') * #A := by
   rw [div_mul_eq_mul_div, le_div_iff₀ hε']
   have := mul_le_mul_of_nonneg_left hQA (by positivity : (0 : ℝ) ≤ 5 * ν)
   linarith
  linarith
 have h2 : ν * #V2 ≤ (ν / ε') * #B := by
  rw [div_mul_eq_mul_div, le_div_iff₀ hε']
  have := mul_le_mul_of_nonneg_left hBs hν0
  linarith
 have e : ((#A - R0) / c - #J) * ((#B - ν * #V2) * ((1 - ν) * (c * p)))
   = (#A - (R0 + #J * c)) * (#B - ν * #V2) * (1 - ν) * p := by
  field_simp; ring
 rw [e]
 set a := 5 * ν / ε'
 set b := ν / ε'
 have ha : 0 ≤ a := by positivity
 have hb : 0 ≤ b := by positivity
 have hab : a + b + ν ≤ ε' := by
  have : a + b = 6 * ν / ε' := by simp only [a, b]; ring
  rw [this]
  have : 6 * ν / ε' ≤ 6 / 7 * ε' := by
   rw [div_le_iff₀ hε']; nlinarith
  nlinarith
 have hA0 : (0 : ℝ) ≤ #A := by positivity
 have hB0 : (0 : ℝ) ≤ #B := by positivity
 have hX : (1 - a) * #A ≤ #A - (R0 + #J * c) := by linarith
 have hY : (1 - b) * #B ≤ #B - ν * #V2 := by linarith
 have ha1 : a ≤ 1 := by linarith
 have hb1 : b ≤ 1 := by linarith
 set X := R0 + #J * c
 set Y := ν * #V2
 have hP : (1 - a) * #A * ((1 - b) * #B) ≤ (#A - X) * (#B - Y) :=
  mul_le_mul hX hY (mul_nonneg (by linarith) hB0) (le_trans (mul_nonneg (by linarith) hA0) hX)
 have hQ : 1 - a - b - ν ≤ (1 - a) * (1 - b) * (1 - ν) := by
  nlinarith [mul_nonneg ha hb, mul_nonneg (mul_nonneg ha hb) (by linarith : (0 : ℝ) ≤ 1 - ν),
   mul_nonneg ha hν0, mul_nonneg hb hν0]
 have hAB : 0 ≤ p * (#A * #B) := by positivity
 have s1 : (1 - ε') * p * #A * #B ≤ (1 - a - b - ν) * (p * (#A * #B)) := by
  have := mul_le_mul_of_nonneg_right (show 1 - ε' ≤ 1 - a - b - ν by linarith) hAB
  linarith
 have s2 : (1 - a - b - ν) * (p * (#A * #B)) ≤ (1 - a) * (1 - b) * (1 - ν) * (p * (#A * #B)) :=
  mul_le_mul_of_nonneg_right hQ hAB
 have s3 : (1 - a) * #A * ((1 - b) * #B) * ((1 - ν) * p) ≤ (#A - X) * (#B - Y) * ((1 - ν) * p) :=
  mul_le_mul_of_nonneg_right hP (mul_nonneg (by linarith) hp)
 have e1 : (1 - a) * (1 - b) * (1 - ν) * (p * (#A * #B)) =
   (1 - a) * #A * ((1 - b) * #B) * ((1 - ν) * p) := by ring
 have e2 : (#A - X) * (#B - Y) * (1 - ν) * p = (#A - X) * (#B - Y) * ((1 - ν) * p) := by ring
 rw [e2]
 linarith
end
end GKRS
namespace GKRS
open Finset
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
lemma sum_seqs_add (V1 : Finset α) : ∀ (a b : ℕ) (f : List α → ℝ),
  ∑ l ∈ seqs V1 (a + b), f l = ∑ l₁ ∈ seqs V1 a, ∑ l₂ ∈ seqs V1 b, f (l₁ ++ l₂) := by
 intro a
 induction a with
 | zero => intro b f; simp [seqs]
 | succ a ih =>
  intro b f
  rw [show a + 1 + b = (a + b) + 1 by omega, sum_seqs_succ, sum_seqs_succ]
  refine sum_congr rfl fun v _ => ?_
  rw [ih b (fun l => f (v :: l))]
  rfl
lemma sum_seqs_one (V1 : Finset α) : ∀ c, ∑ l ∈ seqs V1 c, (1 : ℝ) = (#V1 : ℝ) ^ c := by
 intro c
 induction c with
 | zero => simp [seqs]
 | succ c ih =>
  rw [sum_seqs_succ, sum_congr rfl fun v _ => ih, sum_const, nsmul_eq_mul, pow_succ']
lemma length_of_mem_seqs {V1 : Finset α} {c : ℕ} {l : List α} (h : l ∈ seqs V1 c) : l.length = c :=
 ((mem_seqs V1 c l).mp h).1
section
variable (E : α → β → Prop) [DecidableRel E]
open Classical in
def PB (ν Dd : ℝ) (c : ℕ) (V2 : Finset β) (b : List α) : Prop :=
 b.Nodup ∧ ¬ Supercover E ν Dd c V2 b.toFinset
open Classical in
noncomputable def nb (ν Dd : ℝ) (c : ℕ) (V2 : Finset β) (s : ℕ) : ℕ → List α → ℕ
 | 0, _ => 0
 | t + 1, l => (if PB E ν Dd c V2 (l.take s) then 1 else 0) + nb ν Dd c V2 s t (l.drop s)
open Classical in
theorem gen_blocks (ν Dd : ℝ) (c : ℕ) (V1 : Finset α) (V2 : Finset β) (s : ℕ) (x : ℝ) :
  ∀ t r, ∑ l ∈ seqs V1 (s * t + r), x ^ nb E ν Dd c V2 s t l =
   (∑ b ∈ seqs V1 s, x ^ (if PB E ν Dd c V2 b then 1 else 0)) ^ t * (#V1 : ℝ) ^ r := by
 intro t
 induction t with
 | zero =>
  intro r
  rw [show s * 0 + r = r by ring]
  simp only [nb, pow_zero, one_mul]
  exact sum_seqs_one V1 r
 | succ t ih =>
  intro r
  rw [show s * (t + 1) + r = s + (s * t + r) by ring, sum_seqs_add]
  have h : ∀ l₁ ∈ seqs V1 s, ∑ l₂ ∈ seqs V1 (s * t + r), x ^ nb E ν Dd c V2 s (t + 1) (l₁ ++ l₂) =
    x ^ (if PB E ν Dd c V2 l₁ then 1 else 0) *
     ∑ l₂ ∈ seqs V1 (s * t + r), x ^ nb E ν Dd c V2 s t l₂ := by
   intro l₁ hl₁
   have hlen := length_of_mem_seqs hl₁
   rw [mul_sum]
   refine sum_congr rfl fun l₂ _ => ?_
   simp only [nb, List.take_left' hlen, List.drop_left' hlen, pow_add]
  rw [sum_congr rfl h, ← sum_mul, ih r, pow_succ]
  ring
open Classical in
theorem card_PB (ν Dd : ℝ) (c : ℕ) (V1 : Finset α) (V2 : Finset β) (s : ℕ) :
  #((seqs V1 s).filter (PB E ν Dd c V2)) ≤
   s.factorial * #((V1.powersetCard s).filter fun S => ¬ Supercover E ν Dd c V2 S) := by
 refine (card_le_mul_card_image (f := fun b : List α => b.toFinset) _ s.factorial ?_).trans
  (Nat.mul_le_mul_left _ (card_le_card ?_))
 · intro S hS
   obtain ⟨b, hb, rfl⟩ := mem_image.mp hS
   obtain ⟨hb1, hb2, -⟩ := mem_filter.mp hb
   have hlen := length_of_mem_seqs hb1
   have hcard : #b.toFinset = s := by rw [List.toFinset_card_of_nodup hb2, hlen]
   calc #((seqs V1 s).filter (PB E ν Dd c V2) |>.filter fun a => a.toFinset = b.toFinset)
       ≤ #(b.toFinset.toList.permutations.toFinset) := by
         refine card_le_card fun a ha => ?_
         obtain ⟨ha1, ha2⟩ := mem_filter.mp ha
         have hand := (mem_filter.mp ha1).2.1
         refine List.mem_toFinset.mpr (List.mem_permutations.mpr ?_)
         have h1 : a.toFinset = b.toFinset.toList.toFinset := by rw [toList_toFinset, ha2]
         have h2 := List.toFinset_eq_iff_perm_dedup.mp h1
         rwa [hand.dedup, (nodup_toList _).dedup] at h2
     _ = s.factorial := by
         rw [List.toFinset_card_of_nodup (List.nodup_permutations _ (nodup_toList _)),
           List.length_permutations, length_toList, hcard]
 · intro S hS
   obtain ⟨b, hb, rfl⟩ := mem_image.mp hS
   obtain ⟨hb1, hb2, hb3⟩ := mem_filter.mp hb
   have hlen := length_of_mem_seqs hb1
   refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨fun v hv => ?_, ?_⟩, hb3⟩
   · exact ((mem_seqs V1 s b).mp hb1).2 v (List.mem_toFinset.mp hv)
   · rw [List.toFinset_card_of_nodup hb2, hlen]
open Classical in
theorem blocks_struct (ν Dd : ℝ) (c : ℕ) (V1 : Finset α) (V2 : Finset β) (s : ℕ) (hs : 0 < s) :
  ∀ t r (l : List α), l ∈ seqs V1 (s * t + r) → l.Nodup →
   ∃ F : Finset (Finset α), (∀ X ∈ F, ∀ Y ∈ F, X ≠ Y → Disjoint X Y) ∧
    (∀ X ∈ F, X ⊆ l.toFinset) ∧ (∀ X ∈ F, Supercover E ν Dd c V2 X) ∧ #F ≤ t ∧
    (#l.toFinset : ℝ) ≤ #(F.biUnion id) + nb E ν Dd c V2 s t l * s + r := by
 intro t
 induction t with
 | zero =>
  intro r l hl hnd
  refine ⟨∅, by simp, by simp, by simp, by simp, ?_⟩
  rw [List.toFinset_card_of_nodup hnd, length_of_mem_seqs hl]
  simp [nb]
 | succ t ih =>
  intro r l hl hnd
  have hlen := length_of_mem_seqs hl
  set l₁ := l.take s
  set l₂ := l.drop s
  have hsplit : l₁ ++ l₂ = l := List.take_append_drop s l
  have hl₂ : l₂ ∈ seqs V1 (s * t + r) := by
   refine (mem_seqs V1 _ l₂).mpr ⟨?_, fun v hv => ((mem_seqs V1 _ l).mp hl).2 v
    (List.mem_of_mem_drop hv)⟩
   simp only [l₂, List.length_drop, hlen]; ring_nf; omega
  have hl₁len : l₁.length = s := by
   simp only [l₁, List.length_take, hlen]; apply min_eq_left; nlinarith
  rw [← hsplit] at hnd
  obtain ⟨hnd₁, hnd₂, hdisj⟩ := List.nodup_append.mp hnd
  obtain ⟨F', hF'd, hF's, hF'c, hF't, hF'card⟩ := ih r l₂ hl₂ hnd₂
  have hdisjF : Disjoint l₁.toFinset l₂.toFinset := by
   rw [Finset.disjoint_left]
   intro a ha hb
   exact hdisj a (List.mem_toFinset.mp ha) a (List.mem_toFinset.mp hb) rfl
  have hcardl : (#l.toFinset : ℝ) = #l₁.toFinset + #l₂.toFinset := by
   rw [← hsplit, List.toFinset_append, card_union_of_disjoint hdisjF]; push_cast; ring
  have hl₁card : #l₁.toFinset = s := by rw [List.toFinset_card_of_nodup hnd₁, hl₁len]
  have hsub : ∀ X ∈ F', X ⊆ l.toFinset := fun X hX => (hF's X hX).trans (by
   rw [← hsplit, List.toFinset_append]; exact subset_union_right)
  have hnb : nb E ν Dd c V2 s (t + 1) l =
    (if PB E ν Dd c V2 l₁ then 1 else 0) + nb E ν Dd c V2 s t l₂ := rfl
  by_cases hP : PB E ν Dd c V2 l₁
  · refine ⟨F', hF'd, hsub, hF'c, by omega, ?_⟩
    rw [hnb, if_pos hP, hcardl, hl₁card]
    push_cast
    linarith
  · have hsc : Supercover E ν Dd c V2 l₁.toFinset := by
     by_contra h; exact hP ⟨hnd₁, h⟩
    have hnotin : l₁.toFinset ∉ F' := by
     intro hmem
     have hne : l₁.toFinset.Nonempty := by rw [← card_pos, hl₁card]; exact hs
     obtain ⟨a, ha⟩ := hne
     exact Finset.disjoint_left.mp hdisjF ha (hF's _ hmem ha)
    refine ⟨insert l₁.toFinset F', ?_, ?_, ?_, ?_, ?_⟩
    · intro X hX Y hY hXY
      rcases mem_insert.mp hX with rfl | hX' <;> rcases mem_insert.mp hY with rfl | hY'
      · exact absurd rfl hXY
      · exact disjoint_of_subset_right (hF's Y hY') hdisjF
      · exact disjoint_of_subset_left (hF's X hX') hdisjF.symm
      · exact hF'd X hX' Y hY' hXY
    · intro X hX
      rcases mem_insert.mp hX with rfl | hX'
      · rw [← hsplit, List.toFinset_append]; exact subset_union_left
      · exact hsub X hX'
    · intro X hX
      rcases mem_insert.mp hX with rfl | hX'
      · exact hsc
      · exact hF'c X hX'
    · exact (card_insert_le _ _).trans (by omega)
    · rw [hnb, if_neg hP, biUnion_insert, hcardl, hl₁card]
      have hdU : Disjoint (id l₁.toFinset) (F'.biUnion id) :=
       disjoint_of_subset_right (biUnion_subset.mpr fun X hX => hF's X hX) hdisjF
      rw [card_union_of_disjoint hdU]
      simp only [id] at hF'card ⊢
      have h1R : (#l₁.toFinset : ℝ) = s := by exact_mod_cast hl₁card
      push_cast
      linarith
end
end GKRS
namespace GKRS
open Finset
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
section
variable (E : α → β → Prop) [DecidableRel E]
open Classical in
theorem lreg_count {ν p ε' b : ℝ} (hν0 : 0 ≤ ν) (hν : ν ≤ 1) (hp : 0 ≤ p) (hε' : 0 < ε')
  (hε1 : ε' ≤ 1) (hν' : 7 * ν ≤ ε' ^ 2) (hb : 0 ≤ b) (V1 : Finset α) (V2 : Finset β)
  (c s t r j0 q : ℕ) (hc : 0 < c) (hs : 0 < s) (hq : q = s * t + r) (hj0 : 1 ≤ j0)
  (hsmall : ((j0 - 1 : ℕ) : ℝ) * s + r + t * c ≤ 5 * ν * q)
  (Bs : ℝ) (hBs : (#((V1.powersetCard s).filter fun S => ¬ Supercover E ν (c * p) c V2 S) : ℝ) ≤ Bs)
  (x : ℝ) (hx : 1 ≤ x)
  (hcount : ((#V1 : ℝ) ^ s + (x - 1) * (s.factorial * Bs)) ^ t * (#V1 : ℝ) ^ r / x ^ j0 ≤
   b ^ q * ((#V1 + 1 - q : ℕ) : ℝ) ^ q) :
  (#((V1.powersetCard q).filter fun Q => ¬ LReg E ε' p Q V2) : ℝ) ≤ b ^ q * (#V1).choose q := by
 set Bad := (V1.powersetCard q).filter fun Q => ¬ LReg E ε' p Q V2
 set perms : Finset α → Finset (List α) := fun Q => Q.toList.permutations.toFinset
 have hperm_mem (Q : Finset α) (l : List α) (hl : l ∈ perms Q) :
   l.Perm Q.toList := List.mem_permutations.mp (List.mem_toFinset.mp hl)
 have hbadseq : Bad.biUnion perms ⊆
   (seqs V1 (s * t + r)).filter fun l => j0 ≤ nb E ν (c * p) c V2 s t l := by
  intro l hl
  obtain ⟨Q, hQ, hlQ⟩ := mem_biUnion.mp hl
  obtain ⟨hQ1, hQ2⟩ := mem_filter.mp hQ
  obtain ⟨hQV, hQq⟩ := mem_powersetCard.mp hQ1
  have hp' := hperm_mem Q l hlQ
  have hnd : l.Nodup := hp'.nodup_iff.mpr Q.nodup_toList
  have hlen : l.length = s * t + r := by rw [hp'.length_eq, length_toList, hQq, hq]
  have hfin : l.toFinset = Q := by
   rw [List.toFinset_eq_of_perm l Q.toList hp', toList_toFinset]
  have hmem : l ∈ seqs V1 (s * t + r) :=
   (mem_seqs V1 _ l).mpr ⟨hlen, fun v hv => hQV (hfin ▸ List.mem_toFinset.mpr hv)⟩
  refine mem_filter.mpr ⟨hmem, ?_⟩
  by_contra hk
  push_neg at hk
  apply hQ2
  obtain ⟨F, hFd, hFs, hFc, hFt, hFcard⟩ :=
   blocks_struct E ν (c * p) c V1 V2 s hs t r l hmem hnd
  rw [hfin] at hFs hFcard
  refine lreg_of_blocks E hν0 hν hp hε' c hc V2 Q F id hFd hFs hFc
   (nb E ν (c * p) c V2 s t l * s + r) (by rw [← add_assoc]; exact hFcard) ?_ hν' hε1
  have h1 : (nb E ν (c * p) c V2 s t l : ℝ) ≤ ((j0 - 1 : ℕ) : ℝ) := by
   exact_mod_cast (show nb E ν (c * p) c V2 s t l ≤ j0 - 1 by omega)
  have h2 : (#F : ℝ) ≤ t := by exact_mod_cast hFt
  have h3 : (#Q : ℝ) = q := by exact_mod_cast hQq
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  rw [h3]
  nlinarith [mul_le_mul_of_nonneg_right h1 hs0, mul_le_mul_of_nonneg_right h2 hc0]
 have hcardperm : ∀ Q ∈ Bad, #(perms Q) = q.factorial := by
  intro Q hQ
  have hQq := (mem_powersetCard.mp (mem_filter.mp hQ).1).2
  rw [List.toFinset_card_of_nodup (List.nodup_permutations _ Q.nodup_toList),
   List.length_permutations, length_toList, hQq]
 have hdisj : ∀ Q ∈ Bad, ∀ Q' ∈ Bad, Q ≠ Q' → Disjoint (perms Q) (perms Q') := by
  intro Q _ Q' _ hne
  rw [Finset.disjoint_left]
  intro l h1 h2
  apply hne
  rw [← toList_toFinset Q, ← toList_toFinset Q', ← List.toFinset_eq_of_perm _ _ (hperm_mem Q l h1),
   ← List.toFinset_eq_of_perm _ _ (hperm_mem Q' l h2)]
 have hbiU : #(Bad.biUnion perms) = #Bad * q.factorial := by
  rw [card_biUnion hdisj, sum_congr rfl hcardperm, sum_const, smul_eq_mul]
 have hx0 : 0 < x ^ j0 := pow_pos (by linarith) j0
 have hG : ∑ b ∈ seqs V1 s, x ^ (if PB E ν (c * p) c V2 b then 1 else 0) ≤
   (#V1 : ℝ) ^ s + (x - 1) * (s.factorial * Bs) := by
  have e : ∀ b ∈ seqs V1 s, x ^ (if PB E ν (c * p) c V2 b then 1 else 0) =
    1 + (x - 1) * (if PB E ν (c * p) c V2 b then 1 else 0) := by
   intro b _; split_ifs <;> simp
  rw [sum_congr rfl e, sum_add_distrib, sum_seqs_one, ← mul_sum, sum_boole]
  have h1 := card_PB E ν (c * p) c V1 V2 s
  have h2 : (#((seqs V1 s).filter (PB E ν (c * p) c V2)) : ℝ) ≤ s.factorial * Bs := by
   have : ((#((seqs V1 s).filter (PB E ν (c * p) c V2)) : ℕ) : ℝ) ≤
     (s.factorial : ℝ) * #((V1.powersetCard s).filter fun S => ¬ Supercover E ν (c * p) c V2 S) := by
    exact_mod_cast h1
   exact this.trans (mul_le_mul_of_nonneg_left hBs (Nat.cast_nonneg _))
  have := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ x - 1)
  linarith
 have hG0 : 0 ≤ ∑ b ∈ seqs V1 s, x ^ (if PB E ν (c * p) c V2 b then 1 else 0) :=
  sum_nonneg fun _ _ => pow_nonneg (by linarith) _
 have hmark : (#((seqs V1 (s * t + r)).filter fun l => j0 ≤ nb E ν (c * p) c V2 s t l) : ℝ) * x ^ j0
   ≤ ((#V1 : ℝ) ^ s + (x - 1) * (s.factorial * Bs)) ^ t * (#V1 : ℝ) ^ r := by
  calc (#((seqs V1 (s * t + r)).filter fun l => j0 ≤ nb E ν (c * p) c V2 s t l) : ℝ) * x ^ j0
      = ∑ l ∈ (seqs V1 (s * t + r)).filter (fun l => j0 ≤ nb E ν (c * p) c V2 s t l), x ^ j0 := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ l ∈ (seqs V1 (s * t + r)).filter (fun l => j0 ≤ nb E ν (c * p) c V2 s t l),
          x ^ nb E ν (c * p) c V2 s t l :=
        sum_le_sum fun l hl => pow_le_pow_right₀ hx (mem_filter.mp hl).2
    _ ≤ ∑ l ∈ seqs V1 (s * t + r), x ^ nb E ν (c * p) c V2 s t l :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => pow_nonneg (by linarith) _
    _ = (∑ b ∈ seqs V1 s, x ^ (if PB E ν (c * p) c V2 b then 1 else 0)) ^ t * (#V1 : ℝ) ^ r :=
        gen_blocks E ν (c * p) c V1 V2 s x t r
    _ ≤ ((#V1 : ℝ) ^ s + (x - 1) * (s.factorial * Bs)) ^ t * (#V1 : ℝ) ^ r :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hG0 hG t) (by positivity)
 have hseq : (#((seqs V1 (s * t + r)).filter fun l => j0 ≤ nb E ν (c * p) c V2 s t l) : ℝ)
   ≤ b ^ q * ((#V1 + 1 - q : ℕ) : ℝ) ^ q := by
  rw [← le_div_iff₀ hx0] at hmark
  exact hmark.trans hcount
 have hdesc : ((#V1 + 1 - q : ℕ) : ℝ) ^ q ≤ q.factorial * (#V1).choose q := by
  have := Nat.pow_sub_le_descFactorial (#V1) q
  rw [Nat.descFactorial_eq_factorial_mul_choose] at this
  exact_mod_cast this
 have hfac : (0 : ℝ) < q.factorial := by exact_mod_cast Nat.factorial_pos q
 have hmain : (#Bad : ℝ) * q.factorial ≤ b ^ q * (q.factorial * (#V1).choose q) := by
  have h1 : ((#Bad * q.factorial : ℕ) : ℝ) ≤
    #((seqs V1 (s * t + r)).filter fun l => j0 ≤ nb E ν (c * p) c V2 s t l) := by
   rw [← hbiU]; exact_mod_cast card_le_card hbadseq
  push_cast at h1
  exact h1.trans (hseq.trans (mul_le_mul_of_nonneg_left hdesc (pow_nonneg hb q)))
 have : (#Bad : ℝ) * q.factorial ≤ b ^ q * (#V1).choose q * q.factorial := by nlinarith
 exact le_of_mul_le_mul_right this hfac
end
end GKRS
namespace GKRS
open Finset
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
section
variable (E : α → β → Prop) [DecidableRel E]
lemma lreg_of_large {ε ε' p : ℝ} (hεε : ε ≤ ε') (hε2 : 2 * ε ≤ ε') (hp : 0 ≤ p)
  {V1 : Finset α} {V2 : Finset β} (hreg : LReg E ε p V1 V2) (Q : Finset α) (hQ : Q ⊆ V1)
  (hQs : (#V1 : ℝ) ≤ 2 * #Q) (hε0 : 0 ≤ ε) : LReg E ε' p Q V2 := by
 intro A hA B hB hAs hBs
 have hA1 : ε * #V1 ≤ #A := by
  have : ε * #V1 ≤ ε * (2 * #Q) := mul_le_mul_of_nonneg_left hQs hε0
  have : ε * (2 * #Q) ≤ ε' * #Q := by nlinarith [(Nat.cast_nonneg (#Q) : (0 : ℝ) ≤ #Q)]
  linarith
 have hB1 : ε * #V2 ≤ #B :=
  le_trans (mul_le_mul_of_nonneg_right hεε (Nat.cast_nonneg _)) hBs
 have h := hreg A (hA.trans hQ) B hB hA1 hB1
 have : (1 - ε') * p * #A * #B ≤ (1 - ε) * p * #A * #B := by
  have : 0 ≤ p * #A * #B := by positivity
  nlinarith
 linarith
end
end GKRS
namespace GKRS
open Finset
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
lemma eC_swap (E : α → β → Prop) [DecidableRel E] (A : Finset α) (B : Finset β) :
  eC (fun y x => E x y) B A = eC E A B := by
 rw [eC_eq_sum, eC_eq_sum']
lemma lreg_swap (E : α → β → Prop) [DecidableRel E] {ε p : ℝ} {V1 : Finset α} {V2 : Finset β} :
  LReg (fun y x => E x y) ε p V2 V1 ↔ LReg E ε p V1 V2 := by
 constructor
 · intro h A hA B hB hAs hBs
   have := h B hB A hA hBs hAs
   rw [eC_swap] at this; linarith
 · intro h B hB A hA hBs hAs
   have := h A hA B hB hAs hBs
   rw [eC_swap]; linarith
end GKRS
namespace DPInherit
open Finset DPChernoff
theorem wt_superset {β : Type*} [DecidableEq β] (E F : Finset β) (hF : F ⊆ E) (p : ℝ) :
  ∑ S ∈ E.powerset.filter (fun S => F ⊆ S), wt E p S = p ^ #F := by
 have himg : E.powerset.filter (fun S => F ⊆ S) = (E \ F).powerset.image fun T => T ∪ F := by
  ext S
  simp only [mem_filter, mem_powerset, mem_image]
  constructor
  · rintro ⟨hSE, hFS⟩
    exact ⟨S \ F, sdiff_subset_sdiff hSE le_rfl, sdiff_union_of_subset hFS⟩
  · rintro ⟨T, hT, rfl⟩
    exact ⟨union_subset (hT.trans sdiff_subset) hF, subset_union_right⟩
 rw [himg, sum_image]
 · have : ∀ T ∈ (E \ F).powerset, wt E p (T ∪ F) = p ^ #F * wt (E \ F) p T := by
    intro T hT
    have hTF : Disjoint T F := disjoint_of_subset_left (mem_powerset.mp hT) sdiff_disjoint
    unfold wt
    rw [card_union_of_disjoint hTF, pow_add]
    have : E \ (T ∪ F) = (E \ F) \ T := by
     ext a; simp only [mem_sdiff, mem_union]; tauto
    rw [this]; ring
   rw [sum_congr rfl this, ← mul_sum, total_wt, mul_one]
 · intro T hT T' hT' h
   have hTF : Disjoint T F := disjoint_of_subset_left (mem_powerset.mp hT) sdiff_disjoint
   have hTF' : Disjoint T' F := disjoint_of_subset_left (mem_powerset.mp hT') sdiff_disjoint
   have := congrArg (· \ F) h
   simp only at this
   rwa [union_sdiff_cancel_right hTF, union_sdiff_cancel_right hTF'] at this
theorem greedy {α : Type*} [DecidableEq α] (Viol : α → α → Prop) (U : Finset α) :
  ∀ k : ℕ, (∃ F : Finset (α × α), #F = k ∧ (∀ e ∈ F, e.1 ∈ U ∧ e.2 ∈ U ∧ Viol e.1 e.2) ∧
    ∀ e ∈ F, ∀ e' ∈ F, e ≠ e' → e.1 ≠ e'.1 ∧ e.1 ≠ e'.2 ∧ e.2 ≠ e'.1 ∧ e.2 ≠ e'.2) ∨
   ∃ B : Finset α, #B < 2 * k ∧ ∀ v ∈ U, ∀ w ∈ U, Viol v w → v ∈ B ∨ w ∈ B := by
 classical
 intro k
 induction k with
 | zero => exact Or.inl ⟨∅, by simp, by simp, by simp⟩
 | succ k ih =>
  rcases ih with ⟨F, hFk, hFv, hFd⟩ | ⟨B, hB, hBc⟩
  · set B := F.image Prod.fst ∪ F.image Prod.snd
    have hB : #B ≤ 2 * k := by
     refine (card_union_le _ _).trans ?_
     have := card_image_le (s := F) (f := Prod.fst)
     have := card_image_le (s := F) (f := Prod.snd)
     omega
    by_cases hall : ∀ v ∈ U, ∀ w ∈ U, Viol v w → v ∈ B ∨ w ∈ B
    · exact Or.inr ⟨B, by omega, hall⟩
    · push_neg at hall
      obtain ⟨v, hv, w, hw, hvw, hvB, hwB⟩ := hall
      have hnot : ∀ e ∈ F, e.1 ≠ v ∧ e.1 ≠ w ∧ e.2 ≠ v ∧ e.2 ≠ w := by
       intro e he
       have h1 : e.1 ∈ B := mem_union_left _ (mem_image_of_mem _ he)
       have h2 : e.2 ∈ B := mem_union_right _ (mem_image_of_mem _ he)
       refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> contradiction
      have hnin : (v, w) ∉ F := fun h => (hnot _ h).1 rfl
      refine Or.inl ⟨insert (v, w) F, by rw [card_insert_of_notMem hnin, hFk], ?_, ?_⟩
      · intro e he
        rcases mem_insert.mp he with rfl | he'
        · exact ⟨hv, hw, hvw⟩
        · exact hFv e he'
      · intro e he e' he' hne
        rcases mem_insert.mp he with rfl | h1 <;> rcases mem_insert.mp he' with rfl | h2
        · exact absurd rfl hne
        · obtain ⟨a, b, c, d⟩ := hnot e' h2
          exact ⟨Ne.symm a, Ne.symm c, Ne.symm b, Ne.symm d⟩
        · obtain ⟨a, b, c, d⟩ := hnot e h1
          exact ⟨a, b, c, d⟩
        · exact hFd e h1 e' h2 hne
  · exact Or.inr ⟨B, by omega, hBc⟩
lemma eC_congr {α β : Type*} [DecidableEq α] [DecidableEq β] (E E' : α → β → Prop)
  [DecidableRel E] [DecidableRel E'] (V1 : Finset α) (V2 : Finset β)
  (h : ∀ a ∈ V1, ∀ b ∈ V2, (E a b ↔ E' a b)) (A : Finset α) (B : Finset β) (hA : A ⊆ V1)
  (hB : B ⊆ V2) : GKRS.eC E A B = GKRS.eC E' A B := by
 unfold GKRS.eC
 congr 1
 ext ⟨a, b⟩
 simp only [mem_filter, mem_product]
 constructor
 · rintro ⟨⟨ha, hb⟩, h1⟩; exact ⟨⟨ha, hb⟩, (h a (hA ha) b (hB hb)).mp h1⟩
 · rintro ⟨⟨ha, hb⟩, h1⟩; exact ⟨⟨ha, hb⟩, (h a (hA ha) b (hB hb)).mpr h1⟩
lemma lreg_congr {α β : Type*} [DecidableEq α] [DecidableEq β] (E E' : α → β → Prop)
  [DecidableRel E] [DecidableRel E'] (V1 : Finset α) (V2 : Finset β)
  (h : ∀ a ∈ V1, ∀ b ∈ V2, (E a b ↔ E' a b)) {ε d : ℝ} (A : Finset α) (B : Finset β)
  (hA : A ⊆ V1) (hB : B ⊆ V2) : GKRS.LReg E ε d A B ↔ GKRS.LReg E' ε d A B := by
 constructor
 · intro hr A' hA' B' hB' h1 h2
   rw [← eC_congr E E' V1 V2 h A' B' (hA'.trans hA) (hB'.trans hB)]
   exact hr A' hA' B' hB' h1 h2
 · intro hr A' hA' B' hB' h1 h2
   rw [eC_congr E E' V1 V2 h A' B' (hA'.trans hA) (hB'.trans hB)]
   exact hr A' hA' B' hB' h1 h2
end DPInherit
namespace GKRS
open Finset
set_option maxHeartbeats 4000000 in
open Classical in
theorem lreg_inherit_u (ε' η : ℝ) (hε'0 : 0 < ε') (hε'1 : ε' ≤ 1) (hη0 : 0 < η) (hη1 : η ≤ 1) :
  ∃ ε₀ > 0, ∃ C > 0, ∀ {γ₁ γ₂ : Type} [DecidableEq γ₁] [DecidableEq γ₂] (E : γ₁ → γ₂ → Prop)
   [DecidableRel E], ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ p : ℝ, 0 < p → p ≤ 1 →
   ∀ (V1 : Finset γ₁) (V2 : Finset γ₂), LReg E ε p V1 V2 → ∀ q : ℕ, C / p ≤ q →
    (#((V1.powersetCard q).filter fun Q => ¬ LReg E ε' p Q V2) : ℝ) ≤ η ^ q * (#V1).choose q := by
 set ν := ε' ^ 2 / 7 with hν
 have hν0 : 0 < ν := by positivity
 have hν1 : ν ≤ 1 / 7 := by rw [hν]; nlinarith
 set D := 256 / ν ^ 3 with hD
 have hD0 : 0 < D := by positivity
 set N0 := ⌈2 / ν⌉₊
 set N1 := ⌈1 / ν⌉₊
 have hN0 : 2 ≤ ν * N0 := by
  have := Nat.le_ceil (2 / ν); rw [div_le_iff₀ hν0] at this; linarith
 have hN1 : 1 ≤ ν * N1 := by
  have := Nat.le_ceil (1 / ν); rw [div_le_iff₀ hν0] at this; linarith
 set bs := (η / 4) ^ N0 with hbs
 have hbs0 : 0 < bs := by positivity
 have hbs1 : bs ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
 set bc := (bs / 2) ^ N1 with hbc
 have hbc0 : 0 < bc := by positivity
 have hbc1 : bc ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
 set ε₀ := min (ν / 4) (min (ν / 2 / (D + 1)) ((bc / 4) ^ N0 / (D + 2))) with hε₀
 have hε₀0 : 0 < ε₀ := by
  rw [hε₀]; apply lt_min (by positivity); apply lt_min <;> positivity
 refine ⟨ε₀, hε₀0, (D + 1) / ν ^ 2, by positivity, ?_⟩
 intro γ₁ γ₂ _ _ E _ ε hε0 hεε₀ p hp0 hp1 V1 V2 hreg q hq
 have hεν : ε ≤ ν / 4 := hεε₀.trans (min_le_left _ _)
 have hεD : ε * (D + 1) ≤ ν / 2 := by
  have := hεε₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  rw [le_div_iff₀ (by positivity)] at this; linarith
 have hθ : (D + 2) * ε ≤ (bc / 4) ^ N0 := by
  have := hεε₀.trans ((min_le_right _ _).trans (min_le_right _ _))
  rw [le_div_iff₀ (by positivity)] at this; linarith
 have hνε' : 7 * ν ≤ ε' ^ 2 := by rw [hν]; linarith
 have hνle : ν ≤ ε' := by nlinarith
 set m := #V1
 by_cases hlarge : (m : ℝ) < 2 * q
 · have : (V1.powersetCard q).filter (fun Q => ¬ LReg E ε' p Q V2) = ∅ := by
    rw [filter_eq_empty_iff]
    intro Q hQ hn
    obtain ⟨hQV, hQq⟩ := mem_powersetCard.mp hQ
    apply hn
    refine lreg_of_large E (by linarith) (by linarith) hp0.le hreg Q hQV ?_ hε0.le
    rw [hQq]; linarith
   rw [this, card_empty, Nat.cast_zero]; positivity
 push_neg at hlarge
 set c := ⌈D / p⌉₊ with hc
 have hcp1 : D ≤ c * p := by
  have h1 : D / p ≤ c := by rw [hc]; exact Nat.le_ceil _
  rwa [div_le_iff₀ hp0] at h1
 have hcp2 : (c : ℝ) ≤ D / p + 1 := (Nat.ceil_lt_add_one (by positivity)).le
 have hc1 : (1 : ℝ) ≤ c := by
  have : D ≤ c := le_trans hcp1 (by nlinarith [(Nat.cast_nonneg c : (0:ℝ) ≤ c)])
  have : (1 : ℝ) ≤ D := by
   rw [hD, le_div_iff₀ (by positivity)]
   have : ν ^ 3 ≤ (1 / 7) ^ 3 := pow_le_pow_left₀ hν0.le hν1 3
   linarith
  linarith
 have hcpos : 0 < c := by exact_mod_cast (lt_of_lt_of_le one_pos hc1)
 set s := ⌊(c : ℝ) / ν⌋₊ with hs
 have hs1 : (s : ℝ) ≤ c / ν := Nat.floor_le (by positivity)
 have hs2 : (c : ℝ) / ν < s + 1 := Nat.lt_floor_add_one _
 have hcs : c ≤ s := Nat.le_floor (by rw [le_div_iff₀ hν0]; nlinarith)
 have hspos : 0 < s := lt_of_lt_of_le hcpos hcs
 have hcsR : (c : ℝ) ≤ 2 * ν * s := by
  have : (c : ℝ) / ν - 1 < s := by linarith
  have h2 : (c : ℝ) / (2 * ν) ≤ c / ν - 1 := by
   rw [div_sub_one hν0.ne', div_le_div_iff₀ (by positivity) hν0]
   nlinarith
  have : (c : ℝ) / (2 * ν) ≤ s := by linarith
  rwa [div_le_iff₀ (by positivity), mul_comm] at this
 have hsq : (s : ℝ) ≤ ν * q := by
  have h1 : (s : ℝ) ≤ (D + 1) / (p * ν) := by
   refine hs1.trans ?_
   rw [div_le_div_iff₀ hν0 (by positivity)]
   have : (c : ℝ) * p ≤ D + 1 := by
    have := mul_le_mul_of_nonneg_right hcp2 hp0.le
    rw [add_mul, div_mul_cancel₀ _ hp0.ne'] at this; linarith
   nlinarith
  have h2 : (D + 1) / (p * ν) ≤ ν * q := by
   rw [div_le_iff₀ (by positivity)]
   have := hq; rw [div_le_iff₀ hp0] at this
   have h3 : D + 1 ≤ q * p * ν ^ 2 := by rw [div_le_iff₀ (by positivity)] at this; linarith
   have e : ν * q * (p * ν) = q * p * ν ^ 2 := by ring
   linarith
  linarith
 set t := q / s with ht
 set r := q % s with hr
 have hqst : q = s * t + r := (Nat.div_add_mod q s).symm
 have hrs : r < s := Nat.mod_lt q hspos
 have ht1 : 1 ≤ t := by
  have : s ≤ q := by
   have : (s : ℝ) ≤ q := by nlinarith
   exact_mod_cast this
  exact (Nat.one_le_div_iff hspos).mpr this
 have htq : t ≤ q := by
  have : s * t ≤ q := by omega
  nlinarith
 set j0 := ⌈ν * t⌉₊ with hj0
 have hj0a : ν * t ≤ j0 := Nat.le_ceil _
 have hj0b : (j0 : ℝ) < ν * t + 1 := Nat.ceil_lt_add_one (by positivity)
 have hj01 : 1 ≤ j0 := by
  have ht1R : (1 : ℝ) ≤ t := by exact_mod_cast ht1
  have : (0 : ℝ) < j0 := lt_of_lt_of_le (mul_pos hν0 (by linarith)) hj0a
  exact_mod_cast this
 have hcov := cover_lemma E (ν := ν) (b := bc) hν0 (by linarith) hbc0.le hbc1 le_rfl N0 hN0 hε0 hεν
  hεD hθ hp0 hp1 hreg c rfl
 have hsc := supercover_count E ν (c * p) V1 V2 c s hcs
 have hsm : s ≤ m := by
  have : (s : ℝ) ≤ m := by nlinarith
  exact_mod_cast this
 have hchoose : ((m.choose c * (m - c).choose (s - c) : ℕ) : ℝ) ≤ 2 ^ s * m.choose s := by
  have e := Nat.choose_mul (n := m) (k := s) (s := c) hcs
  rw [← e]
  have := Nat.choose_le_two_pow s c
  push_cast
  have h2 : ((s.choose c : ℕ) : ℝ) ≤ 2 ^ s := by exact_mod_cast this
  nlinarith [(Nat.cast_nonneg (m.choose s) : (0 : ℝ) ≤ m.choose s)]
 have hbcs : bc ^ c * 2 ^ s ≤ bs ^ s := by
  have hsN : s ≤ N1 * c := by
   have : (s : ℝ) ≤ N1 * c := by
    refine hs1.trans ?_
    rw [div_le_iff₀ hν0]; nlinarith
   exact_mod_cast this
  have h1 : bc ^ c ≤ (bs / 2) ^ s := by
   rw [hbc, ← pow_mul]
   exact pow_le_pow_of_le_one (by positivity) (by linarith) (by linarith [hsN])
  calc bc ^ c * 2 ^ s ≤ (bs / 2) ^ s * 2 ^ s := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = bs ^ s := by rw [← mul_pow]; ring_nf
 have hBs : (#((V1.powersetCard s).filter fun S => ¬ Supercover E ν (c * p) c V2 S) : ℝ) ≤
   bs ^ s * m.choose s := by
  have h1 : (#((V1.powersetCard s).filter fun S => ¬ Supercover E ν (c * p) c V2 S) : ℝ) ≤
    (#((V1.powersetCard c).filter fun C => ¬ Cover E ν (c * p) V2 C) : ℝ) * (m - c).choose (s - c) := by
   exact_mod_cast hsc
  have h2 := mul_le_mul_of_nonneg_right hcov (Nat.cast_nonneg ((m - c).choose (s - c)))
  have h3 : bc ^ c * (m.choose c : ℝ) * ((m - c).choose (s - c) : ℝ) ≤ bc ^ c * (2 ^ s * m.choose s) := by
   rw [mul_assoc]
   refine mul_le_mul_of_nonneg_left ?_ (by positivity)
   have := hchoose; push_cast at this; exact this
  have h4 : bc ^ c * (2 ^ s * (m.choose s : ℝ)) ≤ bs ^ s * m.choose s := by
   rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hbcs (Nat.cast_nonneg _)
  linarith
 have hbss0 : 0 < bs ^ s := pow_pos hbs0 s
 have hx : 1 ≤ (bs ^ s)⁻¹ := one_le_inv₀ hbss0 |>.mpr (pow_le_one₀ hbs0.le hbs1)
 refine lreg_count E hν0.le (by linarith) hp0.le hε'0 hε'1 hνε' hη0.le V1 V2 c s t r j0 q hcpos hspos
  hqst hj01 ?_ (bs ^ s * m.choose s) hBs (bs ^ s)⁻¹ hx ?_
 ·
  have hj : ((j0 - 1 : ℕ) : ℝ) = j0 - 1 := by rw [Nat.cast_sub hj01]; simp
  rw [hj]
  have hts : (t : ℝ) * s ≤ q := by
   have : t * s ≤ q := by rw [mul_comm]; omega
   exact_mod_cast this
  have hrR : (r : ℝ) < s := by exact_mod_cast hrs
  have h1 : ((j0 : ℝ) - 1) * s ≤ ν * q := by
   have : ((j0 : ℝ) - 1) * s ≤ ν * t * s := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
   nlinarith
  have h2 : (t : ℝ) * c ≤ 2 * ν * q := by
   have : (t : ℝ) * c ≤ t * (2 * ν * s) := mul_le_mul_of_nonneg_left hcsR (by positivity)
   nlinarith
  linarith
 ·
  have hdesc : (s.factorial : ℝ) * m.choose s ≤ (m : ℝ) ^ s := by
   have := Nat.descFactorial_le_pow m s
   rw [Nat.descFactorial_eq_factorial_mul_choose] at this
   exact_mod_cast this
  have hbase : (m : ℝ) ^ s + ((bs ^ s)⁻¹ - 1) * (s.factorial * (bs ^ s * m.choose s)) ≤ 2 * (m : ℝ) ^ s := by
   have e : (s.factorial : ℝ) * (bs ^ s * m.choose s) = bs ^ s * (s.factorial * m.choose s) := by ring
   rw [e]
   have h1 : ((bs ^ s)⁻¹ - 1) * (bs ^ s * (s.factorial * m.choose s)) ≤
     (bs ^ s)⁻¹ * (bs ^ s * (s.factorial * m.choose s)) := by
    have : 0 ≤ bs ^ s * ((s.factorial : ℝ) * m.choose s) := by positivity
    nlinarith
   have e2 : (bs ^ s)⁻¹ * (bs ^ s * ((s.factorial : ℝ) * m.choose s)) =
     (s.factorial : ℝ) * m.choose s := by
    rw [← mul_assoc, inv_mul_cancel₀ hbss0.ne', one_mul]
   linarith
  have hpowj : ((bs ^ s)⁻¹ ^ j0)⁻¹ ≤ (η / 4) ^ q := by
   rw [inv_pow, inv_inv, ← pow_mul, hbs, ← pow_mul]
   refine pow_le_pow_of_le_one (by positivity) (by linarith) ?_
   have : (q : ℝ) ≤ N0 * (s * j0) := by
    have hq2 : (q : ℝ) ≤ 2 * s * t := by
     have : (q : ℝ) = s * t + r := by exact_mod_cast hqst
     have : (1 : ℝ) ≤ t := by exact_mod_cast ht1
     have hrR : (r : ℝ) < s := by exact_mod_cast hrs
     nlinarith
    have : 2 * (s : ℝ) * t ≤ N0 * (s * j0) := by
     have h1 : (s : ℝ) * (ν * t) ≤ s * j0 := mul_le_mul_of_nonneg_left hj0a (by positivity)
     have h2 : (N0 : ℝ) * (s * (ν * t)) ≤ N0 * (s * j0) := mul_le_mul_of_nonneg_left h1 (by positivity)
     have h3 : 2 * (s : ℝ) * t ≤ N0 * (s * (ν * t)) := by
      have : (0 : ℝ) ≤ s * t := by positivity
      nlinarith
     linarith
    linarith
   exact_mod_cast this
  have hmq : (m : ℝ) / 2 ≤ ((m + 1 - q : ℕ) : ℝ) := by
   have hqm : q ≤ m := by
    have : (q : ℝ) ≤ m := by nlinarith [(Nat.cast_nonneg q : (0:ℝ) ≤ q)]
    exact_mod_cast this
   rw [Nat.cast_sub (by omega)]; push_cast; linarith
  have h2t : (2 : ℝ) ^ t ≤ 2 ^ q := pow_le_pow_right₀ (by norm_num) htq
  rw [div_eq_mul_inv]
  calc ((m : ℝ) ^ s + ((bs ^ s)⁻¹ - 1) * (s.factorial * (bs ^ s * m.choose s))) ^ t * (m : ℝ) ^ r *
        ((bs ^ s)⁻¹ ^ j0)⁻¹
      ≤ (2 * (m : ℝ) ^ s) ^ t * (m : ℝ) ^ r * (η / 4) ^ q := by
        have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
        have hη4 : (0 : ℝ) ≤ η / 4 := div_nonneg hη0.le (by norm_num)
        refine mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ?_ hbase t) (pow_nonneg hm0 r))
          hpowj (inv_nonneg.mpr (pow_nonneg (inv_nonneg.mpr hbss0.le) j0))
          (mul_nonneg (pow_nonneg (mul_nonneg zero_le_two (pow_nonneg hm0 s)) t) (pow_nonneg hm0 r))
        have : 0 ≤ (bs ^ s)⁻¹ - 1 := by linarith
        exact add_nonneg (pow_nonneg hm0 s) (mul_nonneg this
          (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hbss0.le (Nat.cast_nonneg _))))
    _ = 2 ^ t * (m : ℝ) ^ q * (η / 4) ^ q := by
        rw [mul_pow, ← pow_mul, mul_assoc (2 ^ t), ← pow_add, ← hqst]
    _ ≤ 2 ^ q * (m : ℝ) ^ q * (η / 4) ^ q := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2t
          (pow_nonneg (Nat.cast_nonneg _) q)) (pow_nonneg (div_nonneg hη0.le (by norm_num)) q)
    _ = η ^ q * ((m : ℝ) / 2) ^ q := by
        have e4 : (4 : ℝ) ^ q = 2 ^ q * 2 ^ q := by rw [← mul_pow]; norm_num
        first
          | (rw [div_pow, div_pow, e4]; field_simp; ring)
          | (rw [div_pow, div_pow, e4]; field_simp)
    _ ≤ η ^ q * ((m + 1 - q : ℕ) : ℝ) ^ q :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) zero_le_two) hmq q)
          (pow_nonneg hη0.le q)
open Classical in
theorem lreg_inherit_two_u (ε'' η : ℝ) (hε0 : 0 < ε'') (hε1 : ε'' ≤ 1) (hη0 : 0 < η) (hη1 : η ≤ 1) :
  ∃ ε₀ > 0, ∃ C > 0, ∀ {γ₁ γ₂ : Type} [DecidableEq γ₁] [DecidableEq γ₂] (E : γ₁ → γ₂ → Prop)
   [DecidableRel E], ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ p : ℝ, 0 < p → p ≤ 1 →
   ∀ (V1 : Finset γ₁) (V2 : Finset γ₂), LReg E ε p V1 V2 → ∀ q₁ q₂ : ℕ, C / p ≤ q₁ → C / p ≤ q₂ →
    (#((V1.powersetCard q₁ ×ˢ V2.powersetCard q₂).filter fun Q => ¬ LReg E ε'' p Q.1 Q.2) : ℝ)
     ≤ (η ^ q₁ + η ^ q₂) * ((#V1).choose q₁ * (#V2).choose q₂) := by
 obtain ⟨e2, he2, C2, hC2, h2⟩ := lreg_inherit_u ε'' η hε0 hε1 hη0 hη1
 set ε1 := min e2 1
 have hε1pos : 0 < ε1 := lt_min he2 one_pos
 obtain ⟨e1, he1, C1, hC1, h1⟩ := lreg_inherit_u ε1 η hε1pos (min_le_right _ _) hη0 hη1
 refine ⟨e1, he1, max C1 C2, lt_of_lt_of_le hC1 (le_max_left _ _), ?_⟩
 intro γ₁ γ₂ _ _ E _ ε hε hεe p hp0 hp1 V1 V2 hreg q₁ q₂ hq₁ hq₂
 have hq₁' : C1 / p ≤ q₁ := le_trans (div_le_div_of_nonneg_right (le_max_left _ _) hp0.le) hq₁
 have hq₂' : C2 / p ≤ q₂ := le_trans (div_le_div_of_nonneg_right (le_max_right _ _) hp0.le) hq₂
 set Bad1 := (V1.powersetCard q₁).filter fun Q => ¬ LReg E ε1 p Q V2
 set Good1 := (V1.powersetCard q₁).filter fun Q => LReg E ε1 p Q V2
 have hB1 := h1 E ε hε hεe p hp0 hp1 V1 V2 hreg q₁ hq₁'
 have hsub : (V1.powersetCard q₁ ×ˢ V2.powersetCard q₂).filter (fun Q => ¬ LReg E ε'' p Q.1 Q.2) ⊆
   (Bad1 ×ˢ V2.powersetCard q₂) ∪ Good1.biUnion fun Q1 =>
    ((V2.powersetCard q₂).filter fun Q2 => ¬ LReg E ε'' p Q1 Q2).image fun Q2 => (Q1, Q2) := by
  intro Q hQ
  obtain ⟨hQm, hQb⟩ := mem_filter.mp hQ
  obtain ⟨hQ1, hQ2⟩ := mem_product.mp hQm
  by_cases hg : LReg E ε1 p Q.1 V2
  · refine mem_union_right _ (mem_biUnion.mpr ⟨Q.1, mem_filter.mpr ⟨hQ1, hg⟩, ?_⟩)
    exact mem_image.mpr ⟨Q.2, mem_filter.mpr ⟨hQ2, hQb⟩, rfl⟩
  · exact mem_union_left _ (mem_product.mpr ⟨mem_filter.mpr ⟨hQ1, hg⟩, hQ2⟩)
 have hgood : ∀ Q1 ∈ Good1,
   (#(((V2.powersetCard q₂).filter fun Q2 => ¬ LReg E ε'' p Q1 Q2).image fun Q2 => (Q1, Q2)) : ℝ)
    ≤ η ^ q₂ * (#V2).choose q₂ := by
  intro Q1 hQ1
  obtain ⟨hQ1m, hg⟩ := mem_filter.mp hQ1
  have hreg' : LReg (fun y x => E x y) ε1 p V2 Q1 := lreg_swap E |>.mpr hg
  have hε1e2 : ε1 ≤ e2 := min_le_left _ _
  have := h2 (fun y x => E x y) ε1 hε1pos hε1e2 p hp0 hp1 V2 Q1 hreg' q₂ hq₂'
  refine le_trans ?_ this
  have : #(((V2.powersetCard q₂).filter fun Q2 => ¬ LReg E ε'' p Q1 Q2).image fun Q2 => (Q1, Q2)) ≤
    #((V2.powersetCard q₂).filter fun Q2 => ¬ LReg (fun y x => E x y) ε'' p Q2 Q1) := by
   refine card_image_le.trans (card_le_card fun Q2 hQ2 => ?_)
   obtain ⟨hm, hb⟩ := mem_filter.mp hQ2
   exact mem_filter.mpr ⟨hm, fun h => hb ((lreg_swap E).mp h)⟩
  exact_mod_cast this
 have hcard := (card_le_card hsub).trans (card_union_le _ _)
 have hbi := card_biUnion_le (s := Good1) (t := fun Q1 =>
   ((V2.powersetCard q₂).filter fun Q2 => ¬ LReg E ε'' p Q1 Q2).image fun Q2 => (Q1, Q2))
 have hG1 : (#Good1 : ℝ) ≤ (#V1).choose q₁ := by
  have := card_le_card (filter_subset (fun Q => LReg E ε1 p Q V2) (V1.powersetCard q₁))
  rw [card_powersetCard] at this; exact_mod_cast this
 have hsum : (∑ Q1 ∈ Good1, (#(((V2.powersetCard q₂).filter fun Q2 => ¬ LReg E ε'' p Q1 Q2).image
   fun Q2 => (Q1, Q2)) : ℝ)) ≤ (#V1).choose q₁ * (η ^ q₂ * (#V2).choose q₂) := by
  refine (sum_le_sum hgood).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hG1 (by positivity)
 have hprod : (#(Bad1 ×ˢ V2.powersetCard q₂) : ℝ) ≤ η ^ q₁ * (#V1).choose q₁ * (#V2).choose q₂ := by
  rw [card_product, card_powersetCard]; push_cast
  exact mul_le_mul_of_nonneg_right hB1 (Nat.cast_nonneg _)
 have : (#((V1.powersetCard q₁ ×ˢ V2.powersetCard q₂).filter
   fun Q => ¬ LReg E ε'' p Q.1 Q.2) : ℝ) ≤ #(Bad1 ×ˢ V2.powersetCard q₂) +
   ∑ Q1 ∈ Good1, (#(((V2.powersetCard q₂).filter fun Q2 => ¬ LReg E ε'' p Q1 Q2).image
    fun Q2 => (Q1, Q2)) : ℝ) := by
  have := hcard.trans (Nat.add_le_add_left hbi _)
  exact_mod_cast this
 nlinarith
end GKRS
namespace DPInherit
open Finset DPChernoff DPUpper
variable {N : ℕ}
def rel (E1 : Finset (Sym2 (Fin N))) (a b : Fin N) : Prop := s(a, b) ∈ E1
instance (E1 : Finset (Sym2 (Fin N))) : DecidableRel (rel E1) := fun a b => by
 unfold rel; infer_instance
def star (v : Fin N) (A : Finset (Fin N)) : Finset (Sym2 (Fin N)) := A.image fun a => s(v, a)
def outs (V1 V2 : Finset (Fin N)) : Finset (Fin N) := univ \ (V1 ∪ V2)
open Classical in
noncomputable def badP (ε' d : ℝ) (x : ℕ) (V1 V2 : Finset (Fin N)) (E1 : Finset (Sym2 (Fin N))) :
  Finset (Finset (Fin N) × Finset (Fin N)) :=
 (V1.powersetCard x ×ˢ V2.powersetCard x).filter fun Q => ¬ GKRS.LReg (rel E1) ε' d Q.1 Q.2
def DisjRec (q q' : (Fin N × Fin N) × (Finset (Fin N) × Finset (Fin N))) : Prop :=
 q.1.1 ≠ q'.1.1 ∧ q.1.1 ≠ q'.1.2 ∧ q.1.2 ≠ q'.1.1 ∧ q.1.2 ≠ q'.1.2
open Classical in
noncomputable def conf (ε' d : ℝ) (x k : ℕ) (V1 V2 : Finset (Fin N)) (E1 : Finset (Sym2 (Fin N))) :
  Finset (Finset ((Fin N × Fin N) × (Finset (Fin N) × Finset (Fin N)))) :=
 (((outs V1 V2 ×ˢ outs V1 V2) ×ˢ badP ε' d x V1 V2 E1).powersetCard k).filter
  fun T => ∀ q ∈ T, ∀ q' ∈ T, q ≠ q' → DisjRec q q'
def fstar (T : Finset ((Fin N × Fin N) × (Finset (Fin N) × Finset (Fin N)))) :
  Finset (Sym2 (Fin N)) :=
 T.biUnion fun q => star q.1.1 q.2.1 ∪ star q.1.2 q.2.2
open Classical in
noncomputable def goodE (ε d : ℝ) (V1 V2 : Finset (Fin N)) : Finset (Finset (Sym2 (Fin N))) :=
 (Qpairs V1 V2).powerset.filter fun E1 => GKRS.LReg (rel E1) ε d V1 V2
open Classical in
noncomputable def badEv (ε ε' d : ℝ) (x k : ℕ) (V1 V2 : Finset (Fin N)) :
  Finset (Finset (Sym2 (Fin N))) :=
 (goodE ε d V1 V2).biUnion fun E1 => (conf ε' d x k V1 V2 E1).biUnion fun T =>
  (Epairs N).powerset.filter fun S => E1 ∪ fstar T ⊆ S
lemma sym2_out {W : Finset (Fin N)} {u u' a a' : Fin N} (hu : u ∉ W) (hu' : u' ∉ W) (ha : a ∈ W)
  (ha' : a' ∈ W) (h : s(u, a) = s(u', a')) : u = u' ∧ a = a' := by
 rcases Sym2.eq_iff.mp h with h | ⟨h1, -⟩
 · exact h
 · exact absurd (h1 ▸ ha') hu
theorem host_inherit (ε ε' d : ℝ) (x k : ℕ) (S : Finset (Sym2 (Fin N))) (V1 V2 : Finset (Fin N))
  (hdisj : Disjoint V1 V2) (hS : S ∈ (Epairs N).powerset) (hnot : S ∉ badEv ε ε' d x k V1 V2)
  (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
  (hG : G ≤ SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin N)))) (hreg : GKRS.LReg G.Adj ε d V1 V2) :
  ∃ B : Finset (Fin N), #B < 2 * k ∧ ∀ v w, v ∉ B → w ∉ B → v ∉ V1 ∪ V2 → w ∉ V1 ∪ V2 →
   ∀ Nv ⊆ V1, ∀ Nw ⊆ V2, (∀ a ∈ Nv, s(v, a) ∈ S) → (∀ b ∈ Nw, s(w, b) ∈ S) →
    #Nv = x → #Nw = x → GKRS.LReg G.Adj ε' d Nv Nw := by
 classical
 set E1 := ((V1 ×ˢ V2).filter fun q => G.Adj q.1 q.2).image fun q => s(q.1, q.2) with hE1
 have hrel : ∀ a ∈ V1, ∀ b ∈ V2, (G.Adj a b ↔ rel E1 a b) := by
  intro a ha b hb
  simp only [rel, E1, mem_image, mem_filter, mem_product]
  constructor
  · intro h; exact ⟨(a, b), ⟨⟨ha, hb⟩, h⟩, rfl⟩
  · rintro ⟨⟨a', b'⟩, ⟨⟨ha', hb'⟩, h⟩, he⟩
    rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · subst h1; subst h2; exact h
    · subst h1; exact absurd hb (Finset.disjoint_left.mp hdisj ha')
 have hE1Q : E1 ⊆ Qpairs V1 V2 := image_subset_image (filter_subset _ _)
 have hE1S : E1 ⊆ S := by
  intro e he
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.mp he
  have := hG (mem_filter.mp hab).2
  rw [SimpleGraph.fromEdgeSet_adj] at this
  exact this.1
 have hregE : GKRS.LReg (rel E1) ε d V1 V2 :=
  (lreg_congr G.Adj (rel E1) V1 V2 hrel V1 V2 subset_rfl subset_rfl).mp hreg
 have hgood : E1 ∈ goodE ε d V1 V2 := mem_filter.mpr ⟨mem_powerset.mpr hE1Q, hregE⟩
 set Viol : Fin N → Fin N → Prop := fun v w => v ∈ outs V1 V2 ∧ w ∈ outs V1 V2 ∧
  ∃ Q ∈ badP ε' d x V1 V2 E1, (∀ a ∈ Q.1, s(v, a) ∈ S) ∧ (∀ b ∈ Q.2, s(w, b) ∈ S)
 rcases greedy Viol univ k with ⟨F, hFk, hFv, hFd⟩ | ⟨B, hB, hBc⟩
 · exfalso
   apply hnot
   set g : Fin N × Fin N → Finset (Fin N) × Finset (Fin N) := fun e =>
    if h : Viol e.1 e.2 then h.2.2.choose else (∅, ∅)
   have hg : ∀ e ∈ F, g e ∈ badP ε' d x V1 V2 E1 ∧ (∀ a ∈ (g e).1, s(e.1, a) ∈ S) ∧
     (∀ b ∈ (g e).2, s(e.2, b) ∈ S) := by
    intro e he
    have hv := (hFv e he).2.2
    simp only [g, dif_pos hv]
    exact ⟨hv.2.2.choose_spec.1, hv.2.2.choose_spec.2⟩
   set T := F.image fun e => (e, g e)
   have hT : T ∈ conf ε' d x k V1 V2 E1 := by
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
    · intro q hq
      obtain ⟨e, he, rfl⟩ := mem_image.mp hq
      exact mem_product.mpr ⟨mem_product.mpr ⟨(hFv e he).2.2.1, (hFv e he).2.2.2.1⟩, (hg e he).1⟩
    · rw [card_image_of_injective _ (fun e e' h => congrArg Prod.fst h), hFk]
    · intro q hq q' hq' hne
      obtain ⟨e, he, rfl⟩ := mem_image.mp hq
      obtain ⟨e', he', rfl⟩ := mem_image.mp hq'
      have : e ≠ e' := fun h => hne (by rw [h])
      exact hFd e he e' he' this
   refine mem_biUnion.mpr ⟨E1, hgood, mem_biUnion.mpr ⟨T, hT, mem_filter.mpr ⟨hS, ?_⟩⟩⟩
   refine union_subset hE1S ?_
   intro f hf
   obtain ⟨q, hq, hf⟩ := mem_biUnion.mp hf
   obtain ⟨e, he, rfl⟩ := mem_image.mp hq
   rcases mem_union.mp hf with hf | hf
   · obtain ⟨a, ha, rfl⟩ := mem_image.mp hf; exact (hg e he).2.1 a ha
   · obtain ⟨b, hb, rfl⟩ := mem_image.mp hf; exact (hg e he).2.2 b hb
 · refine ⟨B, hB, ?_⟩
   intro v w hvB hwB hv hw Nv hNv Nw hNw hav hbw hx1 hx2
   by_contra hbad
   have hvo : v ∈ outs V1 V2 := mem_sdiff.mpr ⟨mem_univ _, hv⟩
   have hwo : w ∈ outs V1 V2 := mem_sdiff.mpr ⟨mem_univ _, hw⟩
   have hQ : (Nv, Nw) ∈ badP ε' d x V1 V2 E1 := by
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_powersetCard.mpr ⟨hNv, hx1⟩,
     mem_powersetCard.mpr ⟨hNw, hx2⟩⟩, fun h => hbad ?_⟩
    exact (lreg_congr G.Adj (rel E1) V1 V2 hrel Nv Nw hNv hNw).mpr h
   rcases hBc v (mem_univ _) w (mem_univ _) ⟨hvo, hwo, (Nv, Nw), hQ, hav, hbw⟩ with h | h
   · exact hvB h
   · exact hwB h
lemma star_sub_epairs {v : Fin N} {A : Finset (Fin N)} (hv : v ∉ A) : star v A ⊆ Epairs N := by
 intro e he
 obtain ⟨a, ha, rfl⟩ := mem_image.mp he
 refine mem_filter.mpr ⟨Finset.mk_mem_sym2_iff.mpr ⟨mem_univ _, mem_univ _⟩, ?_⟩
 rw [Sym2.mk_isDiag_iff]
 rintro rfl; exact hv ha
lemma card_star {v : Fin N} {A : Finset (Fin N)} (hv : v ∉ A) : #(star v A) = #A := by
 refine card_image_of_injOn fun a ha a' ha' h => ?_
 rcases Sym2.eq_iff.mp h with ⟨-, h⟩ | ⟨h1, -⟩
 · exact h
 · exact absurd (h1 ▸ (mem_coe.mp ha')) hv
lemma conf_facts {ε' d : ℝ} {x k : ℕ} {V1 V2 : Finset (Fin N)} (hdisj : Disjoint V1 V2)
  {E1 : Finset (Sym2 (Fin N))} (hE1 : E1 ⊆ Qpairs V1 V2) {T}
  (hT : T ∈ conf ε' d x k V1 V2 E1) :
  E1 ∪ fstar T ⊆ Epairs N ∧ #(E1 ∪ fstar T) = #E1 + 2 * k * x := by
 classical
 obtain ⟨hT1, hTd⟩ := mem_filter.mp hT
 obtain ⟨hTU, hTk⟩ := mem_powersetCard.mp hT1
 set W := V1 ∪ V2
 have hq : ∀ q ∈ T, q.1.1 ∉ W ∧ q.1.2 ∉ W ∧ q.2.1 ⊆ V1 ∧ q.2.2 ⊆ V2 ∧ #q.2.1 = x ∧ #q.2.2 = x := by
  intro q hqT
  have h := hTU hqT
  obtain ⟨h12, hb⟩ := mem_product.mp h
  obtain ⟨h1, h2⟩ := mem_product.mp h12
  obtain ⟨hQ, -⟩ := mem_filter.mp hb
  obtain ⟨hQ1, hQ2⟩ := mem_product.mp hQ
  obtain ⟨hs1, hc1⟩ := mem_powersetCard.mp hQ1
  obtain ⟨hs2, hc2⟩ := mem_powersetCard.mp hQ2
  exact ⟨(mem_sdiff.mp h1).2, (mem_sdiff.mp h2).2, hs1, hs2, hc1, hc2⟩
 have hnotin : ∀ q ∈ T, q.1.1 ∉ q.2.1 ∧ q.1.2 ∉ q.2.2 := by
  intro q hqT
  obtain ⟨h1, h2, h3, h4, -, -⟩ := hq q hqT
  exact ⟨fun h => h1 (mem_union_left _ (h3 h)), fun h => h2 (mem_union_right _ (h4 h))⟩
 have hfs : ∀ f ∈ fstar T, ∃ u a, u ∉ W ∧ a ∈ W ∧ f = s(u, a) := by
  intro f hf
  obtain ⟨q, hqT, hf⟩ := mem_biUnion.mp hf
  obtain ⟨h1, h2, h3, h4, -, -⟩ := hq q hqT
  rcases mem_union.mp hf with hf | hf
  · obtain ⟨a, ha, rfl⟩ := mem_image.mp hf
    exact ⟨_, a, h1, mem_union_left _ (h3 ha), rfl⟩
  · obtain ⟨a, ha, rfl⟩ := mem_image.mp hf
    exact ⟨_, a, h2, mem_union_right _ (h4 ha), rfl⟩
 have hsubE : E1 ∪ fstar T ⊆ Epairs N := by
  refine union_subset (hE1.trans (Qpairs_subset hdisj)) ?_
  intro f hf
  obtain ⟨q, hqT, hf⟩ := mem_biUnion.mp hf
  rcases mem_union.mp hf with hf | hf
  · exact star_sub_epairs (hnotin q hqT).1 hf
  · exact star_sub_epairs (hnotin q hqT).2 hf
 have hdisjE : Disjoint E1 (fstar T) := by
  rw [Finset.disjoint_left]
  intro f hfE hfF
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.mp (hE1 hfE)
  obtain ⟨ha, hb⟩ := mem_product.mp hab
  obtain ⟨u, c, hu, hc, he⟩ := hfs _ hfF
  rcases Sym2.eq_iff.mp he with ⟨h1, -⟩ | ⟨-, h2⟩
  · exact hu (h1 ▸ mem_union_left _ ha)
  · exact hu (h2 ▸ mem_union_right _ hb)
 have hcardF : #(fstar T) = 2 * k * x := by
  unfold fstar
  rw [card_biUnion]
  · have : ∀ q ∈ T, #(star q.1.1 q.2.1 ∪ star q.1.2 q.2.2) = 2 * x := by
     intro q hqT
     obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hq q hqT
     rw [card_union_of_disjoint, card_star (hnotin q hqT).1, card_star (hnotin q hqT).2, h5, h6]
     · ring
     rw [Finset.disjoint_left]
     intro f hf1 hf2
     obtain ⟨a, ha, rfl⟩ := mem_image.mp hf1
     obtain ⟨b, hb, he⟩ := mem_image.mp hf2
     have := sym2_out h2 h1 (mem_union_right _ (h4 hb)) (mem_union_left _ (h3 ha)) he
     exact Finset.disjoint_left.mp hdisj (h3 ha) (this.2 ▸ h4 hb)
    rw [sum_congr rfl this, sum_const, hTk, smul_eq_mul]; ring
  · intro q hqT q' hq'T hne
    have hd := hTd q hqT q' hq'T hne
    obtain ⟨h1, h2, h3, h4, -, -⟩ := hq q hqT
    obtain ⟨h1', h2', h3', h4', -, -⟩ := hq q' hq'T
    show Disjoint (star q.1.1 q.2.1 ∪ star q.1.2 q.2.2) (star q'.1.1 q'.2.1 ∪ star q'.1.2 q'.2.2)
    rw [Finset.disjoint_left]
    intro f hf hf'
    have hA : ∀ f ∈ star q.1.1 q.2.1 ∪ star q.1.2 q.2.2, ∃ u a, (u = q.1.1 ∨ u = q.1.2) ∧ a ∈ W ∧
      f = s(u, a) := by
     intro f hf
     rcases mem_union.mp hf with hf | hf
     · obtain ⟨a, ha, rfl⟩ := mem_image.mp hf; exact ⟨_, a, Or.inl rfl, mem_union_left _ (h3 ha), rfl⟩
     · obtain ⟨a, ha, rfl⟩ := mem_image.mp hf; exact ⟨_, a, Or.inr rfl, mem_union_right _ (h4 ha), rfl⟩
    have hA' : ∀ f ∈ star q'.1.1 q'.2.1 ∪ star q'.1.2 q'.2.2, ∃ u a, (u = q'.1.1 ∨ u = q'.1.2) ∧
      a ∈ W ∧ f = s(u, a) := by
     intro f hf
     rcases mem_union.mp hf with hf | hf
     · obtain ⟨a, ha, rfl⟩ := mem_image.mp hf; exact ⟨_, a, Or.inl rfl, mem_union_left _ (h3' ha), rfl⟩
     · obtain ⟨a, ha, rfl⟩ := mem_image.mp hf; exact ⟨_, a, Or.inr rfl, mem_union_right _ (h4' ha), rfl⟩
    obtain ⟨u, a, hu, ha, rfl⟩ := hA f hf
    obtain ⟨u', a', hu', ha', he⟩ := hA' _ hf'
    have huW : u ∉ W := by rcases hu with rfl | rfl <;> assumption
    have hu'W : u' ∉ W := by rcases hu' with rfl | rfl <;> assumption
    have := (sym2_out huW hu'W ha ha' he).1
    obtain ⟨d1, d2, d3, d4⟩ := hd
    rcases hu with rfl | rfl <;> rcases hu' with rfl | rfl <;> simp_all
 refine ⟨hsubE, ?_⟩
 rw [card_union_of_disjoint hdisjE, hcardF]
theorem wt_badEv {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (V1 V2 : Finset (Fin N))
  (hdisj : Disjoint V1 V2) (ε ε' d : ℝ) (x k : ℕ) (Φ : ℝ) (hΦ0 : 0 ≤ Φ)
  (hΦ : ∀ E1 ∈ goodE ε d V1 V2, (#(badP ε' d x V1 V2 E1) : ℝ) ≤ Φ) :
  ∑ S ∈ badEv ε ε' d x k V1 V2, wt (Epairs N) p S ≤
   (1 + p) ^ #(Qpairs V1 V2) * (((N : ℝ) ^ 2 * Φ) ^ k * p ^ (2 * k * x)) := by
 classical
 have hwt : ∀ S, 0 ≤ wt (Epairs N) p S := wt_nonneg hp0 hp1
 calc ∑ S ∈ badEv ε ε' d x k V1 V2, wt (Epairs N) p S
     ≤ ∑ E1 ∈ goodE ε d V1 V2, ∑ S ∈ (conf ε' d x k V1 V2 E1).biUnion (fun T =>
         (Epairs N).powerset.filter fun S => E1 ∪ fstar T ⊆ S), wt (Epairs N) p S :=
       sum_biUnion_le' _ _ _ hwt
   _ ≤ ∑ E1 ∈ goodE ε d V1 V2, p ^ #E1 * (((N : ℝ) ^ 2 * Φ) ^ k * p ^ (2 * k * x)) := by
       refine sum_le_sum fun E1 hE1 => ?_
       have hE1Q : E1 ⊆ Qpairs V1 V2 := mem_powerset.mp (mem_filter.mp hE1).1
       refine (sum_biUnion_le' _ _ _ hwt).trans ?_
       have h1 : ∀ T ∈ conf ε' d x k V1 V2 E1,
           ∑ S ∈ (Epairs N).powerset.filter (fun S => E1 ∪ fstar T ⊆ S), wt (Epairs N) p S =
             p ^ #E1 * p ^ (2 * k * x) := by
         intro T hT
         obtain ⟨hsub, hcard⟩ := conf_facts hdisj hE1Q hT
         rw [wt_superset _ _ hsub, hcard, pow_add]
       rw [sum_congr rfl h1, sum_const, nsmul_eq_mul]
       have hconf : (#(conf ε' d x k V1 V2 E1) : ℝ) ≤ ((N : ℝ) ^ 2 * Φ) ^ k := by
         have h2 : #(conf ε' d x k V1 V2 E1) ≤
             #((outs V1 V2 ×ˢ outs V1 V2) ×ˢ badP ε' d x V1 V2 E1) ^ k := by
           refine (card_filter_le _ _).trans ?_
           rw [card_powersetCard]; exact Nat.choose_le_pow _ _
         have h3 : (#((outs V1 V2 ×ˢ outs V1 V2) ×ˢ badP ε' d x V1 V2 E1) : ℝ) ≤ (N : ℝ) ^ 2 * Φ := by
           rw [card_product, card_product]
           have ho : #(outs V1 V2) ≤ N := (card_le_univ _).trans (by simp)
           have hoR : (#(outs V1 V2) : ℝ) ≤ N := by exact_mod_cast ho
           push_cast
           have : (#(outs V1 V2) : ℝ) * #(outs V1 V2) ≤ (N : ℝ) ^ 2 := by nlinarith
           exact mul_le_mul this (hΦ E1 hE1) (Nat.cast_nonneg _) (by positivity)
         calc (#(conf ε' d x k V1 V2 E1) : ℝ)
             ≤ ((#((outs V1 V2 ×ˢ outs V1 V2) ×ˢ badP ε' d x V1 V2 E1) : ℕ) : ℝ) ^ k := by
               exact_mod_cast h2
           _ ≤ ((N : ℝ) ^ 2 * Φ) ^ k := pow_le_pow_left₀ (Nat.cast_nonneg _) h3 k
       have hp' : 0 ≤ p ^ #E1 * p ^ (2 * k * x) := by positivity
       nlinarith
   _ ≤ ∑ E1 ∈ (Qpairs V1 V2).powerset, p ^ #E1 * (((N : ℝ) ^ 2 * Φ) ^ k * p ^ (2 * k * x)) := by
       refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun E1 _ _ => ?_
       positivity
   _ = (1 + p) ^ #(Qpairs V1 V2) * (((N : ℝ) ^ 2 * Φ) ^ k * p ^ (2 * k * x)) := by
       rw [← sum_mul]
       congr 1
       have := Finset.sum_pow_mul_eq_add_pow p 1 (Qpairs V1 V2)
       simpa [add_comm] using this
end DPInherit
namespace DPInherit
open Finset DPChernoff DPUpper
def pairsI (N ñ : ℕ) : Finset (Finset (Fin N) × Finset (Fin N)) :=
 ((univ : Finset (Fin N)).powerset ×ˢ (univ : Finset (Fin N)).powerset).filter
  fun P => Disjoint P.1 P.2 ∧ #P.1 = ñ ∧ #P.2 = ñ
lemma card_pairsI (N ñ : ℕ) : (#(pairsI N ñ) : ℝ) ≤ 4 ^ N := by
 have : #(pairsI N ñ) ≤ 4 ^ N := by
  refine (card_filter_le _ _).trans ?_
  rw [card_product, card_powerset, card_univ, Fintype.card_fin, ← mul_pow]
  norm_num
 exact_mod_cast this
theorem inherit_union (ε' η : ℝ) (hε'0 : 0 < ε') (hε'1 : ε' ≤ 1) (hη0 : 0 < η) (hη1 : η ≤ 1) :
  ∃ ε₀ > 0, ∃ C > 0, ∀ (N : ℕ) (ε : ℝ), 0 < ε → ε ≤ ε₀ → ∀ d : ℝ, 0 < d → d ≤ 1 →
   ∀ x : ℕ, C / d ≤ x → ∀ p : ℝ, 0 ≤ p → p ≤ 1 → ∀ ñ k : ℕ,
    ∑ P ∈ pairsI N ñ, ∑ S ∈ badEv ε ε' d x k P.1 P.2, wt (Epairs N) p S ≤
     4 ^ N * ((1 + p) ^ (ñ * ñ) *
      (((N : ℝ) ^ 2 * (2 * η ^ x * ((ñ.choose x : ℕ) : ℝ) ^ 2)) ^ k * p ^ (2 * k * x))) := by
 obtain ⟨ε₀, hε₀, C, hC, h⟩ := GKRS.lreg_inherit_two_u ε' η hε'0 hε'1 hη0 hη1
 refine ⟨ε₀, hε₀, C, hC, ?_⟩
 intro N ε hε hεε₀ d hd0 hd1 x hx p hp0 hp1 ñ k
 have hterm : ∀ P ∈ pairsI N ñ, ∑ S ∈ badEv ε ε' d x k P.1 P.2, wt (Epairs N) p S ≤
   (1 + p) ^ (ñ * ñ) *
    (((N : ℝ) ^ 2 * (2 * η ^ x * ((ñ.choose x : ℕ) : ℝ) ^ 2)) ^ k * p ^ (2 * k * x)) := by
  intro P hP
  obtain ⟨-, hdisj, h1, h2⟩ := mem_filter.mp hP
  have hb := wt_badEv hp0 hp1 P.1 P.2 hdisj ε ε' d x k (2 * η ^ x * ((ñ.choose x : ℕ) : ℝ) ^ 2)
   (by positivity) (fun E1 hE1 => by
    have hreg := (mem_filter.mp hE1).2
    have := h (rel E1) ε hε hεε₀ d hd0 hd1 P.1 P.2 hreg x x hx hx
    rw [h1, h2] at this
    unfold badP
    convert this using 1
    ring)
  rwa [card_Qpairs hdisj, h1, h2] at hb
 calc ∑ P ∈ pairsI N ñ, ∑ S ∈ badEv ε ε' d x k P.1 P.2, wt (Epairs N) p S
     ≤ ∑ P ∈ pairsI N ñ, (1 + p) ^ (ñ * ñ) *
         (((N : ℝ) ^ 2 * (2 * η ^ x * ((ñ.choose x : ℕ) : ℝ) ^ 2)) ^ k * p ^ (2 * k * x)) :=
       sum_le_sum hterm
   _ = #(pairsI N ñ) * ((1 + p) ^ (ñ * ñ) *
         (((N : ℝ) ^ 2 * (2 * η ^ x * ((ñ.choose x : ℕ) : ℝ) ^ 2)) ^ k * p ^ (2 * k * x))) := by
       rw [sum_const, nsmul_eq_mul]
   _ ≤ 4 ^ N * ((1 + p) ^ (ñ * ñ) *
         (((N : ℝ) ^ 2 * (2 * η ^ x * ((ñ.choose x : ℕ) : ℝ) ^ 2)) ^ k * p ^ (2 * k * x))) :=
       mul_le_mul_of_nonneg_right (card_pairsI N ñ) (by positivity)
end DPInherit
namespace DPCleanSys
open Finset
variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
structure Inv (H : SimpleGraph ι) [DecidableRel H.Adj] (G : α → α → Prop) [DecidableRel G]
  (V : ι → Finset α) (ε d : ℝ) (U : ι → Finset α) (R : ι → ι → Finset α) : Prop where
 sub : ∀ i, U i ⊆ V i
 cover : ∀ i, V i \ U i ⊆ (univ.filter (H.Adj i)).biUnion (R i)
 small : ∀ i j, (#(R i j) : ℝ) < ε * #(V i) ∨ R i j = ∅
 rsub : ∀ i j, R i j ⊆ V i
 low : ∀ i j, ∀ v ∈ R i j, (#((U j).filter (G v)) : ℝ) < d * #(V j) / 2
theorem clean_system (H : SimpleGraph ι) [DecidableRel H.Adj] (Δ : ℕ)
  (hΔ : ∀ i, #(univ.filter (H.Adj i)) ≤ Δ) (G : α → α → Prop) [DecidableRel G]
  (V : ι → Finset α) (ε d : ℝ) (hε : 0 ≤ ε) (hd : 0 ≤ d) (hεΔ : Δ * ε + ε ≤ 1)
  (hhalf : 1 / 2 ≤ (1 - ε) * (1 - Δ * ε))
  (hreg : ∀ i j, H.Adj i j → GKRS.LReg G ε d (V i) (V j)) :
  ∃ U : ι → Finset α, (∀ i, U i ⊆ V i) ∧ (∀ i, (#(V i \ U i) : ℝ) ≤ Δ * ε * #(V i)) ∧
   ∀ i j, H.Adj i j → ∀ v ∈ U i, d * #(V j) / 2 ≤ (#((U j).filter (G v)) : ℝ) := by
 classical
 have hrem : ∀ U R, Inv H G V ε d U R → ∀ i, (#(V i \ U i) : ℝ) ≤ Δ * ε * #(V i) := by
  intro U R hI i
  have h1 := card_le_card (hI.cover i)
  have h2 := card_biUnion_le (s := univ.filter (H.Adj i)) (t := R i)
  have h3 : ∀ j ∈ univ.filter (H.Adj i), (#(R i j) : ℝ) ≤ ε * #(V i) := by
   intro j _
   rcases hI.small i j with h | h
   · exact h.le
   · rw [h, card_empty, Nat.cast_zero]; positivity
  calc (#(V i \ U i) : ℝ) ≤ ∑ j ∈ univ.filter (H.Adj i), (#(R i j) : ℝ) := by
        exact_mod_cast h1.trans h2
    _ ≤ ∑ j ∈ univ.filter (H.Adj i), ε * #(V i) := sum_le_sum h3
    _ = #(univ.filter (H.Adj i)) * (ε * #(V i)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ Δ * (ε * #(V i)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast hΔ i
    _ = Δ * ε * #(V i) := by ring
 have key : ∀ n, ∀ U R, ∑ i, #(U i) = n → Inv H G V ε d U R →
   ∃ U' : ι → Finset α, (∀ i, U' i ⊆ V i) ∧ (∀ i, (#(V i \ U' i) : ℝ) ≤ Δ * ε * #(V i)) ∧
    ∀ i j, H.Adj i j → ∀ v ∈ U' i, d * #(V j) / 2 ≤ (#((U' j).filter (G v)) : ℝ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
   intro U R hn hI
   by_cases hval : ∀ i j, H.Adj i j → ∀ v ∈ U i, d * #(V j) / 2 ≤ (#((U j).filter (G v)) : ℝ)
   · exact ⟨U, hI.sub, hrem U R hI, hval⟩
   push_neg at hval
   obtain ⟨i, j, hij, v, hv, hlow⟩ := hval
   have hne : i ≠ j := H.ne_of_adj hij
   set U' := Function.update U i ((U i).erase v)
   set R' := Function.update R i (Function.update (R i) j (insert v (R i j)))
   have hU'i : U' i = (U i).erase v := by simp [U']
   have hU'k : ∀ k, k ≠ i → U' k = U k := fun k hk => by simp [U', hk]
   have hU'sub : ∀ k, U' k ⊆ U k := by
    intro k
    by_cases hk : k = i
    · subst hk; rw [hU'i]; exact erase_subset _ _
    · rw [hU'k k hk]
   have hR'ij : R' i j = insert v (R i j) := by simp [R']
   have hR'k : ∀ a b, (a, b) ≠ (i, j) → R' a b = R a b := by
    intro a b hab
    by_cases ha : a = i
    · subst ha
      have hb : b ≠ j := fun hb => hab (by rw [hb])
      simp [R', hb]
    · simp [R', ha]
   have hUj : (1 - Δ * ε) * #(V j) ≤ (#(U j) : ℝ) := by
    have h1 := hrem U R hI j
    have h2 : #(V j \ U j) + #(U j) = #(V j) := card_sdiff_add_card_eq_card (hI.sub j)
    have : ((#(V j \ U j) : ℕ) : ℝ) + #(U j) = #(V j) := by exact_mod_cast h2
    nlinarith
   have hsmall' : (#(insert v (R i j)) : ℝ) < ε * #(V i) := by
    by_contra hc
    push_neg at hc
    set A := insert v (R i j)
    have hAV : A ⊆ V i := insert_subset (hI.sub i hv) (hI.rsub i j)
    have hUjs : ε * #(V j) ≤ (#(U j) : ℝ) := by nlinarith
    have hlr := hreg i j hij A hAV (U j) (hI.sub j) hc hUjs
    rw [GKRS.eC_eq_sum] at hlr
    push_cast at hlr
    have hlowA : ∀ w ∈ A, (#((U j).filter (G w)) : ℝ) < d * #(V j) / 2 := by
     intro w hw
     rcases mem_insert.mp hw with rfl | hw
     · exact hlow
     · exact hI.low i j w hw
    have hsum : ∑ w ∈ A, (#((U j).filter (G w)) : ℝ) < ∑ w ∈ A, d * #(V j) / 2 :=
     sum_lt_sum_of_nonempty ⟨v, mem_insert_self _ _⟩ hlowA
    rw [sum_const, nsmul_eq_mul] at hsum
    have hA0 : (0 : ℝ) ≤ #A := Nat.cast_nonneg _
    have : (#A : ℝ) * (d * #(V j) / 2) ≤ (1 - ε) * d * #A * #(U j) := by
     have h1 : d * #(V j) / 2 ≤ (1 - ε) * d * #(U j) := by
      have h2 : (1 - ε) * ((1 - Δ * ε) * #(V j)) ≤ (1 - ε) * #(U j) :=
       mul_le_mul_of_nonneg_left hUj
        (by nlinarith [mul_nonneg (Nat.cast_nonneg Δ : (0 : ℝ) ≤ Δ) hε])
      have hV0 : (0 : ℝ) ≤ #(V j) := Nat.cast_nonneg _
      nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hhalf hV0) hd]
     nlinarith [mul_le_mul_of_nonneg_left h1 hA0]
    linarith
   have hI' : Inv H G V ε d U' R' := by
    refine ⟨fun k => (hU'sub k).trans (hI.sub k), ?_, ?_, ?_, ?_⟩
    · intro k w hw
      obtain ⟨hwV, hwU⟩ := mem_sdiff.mp hw
      by_cases hk : k = i
      · subst hk
        by_cases hwv : w = v
        · subst hwv
          exact mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hij⟩, by rw [hR'ij]; exact mem_insert_self _ _⟩
        · have hwU' : w ∉ U k := fun h => hwU (by rw [hU'i]; exact mem_erase.mpr ⟨hwv, h⟩)
          obtain ⟨b, hb, hwb⟩ := mem_biUnion.mp (hI.cover k (mem_sdiff.mpr ⟨hwV, hwU'⟩))
          refine mem_biUnion.mpr ⟨b, hb, ?_⟩
          by_cases hbj : b = j
          · subst hbj; rw [hR'ij]; exact mem_insert_of_mem hwb
          · rw [hR'k k b (fun h => hbj (Prod.mk.inj h).2)]; exact hwb
      · rw [hU'k k hk] at hwU
        obtain ⟨b, hb, hwb⟩ := mem_biUnion.mp (hI.cover k (mem_sdiff.mpr ⟨hwV, hwU⟩))
        exact mem_biUnion.mpr ⟨b, hb, by rw [hR'k k b (fun h => hk (Prod.mk.inj h).1)]; exact hwb⟩
    · intro a b
      by_cases hab : (a, b) = (i, j)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hab
        rw [hR'ij]; exact Or.inl hsmall'
      · rw [hR'k a b hab]; exact hI.small a b
    · intro a b
      by_cases hab : (a, b) = (i, j)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hab
        rw [hR'ij]; exact insert_subset (hI.sub a hv) (hI.rsub a b)
      · rw [hR'k a b hab]; exact hI.rsub a b
    · intro a b w hw
      have hmono : (#((U' b).filter (G w)) : ℝ) ≤ #((U b).filter (G w)) := by
       exact_mod_cast card_le_card (filter_subset_filter _ (hU'sub b))
      by_cases hab : (a, b) = (i, j)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hab
        rw [hR'ij] at hw
        rcases mem_insert.mp hw with rfl | hw
        · exact lt_of_le_of_lt hmono hlow
        · exact lt_of_le_of_lt hmono (hI.low a b w hw)
      · rw [hR'k a b hab] at hw
        exact lt_of_le_of_lt hmono (hI.low a b w hw)
   have hn' : ∑ k, #(U' k) < n := by
    rw [← hn]
    refine sum_lt_sum (fun k _ => card_le_card (hU'sub k)) ⟨i, mem_univ _, ?_⟩
    rw [hU'i]; exact card_erase_lt_of_mem hv
   exact ih _ hn' U' R' rfl hI'
 refine key _ V (fun _ _ => ∅) rfl ⟨fun i => subset_rfl, by simp, fun i j => Or.inr rfl,
  fun i j => empty_subset _, by simp⟩
end DPCleanSys
namespace GKRS
open Finset
variable {α : Type*} [DecidableEq α]
open Classical in
noncomputable def badG (P : List α → α → Prop) : List α → ℕ
 | [] => 0
 | v :: l => badG P l + if P l v then 0 else 1
open Classical in
theorem gen_boundG (P : List α → α → Prop) (V1 : Finset α) (x b : ℝ) (hx : 1 ≤ x)
  (hb : ∀ l : List α, (#(V1.filter fun v => ¬ P l v) : ℝ) ≤ b) :
  ∀ c, ∑ l ∈ seqs V1 c, x ^ badG P l ≤ (#V1 + (x - 1) * b) ^ c := by
 have hb0 : 0 ≤ b := le_trans (by positivity) (hb [])
 have hB0 : 0 ≤ (#V1 : ℝ) + (x - 1) * b := by
  have : 0 ≤ (x - 1) * b := mul_nonneg (by linarith) hb0
  positivity
 intro c
 induction c with
 | zero => simp [seqs, badG]
 | succ c ih =>
  rw [sum_seqs_succ, sum_comm]
  have hin (l : List α) : ∑ v ∈ V1, x ^ badG P (v :: l) =
    x ^ badG P l * (#V1 + (x - 1) * #(V1.filter fun v => ¬ P l v)) := by
   have : ∀ v ∈ V1, x ^ badG P (v :: l) = x ^ badG P l *
     (1 + (x - 1) * (if ¬ P l v then 1 else 0)) := by
    intro v _
    by_cases hu : P l v
    · simp [badG, hu]
    · simp [badG, hu, pow_succ]
   rw [sum_congr rfl this, ← mul_sum, sum_add_distrib, ← mul_sum, sum_boole]
   simp
  rw [sum_congr rfl fun l _ => hin l, pow_succ]
  calc ∑ l ∈ seqs V1 c, x ^ badG P l * (#V1 + (x - 1) * #(V1.filter fun v => ¬ P l v))
      ≤ ∑ l ∈ seqs V1 c, x ^ badG P l * (#V1 + (x - 1) * b) := by
        refine sum_le_sum fun l _ => mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by linarith) _)
        have := hb l
        have : (x - 1) * (#(V1.filter fun v => ¬ P l v) : ℝ) ≤ (x - 1) * b :=
          mul_le_mul_of_nonneg_left this (by linarith)
        linarith
    _ = (∑ l ∈ seqs V1 c, x ^ badG P l) * (#V1 + (x - 1) * b) := by rw [sum_mul]
    _ ≤ (#V1 + (x - 1) * b) ^ c * (#V1 + (x - 1) * b) := mul_le_mul_of_nonneg_right ih hB0
open Classical in
theorem seq_count (V1 : Finset α) (P : List α → α → Prop) (Bad : Finset α → Prop) (c k : ℕ)
  (b x β : ℝ) (hx : 1 ≤ x) (hβ : 0 ≤ β) (hb : ∀ l : List α, (#(V1.filter fun v => ¬ P l v) : ℝ) ≤ b)
  (hord : ∀ C ⊆ V1, #C = c → Bad C → ∀ l : List α, l.Nodup → l.toFinset = C → k ≤ badG P l)
  (hcount : (#V1 + (x - 1) * b) ^ c / x ^ k ≤ β ^ c * ((#V1 + 1 - c : ℕ) : ℝ) ^ c) :
  (#((V1.powersetCard c).filter Bad) : ℝ) ≤ β ^ c * (#V1).choose c := by
 set Bd := (V1.powersetCard c).filter Bad
 set perms : Finset α → Finset (List α) := fun C => C.toList.permutations.toFinset
 have hperm_mem (C : Finset α) (l : List α) (hl : l ∈ perms C) :
   l.Perm C.toList := List.mem_permutations.mp (List.mem_toFinset.mp hl)
 have hbadseq : Bd.biUnion perms ⊆ (seqs V1 c).filter fun l => k ≤ badG P l := by
  intro l hl
  obtain ⟨C, hC, hlC⟩ := mem_biUnion.mp hl
  obtain ⟨hC1, hC2⟩ := mem_filter.mp hC
  obtain ⟨hCV, hCc⟩ := mem_powersetCard.mp hC1
  have hp := hperm_mem C l hlC
  have hnd : l.Nodup := hp.nodup_iff.mpr C.nodup_toList
  have hlen : l.length = c := by rw [hp.length_eq, length_toList, hCc]
  have hfin : l.toFinset = C := by
   rw [List.toFinset_eq_of_perm l C.toList hp, toList_toFinset]
  refine mem_filter.mpr ⟨(mem_seqs V1 c l).mpr ⟨hlen, fun v hv => hCV ?_⟩,
   hord C hCV hCc hC2 l hnd hfin⟩
  rw [← hfin]; exact List.mem_toFinset.mpr hv
 have hcardperm : ∀ C ∈ Bd, #(perms C) = c.factorial := by
  intro C hC
  have hCc := (mem_powersetCard.mp (mem_filter.mp hC).1).2
  rw [List.toFinset_card_of_nodup (List.nodup_permutations _ C.nodup_toList),
   List.length_permutations, length_toList, hCc]
 have hdisj : ∀ C ∈ Bd, ∀ C' ∈ Bd, C ≠ C' → Disjoint (perms C) (perms C') := by
  intro C _ C' _ hne
  rw [Finset.disjoint_left]
  intro l h1 h2
  apply hne
  rw [← toList_toFinset C, ← toList_toFinset C', ← List.toFinset_eq_of_perm _ _ (hperm_mem C l h1),
   ← List.toFinset_eq_of_perm _ _ (hperm_mem C' l h2)]
 have hbiU : #(Bd.biUnion perms) = #Bd * c.factorial := by
  rw [card_biUnion hdisj, sum_congr rfl hcardperm, sum_const, smul_eq_mul]
 have hx0 : 0 < x ^ k := pow_pos (by linarith) k
 have hmark : (#((seqs V1 c).filter fun l => k ≤ badG P l) : ℝ) * x ^ k ≤
   (#V1 + (x - 1) * b) ^ c := by
  refine le_trans ?_ (gen_boundG P V1 x b hx hb c)
  rw [← nsmul_eq_mul, ← sum_const]
  refine le_trans (sum_le_sum fun l hl => pow_le_pow_right₀ hx (mem_filter.mp hl).2) ?_
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => pow_nonneg (by linarith) _
 have hseq : (#((seqs V1 c).filter fun l => k ≤ badG P l) : ℝ) ≤ β ^ c * ((#V1 + 1 - c : ℕ) : ℝ) ^ c := by
  rw [← le_div_iff₀ hx0] at hmark
  exact hmark.trans hcount
 have hdesc : ((#V1 + 1 - c : ℕ) : ℝ) ^ c ≤ c.factorial * (#V1).choose c := by
  have := Nat.pow_sub_le_descFactorial (#V1) c
  rw [Nat.descFactorial_eq_factorial_mul_choose] at this
  exact_mod_cast this
 have hfac : (0 : ℝ) < c.factorial := by exact_mod_cast Nat.factorial_pos c
 have hmain : (#Bd : ℝ) * c.factorial ≤ β ^ c * (c.factorial * (#V1).choose c) := by
  have h1 : ((#Bd * c.factorial : ℕ) : ℝ) ≤ #((seqs V1 c).filter fun l => k ≤ badG P l) := by
   rw [← hbiU]; exact_mod_cast card_le_card hbadseq
  push_cast at h1
  exact h1.trans (hseq.trans (mul_le_mul_of_nonneg_left hdesc (pow_nonneg hβ c)))
 have : (#Bd : ℝ) * c.factorial ≤ β ^ c * (#V1).choose c * c.factorial := by nlinarith
 exact le_of_mul_le_mul_right this hfac
end GKRS
namespace GKRS
open Finset
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
section
variable (E : α → β → Prop) [DecidableRel E]
def Rn (V2 : Finset β) (l : List α) : Finset β := V2.filter fun y => ∀ v ∈ l, ¬ E v y
def NB (V2 : Finset β) (C : Finset α) : Finset β := V2.filter fun y => ∃ v ∈ C, E v y
def PN (ε p : ℝ) (V2 : Finset β) (l : List α) (v : α) : Prop :=
 ε * #V2 ≤ #(Rn E V2 l) → (1 - ε) * p * #(Rn E V2 l) ≤ (#((Rn E V2 l).filter (E v)) : ℝ)
lemma Rn_cons (V2 : Finset β) (v : α) (l : List α) :
  Rn E V2 (v :: l) = (Rn E V2 l).filter fun y => ¬ E v y := by
 ext y; simp only [Rn, mem_filter, List.mem_cons, forall_eq_or_imp]; tauto
lemma badG_le (P : List α → α → Prop) (l : List α) : badG P l ≤ l.length := by
 induction l with
 | nil => simp [badG]
 | cons v l ih => simp only [badG, List.length_cons]; split_ifs <;> omega
theorem Rn_le {ε p : ℝ} (hε : 0 ≤ ε) (hq0 : 0 ≤ (1 - ε) * p) (hq1 : (1 - ε) * p ≤ 1)
  (V2 : Finset β) (l : List α) :
  (#(Rn E V2 l) : ℝ) ≤ max (ε * #V2) (#V2 * (1 - (1 - ε) * p) ^ (l.length - badG (PN E ε p V2) l)) := by
 set q := (1 - ε) * p
 have hq' : 0 ≤ 1 - q := by linarith
 induction l with
 | nil => simp [Rn, badG]
 | cons v l ih =>
  have hsplit := card_filter_add_card_filter_not (s := Rn E V2 l) (fun y => E v y)
  have hR' : (#(Rn E V2 (v :: l)) : ℝ) = #(Rn E V2 l) - #((Rn E V2 l).filter (E v)) := by
   rw [Rn_cons]
   have : ((#((Rn E V2 l).filter (E v)) : ℕ) : ℝ) + #((Rn E V2 l).filter fun y => ¬ E v y) =
     #(Rn E V2 l) := by exact_mod_cast hsplit
   linarith
  have hle := badG_le (PN E ε p V2) l
  by_cases hu : PN E ε p V2 l v
  · have hb : badG (PN E ε p V2) (v :: l) = badG (PN E ε p V2) l := by simp [badG, hu]
    rw [hb, List.length_cons, show l.length + 1 - badG (PN E ε p V2) l =
     (l.length - badG (PN E ε p V2) l) + 1 by omega, pow_succ]
    set g := l.length - badG (PN E ε p V2) l
    by_cases hbig : ε * #V2 ≤ #(Rn E V2 l)
    · have h1 := hu hbig
      have h2 : (#(Rn E V2 (v :: l)) : ℝ) ≤ (1 - q) * #(Rn E V2 l) := by rw [hR']; linarith
      have h3 := mul_le_mul_of_nonneg_left ih hq'
      refine h2.trans (h3.trans ?_)
      rw [mul_max_of_nonneg _ _ hq']
      refine max_le_max ?_ (le_of_eq (by ring))
      have : 0 ≤ ε * #V2 := by positivity
      nlinarith
    · push_neg at hbig
      have : (#(Rn E V2 (v :: l)) : ℝ) ≤ #(Rn E V2 l) := by
       rw [hR']; have : (0 : ℝ) ≤ #((Rn E V2 l).filter (E v)) := by positivity
       linarith
      exact le_max_of_le_left (by linarith)
  · have hb : badG (PN E ε p V2) (v :: l) = badG (PN E ε p V2) l + 1 := by simp [badG, hu]
    rw [hb, List.length_cons, show l.length + 1 - (badG (PN E ε p V2) l + 1) =
     l.length - badG (PN E ε p V2) l by omega]
    have : (#(Rn E V2 (v :: l)) : ℝ) ≤ #(Rn E V2 l) := by
     rw [hR']; have : (0 : ℝ) ≤ #((Rn E V2 l).filter (E v)) := by positivity
     linarith
    exact this.trans ih
lemma Rn_eq (V2 : Finset β) (l : List α) : Rn E V2 l = V2 \ NB E V2 l.toFinset := by
 ext y
 simp only [Rn, NB, mem_filter, mem_sdiff, List.mem_toFinset, not_and, not_exists]
 constructor
 · rintro ⟨hy, h⟩; exact ⟨hy, fun _ v hv => h v hv⟩
 · rintro ⟨hy, h⟩; exact ⟨hy, fun v hv => h hy v hv⟩
open Classical in
theorem nbhd_count {ε p b x A : ℝ} (hε : 0 ≤ ε) (hq0 : 0 ≤ (1 - ε) * p) (hq1 : (1 - ε) * p ≤ 1)
  (hβ : 0 ≤ b) (hx : 1 ≤ x) {V1 : Finset α} {V2 : Finset β} (hreg : LReg E ε p V1 V2) (c k : ℕ)
  (hA : ∀ g : ℕ, c < g + k → g ≤ c →
   A ≤ #V2 - max (ε * #V2) (#V2 * (1 - (1 - ε) * p) ^ g))
  (hcount : (#V1 + (x - 1) * (ε * #V1)) ^ c / x ^ k ≤ b ^ c * ((#V1 + 1 - c : ℕ) : ℝ) ^ c) :
  (#((V1.powersetCard c).filter fun C => (#(NB E V2 C) : ℝ) < A) : ℝ) ≤ b ^ c * (#V1).choose c := by
 refine seq_count V1 (PN E ε p V2) _ c k (ε * #V1) x b hx hβ ?_ ?_ hcount
 · intro l
   by_cases hbig : ε * #V2 ≤ #(Rn E V2 l)
   · refine le_trans ?_ (lowdeg_left E hε hreg (Rn E V2 l) (filter_subset _ _) hbig)
     exact_mod_cast card_le_card fun v hv => by
      obtain ⟨hv1, hv2⟩ := mem_filter.mp hv
      refine mem_filter.mpr ⟨hv1, ?_⟩
      by_contra h; push_neg at h; exact hv2 fun _ => h
   · have : V1.filter (fun v => ¬ PN E ε p V2 l v) = ∅ := by
      rw [filter_eq_empty_iff]; intro v _ h; exact h fun hb => absurd hb hbig
     rw [this, card_empty, Nat.cast_zero]; positivity
 · intro C hCV hCc hbad l hnd hfin
   by_contra hk
   push_neg at hk
   have hlen : l.length = c := by rw [← List.toFinset_card_of_nodup hnd, hfin, hCc]
   have hle := badG_le (PN E ε p V2) l
   have hR := Rn_le E hε hq0 hq1 V2 l
   rw [Rn_eq, hfin, hlen] at hR
   have hA' := hA (c - badG (PN E ε p V2) l) (by omega) (by omega)
   have hsd : (#(V2 \ NB E V2 C) : ℝ) = #V2 - #(NB E V2 C) := by
    have hsub : NB E V2 C ⊆ V2 := filter_subset _ _
    rw [card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub)]
   rw [hsd] at hR
   linarith
end
end GKRS
namespace DPKLR
open Finset DPChernoff
theorem wt_meets {β : Type*} [DecidableEq β] (U : Finset β) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
  {ι : Type*} [DecidableEq ι] (J : Finset ι) (Q : ι → Finset β) (hQ : ∀ j ∈ J, Q j ⊆ U)
  (hdisj : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (Q i) (Q j)) :
  ∑ S ∈ U.powerset.filter (fun S => ∀ j ∈ J, (S ∩ Q j).Nonempty), wt U q S ≤
   ∏ j ∈ J, (q * #(Q j)) := by
 classical
 set T : (∀ j ∈ J, β) → Finset β := fun f => J.attach.image fun j => f j.1 j.2
 have hsub : U.powerset.filter (fun S => ∀ j ∈ J, (S ∩ Q j).Nonempty) ⊆
   (J.pi Q).biUnion fun f => U.powerset.filter fun S => T f ⊆ S := by
  intro S hS
  obtain ⟨hSU, hS⟩ := mem_filter.mp hS
  set f : ∀ j ∈ J, β := fun j hj => (hS j hj).choose
  have hf : f ∈ J.pi Q := mem_pi.mpr fun j hj => (mem_inter.mp (hS j hj).choose_spec).2
  refine mem_biUnion.mpr ⟨f, hf, mem_filter.mpr ⟨hSU, ?_⟩⟩
  intro b hb
  obtain ⟨j, -, rfl⟩ := mem_image.mp hb
  exact (mem_inter.mp (hS j.1 j.2).choose_spec).1
 have hT : ∀ f ∈ J.pi Q, T f ⊆ U ∧ #(T f) = #J := by
  intro f hf
  have hfm : ∀ j (hj : j ∈ J), f j hj ∈ Q j := fun j hj => mem_pi.mp hf j hj
  refine ⟨fun b hb => ?_, ?_⟩
  · obtain ⟨j, -, rfl⟩ := mem_image.mp hb
    exact hQ j.1 j.2 (hfm j.1 j.2)
  · rw [card_image_of_injective _ ?_, card_attach]
    intro i j hij
    by_contra hne
    have hne' : i.1 ≠ j.1 := fun h => hne (Subtype.ext h)
    have hij' : f i.1 i.2 = f j.1 j.2 := hij
    exact Finset.disjoint_left.mp (hdisj i.1 i.2 j.1 j.2 hne') (hfm i.1 i.2) (by rw [hij']; exact hfm j.1 j.2)
 calc ∑ S ∈ U.powerset.filter (fun S => ∀ j ∈ J, (S ∩ Q j).Nonempty), wt U q S
     ≤ ∑ S ∈ (J.pi Q).biUnion (fun f => U.powerset.filter fun S => T f ⊆ S), wt U q S :=
       sum_le_sum_of_subset_of_nonneg hsub fun S _ _ => wt_nonneg hq0 hq1 S
   _ ≤ ∑ f ∈ J.pi Q, ∑ S ∈ U.powerset.filter (fun S => T f ⊆ S), wt U q S :=
       sum_biUnion_le' _ _ _ (wt_nonneg hq0 hq1)
   _ = ∑ f ∈ J.pi Q, q ^ #J := by
       refine sum_congr rfl fun f hf => ?_
       rw [DPInherit.wt_superset U (T f) (hT f hf).1, (hT f hf).2]
   _ = ∏ j ∈ J, (q * #(Q j)) := by
       rw [sum_const, card_pi, nsmul_eq_mul, prod_mul_distrib, prod_const]
       push_cast; ring
theorem choose_le_epow (n d : ℕ) (hd : 0 < d) :
  ((n.choose d : ℕ) : ℝ) ≤ (Real.exp 1 * n / d) ^ d := by
 have h1 : ((n.choose d : ℕ) : ℝ) ≤ (n : ℝ) ^ d / d.factorial := Nat.choose_le_pow_div d n
 have hdR : (0 : ℝ) < d := by exact_mod_cast hd
 have h2 : (d : ℝ) ^ d / d.factorial ≤ Real.exp d := Real.pow_div_factorial_le_exp _ hdR.le d
 have hf : (0 : ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
 have h3 : (n : ℝ) ^ d / d.factorial = ((n : ℝ) / d) ^ d * ((d : ℝ) ^ d / d.factorial) := by
  rw [div_pow, div_mul_div_comm, mul_comm ((d : ℝ) ^ d), mul_div_mul_right _ _ (pow_ne_zero d hdR.ne')]
 have hed : Real.exp d = Real.exp 1 ^ d := by rw [← Real.exp_nat_mul, mul_one]
 calc ((n.choose d : ℕ) : ℝ) ≤ ((n : ℝ) / d) ^ d * ((d : ℝ) ^ d / d.factorial) := by
       rw [← h3]; exact h1
   _ ≤ ((n : ℝ) / d) ^ d * Real.exp 1 ^ d :=
       mul_le_mul_of_nonneg_left (by rw [← hed]; exact h2) (by positivity)
   _ = (Real.exp 1 * n / d) ^ d := by rw [← mul_pow]; ring_nf
end DPKLR
namespace DPKLR
open Finset
def DisjFam {β : Type*} [DecidableEq β] (V : Finset β) : Finset (Finset (Finset β)) :=
 V.powerset.powerset.filter fun F => ∅ ∉ F ∧ ∀ W ∈ F, ∀ W' ∈ F, W ≠ W' → Disjoint W W'
def memW {β : Type*} [DecidableEq β] (F : Finset (Finset β)) (y : β) : Finset β :=
 (F.filter (y ∈ ·)).sup id
lemma memW_eq {β : Type*} [DecidableEq β] {F : Finset (Finset β)}
  (hF : ∀ W ∈ F, ∀ W' ∈ F, W ≠ W' → Disjoint W W') {W : Finset β} (hW : W ∈ F) {y : β}
  (hy : y ∈ W) : memW F y = W := by
 have : F.filter (y ∈ ·) = {W} := by
  ext W'
  simp only [mem_filter, mem_singleton]
  constructor
  · rintro ⟨hW', hyW'⟩
    by_contra hne
    exact Finset.disjoint_left.mp (hF W' hW' W hW hne) hyW' hy
  · rintro rfl; exact ⟨hW, hy⟩
 rw [memW, this, sup_singleton, id]
lemma memW_none {β : Type*} [DecidableEq β] {F : Finset (Finset β)} {y : β}
  (h : ∀ W ∈ F, y ∉ W) : memW F y = ∅ := by
 have : F.filter (y ∈ ·) = ∅ := filter_eq_empty_iff.mpr fun W hW hy => h W hW hy
 rw [memW, this, sup_empty]; rfl
theorem card_disjFam {β : Type*} [DecidableEq β] [LinearOrder β] (V : Finset β) :
  #(DisjFam V) ≤ (#V + 1) ^ #V := by
 classical
 set enc : Finset (Finset β) → (∀ y ∈ V, WithTop β) := fun F y _ => (memW F y).min
 set vals : Finset (WithTop β) := insert ⊤ (V.image (↑))
 have hmaps : ∀ F ∈ DisjFam V, enc F ∈ V.pi fun _ => vals := by
  intro F hF
  obtain ⟨hFp, -, hFd⟩ := mem_filter.mp hF
  refine mem_pi.mpr fun y hy => ?_
  by_cases h : ∃ W ∈ F, y ∈ W
  · obtain ⟨W, hW, hyW⟩ := h
    simp only [enc, memW_eq hFd hW hyW]
    have hne : W.Nonempty := ⟨y, hyW⟩
    rw [← coe_min' hne]
    exact mem_insert_of_mem (mem_image.mpr ⟨_, mem_powerset.mp (mem_powerset.mp hFp hW) (min'_mem _ _), rfl⟩)
  · push_neg at h
    simp only [enc, memW_none h, min_empty]
    exact mem_insert_self _ _
 have hdisjF : ∀ F ∈ DisjFam V, ∀ W ∈ F, ∀ W' ∈ F, W ≠ W' → Disjoint W W' :=
  fun F hF => (mem_filter.mp hF).2.2
 have hsub : ∀ F ∈ DisjFam V, ∀ W ∈ F, W ⊆ V := fun F hF W hW =>
  mem_powerset.mp (mem_powerset.mp (mem_filter.mp hF).1 hW)
 have hrec : ∀ F ∈ DisjFam V, ∀ y (m0 : β), (memW F y).min = (m0 : WithTop β) →
   ∃ W ∈ F, y ∈ W ∧ m0 ∈ W := by
  intro F hF y m0 h
  by_cases hy : ∃ W ∈ F, y ∈ W
  · obtain ⟨W, hW, hyW⟩ := hy
    rw [memW_eq (hdisjF F hF) hW hyW] at h
    exact ⟨W, hW, hyW, mem_of_min h⟩
  · push_neg at hy
    rw [memW_none hy, min_empty] at h
    exact absurd h WithTop.top_ne_coe
 have key : ∀ F ∈ DisjFam V, ∀ F' ∈ DisjFam V, enc F = enc F' → F ⊆ F' := by
  intro F hF F' hF' he W hW
  have hne : W.Nonempty := nonempty_iff_ne_empty.mpr fun h => (mem_filter.mp hF).2.1 (h ▸ hW)
  set m0 := W.min' hne
  have hm0W : m0 ∈ W := min'_mem _ _
  have hval : ∀ z ∈ W, (memW F z).min = (m0 : WithTop β) := by
   intro z hz; rw [memW_eq (hdisjF F hF) hW hz, ← coe_min' hne]
  have hval' : ∀ z ∈ W, (memW F' z).min = (m0 : WithTop β) := by
   intro z hz
   have := congrFun (congrFun he z) (hsub F hF W hW hz)
   simp only [enc] at this
   rw [← this]; exact hval z hz
  obtain ⟨W', hW', hm0W', -⟩ := hrec F' hF' m0 m0 (hval' m0 hm0W)
  suffices W = W' by rw [this]; exact hW'
  ext z
  constructor
  · intro hz
    obtain ⟨W'', hW'', hzW'', hm0W''⟩ := hrec F' hF' z m0 (hval' z hz)
    by_contra hzW'
    have hne' : W'' ≠ W' := fun h => hzW' (h ▸ hzW'')
    exact Finset.disjoint_left.mp (hdisjF F' hF' W'' hW'' W' hW' hne') hm0W'' hm0W'
  · intro hz
    have hzV := hsub F' hF' W' hW' hz
    have h1 : (memW F' z).min = (m0 : WithTop β) := by
     rw [memW_eq (hdisjF F' hF') hW' hz]
     have := hval' m0 hm0W
     rwa [memW_eq (hdisjF F' hF') hW' hm0W'] at this
    have h2 : (memW F z).min = (m0 : WithTop β) := by
     have := congrFun (congrFun he z) hzV
     simp only [enc] at this
     rw [this]; exact h1
    obtain ⟨W'', hW'', hzW'', hm0W''⟩ := hrec F hF z m0 h2
    by_contra hzW
    have hne' : W'' ≠ W := fun h => hzW (h ▸ hzW'')
    exact Finset.disjoint_left.mp (hdisjF F hF W'' hW'' W hW hne') hm0W'' hm0W
 have hinj : Set.InjOn enc (DisjFam V : Set (Finset (Finset β))) := fun F hF F' hF' he =>
  Subset.antisymm (key F hF F' hF' he) (key F' hF' F hF he.symm)
 calc #(DisjFam V) = #((DisjFam V).image enc) := (card_image_of_injOn hinj).symm
   _ ≤ #(V.pi fun _ => vals) := card_le_card fun x hx => by
       obtain ⟨F, hF, rfl⟩ := mem_image.mp hx; exact hmaps F hF
   _ ≤ (#V + 1) ^ #V := by
       rw [card_pi, prod_const]
       exact Nat.pow_le_pow_left ((card_insert_le _ _).trans (by rw [card_image_of_injective _ WithTop.coe_injective])) _
end DPKLR
namespace DPKLR
open Finset DPChernoff
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
def nbS (V1 : Finset α) (S : Finset (α × β)) (W : Finset β) : Finset α :=
 V1.filter fun v => ∃ w ∈ W, (v, w) ∈ S
open Classical in
noncomputable def badE (V1 : Finset α) (V2 : Finset β) (Marked : Finset α → Prop) (q δ c : ℝ) :
  Finset (Finset (α × β)) :=
 (V1 ×ˢ V2).powerset.filter fun S => ∃ F ∈ DisjFam V2, δ * #V2 < ∑ W ∈ F, (#W : ℝ) ∧
  ∀ W ∈ F, max (#W * q * #V1 / 2) c ≤ #(nbS V1 S W) ∧ Marked (nbS V1 S W)
end DPKLR
namespace DPKLR
open Finset DPChernoff
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
theorem mk_bound_g (V1 : Finset α) (Marked : Finset α → Prop) [DecidablePred Marked] {γ c q : ℝ}
  (hγ : 0 ≤ γ) (hr : 4 * Real.exp 1 * γ ≤ 1 / 2) (hc : 1 ≤ c) (hq : 0 ≤ q) (N0 : ℕ)
  (hN0 : (N0 : ℝ) ≤ 2 * #V1)
  (hmark : ∀ d : ℕ, c ≤ d → (#((V1.powersetCard d).filter Marked) : ℝ) ≤ γ ^ d * N0.choose d)
  (w : ℕ) :
  ∑ D ∈ V1.powerset.filter (fun D => Marked D ∧ max (w * q * #V1 / 2) c ≤ #D), (q * w) ^ #D ≤
   2 * (4 * Real.exp 1 * γ) ^ ⌈max (w * q * #V1 / 2) c⌉₊ := by
 set thr := max (w * q * #V1 / 2) c
 set t0 := ⌈thr⌉₊
 set r := 4 * Real.exp 1 * γ
 set Mk := V1.powerset.filter (fun D => Marked D ∧ thr ≤ #D)
 have hr0 : 0 ≤ r := by positivity
 have hmaps : ∀ D ∈ Mk, #D ∈ Ico t0 (#V1 + 1) := by
  intro D hD
  obtain ⟨hDV, -, hDt⟩ := mem_filter.mp hD
  refine mem_Ico.mpr ⟨Nat.ceil_le.mpr hDt, Nat.lt_succ_of_le (card_le_card (mem_powerset.mp hDV))⟩
 rw [← sum_fiberwise_of_maps_to hmaps]
 have hfib : ∀ d ∈ Ico t0 (#V1 + 1), ∑ D ∈ Mk with #D = d, (q * w) ^ #D ≤ r ^ d := by
  intro d hd
  have hdt := (mem_Ico.mp hd).1
  have hthr : thr ≤ d := le_trans (Nat.le_ceil thr) (by exact_mod_cast hdt)
  have hcd : c ≤ d := le_trans (le_max_right _ _) hthr
  have hd0 : 0 < d := by
   have : (0 : ℝ) < d := by linarith
   exact_mod_cast this
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  rw [sum_congr rfl fun D hD => by rw [(mem_filter.mp hD).2], sum_const, nsmul_eq_mul]
  have hcnt : (#(Mk.filter fun D => #D = d) : ℝ) ≤ γ ^ d * N0.choose d := by
   refine le_trans ?_ (hmark d hcd)
   exact_mod_cast card_le_card fun D hD => by
    obtain ⟨hD1, hD2⟩ := mem_filter.mp hD
    obtain ⟨hDV, hDm, -⟩ := mem_filter.mp hD1
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨mem_powerset.mp hDV, hD2⟩, hDm⟩
  have hch := choose_le_epow N0 d hd0
  have hwq : (w : ℝ) * q * #V1 ≤ 2 * d := by
   have := le_trans (le_max_left _ _) hthr; linarith
  calc (#(Mk.filter fun D => #D = d) : ℝ) * (q * w) ^ d
      ≤ γ ^ d * (Real.exp 1 * N0 / d) ^ d * (q * w) ^ d := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact hcnt.trans (mul_le_mul_of_nonneg_left hch (pow_nonneg hγ d))
    _ = (γ * Real.exp 1 * (w * q * N0) / d) ^ d := by
        rw [← mul_pow, ← mul_pow]; congr 1; field_simp
    _ ≤ r ^ d := by
        refine pow_le_pow_left₀ (by positivity) ?_ d
        rw [div_le_iff₀ hdR]
        have hwq' : (w : ℝ) * q * N0 ≤ 2 * (2 * d) := by
          have : (w : ℝ) * q * N0 ≤ (w : ℝ) * q * (2 * #V1) :=
            mul_le_mul_of_nonneg_left hN0 (by positivity)
          linarith
        have : γ * Real.exp 1 * (w * q * N0) ≤ γ * Real.exp 1 * (2 * (2 * d)) :=
          mul_le_mul_of_nonneg_left hwq' (by positivity)
        simp only [r]; nlinarith
 calc ∑ d ∈ Ico t0 (#V1 + 1), ∑ D ∈ Mk with #D = d, (q * w) ^ #D
     ≤ ∑ d ∈ Ico t0 (#V1 + 1), r ^ d := sum_le_sum hfib
   _ ≤ r ^ t0 / (1 - r) := geom_sum_Ico_le_of_lt_one hr0 (by linarith)
   _ ≤ 2 * r ^ t0 := by
       rw [div_le_iff₀ (by linarith)]
       have : 0 ≤ r ^ t0 := pow_nonneg hr0 _
       nlinarith
open Classical in
noncomputable def badEg (V1 : Finset α) (V2 : Finset β) (Marked : Finset α → Prop) (q δ c : ℝ) :
  Finset (Finset (α × β)) :=
 (V1 ×ˢ V2).powerset.filter fun S => ∃ F ∈ DisjFam V2, δ * #V2 < ∑ W ∈ F, (#W : ℝ) ∧
  ∀ W ∈ F, ∃ D ⊆ nbS V1 S W, max (#W * q * #V1 / 2) c ≤ #D ∧ Marked D
set_option maxHeartbeats 1000000 in
open Classical in
theorem lemma58g [LinearOrder β] (V1 : Finset α) (V2 : Finset β) (Marked : Finset α → Prop) {q γ δ c : ℝ}
  (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hγ : 0 ≤ γ) (hr : 4 * Real.exp 1 * γ ≤ 1 / 2) (hc : 1 ≤ c)
  (N0 : ℕ) (hN0 : (N0 : ℝ) ≤ 2 * #V1)
  (hmark : ∀ d : ℕ, c ≤ d → (#((V1.powersetCard d).filter Marked) : ℝ) ≤ γ ^ d * N0.choose d)
  (K : ℕ) (hK : (K : ℝ) ≤ δ * q * #V1 * #V2 / 2) :
  ∑ S ∈ badEg V1 V2 Marked q δ c, wt (V1 ×ˢ V2) q S ≤
   ((#V2 + 1) ^ #V2 : ℕ) * 2 ^ #V2 * (4 * Real.exp 1 * γ) ^ K := by
 set U := V1 ×ˢ V2
 set r := 4 * Real.exp 1 * γ
 have hr0 : 0 ≤ r := by positivity
 set thr : Finset β → ℝ := fun W => max (#W * q * #V1 / 2) c
 set Mk : Finset β → Finset (Finset α) := fun W => V1.powerset.filter fun D => Marked D ∧ thr W ≤ #D
 set Fam := (DisjFam V2).filter fun F => δ * #V2 < ∑ W ∈ F, (#W : ℝ)
 set J : (F : Finset (Finset β)) → (∀ W ∈ F, Finset α) → Finset (Finset β × α) := fun F D =>
  F.attach.biUnion fun W => (D W.1 W.2).image fun v => (W.1, v)
 set Q : Finset β × α → Finset (α × β) := fun j => {j.2} ×ˢ j.1
 have hcover : badEg V1 V2 Marked q δ c ⊆ Fam.biUnion fun F => (F.pi Mk).biUnion fun D =>
   U.powerset.filter fun S => ∀ j ∈ J F D, (S ∩ Q j).Nonempty := by
  intro S hS
  obtain ⟨hSU, F, hF, hsum, hW⟩ := mem_filter.mp hS
  refine mem_biUnion.mpr ⟨F, mem_filter.mpr ⟨hF, hsum⟩, mem_biUnion.mpr ⟨fun W hW' => (hW W hW').choose, ?_, ?_⟩⟩
  · refine mem_pi.mpr fun W hW' => mem_filter.mpr ⟨mem_powerset.mpr
     ((hW W hW').choose_spec.1.trans (filter_subset _ _)), (hW W hW').choose_spec.2.2,
     (hW W hW').choose_spec.2.1⟩
  · refine mem_filter.mpr ⟨hSU, fun j hj => ?_⟩
    obtain ⟨W, -, hjW⟩ := mem_biUnion.mp hj
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hjW
    obtain ⟨-, w, hw, hvw⟩ := mem_filter.mp ((hW W.1 W.2).choose_spec.1 hv)
    exact ⟨(v, w), mem_inter.mpr ⟨hvw, mem_product.mpr ⟨mem_singleton_self _, hw⟩⟩⟩
 have hFsub : ∀ F ∈ Fam, ∀ W ∈ F, W ⊆ V2 := fun F hF W hW =>
  mem_powerset.mp (mem_powerset.mp (mem_filter.mp (mem_filter.mp hF).1).1 hW)
 have hFdisj : ∀ F ∈ Fam, ∀ W ∈ F, ∀ W' ∈ F, W ≠ W' → Disjoint W W' := fun F hF =>
  (mem_filter.mp (mem_filter.mp hF).1).2.2
 have hevent : ∀ F ∈ Fam, ∀ D ∈ F.pi Mk,
   ∑ S ∈ U.powerset.filter (fun S => ∀ j ∈ J F D, (S ∩ Q j).Nonempty), wt U q S ≤
    ∏ W ∈ F.attach, (q * #W.1) ^ #(D W.1 W.2) := by
  intro F hF D hD
  have hDsub : ∀ W (hW : W ∈ F), D W hW ⊆ V1 := fun W hW =>
   mem_powerset.mp (mem_filter.mp (mem_pi.mp hD W hW)).1
  refine (wt_meets U hq0 hq1 (J F D) Q ?_ ?_).trans (le_of_eq ?_)
  · intro j hj
    obtain ⟨W, -, hjW⟩ := mem_biUnion.mp hj
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hjW
    intro e he
    obtain ⟨he1, he2⟩ := mem_product.mp he
    exact mem_product.mpr ⟨by rw [mem_singleton.mp he1]; exact hDsub W.1 W.2 hv, hFsub F hF W.1 W.2 he2⟩
  · intro i hi j hj hij
    obtain ⟨W, -, hiW⟩ := mem_biUnion.mp hi
    obtain ⟨v, -, rfl⟩ := mem_image.mp hiW
    obtain ⟨W', -, hjW'⟩ := mem_biUnion.mp hj
    obtain ⟨v', -, rfl⟩ := mem_image.mp hjW'
    rw [Finset.disjoint_left]
    intro e he he'
    obtain ⟨h1, h2⟩ := mem_product.mp he
    obtain ⟨h1', h2'⟩ := mem_product.mp he'
    have hvv : v = v' := (mem_singleton.mp h1).symm.trans (mem_singleton.mp h1')
    have hWW : W.1 ≠ W'.1 := fun h => hij (by rw [h, hvv])
    exact Finset.disjoint_left.mp (hFdisj F hF W.1 W.2 W'.1 W'.2 hWW) h2 h2'
  · rw [prod_biUnion]
    · refine prod_congr rfl fun W _ => ?_
      rw [prod_image (fun v _ v' _ h => (Prod.mk.inj h).2)]
      simp only [Q, card_product, card_singleton, one_mul, prod_const]
    · intro W _ W' _ hWW'
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro j hj hj'
      obtain ⟨v, -, rfl⟩ := mem_image.mp hj
      obtain ⟨v', -, he⟩ := mem_image.mp hj'
      exact hWW' (Subtype.ext (Prod.mk.inj he).1.symm)
 have hprodF : ∀ F ∈ Fam, ∑ D ∈ F.pi Mk, ∏ W ∈ F.attach, (q * #W.1) ^ #(D W.1 W.2) ≤
   2 ^ #V2 * r ^ K := by
  intro F hF
  rw [← prod_sum F Mk (fun W D => (q * #W) ^ #D)]
  have hb : ∀ W ∈ F, ∑ D ∈ Mk W, (q * #W) ^ #D ≤ 2 * r ^ ⌈thr W⌉₊ := by
   intro W _
   exact mk_bound_g V1 Marked hγ hr hc hq0 N0 hN0 hmark (#W)
  refine (prod_le_prod (fun W _ => sum_nonneg fun D _ => by positivity) hb).trans ?_
  rw [prod_mul_distrib, prod_const, prod_pow_eq_pow_sum]
  have hcardF : #F ≤ #V2 := by
   have h1 : ∑ W ∈ F, #W = #(F.biUnion id) := (card_biUnion (hFdisj F hF)).symm
   have h2 : #(F.biUnion id) ≤ #V2 := card_le_card (biUnion_subset.mpr (hFsub F hF))
   have h3 : #F ≤ ∑ W ∈ F, #W := by
    rw [card_eq_sum_ones]
    refine sum_le_sum fun W hW => ?_
    have : W ≠ ∅ := fun h => (mem_filter.mp (mem_filter.mp hF).1).2.1 (h ▸ hW)
    exact card_pos.mpr (nonempty_iff_ne_empty.mpr this)
   omega
  have hsumt : K ≤ ∑ W ∈ F, ⌈thr W⌉₊ := by
   have h1 : (K : ℝ) ≤ ∑ W ∈ F, thr W := by
    have hs := (mem_filter.mp hF).2
    calc (K : ℝ) ≤ δ * q * #V1 * #V2 / 2 := hK
      _ ≤ q * #V1 / 2 * ∑ W ∈ F, (#W : ℝ) := by
          have : 0 ≤ q * #V1 / 2 := by positivity
          nlinarith
      _ = ∑ W ∈ F, (#W * q * #V1 / 2) := by rw [mul_sum]; congr 1; ext W; ring
      _ ≤ ∑ W ∈ F, thr W := sum_le_sum fun W _ => le_max_left _ _
   have h2 : ∑ W ∈ F, thr W ≤ ∑ W ∈ F, (⌈thr W⌉₊ : ℝ) := sum_le_sum fun W _ => Nat.le_ceil _
   have : (K : ℝ) ≤ ((∑ W ∈ F, ⌈thr W⌉₊ : ℕ) : ℝ) := by push_cast; linarith
   exact_mod_cast this
  have hr1 : r ≤ 1 := by linarith
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hcardF) (pow_le_pow_of_le_one hr0 hr1 hsumt)
   (by positivity) (by positivity)
 calc ∑ S ∈ badEg V1 V2 Marked q δ c, wt U q S
     ≤ ∑ S ∈ Fam.biUnion (fun F => (F.pi Mk).biUnion fun D =>
         U.powerset.filter fun S => ∀ j ∈ J F D, (S ∩ Q j).Nonempty), wt U q S :=
       sum_le_sum_of_subset_of_nonneg hcover fun S _ _ => wt_nonneg hq0 hq1 S
   _ ≤ ∑ F ∈ Fam, ∑ S ∈ (F.pi Mk).biUnion (fun D =>
         U.powerset.filter fun S => ∀ j ∈ J F D, (S ∩ Q j).Nonempty), wt U q S :=
       sum_biUnion_le' _ _ _ (wt_nonneg hq0 hq1)
   _ ≤ ∑ F ∈ Fam, ∑ D ∈ F.pi Mk, ∏ W ∈ F.attach, (q * #W.1) ^ #(D W.1 W.2) := by
       refine sum_le_sum fun F hF => (sum_biUnion_le' _ _ _ (wt_nonneg hq0 hq1)).trans ?_
       exact sum_le_sum fun D hD => hevent F hF D hD
   _ ≤ ∑ F ∈ Fam, 2 ^ #V2 * r ^ K := sum_le_sum hprodF
   _ = #Fam * (2 ^ #V2 * r ^ K) := by rw [sum_const, nsmul_eq_mul]
   _ ≤ ((#V2 + 1) ^ #V2 : ℕ) * 2 ^ #V2 * r ^ K := by
       rw [mul_assoc]
       refine mul_le_mul_of_nonneg_right ?_ (by positivity)
       exact_mod_cast (card_filter_le _ _).trans (card_disjFam V2)
end DPKLR
namespace DPKLR
open Finset
theorem greedy_sets {β : Type*} [DecidableEq β] (B : Finset β) (Viol : Finset β → Prop) (T : ℝ) :
  (∃ F ∈ DisjFam B, (∀ W ∈ F, Viol W) ∧ T < ∑ W ∈ F, (#W : ℝ)) ∨
   ∃ X ⊆ B, (#X : ℝ) ≤ T ∧ ∀ Q ⊆ B, Q.Nonempty → Viol Q → ¬ Disjoint Q X := by
 classical
 have key : ∀ n, ∀ F ∈ DisjFam B, (∀ W ∈ F, Viol W) → ∑ W ∈ F, (#W : ℝ) ≤ T →
   #B - #(F.biUnion id) = n →
   (∃ F ∈ DisjFam B, (∀ W ∈ F, Viol W) ∧ T < ∑ W ∈ F, (#W : ℝ)) ∨
    ∃ X ⊆ B, (#X : ℝ) ≤ T ∧ ∀ Q ⊆ B, Q.Nonempty → Viol Q → ¬ Disjoint Q X := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
   intro F hF hV hT hn
   obtain ⟨hFp, hF0, hFd⟩ := mem_filter.mp hF
   have hFs : ∀ W ∈ F, W ⊆ B := fun W hW => mem_powerset.mp (mem_powerset.mp hFp hW)
   set U := F.biUnion id
   have hUB : U ⊆ B := biUnion_subset.mpr hFs
   have hUcard : (#U : ℝ) = ∑ W ∈ F, (#W : ℝ) := by
    show ((#(F.biUnion id) : ℕ) : ℝ) = _
    rw [card_biUnion (t := id) (fun x hx y hy h => hFd x hx y hy h)]; push_cast; rfl
   by_cases hall : ∀ Q ⊆ B, Q.Nonempty → Viol Q → ¬ Disjoint Q U
   · exact Or.inr ⟨U, hUB, by rw [hUcard]; exact hT, hall⟩
   push_neg at hall
   obtain ⟨Q, hQB, hQne, hQV, hQU⟩ := hall
   have hQnot : Q ∉ F := by
    intro hQF
    obtain ⟨y, hy⟩ := hQne
    exact Finset.disjoint_left.mp hQU hy (mem_biUnion.mpr ⟨Q, hQF, hy⟩)
   have hF' : insert Q F ∈ DisjFam B := by
    refine mem_filter.mpr ⟨?_, ?_, ?_⟩
    · exact mem_powerset.mpr (insert_subset (mem_powerset.mpr hQB) (mem_powerset.mp hFp))
    · intro h
      rcases mem_insert.mp h with h | h
      · exact (nonempty_iff_ne_empty.mp hQne) h.symm
      · exact hF0 h
    · intro W hW W' hW' hne
      have aux : ∀ X ∈ F, Disjoint Q X := fun X hX =>
       disjoint_of_subset_right (subset_biUnion_of_mem id hX) hQU
      rcases mem_insert.mp hW with h1 | h1 <;> rcases mem_insert.mp hW' with h2 | h2
      · exact absurd (h1.trans h2.symm) hne
      · rw [h1]; exact aux W' h2
      · rw [h2]; exact (aux W h1).symm
      · exact hFd W h1 W' h2 hne
   have hsum' : ∑ W ∈ insert Q F, (#W : ℝ) = #Q + ∑ W ∈ F, (#W : ℝ) := sum_insert hQnot
   by_cases hbig : T < ∑ W ∈ insert Q F, (#W : ℝ)
   · exact Or.inl ⟨insert Q F, hF', fun W hW => by
      rcases mem_insert.mp hW with rfl | hW
      · exact hQV
      · exact hV W hW, hbig⟩
   push_neg at hbig
   have hU' : (insert Q F).biUnion id = Q ∪ U := by rw [biUnion_insert]; rfl
   have hlt : #B - #((insert Q F).biUnion id) < n := by
    rw [hU', card_union_of_disjoint hQU]
    have : #(Q ∪ U) ≤ #B := card_le_card (union_subset hQB hUB)
    rw [card_union_of_disjoint hQU] at this
    have := card_pos.mpr hQne
    omega
   exact ih _ hlt (insert Q F) hF' (fun W hW => by
    rcases mem_insert.mp hW with rfl | hW
    · exact hQV
    · exact hV W hW) hbig rfl
 have h0 : (∅ : Finset (Finset β)) ∈ DisjFam B := mem_filter.mpr ⟨empty_mem_powerset _, by simp, by simp⟩
 by_cases hT : 0 ≤ T
 · exact key _ ∅ h0 (by simp) (by simpa using hT) rfl
 · push_neg at hT
   exact Or.inl ⟨∅, h0, by simp, by simpa using hT⟩
end DPKLR
namespace DPKLR
open Finset GKRS
variable {α : Type*} [DecidableEq α]
def AB (P : List α → Prop) (s : ℕ) : ℕ → List α → Prop
 | 0, _ => True
 | k + 1, l => P (l.take s) ∧ AB P s k (l.drop s)
open Classical in
theorem card_AB (V : Finset α) (P : List α → Prop) (s : ℕ) : ∀ k r,
  (#((seqs V (s * k + r)).filter (AB P s k)) : ℝ) =
   (#((seqs V s).filter P) : ℝ) ^ k * (#V : ℝ) ^ r := by
 intro k
 induction k with
 | zero =>
  intro r
  rw [show s * 0 + r = r by ring, pow_zero, one_mul, ← sum_seqs_one V r, card_filter]
  simp [AB]
 | succ k ih =>
  intro r
  rw [show s * (k + 1) + r = s + (s * k + r) by ring]
  rw [card_filter, Nat.cast_sum, sum_seqs_add]
  have h : ∀ l₁ ∈ seqs V s, ∑ l₂ ∈ seqs V (s * k + r),
    ((if AB P s (k + 1) (l₁ ++ l₂) then 1 else 0 : ℕ) : ℝ) =
    (if P l₁ then 1 else 0) * (#((seqs V (s * k + r)).filter (AB P s k)) : ℝ) := by
   intro l₁ hl₁
   have hlen := length_of_mem_seqs hl₁
   rw [card_filter, Nat.cast_sum, mul_sum]
   refine sum_congr rfl fun l₂ _ => ?_
   simp only [AB, List.take_left' hlen, List.drop_left' hlen]
   by_cases h1 : P l₁ <;> by_cases h2 : AB P s k l₂ <;> simp [h1, h2]
  rw [sum_congr rfl h, ← sum_mul, ih r, pow_succ]
  have : ∑ l₁ ∈ seqs V s, (if P l₁ then (1 : ℝ) else 0) = #((seqs V s).filter P) := by
   rw [card_filter]; push_cast; rfl
  rw [this]; ring
theorem AB_of_all (V : Finset α) (Bad : Finset α → Prop) (s : ℕ) : ∀ k r (l : List α),
  l ∈ seqs V (s * k + r) → l.Nodup → (∀ R ⊆ l.toFinset, #R = s → Bad R) →
   AB (fun b => b.Nodup ∧ Bad b.toFinset) s k l := by
 intro k
 induction k with
 | zero => intro r l _ _ _; trivial
 | succ k ih =>
  intro r l hl hnd hall
  have hlen := length_of_mem_seqs hl
  have hsplit : l.take s ++ l.drop s = l := List.take_append_drop s l
  have hnd' := hnd
  rw [← hsplit] at hnd'
  obtain ⟨hnd1, hnd2, -⟩ := List.nodup_append.mp hnd'
  have hl1 : (l.take s).length = s := by
   rw [List.length_take, hlen]; apply min_eq_left; nlinarith
  refine ⟨⟨hnd1, hall _ ?_ ?_⟩, ih r _ ?_ hnd2 fun R hR hRs => hall R (hR.trans ?_) hRs⟩
  · intro x hx; exact List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hx))
  · rw [List.toFinset_card_of_nodup hnd1, hl1]
  · refine (mem_seqs V _ _).mpr ⟨?_, fun v hv => ((mem_seqs V _ l).mp hl).2 v (List.mem_of_mem_drop hv)⟩
    rw [List.length_drop, hlen]; ring_nf; omega
  · intro x hx; exact List.mem_toFinset.mpr (List.mem_of_mem_drop (List.mem_toFinset.mp hx))
open Classical in
theorem hered_count (V : Finset α) (Bad : Finset α → Prop) (s t : ℕ) (hs : 0 < s) (hst : s ≤ t)
  (ht : 2 * t ≤ #V) {g : ℝ} (hg : 0 ≤ g)
  (hbad : (#((V.powersetCard s).filter Bad) : ℝ) ≤ g ^ s * (#V).choose s) :
  (#((V.powersetCard t).filter fun Q => ∀ R ⊆ Q, #R = s → Bad R) : ℝ) ≤
   2 ^ t * g ^ (s * (t / s)) * (#V).choose t := by
 set k := t / s
 set r := t % s
 have hqt : t = s * k + r := (Nat.div_add_mod t s).symm
 set Bd := (V.powersetCard t).filter fun Q => ∀ R ⊆ Q, #R = s → Bad R
 set P : List α → Prop := fun b => b.Nodup ∧ Bad b.toFinset
 set perms : Finset α → Finset (List α) := fun Q => Q.toList.permutations.toFinset
 have hperm_mem (Q : Finset α) (l : List α) (hl : l ∈ perms Q) :
   l.Perm Q.toList := List.mem_permutations.mp (List.mem_toFinset.mp hl)
 have hsub : Bd.biUnion perms ⊆ (seqs V (s * k + r)).filter (AB P s k) := by
  intro l hl
  obtain ⟨Q, hQ, hlQ⟩ := mem_biUnion.mp hl
  obtain ⟨hQ1, hQ2⟩ := mem_filter.mp hQ
  obtain ⟨hQV, hQt⟩ := mem_powersetCard.mp hQ1
  have hp := hperm_mem Q l hlQ
  have hnd : l.Nodup := hp.nodup_iff.mpr Q.nodup_toList
  have hfin : l.toFinset = Q := by rw [List.toFinset_eq_of_perm l Q.toList hp, toList_toFinset]
  have hmem : l ∈ seqs V (s * k + r) := (mem_seqs V _ l).mpr
   ⟨by rw [hp.length_eq, length_toList, hQt, hqt], fun v hv => hQV (hfin ▸ List.mem_toFinset.mpr hv)⟩
  exact mem_filter.mpr ⟨hmem, AB_of_all V Bad s k r l hmem hnd (hfin ▸ hQ2)⟩
 have hcardperm : ∀ Q ∈ Bd, #(perms Q) = t.factorial := by
  intro Q hQ
  have hQt := (mem_powersetCard.mp (mem_filter.mp hQ).1).2
  rw [List.toFinset_card_of_nodup (List.nodup_permutations _ Q.nodup_toList),
   List.length_permutations, length_toList, hQt]
 have hdisj : ∀ Q ∈ Bd, ∀ Q' ∈ Bd, Q ≠ Q' → Disjoint (perms Q) (perms Q') := by
  intro Q _ Q' _ hne
  rw [Finset.disjoint_left]
  intro l h1 h2
  apply hne
  rw [← toList_toFinset Q, ← toList_toFinset Q', ← List.toFinset_eq_of_perm _ _ (hperm_mem Q l h1),
   ← List.toFinset_eq_of_perm _ _ (hperm_mem Q' l h2)]
 have hbiU : #(Bd.biUnion perms) = #Bd * t.factorial := by
  rw [card_biUnion hdisj, sum_congr rfl hcardperm, sum_const, smul_eq_mul]
 have hPs : (#((seqs V s).filter P) : ℝ) ≤ g ^ s * (#V : ℝ) ^ s := by
  have h1 : #((seqs V s).filter P) ≤ s.factorial * #((V.powersetCard s).filter Bad) := by
   refine (card_le_mul_card_image (f := fun b : List α => b.toFinset) _ s.factorial ?_).trans
    (Nat.mul_le_mul_left _ (card_le_card ?_))
   · intro S hS
     obtain ⟨b, hb, rfl⟩ := mem_image.mp hS
     obtain ⟨hb1, hb2, -⟩ := mem_filter.mp hb
     have hlen := length_of_mem_seqs hb1
     have hcard : #b.toFinset = s := by rw [List.toFinset_card_of_nodup hb2, hlen]
     calc #(((seqs V s).filter P).filter fun a => a.toFinset = b.toFinset)
         ≤ #(b.toFinset.toList.permutations.toFinset) := by
           refine card_le_card fun a ha => ?_
           obtain ⟨ha1, ha2⟩ := mem_filter.mp ha
           have hand := (mem_filter.mp ha1).2.1
           refine List.mem_toFinset.mpr (List.mem_permutations.mpr ?_)
           have h1 : a.toFinset = b.toFinset.toList.toFinset := by rw [toList_toFinset, ha2]
           have h2 := List.toFinset_eq_iff_perm_dedup.mp h1
           rwa [hand.dedup, (nodup_toList _).dedup] at h2
       _ = s.factorial := by
           rw [List.toFinset_card_of_nodup (List.nodup_permutations _ (nodup_toList _)),
             List.length_permutations, length_toList, hcard]
   · intro S hS
     obtain ⟨b, hb, rfl⟩ := mem_image.mp hS
     obtain ⟨hb1, hb2, hb3⟩ := mem_filter.mp hb
     have hlen := length_of_mem_seqs hb1
     refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨fun v hv => ?_, ?_⟩, hb3⟩
     · exact ((mem_seqs V s b).mp hb1).2 v (List.mem_toFinset.mp hv)
     · rw [List.toFinset_card_of_nodup hb2, hlen]
  have h2 : (s.factorial : ℝ) * (#V).choose s ≤ (#V : ℝ) ^ s := by
   have := Nat.descFactorial_le_pow (#V) s
   rw [Nat.descFactorial_eq_factorial_mul_choose] at this
   exact_mod_cast this
  have h1R : (#((seqs V s).filter P) : ℝ) ≤ s.factorial * #((V.powersetCard s).filter Bad) := by
   exact_mod_cast h1
  calc (#((seqs V s).filter P) : ℝ) ≤ s.factorial * (g ^ s * (#V).choose s) :=
        h1R.trans (mul_le_mul_of_nonneg_left hbad (Nat.cast_nonneg _))
    _ = g ^ s * ((s.factorial : ℝ) * (#V).choose s) := by ring
    _ ≤ g ^ s * (#V : ℝ) ^ s := mul_le_mul_of_nonneg_left h2 (pow_nonneg hg s)
 have hseqs : (#((seqs V (s * k + r)).filter (AB P s k)) : ℝ) ≤ g ^ (s * k) * (#V : ℝ) ^ t := by
  rw [card_AB V P s k r]
  have e : ∀ inst : DecidablePred P,
    (#(@Finset.filter _ P inst (seqs V s)) : ℝ) ≤ g ^ s * (#V : ℝ) ^ s := fun inst => by
   convert hPs
  calc _ ≤ (g ^ s * (#V : ℝ) ^ s) ^ k * (#V : ℝ) ^ r :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (e _) k)
          (pow_nonneg (Nat.cast_nonneg _) _)
    _ = g ^ (s * k) * (#V : ℝ) ^ t := by rw [mul_pow, ← pow_mul, ← pow_mul, hqt, pow_add]; ring
 have hdesc : (#V : ℝ) ^ t ≤ 2 ^ t * (t.factorial * (#V).choose t) := by
  have h1 := Nat.pow_sub_le_descFactorial (#V) t
  rw [Nat.descFactorial_eq_factorial_mul_choose] at h1
  have h2 : ((#V + 1 - t : ℕ) : ℝ) ^ t ≤ t.factorial * (#V).choose t := by exact_mod_cast h1
  have h3 : (#V : ℝ) ≤ 2 * ((#V + 1 - t : ℕ) : ℝ) := by
   rw [Nat.cast_sub (by omega)]; push_cast
   have : (2 * t : ℝ) ≤ #V := by exact_mod_cast ht
   linarith
  calc (#V : ℝ) ^ t ≤ (2 * ((#V + 1 - t : ℕ) : ℝ)) ^ t := pow_le_pow_left₀ (Nat.cast_nonneg _) h3 t
    _ = 2 ^ t * ((#V + 1 - t : ℕ) : ℝ) ^ t := mul_pow _ _ _
    _ ≤ 2 ^ t * (t.factorial * (#V).choose t) := mul_le_mul_of_nonneg_left h2 (pow_nonneg zero_le_two _)
 have hfac : (0 : ℝ) < t.factorial := by exact_mod_cast Nat.factorial_pos t
 have hmain : (#Bd : ℝ) * t.factorial ≤ 2 ^ t * g ^ (s * k) * (#V).choose t * t.factorial := by
  have h1 : ((#Bd * t.factorial : ℕ) : ℝ) ≤ #((seqs V (s * k + r)).filter (AB P s k)) := by
   rw [← hbiU]; exact_mod_cast card_le_card hsub
  push_cast at h1
  calc (#Bd : ℝ) * t.factorial ≤ g ^ (s * k) * (#V : ℝ) ^ t := h1.trans hseqs
    _ ≤ g ^ (s * k) * (2 ^ t * (t.factorial * (#V).choose t)) :=
        mul_le_mul_of_nonneg_left hdesc (pow_nonneg hg _)
    _ = 2 ^ t * g ^ (s * k) * (#V).choose t * t.factorial := by ring
 exact le_of_mul_le_mul_right hmain hfac
end DPKLR
namespace DPKLR
open Finset
variable {α : Type*} [DecidableEq α] [LinearOrder α]
open Classical in
lemma mem_badEg_of {β' : Type*} [DecidableEq β'] (V1 : Finset α) (V2 : Finset β')
  (Marked : Finset α → Prop) (q δ c : ℝ) (S : Finset (α × β')) (hS : S ⊆ V1 ×ˢ V2)
  (F : Finset (Finset β')) (hF : F ∈ DisjFam V2) (hsum : δ * #V2 < ∑ W ∈ F, (#W : ℝ))
  (hW : ∀ W ∈ F, ∃ D ⊆ nbS V1 S W, max (#W * q * #V1 / 2) c ≤ #D ∧ Marked D) :
  S ∈ badEg V1 V2 Marked q δ c :=
 mem_filter.mpr ⟨mem_powerset.mpr hS, F, hF, hsum, hW⟩
set_option maxHeartbeats 1000000 in
open Classical in
theorem one_step (A B X' : Finset α) (Sp : Finset α → Prop)
  (hSp : ∀ D D', D ⊆ D' → Sp D → Sp D') {q δ c' g : ℝ} (hc' : 1 ≤ c') (hg0 : 0 ≤ g) (hg1 : g ≤ 1)
  (dmax' t1 C dmax : ℕ) (hthr : max (t1 * q * #(A \ X') / 2) c' ≤ dmax') (hC : 1 ≤ C)
  (hCt : C ≤ t1) (hdmax : 2 * dmax ≤ #B) (hq : 0 ≤ q) (E : Finset (α × α))
  (hE : E.filter (· ∈ (A \ X') ×ˢ B) ∉ badEg (A \ X') B (fun D => ¬ Sp D ∧ #D ≤ dmax') q δ c')
  (hsmallnb : ∀ t : ℕ, C ≤ t → t ≤ t1 →
   (#((B.powersetCard t).filter fun Q =>
    (#(nbS (A \ X') E Q) : ℝ) < max (t * q * #(A \ X') / 2) c') : ℝ) ≤ (g ^ 2) ^ t * (#B).choose t) :
  ∃ X ⊆ B, (#X : ℝ) ≤ δ * #B ∧ ∀ t : ℕ, C ≤ t → t ≤ dmax →
   (#((B \ X).powersetCard t |>.filter fun Q => ¬ Sp (nbS A E Q)) : ℝ) ≤ (2 * g) ^ t * (#B).choose t := by
 obtain ⟨A'', hA''⟩ : ∃ A'', A'' = A \ X' := ⟨_, rfl⟩
 rw [← hA''] at hthr hE hsmallnb
 obtain ⟨E'', hE''⟩ : ∃ E'', E'' = E.filter (· ∈ A'' ×ˢ B) := ⟨_, rfl⟩
 rw [← hE''] at hE
 have hnb'' : ∀ W ⊆ B, nbS A'' E'' W = nbS A'' E W := by
  intro W hW
  ext v
  simp only [nbS, mem_filter, mem_product, hE'']
  constructor
  · rintro ⟨hv, w, hw, hvw, -⟩; exact ⟨hv, w, hw, hvw⟩
  · rintro ⟨hv, w, hw, hvw⟩; exact ⟨hv, w, hw, hvw, hv, hW hw⟩
 have hnbmono : ∀ W, nbS A'' E W ⊆ nbS A E W := fun W v hv => by
  obtain ⟨hv1, hv2⟩ := mem_filter.mp hv
  rw [hA''] at hv1
  exact mem_filter.mpr ⟨(mem_sdiff.mp hv1).1, hv2⟩
 have hnbmono2 : ∀ R Q, R ⊆ Q → nbS A E R ⊆ nbS A E Q := fun R Q hRQ v hv => by
  obtain ⟨hv1, w, hw, hvw⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨hv1, w, hRQ hw, hvw⟩
 obtain ⟨Viol, hViol⟩ : ∃ Viol : Finset α → Prop, Viol = fun Q => #Q ≤ t1 ∧
  max (#Q * q * #A'' / 2) c' ≤ #(nbS A'' E Q) ∧ ¬ Sp (nbS A E Q) := ⟨_, rfl⟩
 rcases greedy_sets B Viol (δ * #B) with ⟨F, hF, hFV, hFs⟩ | ⟨X, hXB, hXc, hXm⟩
 · exfalso
   apply hE
   have hFsub : ∀ W ∈ F, W ⊆ B := fun W hW => mem_powerset.mp (mem_powerset.mp (mem_filter.mp hF).1 hW)
   refine mem_badEg_of _ _ _ _ _ _ _ (fun e he => by rw [hE''] at he; exact (mem_filter.mp he).2) F hF hFs ?_
   intro W hW
   have hFVW := hFV W hW
   rw [hViol] at hFVW
   obtain ⟨hWt, hWthr, hWsp⟩ := hFVW
   set thr := max (#W * q * #A'' / 2) c'
   have hceil : ⌈thr⌉₊ ≤ #(nbS A'' E'' W) := by
    rw [hnb'' W (hFsub W hW)]; exact Nat.ceil_le.mpr hWthr
   obtain ⟨D, hDsub, hDcard⟩ := exists_subset_card_eq hceil
   refine ⟨D, hDsub, ?_, ?_, ?_⟩
   · rw [hDcard]; exact Nat.le_ceil _
   · intro hD
     apply hWsp
     refine hSp D _ (fun v hv => ?_) hD
     have := hDsub hv
     rw [hnb'' W (hFsub W hW)] at this
     exact hnbmono W this
   · rw [hDcard]
     refine Nat.ceil_le.mpr (le_trans ?_ hthr)
     have hW' : (#W : ℝ) ≤ t1 := by exact_mod_cast hWt
     have : (#W : ℝ) * q * #A'' / 2 ≤ t1 * q * #A'' / 2 := by
      have : (0 : ℝ) ≤ q * #A'' / 2 := by positivity
      nlinarith
     exact max_le_max this le_rfl
 refine ⟨X, hXB, hXc, ?_⟩
 have hsmall : ∀ t : ℕ, C ≤ t → t ≤ t1 →
   (#((B \ X).powersetCard t |>.filter fun Q => ¬ Sp (nbS A E Q)) : ℝ) ≤ (g ^ 2) ^ t * (#B).choose t := by
  intro t hCt' htt1
  refine le_trans ?_ (hsmallnb t hCt' htt1)
  exact_mod_cast card_le_card fun Q hQ => by
   obtain ⟨hQ1, hQsp⟩ := mem_filter.mp hQ
   obtain ⟨hQBX, hQt⟩ := mem_powersetCard.mp hQ1
   have hQB : Q ⊆ B := hQBX.trans sdiff_subset
   refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hQB, hQt⟩, ?_⟩
   by_contra hge
   push_neg at hge
   have hQne : Q.Nonempty := by rw [← card_pos, hQt]; omega
   have hdisj : Disjoint Q X := disjoint_of_subset_left hQBX sdiff_disjoint
   refine hXm Q hQB hQne ?_ hdisj
   rw [hViol]
   refine ⟨by omega, ?_, hQsp⟩
   rw [hQt]; exact hge
 intro t hCt' htd
 by_cases htt1 : t ≤ t1
 · refine (hsmall t hCt' htt1).trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
   exact pow_le_pow_left₀ (sq_nonneg g) (by nlinarith) t
 push_neg at htt1
 have ht1pos : 0 < t1 := by omega
 have hbad : (#((B.powersetCard t1).filter fun R => R ⊆ B \ X ∧ ¬ Sp (nbS A E R)) : ℝ) ≤
   (g ^ 2) ^ t1 * (#B).choose t1 := by
  refine le_trans ?_ (hsmall t1 hCt le_rfl)
  exact_mod_cast card_le_card fun R hR => by
   obtain ⟨hR1, hRX, hRsp⟩ := mem_filter.mp hR
   exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hRX, (mem_powersetCard.mp hR1).2⟩, hRsp⟩
 have hh := hered_count B (fun R => R ⊆ B \ X ∧ ¬ Sp (nbS A E R)) t1 t ht1pos htt1.le
  (by omega) (g := g ^ 2) (sq_nonneg g) (by convert hbad)
 have hsub : ((B \ X).powersetCard t |>.filter fun Q => ¬ Sp (nbS A E Q)) ⊆
   (B.powersetCard t).filter fun Q => ∀ R ⊆ Q, #R = t1 → R ⊆ B \ X ∧ ¬ Sp (nbS A E R) := by
  intro Q hQ
  obtain ⟨hQ1, hQsp⟩ := mem_filter.mp hQ
  obtain ⟨hQBX, hQt⟩ := mem_powersetCard.mp hQ1
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hQBX.trans sdiff_subset, hQt⟩, fun R hRQ _ => ⟨hRQ.trans hQBX,
   fun hR => hQsp (hSp _ _ (hnbmono2 R Q hRQ) hR)⟩⟩
 have hk : t ≤ 2 * (t1 * (t / t1)) := by
  have h1 := Nat.div_add_mod t t1
  have h2 := Nat.mod_lt t ht1pos
  have h3 : 1 ≤ t / t1 := (Nat.one_le_div_iff ht1pos).mpr htt1.le
  have h4 : t1 ≤ t1 * (t / t1) := Nat.le_mul_of_pos_right t1 h3
  generalize t1 * (t / t1) = m at h1 h4 ⊢
  omega
 have s1 : (#((B \ X).powersetCard t |>.filter fun Q => ¬ Sp (nbS A E Q)) : ℝ) ≤
   #((B.powersetCard t).filter fun Q => ∀ R ⊆ Q, #R = t1 → R ⊆ B \ X ∧ ¬ Sp (nbS A E R)) := by
  exact_mod_cast card_le_card hsub
 have s2 : (#((B.powersetCard t).filter fun Q => ∀ R ⊆ Q, #R = t1 → R ⊆ B \ X ∧ ¬ Sp (nbS A E R)) : ℝ)
   ≤ 2 ^ t * (g ^ 2) ^ (t1 * (t / t1)) * (#B).choose t := by
  convert hh using 3
  ext Q
  simp only [mem_filter]
 have s3 : (g ^ 2) ^ (t1 * (t / t1)) ≤ g ^ t := by
  rw [← pow_mul]; exact pow_le_pow_of_le_one hg0 hg1 hk
 have s4 : 2 ^ t * (g ^ 2) ^ (t1 * (t / t1)) * ((#B).choose t : ℝ) ≤ 2 ^ t * g ^ t * (#B).choose t :=
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left s3 (pow_nonneg zero_le_two _))
   (Nat.cast_nonneg _)
 have s5 : (2 : ℝ) ^ t * g ^ t = (2 * g) ^ t := (mul_pow _ _ _).symm
 rw [← s5]
 exact s1.trans (s2.trans s4)
end DPKLR
namespace GKRS
open Finset
theorem lreg_subset {α β : Type*} [DecidableEq α] [DecidableEq β] (E : α → β → Prop)
  [DecidableRel E] {ε p lam : ℝ} (hε : 0 ≤ ε) (hp : 0 ≤ p) (hl0 : 0 < lam) (hl1 : lam ≤ 1)
  {V1 V1' : Finset α} {V2 : Finset β} (hreg : LReg E ε p V1 V2) (hsub : V1' ⊆ V1)
  (hcard : lam * #V1 ≤ #V1') : LReg E (ε / lam) p V1' V2 := by
 intro A hA B hB hAs hBs
 have hεl : ε ≤ ε / lam := by rw [le_div_iff₀ hl0]; nlinarith
 have hA' : ε * #V1 ≤ #A := by
  have h1 : ε / lam * (lam * #V1) ≤ ε / lam * #V1' :=
   mul_le_mul_of_nonneg_left hcard (div_nonneg hε hl0.le)
  have h2 : ε / lam * (lam * #V1) = ε * #V1 := by field_simp
  linarith
 have hB' : ε * #V2 ≤ #B := le_trans (mul_le_mul_of_nonneg_right hεl (Nat.cast_nonneg _)) hBs
 have h := hreg A (hA.trans hsub) B hB hA' hB'
 have : (1 - ε / lam) * p * #A * #B ≤ (1 - ε) * p * #A * #B := by
  have : 0 ≤ p * #A * #B := by positivity
  nlinarith
 linarith
end GKRS
namespace DPKLR
open Finset
theorem one_sub_pow_mul_le (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
  ∀ g : ℕ, (1 - y) ^ g * (1 + g * y) ≤ 1 := by
 intro g
 induction g with
 | zero => simp
 | succ g ih =>
  have h1 : 0 ≤ (1 - y) ^ g := pow_nonneg (by linarith) g
  have h2 : (1 - y) * (1 + (g + 1) * y) ≤ 1 + g * y := by
   have : 0 ≤ (g : ℝ) * y ^ 2 + y ^ 2 := by positivity
   nlinarith
  push_cast
  calc (1 - y) ^ (g + 1) * (1 + (g + 1) * y) = (1 - y) ^ g * ((1 - y) * (1 + (g + 1) * y)) := by ring
    _ ≤ (1 - y) ^ g * (1 + g * y) := mul_le_mul_of_nonneg_left h2 h1
    _ ≤ 1 := ih
variable {α : Type*} [DecidableEq α]
set_option maxHeartbeats 2000000 in
theorem hsmallnb_of (A'' B : Finset α) (E : Finset (α × α)) {ε q g c' : ℝ} (hε0 : 0 < ε)
  (hε8 : ε ≤ 1 / 8) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hg0 : 0 ≤ g) (hg1 : g ≤ 1)
  (hεg : ε ≤ (g ^ 2 / 4) ^ 8) (C t1 : ℕ) (ht1q : (t1 : ℝ) * q ≤ 1 / 12) (hC : 1 ≤ C)
  (hCc : 2 * c' ≤ C * q * #A'') (ht1B : 2 * t1 ≤ #B)
  (hreg : GKRS.LReg (fun a b => (a, b) ∈ E) ε q A'' B) :
  ∀ t : ℕ, C ≤ t → t ≤ t1 →
   (#((B.powersetCard t).filter fun Q =>
    (#(nbS A'' E Q) : ℝ) < max (t * q * #A'' / 2) c') : ℝ) ≤ (g ^ 2) ^ t * (#B).choose t := by
 intro t hCt htt1
 set n := (#A'' : ℝ)
 have hn0 : 0 ≤ n := Nat.cast_nonneg _
 have htR : (C : ℝ) ≤ t := by exact_mod_cast hCt
 have ht1R : (t : ℝ) ≤ t1 := by exact_mod_cast htt1
 have htq : (t : ℝ) * q ≤ 1 / 12 := le_trans (mul_le_mul_of_nonneg_right ht1R hq0) ht1q
 have hmax : max (t * q * n / 2) c' = t * q * n / 2 := by
  apply max_eq_left
  have : (C : ℝ) * q * n ≤ t * q * n := by
   have : 0 ≤ q * n := mul_nonneg hq0 hn0
   nlinarith
  linarith
 have hregs : GKRS.LReg (fun b a => (a, b) ∈ E) ε q B A'' :=
  (GKRS.lreg_swap (fun a b => (a, b) ∈ E)).mpr hreg
 have hNB : ∀ Q, GKRS.NB (fun b a => (a, b) ∈ E) A'' Q = nbS A'' E Q := by
  intro Q; ext v; simp [GKRS.NB, nbS]
 set k := (t + 7) / 8
 have hk1 : t ≤ 8 * k := by omega
 have hk2 : 8 * k ≤ t + 7 := by omega
 have hbound := GKRS.nbhd_count (fun b a => (a, b) ∈ E) (le_of_lt hε0)
  (mul_nonneg (by linarith) hq0) (by nlinarith) (sq_nonneg g) (one_le_inv₀ hε0 |>.mpr (by linarith))
  hregs t k (A := max (t * q * n / 2) c') ?_ ?_
 · simpa only [hNB] using hbound
 ·
  intro g' hg' hg't
  rw [hmax]
  set q' := (1 - ε) * q
  have hq'0 : 0 ≤ q' := mul_nonneg (by linarith) hq0
  have hq'1 : q' ≤ 1 := by nlinarith
  have hq'q : (7 / 8) * q ≤ q' := by nlinarith
  have hg'R : (7 / 8) * (t : ℝ) ≤ g' := by
   have : 7 * t + 1 ≤ 8 * g' := by omega
   have : (7 * t + 1 : ℝ) ≤ 8 * g' := by exact_mod_cast this
   linarith
  have hg'tR : (g' : ℝ) ≤ t := by exact_mod_cast hg't
  set y := (g' : ℝ) * q'
  have hy0 : 0 ≤ y := mul_nonneg (Nat.cast_nonneg _) hq'0
  have hyl : (49 / 64) * (t * q) ≤ y := by
   have := mul_le_mul hg'R hq'q (by positivity) (Nat.cast_nonneg _)
   nlinarith
  have hyu : y ≤ t * q := mul_le_mul hg'tR (by nlinarith) hq'0 (Nat.cast_nonneg _)
  have hpow := one_sub_pow_mul_le q' hq'0 hq'1 g'
  have hP0 : 0 ≤ (1 - q') ^ g' := pow_nonneg (by linarith) _
  have hkey : (1 - q') ^ g' ≤ 1 - t * q / 2 := by
   have h1 : (1 - q') ^ g' * (1 + y) ≤ 1 := hpow
   have h2 : (1 - t * q / 2) * (1 + y) ≥ 1 := by nlinarith
   by_contra hc
   push_neg at hc
   have : (1 - t * q / 2) * (1 + y) < (1 - q') ^ g' * (1 + y) :=
    mul_lt_mul_of_pos_right hc (by linarith)
   linarith
  have hm1 : max (ε * n) (n * (1 - q') ^ g') ≤ n - t * q * n / 2 := by
   refine max_le ?_ ?_
   · have : t * q * n / 2 ≤ n / 24 := by nlinarith
     nlinarith
   · nlinarith
  linarith
 ·
  set m := (#B : ℝ)
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  have hbase : m + (ε⁻¹ - 1) * (ε * m) ≤ 2 * m := by
   have : (ε⁻¹ - 1) * (ε * m) = m - ε * m := by field_simp
   rw [this]; nlinarith
  have hεk : ε ^ k ≤ (g ^ 2 / 4) ^ t := by
   have h1 : ε ^ k ≤ ((g ^ 2 / 4) ^ 8) ^ k := pow_le_pow_left₀ hε0.le hεg k
   rw [← pow_mul] at h1
   exact h1.trans (pow_le_pow_of_le_one (by positivity) (by nlinarith) hk1)
  have hmt : m / 2 ≤ ((#B + 1 - t : ℕ) : ℝ) := by
   rw [Nat.cast_sub (by omega)]; push_cast
   have : (2 * t : ℝ) ≤ m := by
    have : (2 * t1 : ℝ) ≤ m := by simp only [m]; exact_mod_cast ht1B
    linarith
   linarith
  rw [div_eq_mul_inv, inv_pow, inv_inv]
  calc (m + (ε⁻¹ - 1) * (ε * m)) ^ t * ε ^ k ≤ (2 * m) ^ t * (g ^ 2 / 4) ^ t := by
        refine mul_le_mul (pow_le_pow_left₀ ?_ hbase t) hεk (pow_nonneg hε0.le _) (by positivity)
        have : 0 ≤ (ε⁻¹ - 1) * (ε * m) := by
          have : 1 ≤ ε⁻¹ := one_le_inv₀ hε0 |>.mpr (by linarith)
          have : 0 ≤ ε * m := mul_nonneg hε0.le hm0
          nlinarith
        linarith
    _ = (g ^ 2) ^ t * (m / 2) ^ t := by
        rw [← mul_pow, ← mul_pow]; congr 1; ring
    _ ≤ (g ^ 2) ^ t * ((#B + 1 - t : ℕ) : ℝ) ^ t :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hmt t) (by positivity)
end DPKLR
namespace DPKLR
open Finset
variable {α : Type*} [DecidableEq α] [LinearOrder α]
theorem step_full (A B X' : Finset α) (Sp : Finset α → Prop) (hSp : ∀ D D', D ⊆ D' → Sp D → Sp D')
  {q δ c' g ε0 : ℝ} (hc' : 1 ≤ c') (hg0 : 0 ≤ g) (hg1 : g ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
  (hε0 : 0 < ε0) (hε8 : 2 * ε0 ≤ 1 / 8) (hεg : 2 * ε0 ≤ (g ^ 2 / 4) ^ 8)
  (hX'A : X' ⊆ A) (hX' : 2 * #X' ≤ #A)
  (dmax' t1 C dmax : ℕ) (hthr : max (t1 * q * #(A \ X') / 2) c' ≤ dmax') (hC : 1 ≤ C)
  (hCt : C ≤ t1) (ht1q : (t1 : ℝ) * q ≤ 1 / 12) (hCc : 2 * c' ≤ C * q * #(A \ X'))
  (hdmax : 2 * dmax ≤ #B) (ht1d : t1 ≤ dmax)
  (E : Finset (α × α)) (hreg : GKRS.LReg (fun a b => (a, b) ∈ E) ε0 q A B)
  (hE : E.filter (· ∈ (A \ X') ×ˢ B) ∉ badEg (A \ X') B (fun D => ¬ Sp D ∧ #D ≤ dmax') q δ c') :
  ∃ X ⊆ B, (#X : ℝ) ≤ δ * #B ∧ ∀ t : ℕ, C ≤ t → t ≤ dmax →
   (#((B \ X).powersetCard t |>.filter fun Q => ¬ Sp (nbS A E Q)) : ℝ) ≤ (2 * g) ^ t * (#B).choose t := by
 have hA'' : (1 / 2 : ℝ) * #A ≤ #(A \ X') := by
  rw [card_sdiff_of_subset hX'A, Nat.cast_sub (card_le_card hX'A)]
  have : (2 * #X' : ℝ) ≤ #A := by exact_mod_cast hX'
  linarith
 have hreg'' : GKRS.LReg (fun a b => (a, b) ∈ E) (2 * ε0) q (A \ X') B := by
  have := GKRS.lreg_subset (fun a b => (a, b) ∈ E) hε0.le hq0 (by norm_num : (0 : ℝ) < 1 / 2)
   (by norm_num) hreg sdiff_subset hA''
  convert this using 1; ring
 have hsmall := hsmallnb_of (A \ X') B E (by linarith) hε8 hq0 hq1 hg0 hg1 hεg C t1 ht1q hC hCc
  (by omega) hreg''
 exact one_step A B X' Sp hSp hc' hg0 hg1 dmax' t1 C dmax hthr hC hCt hdmax hq0 E hE hsmall
end DPKLR
namespace DPKLR
open Finset
variable {α : Type*} [DecidableEq α] [LinearOrder α]
def SpC (V : ℕ → Finset α) (E : ℕ → Finset (α × α)) (ν : ℝ) : ℕ → Finset α → Prop
 | 0, D => (1 - ν) * #(V 0) ≤ #D
 | j + 1, Q => SpC V E ν j (nbS (V j) (E j) Q)
lemma SpC_mono (V : ℕ → Finset α) (E : ℕ → Finset (α × α)) (ν : ℝ) :
  ∀ j D D', D ⊆ D' → SpC V E ν j D → SpC V E ν j D' := by
 intro j
 induction j with
 | zero =>
  intro D D' h hD
  simp only [SpC] at hD ⊢
  exact le_trans hD (by exact_mod_cast card_le_card h)
 | succ j ih =>
  intro D D' h hD
  simp only [SpC] at hD ⊢
  refine ih _ _ (fun v hv => ?_) hD
  obtain ⟨hv1, w, hw, hvw⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨hv1, w, h hw, hvw⟩
open Classical in
def ExpC (V : ℕ → Finset α) (E : ℕ → Finset (α × α)) (ν : ℝ) (j : ℕ) (X : Finset α)
  (C dmax : ℕ) (γ δ : ℝ) : Prop :=
 X ⊆ V j ∧ (#X : ℝ) ≤ δ * #(V j) ∧ ∀ t : ℕ, C ≤ t → t ≤ dmax →
  (#((V j \ X).powersetCard t |>.filter fun Q => ¬ SpC V E ν j Q) : ℝ) ≤ γ ^ t * (#(V j)).choose t
open Classical in
noncomputable def Xc (V : ℕ → Finset α) (E : ℕ → Finset (α × α)) (ν : ℝ) (j C dmax : ℕ) (γ δ : ℝ) :
  Finset α :=
 if h : ∃ X, ExpC V E ν j X C dmax γ δ then h.choose else ∅
open Classical in
def GoodStep (V : ℕ → Finset α) (E : ℕ → Finset (α × α)) (ν q δ : ℝ) (j C dmax : ℕ) (γ : ℝ) : Prop :=
 (E j).filter (· ∈ (V j \ Xc V E ν j C dmax γ δ) ×ˢ V (j + 1)) ∉
  badEg (V j \ Xc V E ν j C dmax γ δ) (V (j + 1))
   (fun D => ¬ SpC V E ν j D ∧ #D ≤ dmax) q δ C
theorem chain_det (V : ℕ → Finset α) (E : ℕ → Finset (α × α)) (ν q δ g ε0 η : ℝ)
  (Cs : ℕ → ℕ) (dmax t1 L : ℕ) (hg0 : 0 ≤ g) (hg1 : g ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
  (hε0 : 0 < ε0) (hε8 : 2 * ε0 ≤ 1 / 8) (hεg : 2 * ε0 ≤ (g ^ 2 / 4) ^ 8) (hδ : δ ≤ 1 / 2)
  (ht1q : (t1 : ℝ) * q ≤ 1 / 12) (ht1d : t1 ≤ dmax)
  (hCs : ∀ j, 1 ≤ Cs j) (hCt : ∀ j, 2 ≤ j → Cs j ≤ t1)
  (hCc : ∀ j, 4 * (Cs j : ℝ) ≤ Cs (j + 1) * q * #(V j))
  (hthr : ∀ j, max (t1 * q * #(V j) / 2) (Cs j : ℝ) ≤ dmax)
  (hdmax : ∀ j, 2 * dmax ≤ #(V j))
  (γs : ℕ → ℝ) (hγs : ∀ j, 2 ≤ j → γs j = 2 * g)
  (hbase : ∃ X, ExpC V E ν 1 X (Cs 1) dmax (γs 1) δ)
  (hstep : ∀ j, 1 ≤ j → j < L →
   GKRS.LReg (fun a b => (a, b) ∈ E j) ε0 q (V j) (V (j + 1)) ∧
    GoodStep V E ν q δ j (Cs j) dmax (γs j)) :
  ∀ j, 1 ≤ j → j ≤ L → ∃ X, ExpC V E ν j X (Cs j) dmax (γs j) δ := by
 intro j hj1 hjL
 induction j with
 | zero => omega
 | succ j ih =>
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · exact hbase
  have hprev := ih hjpos (by omega)
  obtain ⟨hreg, hgood⟩ := hstep j hjpos (by omega)
  set X' := Xc V E ν j (Cs j) dmax (γs j) δ
  have hX'spec : ExpC V E ν j X' (Cs j) dmax (γs j) δ := by
   simp only [X', Xc, dif_pos hprev]; exact hprev.choose_spec
  obtain ⟨hX'sub, hX'card, -⟩ := hX'spec
  have hX'2 : 2 * #X' ≤ #(V j) := by
   have : (2 * #X' : ℝ) ≤ #(V j) := by
    have : (0 : ℝ) ≤ #(V j) := Nat.cast_nonneg _
    nlinarith
   exact_mod_cast this
  have hA'' : (#(V j) : ℝ) ≤ 2 * #(V j \ X') := by
   rw [card_sdiff_of_subset hX'sub, Nat.cast_sub (card_le_card hX'sub)]
   have : (2 * #X' : ℝ) ≤ #(V j) := by exact_mod_cast hX'2
   linarith
  have hCc' : 2 * (Cs j : ℝ) ≤ Cs (j + 1) * q * #(V j \ X') := by
   have h1 := hCc j
   have : (Cs (j + 1) : ℝ) * q * #(V j) ≤ Cs (j + 1) * q * (2 * #(V j \ X')) :=
    mul_le_mul_of_nonneg_left hA'' (by positivity)
   linarith
  have hthr' : max (t1 * q * #(V j \ X') / 2) (Cs j : ℝ) ≤ dmax := by
   refine le_trans (max_le_max ?_ le_rfl) (hthr j)
   have : (#(V j \ X') : ℝ) ≤ #(V j) := by exact_mod_cast card_le_card sdiff_subset
   have : (0 : ℝ) ≤ t1 * q := by positivity
   nlinarith
  obtain ⟨X, hXB, hXc, hXcount⟩ := step_full (V j) (V (j + 1)) X' (SpC V E ν j)
   (SpC_mono V E ν j) (q := q) (δ := δ) (by exact_mod_cast hCs j) hg0 hg1 hq0 hq1 hε0 hε8 hεg
   hX'sub hX'2 dmax t1 (Cs (j + 1)) dmax hthr' (hCs (j + 1)) (hCt (j + 1) (by omega)) ht1q hCc'
   (hdmax (j + 1)) ht1d (E j) hreg hgood
  refine ⟨X, hXB, hXc, fun t ht1 ht2 => ?_⟩
  rw [hγs (j + 1) (by omega)]
  exact hXcount t ht1 ht2
end DPKLR
namespace DPKLR
open Finset
variable {α : Type*} [DecidableEq α] [LinearOrder α]
theorem SpC_congr (V : ℕ → Finset α) (E E' : ℕ → Finset (α × α)) (ν : ℝ) :
  ∀ j, (∀ i < j, E i = E' i) → SpC V E ν j = SpC V E' ν j := by
 intro j
 induction j with
 | zero => intro _; rfl
 | succ j ih =>
  intro h
  funext Q
  simp only [SpC]
  rw [h j (Nat.lt_succ_self j), ih fun i hi => h i (Nat.lt_succ_of_lt hi)]
theorem ExpC_congr (V : ℕ → Finset α) (E E' : ℕ → Finset (α × α)) (ν : ℝ) (j : ℕ)
  (h : ∀ i < j, E i = E' i) (X : Finset α) (C dmax : ℕ) (γ δ : ℝ) :
  ExpC V E ν j X C dmax γ δ ↔ ExpC V E' ν j X C dmax γ δ := by
 unfold ExpC
 rw [SpC_congr V E E' ν j h]
theorem Xc_congr (V : ℕ → Finset α) (E E' : ℕ → Finset (α × α)) (ν : ℝ) (j : ℕ)
  (h : ∀ i < j, E i = E' i) (C dmax : ℕ) (γ δ : ℝ) :
  Xc V E ν j C dmax γ δ = Xc V E' ν j C dmax γ δ := by
 unfold Xc
 have hiff : (∃ X, ExpC V E ν j X C dmax γ δ) ↔ (∃ X, ExpC V E' ν j X C dmax γ δ) :=
  exists_congr fun X => ExpC_congr V E E' ν j h X C dmax γ δ
 by_cases h1 : ∃ X, ExpC V E ν j X C dmax γ δ
 · have h2 := hiff.mp h1
   rw [dif_pos h1, dif_pos h2]
   congr 1
   funext X
   exact propext (ExpC_congr V E E' ν j h X C dmax γ δ)
 · have h2 : ¬ ∃ X, ExpC V E' ν j X C dmax γ δ := fun h => h1 (hiff.mpr h)
   rw [dif_neg h1, dif_neg h2]
end DPKLR
namespace DPKLR
open Finset DPChernoff DPUpper
variable {N : ℕ}
def symE (P : Finset (Fin N × Fin N)) : Finset (Sym2 (Fin N)) := P.image fun ab => s(ab.1, ab.2)
def Wlt (V : ℕ → Finset (Fin N)) (j : ℕ) : Finset (Fin N × Fin N) :=
 (range j).biUnion fun i => V i ×ˢ V (i + 1)
def EP (V : ℕ → Finset (Fin N)) (P : Finset (Fin N × Fin N)) : ℕ → Finset (Fin N × Fin N) :=
 fun i => P.filter (· ∈ V i ×ˢ V (i + 1))
open Classical in
noncomputable def PSet (V : ℕ → Finset (Fin N)) (j : ℕ) (ν : ℝ) (Cj dmax : ℕ) (γ δ : ℝ) :
  Finset (Finset (Fin N × Fin N)) :=
 (Wlt V j).powerset.filter fun P => ∃ X, ExpC V (EP V P) ν j X Cj dmax γ δ
open Classical in
noncomputable def badT (V : ℕ → Finset (Fin N)) (P : Finset (Fin N × Fin N)) (j : ℕ) (ν q δ : ℝ)
  (Cj dmax : ℕ) (γ : ℝ) : Finset (Finset (Fin N × Fin N)) :=
 badEg (V j \ Xc V (EP V P) ν j Cj dmax γ δ) (V (j + 1))
  (fun D => ¬ SpC V (EP V P) ν j D ∧ #D ≤ dmax) q δ Cj
open Classical in
noncomputable def lvlBad (V : ℕ → Finset (Fin N)) (j : ℕ) (ν q δ : ℝ) (Cj dmax : ℕ) (γ : ℝ)
  (M : ℕ) : Finset (Finset (Sym2 (Fin N))) :=
 (Epairs N).powerset.filter fun S => ∃ P ∈ PSet V j ν Cj dmax γ δ,
  ∃ T ∈ badT V P j ν q δ Cj dmax γ, #T ≤ M ∧ symE (P ∪ T) ⊆ S
lemma symE_facts (V : ℕ → Finset (Fin N)) (j : ℕ)
  (hV : ∀ i ≤ j + 1, ∀ i' ≤ j + 1, i ≠ i' → Disjoint (V i) (V i'))
  (Q : Finset (Fin N × Fin N)) (hQ : Q ⊆ (range (j + 1)).biUnion fun i => V i ×ˢ V (i + 1)) :
  symE Q ⊆ Epairs N ∧ #(symE Q) = #Q := by
 have hmem : ∀ ab ∈ Q, ∃ i, i ≤ j ∧ ab.1 ∈ V i ∧ ab.2 ∈ V (i + 1) := by
  intro ab hab
  obtain ⟨i, hi', hi⟩ := mem_biUnion.mp (hQ hab)
  exact ⟨i, Nat.lt_succ_iff.mp (mem_range.mp hi'), (mem_product.mp hi).1, (mem_product.mp hi).2⟩
 have hne : ∀ i ≤ j, ∀ x ∈ V i, ∀ y ∈ V (i + 1), x ≠ y := by
  intro i hij x hx y hy hxy
  exact Finset.disjoint_left.mp (hV i (by omega) (i + 1) (by omega) (by omega)) hx (hxy ▸ hy)
 refine ⟨fun e he => ?_, card_image_of_injOn fun ab hab ab' hab' h => ?_⟩
 · obtain ⟨ab, hab, rfl⟩ := mem_image.mp he
   obtain ⟨i, hij, h1, h2⟩ := hmem ab hab
   refine mem_filter.mpr ⟨Finset.mk_mem_sym2_iff.mpr ⟨mem_univ _, mem_univ _⟩, ?_⟩
   rw [Sym2.mk_isDiag_iff]; exact hne i hij _ h1 _ h2
 · obtain ⟨i, hij, h1, h2⟩ := hmem ab hab
   obtain ⟨i', hij', h1', h2'⟩ := hmem ab' hab'
   rcases Sym2.eq_iff.mp h with ⟨e1, e2⟩ | ⟨e1, e2⟩
   · exact Prod.ext e1 e2
   · exfalso
     have hi1 : i = i' + 1 := by
      by_contra hc
      exact Finset.disjoint_left.mp (hV i (by omega) (i' + 1) (by omega) hc) h1 (e1 ▸ h2')
     have hi2 : i + 1 = i' := by
      by_contra hc
      exact Finset.disjoint_left.mp (hV (i + 1) (by omega) i' (by omega) hc) h2 (e2 ▸ h1')
     omega
open Classical in
lemma badEg_sub {α β : Type*} [DecidableEq α] [DecidableEq β] (V1 : Finset α) (V2 : Finset β)
  (Marked : Finset α → Prop) (q δ c : ℝ) : badEg V1 V2 Marked q δ c ⊆ (V1 ×ˢ V2).powerset :=
 filter_subset _ _
set_option maxHeartbeats 2000000 in
open Classical in
theorem lvl_wt (V : ℕ → Finset (Fin N)) (j : ℕ)
  (hV : ∀ i ≤ j + 1, ∀ i' ≤ j + 1, i ≠ i' → Disjoint (V i) (V i'))
  {ν p q δ γ : ℝ} (hq0 : 0 < q) (hqp : q ≤ p) (hp1 : p ≤ 1) (hq1 : q < 1) (hδ0 : 0 ≤ δ)
  (hδ : δ ≤ 1 / 2) (hγ : 0 ≤ γ) (hr : 4 * Real.exp 1 * γ ≤ 1 / 2) (Cj dmax : ℕ) (hCj : 1 ≤ Cj)
  (M K : ℕ) (hK : (K : ℝ) ≤ δ * q * #(V j) * #(V (j + 1)) / 4) :
  ∑ S ∈ lvlBad V j ν q δ Cj dmax γ M, wt (Epairs N) p S ≤
   (1 + p) ^ #(Wlt V j) * ((p / q) ^ M * ((1 - q) ^ (#(V j) * #(V (j + 1))))⁻¹ *
    (((#(V (j + 1)) + 1) ^ #(V (j + 1)) : ℕ) * 2 ^ #(V (j + 1)) * (4 * Real.exp 1 * γ) ^ K)) := by
 set B58 : ℝ := ((#(V (j + 1)) + 1) ^ #(V (j + 1)) : ℕ) * 2 ^ #(V (j + 1)) * (4 * Real.exp 1 * γ) ^ K
 have hp0 : 0 ≤ p := hq0.le.trans hqp
 have hpq : 1 ≤ p / q := by rw [le_div_iff₀ hq0]; linarith
 have hcover : lvlBad V j ν q δ Cj dmax γ M ⊆ (PSet V j ν Cj dmax γ δ).biUnion fun P =>
   ((badT V P j ν q δ Cj dmax γ).filter fun T => #T ≤ M).biUnion fun T =>
    (Epairs N).powerset.filter fun S => symE (P ∪ T) ⊆ S := by
  intro S hS
  obtain ⟨hSE, P, hP, T, hT, hTM, hsub⟩ := mem_filter.mp hS
  exact mem_biUnion.mpr ⟨P, hP, mem_biUnion.mpr ⟨T, mem_filter.mpr ⟨hT, hTM⟩, mem_filter.mpr ⟨hSE, hsub⟩⟩⟩
 have hper : ∀ P ∈ PSet V j ν Cj dmax γ δ,
   ∑ T ∈ (badT V P j ν q δ Cj dmax γ).filter (fun T => #T ≤ M),
    ∑ S ∈ (Epairs N).powerset.filter (fun S => symE (P ∪ T) ⊆ S), wt (Epairs N) p S ≤
   p ^ #P * ((p / q) ^ M * ((1 - q) ^ (#(V j) * #(V (j + 1))))⁻¹ * B58) := by
  intro P hP
  obtain ⟨hPW, hPexp⟩ := mem_filter.mp hP
  have hPW' : P ⊆ Wlt V j := mem_powerset.mp hPW
  set X := Xc V (EP V P) ν j Cj dmax γ δ
  have hXspec : ExpC V (EP V P) ν j X Cj dmax γ δ := by
   simp only [X, Xc, dif_pos hPexp]; exact hPexp.choose_spec
  obtain ⟨hXV, hXc, hXcount⟩ := hXspec
  set A := V j \ X
  have hAc : (#(V j) : ℝ) ≤ 2 * #A := by
   rw [card_sdiff_of_subset hXV, Nat.cast_sub (card_le_card hXV)]
   have : (0 : ℝ) ≤ #(V j) := Nat.cast_nonneg _
   nlinarith
  set U := A ×ˢ V (j + 1)
  have hUc : #U ≤ #(V j) * #(V (j + 1)) := by
   rw [card_product]; exact Nat.mul_le_mul_right _ (card_le_card sdiff_subset)
  have hev : ∀ T ∈ (badT V P j ν q δ Cj dmax γ).filter (fun T => #T ≤ M),
    ∑ S ∈ (Epairs N).powerset.filter (fun S => symE (P ∪ T) ⊆ S), wt (Epairs N) p S =
     p ^ #P * p ^ #T := by
   intro T hT
   have hTU : T ⊆ U := by
    have := (mem_filter.mp hT).1
    exact mem_powerset.mp (badEg_sub _ _ _ _ _ _ this)
   have hPT : Disjoint P T := by
    rw [Finset.disjoint_left]
    intro ab h1 h2
    obtain ⟨i, hi, hab⟩ := mem_biUnion.mp (hPW' h1)
    have ha1 := (mem_product.mp hab).1
    have ha2 := (mem_product.mp (hTU h2)).1
    have hij : i ≠ j := by have := mem_range.mp hi; omega
    have hi' := mem_range.mp hi
    exact Finset.disjoint_left.mp (hV i (by omega) j (by omega) hij) ha1 (mem_sdiff.mp ha2).1
   have hQ : P ∪ T ⊆ (range (j + 1)).biUnion fun i => V i ×ˢ V (i + 1) := by
    refine union_subset (fun ab h => ?_) (fun ab h => ?_)
    · obtain ⟨i, hi, hab⟩ := mem_biUnion.mp (hPW' h)
      exact mem_biUnion.mpr ⟨i, mem_range.mpr (by have := mem_range.mp hi; omega), hab⟩
    · exact mem_biUnion.mpr ⟨j, mem_range.mpr (by omega),
       product_subset_product sdiff_subset subset_rfl (hTU h)⟩
   obtain ⟨hsE, hsc⟩ := symE_facts V j hV (P ∪ T) hQ
   rw [DPInherit.wt_superset _ _ hsE, hsc, card_union_of_disjoint hPT, pow_add]
  rw [sum_congr rfl hev, ← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hp0 _)
  have hpT : ∀ T ∈ (badT V P j ν q δ Cj dmax γ).filter (fun T => #T ≤ M), T ⊆ U →
    p ^ #T ≤ (p / q) ^ M * ((1 - q) ^ (#(V j) * #(V (j + 1))))⁻¹ * wt U q T := by
   intro T hT hTU
   have hTM := (mem_filter.mp hT).2
   have hTUc : #T ≤ #U := card_le_card hTU
   have h1 : p ^ #T = (p / q) ^ #T * q ^ #T := by
    rw [← mul_pow, div_mul_cancel₀ _ hq0.ne']
   have h2 : (p / q) ^ #T ≤ (p / q) ^ M := pow_le_pow_right₀ hpq hTM
   have h3 : q ^ #T ≤ ((1 - q) ^ (#(V j) * #(V (j + 1))))⁻¹ * wt U q T := by
    unfold wt
    have hq' : 0 < 1 - q := by linarith
    have hc : #(U \ T) ≤ #(V j) * #(V (j + 1)) := (card_le_card sdiff_subset).trans hUc
    have h4 : (1 - q) ^ (#(V j) * #(V (j + 1))) ≤ (1 - q) ^ #(U \ T) :=
     pow_le_pow_of_le_one hq'.le (by linarith) hc
    rw [inv_mul_eq_div, le_div_iff₀ (pow_pos hq' _)]
    exact mul_le_mul_of_nonneg_left h4 (pow_nonneg hq0.le _)
   rw [h1]
   calc (p / q) ^ #T * q ^ #T ≤ (p / q) ^ M * (((1 - q) ^ (#(V j) * #(V (j + 1))))⁻¹ * wt U q T) :=
         mul_le_mul h2 h3 (pow_nonneg hq0.le _) (by positivity)
     _ = _ := by ring
  have hsumT : ∑ T ∈ (badT V P j ν q δ Cj dmax γ).filter (fun T => #T ≤ M), p ^ #T ≤
    (p / q) ^ M * ((1 - q) ^ (#(V j) * #(V (j + 1))))⁻¹ *
     ∑ T ∈ badT V P j ν q δ Cj dmax γ, wt U q T := by
   rw [mul_sum]
   refine le_trans (sum_le_sum fun T hT => hpT T hT ?_) ?_
   · have := (mem_filter.mp hT).1
     exact mem_powerset.mp (badEg_sub _ _ _ _ _ _ this)
   · exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun T _ _ =>
      mul_nonneg (by positivity) (wt_nonneg hq0.le hq1.le T)
  refine hsumT.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hmark : ∀ d : ℕ, (Cj : ℝ) ≤ d →
    (#((A.powersetCard d).filter fun D => ¬ SpC V (EP V P) ν j D ∧ #D ≤ dmax) : ℝ) ≤
     γ ^ d * (#(V j)).choose d := by
   intro d hd
   by_cases hdd : d ≤ dmax
   · refine le_trans ?_ (hXcount d (by exact_mod_cast hd) hdd)
     exact_mod_cast card_le_card fun D hD => by
      obtain ⟨h1, h2, -⟩ := mem_filter.mp hD
      exact mem_filter.mpr ⟨h1, h2⟩
   · have : (A.powersetCard d).filter (fun D => ¬ SpC V (EP V P) ν j D ∧ #D ≤ dmax) = ∅ := by
      rw [filter_eq_empty_iff]
      intro D hD h
      rw [(mem_powersetCard.mp hD).2] at h
      exact hdd h.2
     rw [this, card_empty, Nat.cast_zero]; positivity
  have hK' : (K : ℝ) ≤ δ * q * #A * #(V (j + 1)) / 2 := by
   refine hK.trans ?_
   have : 0 ≤ δ * q * #(V (j + 1)) := by positivity
   nlinarith
  exact lemma58g A (V (j + 1)) (fun D => ¬ SpC V (EP V P) ν j D ∧ #D ≤ dmax) hq0.le hq1.le hγ hr
   (by exact_mod_cast hCj) (#(V j)) hAc (fun d hd => by convert hmark d hd) K hK'
 calc ∑ S ∈ lvlBad V j ν q δ Cj dmax γ M, wt (Epairs N) p S
     ≤ ∑ S ∈ (PSet V j ν Cj dmax γ δ).biUnion (fun P =>
         ((badT V P j ν q δ Cj dmax γ).filter fun T => #T ≤ M).biUnion fun T =>
           (Epairs N).powerset.filter fun S => symE (P ∪ T) ⊆ S), wt (Epairs N) p S :=
       sum_le_sum_of_subset_of_nonneg hcover fun S _ _ => wt_nonneg hp0 hp1 S
   _ ≤ ∑ P ∈ PSet V j ν Cj dmax γ δ, ∑ T ∈ (badT V P j ν q δ Cj dmax γ).filter (fun T => #T ≤ M),
         ∑ S ∈ (Epairs N).powerset.filter (fun S => symE (P ∪ T) ⊆ S), wt (Epairs N) p S := by
       refine (sum_biUnion_le' _ _ _ (wt_nonneg hp0 hp1)).trans (sum_le_sum fun P _ => ?_)
       exact sum_biUnion_le' _ _ _ (wt_nonneg hp0 hp1)
   _ ≤ ∑ P ∈ PSet V j ν Cj dmax γ δ,
         p ^ #P * ((p / q) ^ M * ((1 - q) ^ (#(V j) * #(V (j + 1))))⁻¹ * B58) := sum_le_sum hper
   _ ≤ ∑ P ∈ (Wlt V j).powerset,
         p ^ #P * ((p / q) ^ M * ((1 - q) ^ (#(V j) * #(V (j + 1))))⁻¹ * B58) :=
       sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun P _ _ => by
         have : 0 ≤ B58 := by positivity
         have : 0 < 1 - q := by linarith
         positivity
   _ = (1 + p) ^ #(Wlt V j) * ((p / q) ^ M * ((1 - q) ^ (#(V j) * #(V (j + 1))))⁻¹ * B58) := by
       rw [← sum_mul]
       congr 1
       have := Finset.sum_pow_mul_eq_add_pow p 1 (Wlt V j)
       simpa [add_comm] using this
end DPKLR
namespace DPKLR
open Finset DPChernoff DPUpper
variable {N : ℕ}
def EG (V : ℕ → Finset (Fin N)) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
  ℕ → Finset (Fin N × Fin N) :=
 fun i => (V i ×ˢ V (i + 1)).filter fun ab => G.Adj ab.1 ab.2
set_option maxHeartbeats 2000000 in
open Classical in
theorem goodstep_of (V : ℕ → Finset (Fin N)) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
  (S : Finset (Sym2 (Fin N))) (hS : S ∈ (Epairs N).powerset)
  (hG : G ≤ SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin N)))) (i : ℕ) {ν q δ γ : ℝ}
  (Ci dmax M : ℕ)
  (hM : #((V i ×ˢ V (i + 1)).filter fun ab => s(ab.1, ab.2) ∈ S) ≤ M)
  (hnot : S ∉ lvlBad V i ν q δ Ci dmax γ M)
  (hexp : ∃ X, ExpC V (EG V G) ν i X Ci dmax γ δ) :
  GoodStep V (EG V G) ν q δ i Ci dmax γ := by
 intro hbad
 apply hnot
 set P := (Wlt V i).filter fun ab => G.Adj ab.1 ab.2
 have hEP : ∀ k < i, EP V P k = EG V G k := by
  intro k hk
  ext ab
  simp only [EP, EG, P, mem_filter]
  constructor
  · rintro ⟨⟨-, h⟩, h'⟩; exact ⟨h', h⟩
  · rintro ⟨h', h⟩
    exact ⟨⟨mem_biUnion.mpr ⟨k, mem_range.mpr hk, h'⟩, h⟩, h'⟩
 have hadjS : ∀ a b, G.Adj a b → s(a, b) ∈ S := by
  intro a b h
  have := hG h
  rw [SimpleGraph.fromEdgeSet_adj] at this
  exact this.1
 set T := (EG V G i).filter (· ∈ (V i \ Xc V (EG V G) ν i Ci dmax γ δ) ×ˢ V (i + 1))
 refine mem_filter.mpr ⟨hS, P, ?_, T, ?_, ?_, ?_⟩
 · refine mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _), ?_⟩
   obtain ⟨X, hX⟩ := hexp
   exact ⟨X, (ExpC_congr V (EP V P) (EG V G) ν i hEP X Ci dmax γ δ).mpr hX⟩
 · show T ∈ badEg (V i \ Xc V (EP V P) ν i Ci dmax γ δ) (V (i + 1))
    (fun D => ¬ SpC V (EP V P) ν i D ∧ #D ≤ dmax) q δ Ci
   rw [Xc_congr V (EP V P) (EG V G) ν i hEP, SpC_congr V (EP V P) (EG V G) ν i hEP]
   exact hbad
 · refine le_trans (card_le_card fun ab hab => ?_) hM
   obtain ⟨hab1, -⟩ := mem_filter.mp hab
   obtain ⟨hab2, hadj⟩ := mem_filter.mp hab1
   exact mem_filter.mpr ⟨hab2, hadjS _ _ hadj⟩
 · intro e he
   obtain ⟨ab, hab, rfl⟩ := mem_image.mp he
   rcases mem_union.mp hab with h | h
   · exact hadjS _ _ (mem_filter.mp h).2
   · exact hadjS _ _ (mem_filter.mp (mem_filter.mp h).1).2
theorem host_chain (V : ℕ → Finset (Fin N)) (S : Finset (Sym2 (Fin N)))
  (hS : S ∈ (Epairs N).powerset) (ν q δ g ε0 : ℝ) (Cs : ℕ → ℕ) (dmax t1 L M : ℕ)
  (hg0 : 0 ≤ g) (hg1 : g ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
  (hε0 : 0 < ε0) (hε8 : 2 * ε0 ≤ 1 / 8) (hεg : 2 * ε0 ≤ (g ^ 2 / 4) ^ 8) (hδ : δ ≤ 1 / 2)
  (ht1q : (t1 : ℝ) * q ≤ 1 / 12) (ht1d : t1 ≤ dmax)
  (hCs : ∀ j, 1 ≤ Cs j) (hCt : ∀ j, 2 ≤ j → Cs j ≤ t1)
  (hCc : ∀ j, 4 * (Cs j : ℝ) ≤ Cs (j + 1) * q * #(V j))
  (hthr : ∀ j, max (t1 * q * #(V j) / 2) (Cs j : ℝ) ≤ dmax)
  (hdmax : ∀ j, 2 * dmax ≤ #(V j)) (γs : ℕ → ℝ) (hγs : ∀ j, 2 ≤ j → γs j = 2 * g)
  (hM : ∀ j, j < L → #((V j ×ˢ V (j + 1)).filter fun ab => s(ab.1, ab.2) ∈ S) ≤ M)
  (hnot : ∀ j, 1 ≤ j → j < L → S ∉ lvlBad V j ν q δ (Cs j) dmax (γs j) M)
  (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
  (hG : G ≤ SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin N))))
  (hbase : ∃ X, ExpC V (EG V G) ν 1 X (Cs 1) dmax (γs 1) δ)
  (hreg : ∀ j, 1 ≤ j → j < L → GKRS.LReg (fun a b => (a, b) ∈ EG V G j) ε0 q (V j) (V (j + 1))) :
  ∀ j, 1 ≤ j → j ≤ L → ∃ X, ExpC V (EG V G) ν j X (Cs j) dmax (γs j) δ := by
 have key : ∀ j, 1 ≤ j → j ≤ L → ∀ i, 1 ≤ i → i ≤ j → ∃ X, ExpC V (EG V G) ν i X (Cs i) dmax (γs i) δ := by
  intro j
  induction j with
  | zero => intro h; omega
  | succ j ih =>
   intro hj1 hjL i hi1 hij
   rcases Nat.eq_zero_or_pos j with rfl | hjpos
   · obtain rfl : i = 1 := by omega
     exact hbase
   by_cases hij' : i ≤ j
   · exact ih hjpos (by omega) i hi1 hij'
   obtain rfl : i = j + 1 := by omega
   have hprev := ih hjpos (by omega)
   exact chain_det V (EG V G) ν q δ g ε0 1 Cs dmax t1 (j + 1) hg0 hg1 hq0 hq1 hε0 hε8 hεg hδ ht1q ht1d
    hCs hCt hCc hthr hdmax γs hγs hbase (fun k hk1 hkL => ⟨hreg k hk1 (by omega),
     goodstep_of V G S hS hG k (Cs k) dmax M (hM k (by omega)) (hnot k hk1 (by omega))
      (hprev k hk1 (by omega))⟩) (j + 1) (by omega) le_rfl
 exact fun j h1 h2 => key j h1 h2 j h1 le_rfl
end DPKLR
namespace DPPath
open Finset
theorem exists_indep {ι : Type*} [DecidableEq ι] (Conf : ι → ι → Prop) [DecidableRel Conf]
  (hsymm : ∀ a b, Conf a b → Conf b a) (D : ℕ) :
  ∀ I : Finset ι, (∀ a ∈ I, #(I.filter fun b => b ≠ a ∧ Conf a b) ≤ D) →
   ∃ J ⊆ I, (∀ a ∈ J, ∀ b ∈ J, a ≠ b → ¬ Conf a b) ∧ #I ≤ (D + 1) * #J := by
 intro I
 induction I using Finset.strongInduction with
 | H I ih =>
  intro hdeg
  rcases I.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · exact ⟨∅, empty_subset _, by simp, by simp⟩
  set R := I.filter fun b => b ≠ a ∧ Conf a b
  set I' := (I.erase a) \ R
  have hI'sub : I' ⊂ I := by
   refine (ssubset_iff_of_subset ((sdiff_subset).trans (erase_subset _ _))).mpr ⟨a, ha, ?_⟩
   intro h; exact (mem_erase.mp (mem_sdiff.mp h).1).1 rfl
  have hdeg' : ∀ b ∈ I', #(I'.filter fun c => c ≠ b ∧ Conf b c) ≤ D := by
   intro b hb
   refine le_trans (card_le_card fun c hc => ?_) (hdeg b ((sdiff_subset.trans (erase_subset _ _)) hb))
   obtain ⟨hc1, hc2⟩ := mem_filter.mp hc
   exact mem_filter.mpr ⟨(sdiff_subset.trans (erase_subset _ _)) hc1, hc2⟩
  obtain ⟨J, hJ, hJind, hJcard⟩ := ih I' hI'sub hdeg'
  have haJ : a ∉ J := fun h => (mem_erase.mp (mem_sdiff.mp (hJ h)).1).1 rfl
  refine ⟨insert a J, insert_subset ha (hJ.trans ((sdiff_subset).trans (erase_subset _ _))), ?_, ?_⟩
  · intro x hx y hy hxy
    rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
    · exact absurd rfl hxy
    · intro hc
      exact (mem_sdiff.mp (hJ hy')).2 (mem_filter.mpr ⟨(mem_erase.mp (mem_sdiff.mp (hJ hy')).1).2, Ne.symm hxy, hc⟩)
    · intro hc
      exact (mem_sdiff.mp (hJ hx')).2 (mem_filter.mpr ⟨(mem_erase.mp (mem_sdiff.mp (hJ hx')).1).2, hxy, hsymm _ _ hc⟩)
    · exact hJind x hx' y hy' hxy
  · rw [card_insert_of_notMem haJ]
    have h6 : #I' + #((I.erase a) ∩ R) = #I - 1 := by
     rw [← card_erase_of_mem ha]; exact card_sdiff_add_card_inter _ _
    have h2 : #((I.erase a) ∩ R) ≤ #R := card_le_card inter_subset_right
    have h4 : #R ≤ D := hdeg a ha
    have h5 : 0 < #I := card_pos.mpr ⟨a, ha⟩
    have h7 : #I ≤ #I' + 1 + D := by omega
    calc #I ≤ #I' + 1 + D := h7
      _ ≤ (D + 1) * #J + 1 + D := by omega
      _ = (D + 1) * (#J + 1) := by ring
end DPPath
namespace DPPath
open Finset
variable {α : Type*} [DecidableEq α]
set_option maxHeartbeats 2000000 in
theorem stuck_bound (G : SimpleGraph α) [DecidableRel G.Adj] (cn : α → α → Finset α)
  (N : ℕ → Finset α) (s : ℕ → α) (bucket : α → ℕ) (t Δ z : ℕ) (D U1 L1 Fmax : ℝ)
  (hcn : ∀ k, 1 ≤ k → k < t → ∀ y ∈ N (k - 1), ∀ x ∈ N k, G.Adj y x → x ∈ cn y (s k))
  (hU1 : ∀ k, 1 ≤ k → k < t → ∀ y ∈ N (k - 1), (#(cn y (s k)) : ℝ) ≤ U1)
  (hL1 : ∀ F : Finset (α × α), (#F : ℝ) ≤ Fmax →
   (∀ e ∈ F, e.1 ≠ e.2) → (∀ e ∈ F, ∀ e' ∈ F, e ≠ e' →
    e.1 ≠ e'.1 ∧ e.1 ≠ e'.2 ∧ e.2 ≠ e'.1 ∧ e.2 ≠ e'.2) →
   L1 * #F ≤ #(F.biUnion fun e => cn e.1 e.2))
  (hmult : ∀ x, #((range t).filter (s · = x)) ≤ Δ)
  (hsN : ∀ k, 1 ≤ k → k < t → s k ∉ N (k - 1))
  (hdeg : ∀ k, 1 ≤ k → k < t → ∀ u ∈ N (k - 1), ∀ j ≤ z,
   D ≤ #((N k).filter fun x => G.Adj u x ∧ bucket x = j))
  (hD : 0 < D) (hgap : U1 - L1 ≤ D / 2) (hr : 2 * (2 * Δ + 2) / D ≤ 1)
  (hFmax : (t : ℝ) + D / 2 ≤ Fmax * D / 2) (hF0 : 0 ≤ Fmax)
  (i : ℕ) (hit : i ≤ t) (φ : ℕ → α)
  (hinj : ∀ a < i, ∀ b < i, φ a = φ b → a = b) (hmem : ∀ k < i, φ k ∈ N k)
  (hb0 : 0 < i → bucket (φ 0) = 0)
  (hff : ∀ k, 1 ≤ k → k < i → ∀ j < bucket (φ k),
   (N k).filter (fun x => G.Adj (φ (k - 1)) x ∧ bucket x = j) ⊆ (range k).image φ) :
  ∀ j ≤ z, (#(((range i).image φ).filter fun x => bucket x = j) : ℝ) ≤
   t * (2 * (2 * Δ + 2) / D) ^ j := by
 set r := 2 * (2 * Δ + 2) / D
 have hr0 : 0 ≤ r := by positivity
 set X : ℕ → Finset α := fun j => ((range i).image φ).filter fun x => bucket x = j
 have hBt : ∀ j : ℕ, (t : ℝ) * r ^ j ≤ t := fun j =>
  mul_le_of_le_one_right (Nat.cast_nonneg _) (pow_le_one₀ hr0 hr)
 intro j
 induction j with
 | zero =>
  intro _
  simp only [pow_zero, mul_one]
  have : #(X 0) ≤ i := (card_le_card (filter_subset _ _)).trans (card_image_le.trans (by simp))
  exact_mod_cast this.trans hit
 | succ j ih =>
  intro hjz
  have ih := ih (by omega)
  set I := (range i).filter fun k => bucket (φ k) = j + 1
  have hIX : #I = #(X (j + 1)) := by
   have : X (j + 1) = I.image φ := by
    ext x; simp only [X, I, mem_filter, mem_image, mem_range]
    constructor
    · rintro ⟨⟨k, hk, rfl⟩, hb⟩; exact ⟨k, ⟨hk, hb⟩, rfl⟩
    · rintro ⟨k, ⟨hk, hb⟩, rfl⟩; exact ⟨⟨k, hk, rfl⟩, hb⟩
   rw [this, card_image_of_injOn]
   intro a ha b hb h
   exact hinj a (mem_range.mp (mem_filter.mp ha).1) b (mem_range.mp (mem_filter.mp hb).1) h
  have hI1 : ∀ k ∈ I, 1 ≤ k ∧ k < i := by
   intro k hk
   obtain ⟨hk1, hk2⟩ := mem_filter.mp hk
   refine ⟨Nat.one_le_iff_ne_zero.mpr fun h0 => ?_, mem_range.mp hk1⟩
   subst h0
   rw [hb0 (by have := mem_range.mp hk1; omega)] at hk2
   omega
  set A : ℕ → Finset α := fun k => (N k).filter fun x => G.Adj (φ (k - 1)) x ∧ bucket x = j
  have hAX : ∀ k ∈ I, A k ⊆ X j := by
   intro k hk
   obtain ⟨hk1, hki⟩ := hI1 k hk
   intro x hx
   have hsub := hff k hk1 hki j (by rw [(mem_filter.mp hk).2]; omega) hx
   obtain ⟨m, hm, rfl⟩ := mem_image.mp hsub
   exact mem_filter.mpr ⟨mem_image.mpr ⟨m, mem_range.mpr (by have := mem_range.mp hm; omega), rfl⟩,
    (mem_filter.mp hx).2.2⟩
  have hAD : ∀ k ∈ I, D ≤ #(A k) := by
   intro k hk
   obtain ⟨hk1, hki⟩ := hI1 k hk
   exact hdeg k hk1 (by omega) (φ (k - 1)) (by have := hmem (k - 1) (by omega); exact this) j (by omega)
  have hAcn : ∀ k ∈ I, A k ⊆ cn (φ (k - 1)) (s k) := by
   intro k hk x hx
   obtain ⟨hk1, hki⟩ := hI1 k hk
   obtain ⟨hxN, hadj, -⟩ := mem_filter.mp hx
   exact hcn k hk1 (by omega) _ (hmem (k - 1) (by omega)) x hxN hadj
  set Conf : ℕ → ℕ → Prop := fun k k' =>
   φ (k - 1) = s k' ∨ s k = φ (k' - 1) ∨ s k = s k'
  have hdegC : ∀ k ∈ I, #(I.filter fun k' => k' ≠ k ∧ Conf k k') ≤ 2 * Δ + 1 := by
   intro k hk
   obtain ⟨hk1, hki⟩ := hI1 k hk
   have hsplit : I.filter (fun k' => k' ≠ k ∧ Conf k k') ⊆
     ((range t).filter (s · = φ (k - 1))) ∪ (I.filter fun k' => s k = φ (k' - 1)) ∪
      ((range t).filter (s · = s k)) := by
    intro k' hk'
    obtain ⟨hk'I, -, hc⟩ := mem_filter.mp hk'
    have hk't : k' < t := by have := (hI1 k' hk'I).2; omega
    rcases hc with h | h | h
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr hk't, h.symm⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hk'I, h⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr hk't, h.symm⟩)
   have h2 : #(I.filter fun k' => s k = φ (k' - 1)) ≤ 1 := by
    rw [card_le_one]
    intro a ha b hb
    obtain ⟨haI, hav⟩ := mem_filter.mp ha
    obtain ⟨hbI, hbv⟩ := mem_filter.mp hb
    have := hinj (a - 1) (by have := (hI1 a haI).2; omega) (b - 1) (by have := (hI1 b hbI).2; omega)
     (hav.symm.trans hbv)
    have := (hI1 a haI).1; have := (hI1 b hbI).1
    omega
   refine (card_le_card hsplit).trans ((card_union_le _ _).trans ?_)
   have := (card_union_le ((range t).filter (s · = φ (k - 1))) (I.filter fun k' => s k = φ (k' - 1)))
   have := hmult (φ (k - 1)); have := hmult (s k)
   omega
  obtain ⟨J, hJI, hJind, hJcard⟩ := exists_indep Conf
   (fun a b h => by
    rcases h with h | h | h
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr h.symm)) (2 * Δ + 1) I hdegC
  have hJ'ex : ∃ J' ⊆ J, (#J' : ℝ) ≤ Fmax ∧ (#J' = #J ∨ Fmax < #J' + 1) := by
   by_cases hc : (#J : ℝ) ≤ Fmax
   · exact ⟨J, subset_rfl, hc, Or.inl rfl⟩
   · push_neg at hc
     obtain ⟨J', hJ'J, hJ'c⟩ := exists_subset_card_eq (show ⌊Fmax⌋₊ ≤ #J from by
      have := Nat.floor_le hF0
      have : (⌊Fmax⌋₊ : ℝ) ≤ #J := by linarith
      exact_mod_cast this)
     refine ⟨J', hJ'J, by rw [hJ'c]; exact Nat.floor_le hF0, Or.inr ?_⟩
     rw [hJ'c]; exact Nat.lt_floor_add_one Fmax
  obtain ⟨J', hJ'J, hJ'F, hJ'or⟩ := hJ'ex
  set F := J'.image fun k => (φ (k - 1), s k)
  have hinjF : Set.InjOn (fun k => (φ (k - 1), s k)) (J' : Set ℕ) := by
   intro a ha b hb h
   have haI := hJI (hJ'J ha); have hbI := hJI (hJ'J hb)
   have := hinj (a - 1) (by have := (hI1 a haI).2; omega) (b - 1) (by have := (hI1 b hbI).2; omega)
    (Prod.mk.inj h).1
   have := (hI1 a haI).1; have := (hI1 b hbI).1
   omega
  have hFc : #F = #J' := card_image_of_injOn hinjF
  have hL := hL1 F (by rw [hFc]; exact hJ'F)
   (by
    intro e he
    obtain ⟨k, hk, rfl⟩ := mem_image.mp he
    obtain ⟨hk1, hki⟩ := hI1 k (hJI (hJ'J hk))
    intro h
    have hm := hmem (k - 1) (by omega)
    have h' : φ (k - 1) = s k := h
    rw [h'] at hm
    exact hsN k hk1 (by omega) hm)
   (by
    intro e he e' he' hne
    obtain ⟨k, hk, rfl⟩ := mem_image.mp he
    obtain ⟨k', hk', rfl⟩ := mem_image.mp he'
    have hkk : k ≠ k' := fun h => hne (by rw [h])
    have hnc := hJind k (hJ'J hk) k' (hJ'J hk') hkk
    have hnc' := hJind k' (hJ'J hk') k (hJ'J hk) (Ne.symm hkk)
    simp only [Conf, not_or] at hnc hnc'
    refine ⟨fun h => hkk ?_, hnc.1, hnc.2.1, hnc.2.2⟩
    have hkI := hJI (hJ'J hk); have hk'I := hJI (hJ'J hk')
    have := hinj (k - 1) (by have := (hI1 k hkI).2; omega) (k' - 1)
     (by have := (hI1 k' hk'I).2; omega) h
    have := (hI1 k hkI).1; have := (hI1 k' hk'I).1
    omega)
  have hunion : #(F.biUnion fun e => cn e.1 e.2) ≤ #(X j) + ∑ k ∈ J', #(cn (φ (k - 1)) (s k) \ A k) := by
   have hsub : F.biUnion (fun e => cn e.1 e.2) ⊆ X j ∪ J'.biUnion fun k => cn (φ (k - 1)) (s k) \ A k := by
    intro x hx
    obtain ⟨e, he, hxe⟩ := mem_biUnion.mp hx
    obtain ⟨k, hk, rfl⟩ := mem_image.mp he
    by_cases hxA : x ∈ A k
    · exact mem_union_left _ (hAX k (hJI (hJ'J hk)) hxA)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨k, hk, mem_sdiff.mpr ⟨hxe, hxA⟩⟩)
   exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  have hdiff : ∀ k ∈ J', (#(cn (φ (k - 1)) (s k) \ A k) : ℝ) ≤ U1 - D := by
   intro k hk
   have hkI := hJI (hJ'J hk)
   rw [card_sdiff_of_subset (hAcn k hkI), Nat.cast_sub (card_le_card (hAcn k hkI))]
   have hk12 := hI1 k hkI
   linarith [hU1 k hk12.1 (by omega) (φ (k - 1)) (hmem (k - 1) (by omega)), hAD k hkI]
  have hXj : (#J' : ℝ) * (D / 2) ≤ #(X j) := by
   have h1 : L1 * #J' ≤ (#(F.biUnion fun e => cn e.1 e.2) : ℝ) := by rw [← hFc]; exact hL
   have h2 : (#(F.biUnion fun e => cn e.1 e.2) : ℝ) ≤ #(X j) + ∑ k ∈ J', (U1 - D) := by
    have : ((#(F.biUnion fun e => cn e.1 e.2) : ℕ) : ℝ) ≤
      ((#(X j) + ∑ k ∈ J', #(cn (φ (k - 1)) (s k) \ A k) : ℕ) : ℝ) := by exact_mod_cast hunion
    push_cast at this
    linarith [sum_le_sum hdiff]
   rw [sum_const, nsmul_eq_mul] at h2
   have : (#J' : ℝ) * (D / 2) ≤ #J' * (L1 - U1 + D) :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
   nlinarith
  have hJ'small : (#J' : ℝ) * (D / 2) ≤ t * r ^ j := hXj.trans ih
  have hJJ' : #J' = #J := by
   rcases hJ'or with h | h
   · exact h
   · exfalso
     have h1 : (Fmax - 1) * (D / 2) < #J' * (D / 2) :=
      mul_lt_mul_of_pos_right (by linarith) (by linarith)
     have h2 := hBt j
     linarith
  have hIc : (#I : ℝ) ≤ (2 * Δ + 2) * #J' := by
   rw [hJJ']
   have : ((#I : ℕ) : ℝ) ≤ ((2 * Δ + 1 + 1) * #J : ℕ) := by exact_mod_cast hJcard
   push_cast at this; linarith
  have hJ'b : (#J' : ℝ) ≤ t * r ^ j * (2 / D) := by
   rw [show t * r ^ j * (2 / D) = (t * r ^ j) / (D / 2) by field_simp]
   rw [le_div_iff₀ (by linarith)]; exact hJ'small
  show (#(X (j + 1)) : ℝ) ≤ t * r ^ (j + 1)
  rw [← hIX]
  calc (#I : ℝ) ≤ (2 * Δ + 2) * #J' := hIc
    _ ≤ (2 * Δ + 2) * (t * r ^ j * (2 / D)) := mul_le_mul_of_nonneg_left hJ'b (by positivity)
    _ = t * r ^ (j + 1) := by simp only [r]; rw [pow_succ]; field_simp
end DPPath
namespace DPPath
open Finset
variable {α : Type*} [DecidableEq α]
set_option maxHeartbeats 2000000 in
open Classical in
theorem path_embed (G : SimpleGraph α) [DecidableRel G.Adj] (cn : α → α → Finset α)
  (N : ℕ → Finset α) (s : ℕ → α) (bucket : α → ℕ) (t Δ z : ℕ) (D U1 L1 Fmax : ℝ)
  (hcn : ∀ k, 1 ≤ k → k < t → ∀ y ∈ N (k - 1), ∀ x ∈ N k, G.Adj y x → x ∈ cn y (s k))
  (hU1 : ∀ k, 1 ≤ k → k < t → ∀ y ∈ N (k - 1), (#(cn y (s k)) : ℝ) ≤ U1)
  (hL1 : ∀ F : Finset (α × α), (#F : ℝ) ≤ Fmax →
   (∀ e ∈ F, e.1 ≠ e.2) → (∀ e ∈ F, ∀ e' ∈ F, e ≠ e' →
    e.1 ≠ e'.1 ∧ e.1 ≠ e'.2 ∧ e.2 ≠ e'.1 ∧ e.2 ≠ e'.2) →
   L1 * #F ≤ #(F.biUnion fun e => cn e.1 e.2))
  (hmult : ∀ x, #((range t).filter (s · = x)) ≤ Δ)
  (hsN : ∀ k, 1 ≤ k → k < t → s k ∉ N (k - 1))
  (hdeg : ∀ k, 1 ≤ k → k < t → ∀ u ∈ N (k - 1), ∀ j ≤ z,
   D ≤ #((N k).filter fun x => G.Adj u x ∧ bucket x = j))
  (hD1 : 1 ≤ D) (hgap : U1 - L1 ≤ D / 2) (hr : 2 * (2 * Δ + 2) / D ≤ 1)
  (hFmax : (t : ℝ) + D / 2 ≤ Fmax * D / 2) (hF0 : 0 ≤ Fmax)
  (hz : (t : ℝ) * (2 * (2 * Δ + 2) / D) ^ z < 1)
  (ht : 1 ≤ t) (h0 : ((N 0).filter fun x => bucket x = 0).Nonempty) :
  ∃ φ : ℕ → α, (∀ a < t, ∀ b < t, φ a = φ b → a = b) ∧ (∀ k < t, φ k ∈ N k) ∧
   ∀ k, 1 ≤ k → k < t → G.Adj (φ (k - 1)) (φ k) := by
 have hD : 0 < D := by linarith
 let Inv : ℕ → (ℕ → α) → Prop := fun i φ =>
  (∀ a < i, ∀ b < i, φ a = φ b → a = b) ∧ (∀ k < i, φ k ∈ N k) ∧ (0 < i → bucket (φ 0) = 0) ∧
   (∀ k, 1 ≤ k → k < i → ∀ j < bucket (φ k),
    (N k).filter (fun x => G.Adj (φ (k - 1)) x ∧ bucket x = j) ⊆ (range k).image φ) ∧
   (∀ k, 1 ≤ k → k < i → G.Adj (φ (k - 1)) (φ k))
 have key : ∀ i, 1 ≤ i → i ≤ t → ∃ φ, Inv i φ := by
  intro i
  induction i with
  | zero => intro h; omega
  | succ i ih =>
   intro _ hit
   rcases Nat.eq_zero_or_pos i with rfl | hipos
   · obtain ⟨x0, hx0⟩ := h0
     refine ⟨fun _ => x0, fun a ha b hb _ => by omega, fun k hk => ?_, fun _ => (mem_filter.mp hx0).2,
      fun k hk1 hk => by omega, fun k hk1 hk => by omega⟩
     obtain rfl : k = 0 := by omega
     exact (mem_filter.mp hx0).1
   obtain ⟨φ, hinj, hmem, hb0, hff, hadj⟩ := ih hipos (by omega)
   set Aj : ℕ → Finset α := fun j =>
    ((N i).filter fun x => G.Adj (φ (i - 1)) x ∧ bucket x = j) \ (range i).image φ
   by_cases hex : ∃ j, (Aj j).Nonempty
   · set j0 := Nat.find hex
     have hj0 : (Aj j0).Nonempty := Nat.find_spec hex
     have hmin : ∀ j < j0, ¬ (Aj j).Nonempty := fun j hj => Nat.find_min hex hj
     obtain ⟨x, hx⟩ := hj0
     obtain ⟨hxf, hxnot⟩ := mem_sdiff.mp hx
     obtain ⟨hxN, hxadj, hxb⟩ := mem_filter.mp hxf
     set φ' := Function.update φ i x
     have hφ'lt : ∀ k < i, φ' k = φ k := fun k hk => by simp [φ', Function.update_of_ne (by omega : k ≠ i)]
     have hφ'i : φ' i = x := by simp [φ']
     have himg : ∀ k ≤ i, (range k).image φ' = (range k).image φ := by
      intro k hk
      refine image_congr fun m hm => hφ'lt m (by have := mem_range.mp hm; omega)
     refine ⟨φ', ?_, ?_, ?_, ?_, ?_⟩
     · intro a ha b hb hab
       rcases Nat.lt_succ_iff_lt_or_eq.mp ha with ha | rfl <;>
        rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hb | rfl
       · rw [hφ'lt a ha, hφ'lt b hb] at hab; exact hinj a ha b hb hab
       · rw [hφ'lt a ha, hφ'i] at hab
         exact absurd (mem_image.mpr ⟨a, mem_range.mpr ha, hab⟩) hxnot
       · rw [hφ'i, hφ'lt b hb] at hab
         exact absurd (mem_image.mpr ⟨b, mem_range.mpr hb, hab.symm⟩) hxnot
       · rfl
     · intro k hk
       rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
       · rw [hφ'lt k hk]; exact hmem k hk
       · rw [hφ'i]; exact hxN
     · intro _; rw [hφ'lt 0 hipos]; exact hb0 hipos
     · intro k hk1 hk j hj
       rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
       · rw [hφ'lt k hk, hφ'lt (k - 1) (by omega), himg k hk.le] at *
         exact hff k hk1 hk j hj
       · rw [hφ'i, hxb] at hj
         rw [hφ'lt (k - 1) (by omega), himg k le_rfl]
         intro y hy
         by_contra hyn
         exact hmin j hj ⟨y, mem_sdiff.mpr ⟨hy, hyn⟩⟩
     · intro k hk1 hk
       rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
       · rw [hφ'lt k hk, hφ'lt (k - 1) (by omega)]; exact hadj k hk1 hk
       · rw [hφ'i, hφ'lt (k - 1) (by omega)]; exact hxadj
   · exfalso
     push_neg at hex
     have hsb := stuck_bound G cn N s bucket t Δ z D U1 L1 Fmax hcn hU1 hL1 hmult hsN hdeg hD hgap hr
      hFmax hF0 i (by omega) φ hinj hmem hb0 hff z le_rfl
     have hsub : (N i).filter (fun x => G.Adj (φ (i - 1)) x ∧ bucket x = z) ⊆
       ((range i).image φ).filter fun x => bucket x = z := by
      intro y hy
      have : y ∉ Aj z := by rw [hex z]; exact notMem_empty y
      have hyimg : y ∈ (range i).image φ := by
       by_contra hn; exact this (mem_sdiff.mpr ⟨hy, hn⟩)
      exact mem_filter.mpr ⟨hyimg, (mem_filter.mp hy).2.2⟩
     have hdz := hdeg i hipos (by omega) (φ (i - 1)) (hmem (i - 1) (by omega)) z le_rfl
     have : D ≤ (#(((range i).image φ).filter fun x => bucket x = z) : ℝ) :=
      hdz.trans (by exact_mod_cast card_le_card hsub)
     linarith
 obtain ⟨φ, hinj, hmem, -, -, hadj⟩ := key t ht le_rfl
 exact ⟨φ, hinj, hmem, hadj⟩
end DPPath
namespace DPKLR
open Finset DPChernoff
variable {α : Type*} [DecidableEq α]
def outN (V0 : Finset α) (T : Finset (α × α)) (v : α) : Finset α := V0.filter fun a => (v, a) ∈ T
open Classical in
noncomputable def badClose (Vl V0 : Finset α) (R : α → Finset α) (d0 k : ℕ) :
  Finset (Finset (α × α)) :=
 (Vl ×ˢ V0).powerset.filter fun T => ∃ Y ⊆ Vl, k ≤ #Y ∧
  ∀ v ∈ Y, d0 ≤ #(outN V0 T v) ∧ Disjoint (outN V0 T v) (R v)
set_option maxHeartbeats 1000000 in
open Classical in
theorem close_wt (Vl V0 : Finset α) (R : α → Finset α) (d0 k m : ℕ) {q : ℝ} (hq0 : 0 ≤ q)
  (hq1 : q ≤ 1) (hR : ∀ v ∈ Vl, #(V0 \ R v) ≤ m) (hbase : ((m.choose d0 : ℕ) : ℝ) * q ^ d0 ≤ 1) :
  ∑ T ∈ badClose Vl V0 R d0 k, wt (Vl ×ˢ V0) q T ≤
   2 ^ #Vl * (((m.choose d0 : ℕ) : ℝ) * q ^ d0) ^ k := by
 set U := Vl ×ˢ V0
 set b := ((m.choose d0 : ℕ) : ℝ) * q ^ d0
 have hb0 : 0 ≤ b := by positivity
 set Ys := (Vl.powerset).filter fun Y => k ≤ #Y
 set Fe : (Y : Finset α) → (∀ v ∈ Y, Finset α) → Finset (α × α) := fun Y D =>
  Y.attach.biUnion fun v => {v.1} ×ˢ D v.1 v.2
 have hcover : badClose Vl V0 R d0 k ⊆ Ys.biUnion fun Y => (Y.pi fun v => (V0 \ R v).powersetCard d0).biUnion
   fun D => U.powerset.filter fun T => Fe Y D ⊆ T := by
  intro T hT
  obtain ⟨hTU, Y, hYV, hYk, hY⟩ := mem_filter.mp hT
  have hD : ∀ v ∈ Y, ∃ D ⊆ outN V0 T v, #D = d0 := fun v hv => exists_subset_card_eq (hY v hv).1
  refine mem_biUnion.mpr ⟨Y, mem_filter.mpr ⟨mem_powerset.mpr hYV, hYk⟩, mem_biUnion.mpr
   ⟨fun v hv => (hD v hv).choose, mem_pi.mpr fun v hv => ?_, mem_filter.mpr ⟨hTU, ?_⟩⟩⟩
  · refine mem_powersetCard.mpr ⟨fun a ha => ?_, (hD v hv).choose_spec.2⟩
    have ha' := (hD v hv).choose_spec.1 ha
    obtain ⟨haV, -⟩ := mem_filter.mp ha'
    refine mem_sdiff.mpr ⟨haV, fun haR => ?_⟩
    exact Finset.disjoint_left.mp (hY v hv).2 ha' haR
  · intro e he
    obtain ⟨v, -, hev⟩ := mem_biUnion.mp he
    obtain ⟨h1, h2⟩ := mem_product.mp hev
    have he1 : e.1 = v.1 := mem_singleton.mp h1
    have := (hD v.1 v.2).choose_spec.1 h2
    obtain ⟨-, hva⟩ := mem_filter.mp this
    have : e = (v.1, e.2) := Prod.ext he1 rfl
    rw [this]; exact hva
 have hFe : ∀ Y ∈ Ys, ∀ D ∈ Y.pi (fun v => (V0 \ R v).powersetCard d0), Fe Y D ⊆ U ∧ #(Fe Y D) = d0 * #Y := by
  intro Y hY D hD
  have hYV : Y ⊆ Vl := mem_powerset.mp (mem_filter.mp hY).1
  have hDm : ∀ v (hv : v ∈ Y), D v hv ⊆ V0 \ R v ∧ #(D v hv) = d0 := fun v hv =>
   mem_powersetCard.mp (mem_pi.mp hD v hv)
  refine ⟨fun e he => ?_, ?_⟩
  · obtain ⟨v, -, hev⟩ := mem_biUnion.mp he
    obtain ⟨h1, h2⟩ := mem_product.mp hev
    exact mem_product.mpr ⟨by rw [mem_singleton.mp h1]; exact hYV v.2,
     (mem_sdiff.mp ((hDm v.1 v.2).1 h2)).1⟩
  · rw [card_biUnion]
    · rw [sum_congr rfl fun v _ => by rw [card_product, card_singleton, one_mul, (hDm v.1 v.2).2]]
      rw [sum_const, card_attach, smul_eq_mul, mul_comm]
    · intro v _ w _ hvw
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro e h1 h2
      obtain ⟨e1, -⟩ := mem_product.mp h1
      obtain ⟨e2, -⟩ := mem_product.mp h2
      exact hvw (Subtype.ext ((mem_singleton.mp e1).symm.trans (mem_singleton.mp e2)))
 calc ∑ T ∈ badClose Vl V0 R d0 k, wt U q T
     ≤ ∑ T ∈ Ys.biUnion (fun Y => (Y.pi fun v => (V0 \ R v).powersetCard d0).biUnion
         fun D => U.powerset.filter fun T => Fe Y D ⊆ T), wt U q T :=
       sum_le_sum_of_subset_of_nonneg hcover fun T _ _ => wt_nonneg hq0 hq1 T
   _ ≤ ∑ Y ∈ Ys, ∑ D ∈ Y.pi (fun v => (V0 \ R v).powersetCard d0),
         ∑ T ∈ U.powerset.filter (fun T => Fe Y D ⊆ T), wt U q T := by
       refine (sum_biUnion_le' _ _ _ (wt_nonneg hq0 hq1)).trans (sum_le_sum fun Y _ => ?_)
       exact sum_biUnion_le' _ _ _ (wt_nonneg hq0 hq1)
   _ = ∑ Y ∈ Ys, ∑ D ∈ Y.pi (fun v => (V0 \ R v).powersetCard d0), q ^ (d0 * #Y) := by
       refine sum_congr rfl fun Y hY => sum_congr rfl fun D hD => ?_
       rw [DPInherit.wt_superset U _ (hFe Y hY D hD).1, (hFe Y hY D hD).2]
   _ ≤ ∑ Y ∈ Ys, b ^ k := by
       refine sum_le_sum fun Y hY => ?_
       have hYV : Y ⊆ Vl := mem_powerset.mp (mem_filter.mp hY).1
       rw [sum_const, card_pi, nsmul_eq_mul]
       have hcard : (∏ v ∈ Y, #((V0 \ R v).powersetCard d0) : ℝ) ≤ ((m.choose d0 : ℕ) : ℝ) ^ #Y := by
         push_cast
         rw [← prod_const]
         refine prod_le_prod (fun v _ => Nat.cast_nonneg _) fun v hv => ?_
         rw [card_powersetCard]
         exact_mod_cast Nat.choose_le_choose d0 (hR v (hYV hv))
       calc ((∏ v ∈ Y, #((V0 \ R v).powersetCard d0) : ℕ) : ℝ) * q ^ (d0 * #Y)
           ≤ ((m.choose d0 : ℕ) : ℝ) ^ #Y * q ^ (d0 * #Y) := by
             refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hq0 _)
             push_cast; exact hcard
         _ = b ^ #Y := by rw [mul_pow, ← pow_mul, mul_comm d0]
         _ ≤ b ^ k := pow_le_pow_of_le_one hb0 hbase (mem_filter.mp hY).2
   _ ≤ 2 ^ #Vl * b ^ k := by
       rw [sum_const, nsmul_eq_mul]
       refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hb0 _)
       have : #Ys ≤ 2 ^ #Vl := (card_filter_le _ _).trans (by rw [card_powerset])
       exact_mod_cast this
end DPKLR
namespace DPKLR
open Finset DPChernoff
variable {β : Type*} [DecidableEq β]
theorem wt_split (U U' : Finset β) (hU' : U' ⊆ U) (p : ℝ) (g h : Finset β → ℝ) :
  ∑ S ∈ U.powerset, wt U p S * (g (S ∩ U') * h (S \ U')) =
   (∑ T ∈ U'.powerset, wt U' p T * g T) * ∑ R ∈ (U \ U').powerset, wt (U \ U') p R * h R := by
 set Rr := U \ U'
 have himg : U.powerset = (U'.powerset ×ˢ Rr.powerset).image fun x => x.1 ∪ x.2 := by
  ext S
  simp only [mem_powerset, mem_image, mem_product, Prod.exists]
  constructor
  · intro hSU
    refine ⟨S ∩ U', S \ U', ⟨inter_subset_right, ?_⟩, ?_⟩
    · intro x hx; exact mem_sdiff.mpr ⟨hSU (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩
    · ext x; simp only [mem_union, mem_inter, mem_sdiff]; tauto
  · rintro ⟨a, b, ⟨ha, hb⟩, rfl⟩
    exact union_subset (ha.trans hU') (hb.trans sdiff_subset)
 have hparts : ∀ a ⊆ U', ∀ b ⊆ Rr, (a ∪ b) ∩ U' = a ∧ (a ∪ b) \ U' = b := by
  intro a ha b hb
  constructor
  · ext x; simp only [mem_union, mem_inter]
    constructor
    · rintro ⟨hx | hx, hxU⟩
      · exact hx
      · exact absurd hxU (mem_sdiff.mp (hb hx)).2
    · intro hx; exact ⟨Or.inl hx, ha hx⟩
  · ext x; simp only [mem_union, mem_sdiff]
    constructor
    · rintro ⟨hx | hx, hxU⟩
      · exact absurd (ha hx) hxU
      · exact hx
    · intro hx; exact ⟨Or.inr hx, (mem_sdiff.mp (hb hx)).2⟩
 rw [himg, sum_image]
 · rw [sum_product, sum_mul_sum]
   refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
   have ha' := mem_powerset.mp ha
   have hb' := mem_powerset.mp hb
   obtain ⟨h1, h2⟩ := hparts a ha' b hb'
   simp only [h1, h2]
   have hab : Disjoint a b := by
    rw [Finset.disjoint_left]; intro x hxa hxb
    exact (mem_sdiff.mp (hb' hxb)).2 (ha' hxa)
   have hsplit : U \ (a ∪ b) = (U' \ a) ∪ (Rr \ b) := by
    ext x; simp only [mem_sdiff, mem_union, Rr]
    constructor
    · rintro ⟨hxU, hxab⟩
      by_cases hx : x ∈ U'
      · exact Or.inl ⟨hx, fun h => hxab (Or.inl h)⟩
      · exact Or.inr ⟨⟨hxU, hx⟩, fun h => hxab (Or.inr h)⟩
    · rintro (⟨hxU', hxa⟩ | ⟨⟨hxU, hxU'⟩, hxb⟩)
      · refine ⟨hU' hxU', ?_⟩
        rintro (h | h)
        · exact hxa h
        · exact (mem_sdiff.mp (hb' h)).2 hxU'
      · refine ⟨hxU, ?_⟩
        rintro (h | h)
        · exact hxU' (ha' h)
        · exact hxb h
   have hd : Disjoint (U' \ a) (Rr \ b) := by
    rw [Finset.disjoint_left]; intro x hx hx'
    exact (mem_sdiff.mp (mem_sdiff.mp hx').1).2 (mem_sdiff.mp hx).1
   unfold wt
   rw [card_union_of_disjoint hab, hsplit, card_union_of_disjoint hd, pow_add, pow_add]
   ring
 · rintro ⟨a, b⟩ hx ⟨a', b'⟩ hx' heq
   simp only [coe_product, Set.mem_prod, mem_coe, mem_powerset] at hx hx'
   have h1 := hparts a hx.1 b hx.2
   have h2 := hparts a' hx'.1 b' hx'.2
   simp only at heq
   rw [heq] at h1
   exact Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2)
theorem wt_prod_blocks (p : ℝ) {ι : Type*} [DecidableEq ι] (B : ι → Finset β) (f : ι → Finset β → ℝ) :
  ∀ (I : Finset ι) (U : Finset β), (∀ i ∈ I, B i ⊆ U) →
   (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (B i) (B j)) →
   ∑ S ∈ U.powerset, wt U p S * ∏ i ∈ I, f i (S ∩ B i) =
    ∏ i ∈ I, ∑ T ∈ (B i).powerset, wt (B i) p T * f i T := by
 intro I
 induction I using Finset.induction_on with
 | empty => intro U _ _; simp [total_wt]
 | insert i0 I hi0 ih =>
  intro U hsub hdisj
  have hB0 : B i0 ⊆ U := hsub i0 (mem_insert_self _ _)
  have hsubI : ∀ i ∈ I, B i ⊆ U \ B i0 := by
   intro i hi x hx
   exact mem_sdiff.mpr ⟨hsub i (mem_insert_of_mem hi) hx, fun h =>
    Finset.disjoint_left.mp (hdisj i (mem_insert_of_mem hi) i0 (mem_insert_self _ _)
     (fun e => hi0 (e ▸ hi))) hx h⟩
  have hrest : ∀ S, ∀ i ∈ I, S ∩ B i = (S \ B i0) ∩ B i := by
   intro S i hi
   ext x; simp only [mem_inter, mem_sdiff]
   constructor
   · rintro ⟨hxS, hxB⟩; exact ⟨⟨hxS, (mem_sdiff.mp (hsubI i hi hxB)).2⟩, hxB⟩
   · rintro ⟨⟨hxS, -⟩, hxB⟩; exact ⟨hxS, hxB⟩
  rw [prod_insert hi0]
  have := wt_split U (B i0) hB0 p (f i0) (fun R => ∏ i ∈ I, f i (R ∩ B i))
  rw [← ih (U \ B i0) hsubI (fun i hi j hj hij => hdisj i (mem_insert_of_mem hi) j (mem_insert_of_mem hj) hij),
   ← this]
  refine sum_congr rfl fun S _ => ?_
  have hp : ∏ i ∈ I, f i (S ∩ B i) = ∏ i ∈ I, f i ((S \ B i0) ∩ B i) :=
   prod_congr rfl fun i hi => by rw [hrest S i hi]
  rw [prod_insert hi0, hp]
end DPKLR
namespace DPKLR
open Finset DPChernoff
variable {β : Type*} [DecidableEq β]
open Classical in
theorem block_mgf (U : Finset β) {p : ℝ} {ι : Type*} [DecidableEq ι] (I : Finset ι) (B : ι → Finset β)
  (hB : ∀ i ∈ I, B i ⊆ U) (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (B i) (B j))
  (P : ι → Finset β → Prop) (l : ℝ) :
  ∑ S ∈ U.powerset, wt U p S * l ^ #(I.filter fun i => P i (S ∩ B i)) =
   ∏ i ∈ I, (1 - ∑ T ∈ (B i).powerset.filter (P i), wt (B i) p T +
    (∑ T ∈ (B i).powerset.filter (P i), wt (B i) p T) * l) := by
 have h1 : ∀ S, l ^ #(I.filter fun i => P i (S ∩ B i)) = ∏ i ∈ I, (if P i (S ∩ B i) then l else 1) := by
  intro S; rw [prod_ite, prod_const_one, mul_one, prod_const]
 simp_rw [h1]
 rw [wt_prod_blocks p B (fun i T => if P i T then l else 1) I U hB hdisj]
 refine prod_congr rfl fun i _ => ?_
 have htot := total_wt (B i) p
 rw [← sum_filter_add_sum_filter_not (B i).powerset (P i)] at htot
 have : ∑ T ∈ (B i).powerset, wt (B i) p T * (if P i T then l else 1) =
   (∑ T ∈ (B i).powerset.filter (P i), wt (B i) p T) * l +
    ∑ T ∈ (B i).powerset.filter (fun T => ¬ P i T), wt (B i) p T := by
  rw [← sum_filter_add_sum_filter_not (B i).powerset (P i), sum_mul]
  congr 1
  · exact sum_congr rfl fun T hT => by rw [if_pos (mem_filter.mp hT).2]
  · exact sum_congr rfl fun T hT => by rw [if_neg (mem_filter.mp hT).2, mul_one]
 rw [this]; linarith
open Classical in
theorem block_lower (U : Finset β) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {ι : Type*} [DecidableEq ι]
  (I : Finset ι) (B : ι → Finset β) (hB : ∀ i ∈ I, B i ⊆ U)
  (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (B i) (B j)) (P : ι → Finset β → Prop) {π l : ℝ}
  (hπ : ∀ i ∈ I, π ≤ ∑ T ∈ (B i).powerset.filter (P i), wt (B i) p T) (hl0 : 0 < l) (hl1 : l ≤ 1)
  (k : ℕ) :
  ∑ S ∈ U.powerset.filter (fun S => #(I.filter fun i => P i (S ∩ B i)) ≤ k), wt U p S ≤
   (1 - π + π * l) ^ #I / l ^ k := by
 have hlk : 0 < l ^ k := pow_pos hl0 k
 rw [le_div_iff₀ hlk, sum_mul]
 have hπi1 : ∀ i ∈ I, ∑ T ∈ (B i).powerset.filter (P i), wt (B i) p T ≤ 1 := fun i _ =>
  (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun T _ _ => wt_nonneg hp0 hp1 T).trans
   (le_of_eq (total_wt _ _))
 calc ∑ S ∈ U.powerset.filter (fun S => #(I.filter fun i => P i (S ∩ B i)) ≤ k), wt U p S * l ^ k
     ≤ ∑ S ∈ U.powerset.filter (fun S => #(I.filter fun i => P i (S ∩ B i)) ≤ k),
         wt U p S * l ^ #(I.filter fun i => P i (S ∩ B i)) :=
       sum_le_sum fun S hS => mul_le_mul_of_nonneg_left
         (pow_le_pow_of_le_one hl0.le hl1 (mem_filter.mp hS).2) (wt_nonneg hp0 hp1 S)
   _ ≤ ∑ S ∈ U.powerset, wt U p S * l ^ #(I.filter fun i => P i (S ∩ B i)) :=
       sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun S _ _ =>
         mul_nonneg (wt_nonneg hp0 hp1 S) (pow_nonneg hl0.le _)
   _ = ∏ i ∈ I, (1 - ∑ T ∈ (B i).powerset.filter (P i), wt (B i) p T +
         (∑ T ∈ (B i).powerset.filter (P i), wt (B i) p T) * l) := block_mgf U I B hB hdisj P l
   _ ≤ ∏ _i ∈ I, (1 - π + π * l) := by
       refine prod_le_prod (fun i hi => ?_) fun i hi => ?_
       · have := hπi1 i hi
         nlinarith
       · have := hπ i hi
         nlinarith
   _ = (1 - π + π * l) ^ #I := prod_const _
open Classical in
theorem block_upper (U : Finset β) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {ι : Type*} [DecidableEq ι]
  (I : Finset ι) (B : ι → Finset β) (hB : ∀ i ∈ I, B i ⊆ U)
  (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (B i) (B j)) (P : ι → Finset β → Prop) {π l : ℝ}
  (hπ : ∀ i ∈ I, ∑ T ∈ (B i).powerset.filter (P i), wt (B i) p T ≤ π) (hl1 : 1 ≤ l) (k : ℕ) :
  ∑ S ∈ U.powerset.filter (fun S => k ≤ #(I.filter fun i => P i (S ∩ B i))), wt U p S ≤
   (1 - π + π * l) ^ #I / l ^ k := by
 have hlk : 0 < l ^ k := pow_pos (by linarith) k
 rw [le_div_iff₀ hlk, sum_mul]
 have hπi0 : ∀ i ∈ I, 0 ≤ ∑ T ∈ (B i).powerset.filter (P i), wt (B i) p T := fun i _ =>
  sum_nonneg fun T _ => wt_nonneg hp0 hp1 T
 calc ∑ S ∈ U.powerset.filter (fun S => k ≤ #(I.filter fun i => P i (S ∩ B i))), wt U p S * l ^ k
     ≤ ∑ S ∈ U.powerset.filter (fun S => k ≤ #(I.filter fun i => P i (S ∩ B i))),
         wt U p S * l ^ #(I.filter fun i => P i (S ∩ B i)) :=
       sum_le_sum fun S hS => mul_le_mul_of_nonneg_left
         (pow_le_pow_right₀ hl1 (mem_filter.mp hS).2) (wt_nonneg hp0 hp1 S)
   _ ≤ ∑ S ∈ U.powerset, wt U p S * l ^ #(I.filter fun i => P i (S ∩ B i)) :=
       sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun S _ _ =>
         mul_nonneg (wt_nonneg hp0 hp1 S) (pow_nonneg (by linarith) _)
   _ = ∏ i ∈ I, (1 - ∑ T ∈ (B i).powerset.filter (P i), wt (B i) p T +
         (∑ T ∈ (B i).powerset.filter (P i), wt (B i) p T) * l) := block_mgf U I B hB hdisj P l
   _ ≤ ∏ _i ∈ I, (1 - π + π * l) := by
       refine prod_le_prod (fun i hi => ?_) fun i hi => ?_
       · have := hπi0 i hi
         nlinarith
       · have := hπ i hi
         nlinarith
   _ = (1 - π + π * l) ^ #I := prod_const _
end DPKLR
namespace DPKLR
open Finset DPChernoff
variable {β : Type*} [DecidableEq β]
open Classical in
theorem wt_none_contains (B : Finset β) (p : ℝ) {ι : Type*} [DecidableEq ι] (F : Finset ι)
  (C : ι → Finset β) (hC : ∀ e ∈ F, C e ⊆ B) (hC2 : ∀ e ∈ F, #(C e) = 2)
  (hdisj : ∀ e ∈ F, ∀ f ∈ F, e ≠ f → Disjoint (C e) (C f)) :
  ∑ T ∈ B.powerset.filter (fun T => ∀ e ∈ F, ¬ C e ⊆ T), wt B p T = (1 - p ^ 2) ^ #F := by
 have h1 : ∑ T ∈ B.powerset.filter (fun T => ∀ e ∈ F, ¬ C e ⊆ T), wt B p T =
   ∑ T ∈ B.powerset, wt B p T * ∏ e ∈ F, (if C e ⊆ T ∩ C e then (0 : ℝ) else 1) := by
  rw [sum_filter]
  refine sum_congr rfl fun T _ => ?_
  by_cases h : ∀ e ∈ F, ¬ C e ⊆ T
  · rw [if_pos h, prod_eq_one fun e he => by
     rw [if_neg]; intro hc; exact h e he (hc.trans inter_subset_left)]
    ring
  · push_neg at h
    obtain ⟨e, he, hCe⟩ := h
    rw [if_neg (by push_neg; exact ⟨e, he, hCe⟩), prod_eq_zero he (by
     rw [if_pos (subset_inter hCe subset_rfl)])]
    ring
 rw [h1, wt_prod_blocks p C (fun e T => if C e ⊆ T then (0 : ℝ) else 1) F B hC hdisj]
 rw [← prod_const]
 refine prod_congr rfl fun e he => ?_
 have htot := total_wt (C e) p
 have hsup := DPInherit.wt_superset (C e) (C e) subset_rfl p
 rw [hC2 e he] at hsup
 have : ∑ T ∈ (C e).powerset, wt (C e) p T * (if C e ⊆ T then (0 : ℝ) else 1) =
   ∑ T ∈ (C e).powerset, wt (C e) p T - ∑ T ∈ (C e).powerset.filter (fun T => C e ⊆ T), wt (C e) p T := by
  rw [← sum_filter_add_sum_filter_not (C e).powerset (fun T => C e ⊆ T)]
  rw [sum_congr rfl fun T hT => by rw [if_pos (mem_filter.mp hT).2, mul_zero]]
  rw [sum_congr rfl (g := fun T => wt (C e) p T) (s₁ := (C e).powerset.filter fun T => ¬ C e ⊆ T)
   fun T hT => by rw [if_neg (mem_filter.mp hT).2, mul_one]]
  rw [sum_const_zero, zero_add]
  have := sum_filter_add_sum_filter_not (C e).powerset (fun T => C e ⊆ T) (wt (C e) p)
  linarith
 rw [this, htot, hsup]
end DPKLR
namespace DPKLR
open Finset DPChernoff DPUpper
variable {N : ℕ}
def ends (F : Finset (Fin N × Fin N)) : Finset (Fin N) := F.image Prod.fst ∪ F.image Prod.snd
set_option maxHeartbeats 2000000 in
open Classical in
theorem codeg_family (F : Finset (Fin N × Fin N)) (hF1 : ∀ e ∈ F, e.1 ≠ e.2)
  (hF2 : ∀ e ∈ F, ∀ f ∈ F, e ≠ f → e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2)
  {p γ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (m : ℕ)
  (hm : (m : ℝ) ≤ (1 - γ) * (1 - (1 - p ^ 2) ^ #F) * #((univ : Finset (Fin N)) \ ends F)) :
  ∑ S ∈ (Epairs N).powerset.filter (fun S =>
    #(((univ : Finset (Fin N)) \ ends F).filter fun x => ∃ e ∈ F, s(x, e.1) ∈ S ∧ s(x, e.2) ∈ S) ≤ m),
   wt (Epairs N) p S ≤
   Real.exp (-(γ ^ 2 * (1 - (1 - p ^ 2) ^ #F) * #((univ : Finset (Fin N)) \ ends F) / 4)) := by
 set I := (univ : Finset (Fin N)) \ ends F
 set B : Fin N → Finset (Sym2 (Fin N)) := fun x => F.biUnion fun e => {s(x, e.1), s(x, e.2)}
 set π := 1 - (1 - p ^ 2) ^ #F
 have hend : ∀ x ∈ I, ∀ e ∈ F, x ≠ e.1 ∧ x ≠ e.2 := by
  intro x hx e he
  have hx' := (mem_sdiff.mp hx).2
  exact ⟨fun h => hx' (mem_union_left _ (mem_image.mpr ⟨e, he, h.symm⟩)),
   fun h => hx' (mem_union_right _ (mem_image.mpr ⟨e, he, h.symm⟩))⟩
 have hendm : ∀ e ∈ F, e.1 ∈ ends F ∧ e.2 ∈ ends F := fun e he =>
  ⟨mem_union_left _ (mem_image_of_mem _ he), mem_union_right _ (mem_image_of_mem _ he)⟩
 have hBsub : ∀ x ∈ I, B x ⊆ Epairs N := by
  intro x hx f hf
  obtain ⟨e, he, hf⟩ := mem_biUnion.mp hf
  rcases mem_insert.mp hf with rfl | hf
  · exact mem_filter.mpr ⟨Finset.mk_mem_sym2_iff.mpr ⟨mem_univ _, mem_univ _⟩,
     by rw [Sym2.mk_isDiag_iff]; exact (hend x hx e he).1⟩
  · rw [mem_singleton.mp hf]
    exact mem_filter.mpr ⟨Finset.mk_mem_sym2_iff.mpr ⟨mem_univ _, mem_univ _⟩,
     by rw [Sym2.mk_isDiag_iff]; exact (hend x hx e he).2⟩
 have hBdisj : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → Disjoint (B x) (B y) := by
  intro x hx y hy hxy
  rw [Finset.disjoint_left]
  intro f hfx hfy
  obtain ⟨e, he, hfe⟩ := mem_biUnion.mp hfx
  obtain ⟨e', he', hfe'⟩ := mem_biUnion.mp hfy
  have key : ∀ a ∈ ends F, ∀ a' ∈ ends F, s(x, a) = s(y, a') → False := by
   intro a ha a' ha' h
   rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨h1, -⟩
   · exact hxy h1
   · exact (mem_sdiff.mp hx).2 (h1 ▸ ha')
  rcases mem_insert.mp hfe with rfl | hfe <;> rcases mem_insert.mp hfe' with h | h
  · exact key _ (hendm e he).1 _ (hendm e' he').1 h
  · exact key _ (hendm e he).1 _ (hendm e' he').2 (mem_singleton.mp h)
  · rw [mem_singleton.mp hfe] at h; exact key _ (hendm e he).2 _ (hendm e' he').1 h
  · rw [mem_singleton.mp hfe] at h; exact key _ (hendm e he).2 _ (hendm e' he').2 (mem_singleton.mp h)
 have hblock : ∀ x ∈ I, π ≤ ∑ T ∈ (B x).powerset.filter
   (fun T => ∃ e ∈ F, s(x, e.1) ∈ T ∧ s(x, e.2) ∈ T), wt (B x) p T := by
  intro x hx
  set C : Fin N × Fin N → Finset (Sym2 (Fin N)) := fun e => {s(x, e.1), s(x, e.2)}
  have hCB : ∀ e ∈ F, C e ⊆ B x := fun e he => subset_biUnion_of_mem C he
  have hC2 : ∀ e ∈ F, #(C e) = 2 := by
   intro e he
   refine card_pair fun h => hF1 e he ?_
   rcases Sym2.eq_iff.mp h with ⟨-, h2⟩ | ⟨h1, -⟩
   · exact h2
   · exact absurd h1 (hend x hx e he).2
  have hCd : ∀ e ∈ F, ∀ f ∈ F, e ≠ f → Disjoint (C e) (C f) := by
   intro e he f hf hef
   obtain ⟨d1, d2, d3, d4⟩ := hF2 e he f hf hef
   rw [Finset.disjoint_left]
   intro g hg hg'
   have aux : ∀ a b, (a = e.1 ∨ a = e.2) → (b = f.1 ∨ b = f.2) → s(x, a) ≠ s(x, b) := by
    intro a b ha hb h
    rcases Sym2.eq_iff.mp h with ⟨-, h2⟩ | ⟨h1, h2⟩
    · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all
    · rcases ha with rfl | rfl
      · exact (hend x hx e he).1 h2.symm
      · exact (hend x hx e he).2 h2.symm
   rcases mem_insert.mp hg with rfl | hg <;> rcases mem_insert.mp hg' with h | h
   · exact aux _ _ (Or.inl rfl) (Or.inl rfl) h
   · exact aux _ _ (Or.inl rfl) (Or.inr rfl) (mem_singleton.mp h)
   · rw [mem_singleton.mp hg] at h; exact aux _ _ (Or.inr rfl) (Or.inl rfl) h
   · rw [mem_singleton.mp hg] at h; exact aux _ _ (Or.inr rfl) (Or.inr rfl) (mem_singleton.mp h)
  have hnone := wt_none_contains (B x) p F C hCB hC2 hCd
  have htot := total_wt (B x) p
  rw [← sum_filter_add_sum_filter_not (B x).powerset (fun T => ∃ e ∈ F, s(x, e.1) ∈ T ∧ s(x, e.2) ∈ T)] at htot
  have heq : (B x).powerset.filter (fun T => ¬ ∃ e ∈ F, s(x, e.1) ∈ T ∧ s(x, e.2) ∈ T) =
    (B x).powerset.filter (fun T => ∀ e ∈ F, ¬ C e ⊆ T) := by
   refine filter_congr fun T _ => ?_
   simp only [C, not_exists, not_and, insert_subset_iff, singleton_subset_iff]
  have hn' : ∑ T ∈ (B x).powerset.filter (fun T => ∀ e ∈ F, ¬ C e ⊆ T), wt (B x) p T =
    (1 - p ^ 2) ^ #F := by
   rw [← hnone]; congr 1
   ext T; simp only [mem_filter]
  rw [heq, hn'] at htot
  simp only [π]; linarith
 have hπ0 : 0 ≤ π := by
  have : (1 - p ^ 2) ^ #F ≤ 1 := pow_le_one₀ (by nlinarith) (by nlinarith)
  simp only [π]; linarith
 have hπ1 : π ≤ 1 := by
  have : 0 ≤ (1 - p ^ 2) ^ #F := pow_nonneg (by nlinarith) _
  simp only [π]; linarith
 have hcount : ∀ S, #(I.filter fun x => ∃ e ∈ F, s(x, e.1) ∈ S ∧ s(x, e.2) ∈ S) =
   #(I.filter fun x => ∃ e ∈ F, s(x, e.1) ∈ S ∩ B x ∧ s(x, e.2) ∈ S ∩ B x) := by
  intro S
  congr 1
  refine filter_congr fun x _ => ?_
  constructor
  · rintro ⟨e, he, h1, h2⟩
    exact ⟨e, he, mem_inter.mpr ⟨h1, mem_biUnion.mpr ⟨e, he, mem_insert_self _ _⟩⟩,
     mem_inter.mpr ⟨h2, mem_biUnion.mpr ⟨e, he, mem_insert_of_mem (mem_singleton_self _)⟩⟩⟩
  · rintro ⟨e, he, h1, h2⟩; exact ⟨e, he, (mem_inter.mp h1).1, (mem_inter.mp h2).1⟩
 have hl := block_lower (Epairs N) hp0 hp1 I B hBsub hBdisj
  (fun x T => ∃ e ∈ F, s(x, e.1) ∈ T ∧ s(x, e.2) ∈ T) (π := π) (fun x hx => by convert hblock x hx)
  (l := 1 - γ / 2)
  (by linarith) (by linarith) m
 have htail := tail_lower π γ #I m hπ0 hπ1 hγ0 hγ1 (by linarith [hm])
 refine le_trans (le_of_eq ?_) (hl.trans htail)
 refine sum_congr ?_ fun S _ => rfl
 refine filter_congr fun S _ => ?_
 rw [hcount S]
 constructor <;> intro h <;> refine le_trans (le_of_eq ?_) h <;> congr 1 <;> ext x <;>
  simp only [mem_filter]
end DPKLR
namespace DPKLR
open Finset DPChernoff DPUpper
variable {N : ℕ}
set_option maxHeartbeats 2000000 in
open Classical in
theorem codeg_pair (a b : Fin N) (hab : a ≠ b) {p γ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
  (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (m : ℕ)
  (hm : (1 + γ) * p ^ 2 * #((univ : Finset (Fin N)) \ {a, b}) ≤ m) :
  ∑ S ∈ (Epairs N).powerset.filter (fun S =>
    m ≤ #(((univ : Finset (Fin N)) \ {a, b}).filter fun x => s(x, a) ∈ S ∧ s(x, b) ∈ S)),
   wt (Epairs N) p S ≤ Real.exp (-(γ ^ 2 * p ^ 2 * #((univ : Finset (Fin N)) \ {a, b}) / 6)) := by
 set I := (univ : Finset (Fin N)) \ {a, b}
 set B : Fin N → Finset (Sym2 (Fin N)) := fun x => {s(x, a), s(x, b)}
 have hxI : ∀ x ∈ I, x ≠ a ∧ x ≠ b := by
  intro x hx
  have := (mem_sdiff.mp hx).2
  simp only [mem_insert, mem_singleton, not_or] at this
  exact this
 have hBsub : ∀ x ∈ I, B x ⊆ Epairs N := by
  intro x hx f hf
  rcases mem_insert.mp hf with rfl | hf
  · exact mem_filter.mpr ⟨Finset.mk_mem_sym2_iff.mpr ⟨mem_univ _, mem_univ _⟩,
     by rw [Sym2.mk_isDiag_iff]; exact (hxI x hx).1⟩
  · rw [mem_singleton.mp hf]
    exact mem_filter.mpr ⟨Finset.mk_mem_sym2_iff.mpr ⟨mem_univ _, mem_univ _⟩,
     by rw [Sym2.mk_isDiag_iff]; exact (hxI x hx).2⟩
 have hBdisj : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → Disjoint (B x) (B y) := by
  intro x hx y hy hxy
  rw [Finset.disjoint_left]
  intro f hfx hfy
  have key : ∀ c ∈ ({a, b} : Finset (Fin N)), ∀ c' ∈ ({a, b} : Finset (Fin N)),
    s(x, c) = s(y, c') → False := by
   intro c hc c' hc' h
   rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨h1, -⟩
   · exact hxy h1
   · exact (mem_sdiff.mp hx).2 (h1 ▸ hc')
  have ha : a ∈ ({a, b} : Finset (Fin N)) := mem_insert_self _ _
  have hb : b ∈ ({a, b} : Finset (Fin N)) := mem_insert_of_mem (mem_singleton_self _)
  rcases mem_insert.mp hfx with rfl | hfx <;> rcases mem_insert.mp hfy with h | h
  · exact key _ ha _ ha h
  · exact key _ ha _ hb (mem_singleton.mp h)
  · rw [mem_singleton.mp hfx] at h; exact key _ hb _ ha h
  · rw [mem_singleton.mp hfx] at h; exact key _ hb _ hb (mem_singleton.mp h)
 have hblock : ∀ x ∈ I, ∑ T ∈ (B x).powerset.filter (fun T => s(x, a) ∈ T ∧ s(x, b) ∈ T),
   wt (B x) p T ≤ p ^ 2 := by
  intro x hx
  have hne : s(x, a) ≠ s(x, b) := by
   intro h
   rcases Sym2.eq_iff.mp h with ⟨-, h2⟩ | ⟨h1, -⟩
   · exact hab h2
   · exact (hxI x hx).2 h1
  have hc : #(B x) = 2 := card_pair hne
  have := DPInherit.wt_superset (B x) (B x) subset_rfl p
  rw [hc] at this
  rw [← this]
  refine le_of_eq (sum_congr (filter_congr fun T hT => ?_) fun _ _ => rfl)
  simp only [B, insert_subset_iff, singleton_subset_iff]
 have hu := block_upper (Epairs N) hp0 hp1 I B hBsub hBdisj
  (fun x T => s(x, a) ∈ T ∧ s(x, b) ∈ T) (π := p ^ 2) (fun x hx => by convert hblock x hx)
  (l := 1 + γ / 2) (by linarith) m
 have htail := tail_upper (p ^ 2) γ #I m (by positivity) hγ0 hγ1 hm
 refine le_trans (le_of_eq ?_) (hu.trans htail)
 refine sum_congr (filter_congr fun S _ => ?_) fun _ _ => rfl
 have : (I.filter fun x => s(x, a) ∈ S ∧ s(x, b) ∈ S) =
   I.filter fun x => s(x, a) ∈ S ∩ B x ∧ s(x, b) ∈ S ∩ B x := by
  refine filter_congr fun x _ => ?_
  simp only [B, mem_inter, mem_insert, mem_singleton, true_or, or_true, and_true]
 rw [this]
 constructor <;> intro h <;> refine le_trans h (le_of_eq ?_) <;> congr 1 <;> ext x <;>
  simp only [mem_filter]
end DPKLR
namespace DPPath
open Finset
variable {α : Type*} [Fintype α] [DecidableEq α]
theorem card_label_class (z : ℕ) (j : Fin (z + 1)) (T : Finset α) :
  #((univ : Finset (α → Fin (z + 1))).filter fun ℓ => univ.filter (fun x => ℓ x = j) = T) =
   z ^ (Fintype.card α - #T) := by
 classical
 have hset : (univ : Finset (α → Fin (z + 1))).filter (fun ℓ => univ.filter (fun x => ℓ x = j) = T) =
   Fintype.piFinset fun x => if x ∈ T then {j} else univ.erase j := by
  ext ℓ
  simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
  constructor
  · intro h x
    by_cases hx : x ∈ T
    · rw [if_pos hx]
      have : x ∈ univ.filter (fun x => ℓ x = j) := h ▸ hx
      exact mem_singleton.mpr (mem_filter.mp this).2
    · rw [if_neg hx]
      refine mem_erase.mpr ⟨fun hj => hx ?_, mem_univ _⟩
      rw [← h]; exact mem_filter.mpr ⟨mem_univ _, hj⟩
  · intro h
    ext x
    simp only [mem_filter, mem_univ, true_and]
    have hx := h x
    by_cases hxT : x ∈ T
    · rw [if_pos hxT] at hx; exact ⟨fun _ => hxT, fun _ => mem_singleton.mp hx⟩
    · rw [if_neg hxT] at hx
      exact ⟨fun hj => absurd hj (mem_erase.mp hx).1, fun h' => absurd h' hxT⟩
 rw [hset, Fintype.card_piFinset]
 have : ∀ x, #(if x ∈ T then ({j} : Finset (Fin (z + 1))) else univ.erase j) = if x ∈ T then 1 else z := by
  intro x
  split_ifs
  · exact card_singleton _
  · rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; rfl
 simp_rw [this]
 rw [prod_ite, prod_const_one, one_mul, prod_const]
 congr 1
 rw [filter_not, card_sdiff_of_subset (filter_subset _ _), card_univ]
 congr 1
 rw [filter_mem_eq_inter, univ_inter]
end DPPath
namespace DPPath
open Finset DPChernoff
variable {α : Type*} [Fintype α] [DecidableEq α]
theorem exists_good_labels (z : ℕ) {ι : Type*} (Ev : Finset ι) (lab : ι → Fin (z + 1))
  (Bad : ι → Finset (Finset α))
  (hsum : ∑ e ∈ Ev, ∑ T ∈ Bad e, wt (univ : Finset α) (1 / (z + 1)) T < 1) :
  ∃ ℓ : α → Fin (z + 1), ∀ e ∈ Ev, univ.filter (fun x => ℓ x = lab e) ∉ Bad e := by
 classical
 by_contra hno
 push_neg at hno
 set L := (univ : Finset (α → Fin (z + 1)))
 have hcover : L ⊆ Ev.biUnion fun e => (Bad e).biUnion fun T =>
   L.filter fun ℓ => univ.filter (fun x => ℓ x = lab e) = T := by
  intro ℓ _
  obtain ⟨e, he, hb⟩ := hno ℓ
  exact mem_biUnion.mpr ⟨e, he, mem_biUnion.mpr ⟨_, hb, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩⟩
 have hz : (0 : ℝ) < z + 1 := by positivity
 have hwt : ∀ T : Finset α, ((z : ℝ) ^ (Fintype.card α - #T)) =
   (z + 1 : ℝ) ^ Fintype.card α * wt (univ : Finset α) (1 / (z + 1)) T := by
  intro T
  unfold wt
  have hT : #T ≤ Fintype.card α := card_le_univ T
  have h1 : (1 : ℝ) - 1 / (z + 1) = z / (z + 1) := by field_simp; ring
  rw [h1, div_pow, div_pow, one_pow, card_univ_diff]
  have e : (z + 1 : ℝ) ^ Fintype.card α = (z + 1) ^ #T * (z + 1) ^ (Fintype.card α - #T) := by
   rw [← pow_add]; congr 1; omega
  rw [e]
  first
   | (field_simp; ring)
   | field_simp
 have hcard : (#L : ℝ) ≤ ∑ e ∈ Ev, ∑ T ∈ Bad e, (z : ℝ) ^ (Fintype.card α - #T) := by
  have h1 := card_le_card hcover
  have h2 := card_biUnion_le (s := Ev) (t := fun e => (Bad e).biUnion fun T =>
   L.filter fun ℓ => univ.filter (fun x => ℓ x = lab e) = T)
  have h3 : ∀ e ∈ Ev, #((Bad e).biUnion fun T => L.filter fun ℓ => univ.filter (fun x => ℓ x = lab e) = T) ≤
    ∑ T ∈ Bad e, z ^ (Fintype.card α - #T) := by
   intro e _
   refine card_biUnion_le.trans (le_of_eq (sum_congr rfl fun T _ => ?_))
   exact card_label_class z (lab e) T
  have : #L ≤ ∑ e ∈ Ev, ∑ T ∈ Bad e, z ^ (Fintype.card α - #T) :=
   h1.trans (h2.trans (sum_le_sum h3))
  exact_mod_cast this
 have hL : (#L : ℝ) = (z + 1 : ℝ) ^ Fintype.card α := by
  simp [L, card_univ, Fintype.card_fun, Fintype.card_fin]
 simp_rw [hwt, ← mul_sum] at hcard
 rw [hL] at hcard
 have hpos : (0 : ℝ) < (z + 1 : ℝ) ^ Fintype.card α := pow_pos hz _
 have := mul_lt_mul_of_pos_left hsum hpos
 linarith
end DPPath
namespace DPKLR
open Finset
variable {α : Type*} [DecidableEq α] [LinearOrder α]
def reachC (V : ℕ → Finset α) (E : ℕ → Finset (α × α)) : ℕ → Finset α → Finset α
 | 0, Q => Q
 | j + 1, Q => reachC V E j (nbS (V j) (E j) Q)
theorem SpC_iff_reach (V : ℕ → Finset α) (E : ℕ → Finset (α × α)) (ν : ℝ) :
  ∀ j Q, SpC V E ν j Q ↔ (1 - ν) * #(V 0) ≤ #(reachC V E j Q) := by
 intro j
 induction j with
 | zero => intro Q; rfl
 | succ j ih => intro Q; exact ih _
theorem reach_sub (V : ℕ → Finset α) (E : ℕ → Finset (α × α)) :
  ∀ j, 1 ≤ j → ∀ Q, reachC V E j Q ⊆ V 0 := by
 intro j hj
 induction j with
 | zero => omega
 | succ j ih =>
  intro Q
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · exact filter_subset _ _
  · exact ih hjpos _
theorem reach_path (V : ℕ → Finset α) (E : ℕ → Finset (α × α)) :
  ∀ j (Q : Finset α) a, a ∈ reachC V E j Q →
   ∃ w : ℕ → α, w 0 = a ∧ w j ∈ Q ∧ (∀ i < j, w i ∈ V i ∧ (w i, w (i + 1)) ∈ E i) := by
 intro j
 induction j with
 | zero => intro Q a ha; exact ⟨fun _ => a, rfl, ha, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
 | succ j ih =>
  intro Q a ha
  obtain ⟨w, hw0, hwj, hw⟩ := ih (nbS (V j) (E j) Q) a ha
  obtain ⟨hwjV, b, hbQ, hwb⟩ := mem_filter.mp hwj
  refine ⟨Function.update w (j + 1) b, ?_, by simp [hbQ], fun i hi => ?_⟩
  · rw [Function.update_of_ne (by omega)]; exact hw0
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact hw i hi
    · rw [Function.update_of_ne (by omega), Function.update_self]
      exact ⟨hwjV, hwb⟩
end DPKLR
namespace DPKLR
open Finset DPChernoff DPUpper
variable {N : ℕ}
lemma symE_cycle (V : ℕ → Finset (Fin N)) (L : ℕ)
  (hV : ∀ i ≤ L, ∀ i' ≤ L, i ≠ i' → Disjoint (V i) (V i')) (hL : 2 ≤ L) (P T : Finset (Fin N × Fin N)) (hP : P ⊆ Wlt V L) (hT : T ⊆ V L ×ˢ V 0) :
  symE (P ∪ T) ⊆ Epairs N ∧ #(symE (P ∪ T)) = #P + #T := by
 have hmem : ∀ ab ∈ P ∪ T, ∃ i j, ab.1 ∈ V i ∧ ab.2 ∈ V j ∧
   ((i < L ∧ j = i + 1) ∨ (i = L ∧ j = 0)) := by
  intro ab hab
  rcases mem_union.mp hab with h | h
  · obtain ⟨i, hi, hab'⟩ := mem_biUnion.mp (hP h)
    exact ⟨i, i + 1, (mem_product.mp hab').1, (mem_product.mp hab').2, Or.inl ⟨mem_range.mp hi, rfl⟩⟩
  · exact ⟨L, 0, (mem_product.mp (hT h)).1, (mem_product.mp (hT h)).2, Or.inr ⟨rfl, rfl⟩⟩
 have hidx : ∀ i j x, i ≤ L → j ≤ L → x ∈ V i → x ∈ V j → i = j := by
  intro i j x hiL hjL hi hj
  by_contra hne
  exact Finset.disjoint_left.mp (hV i hiL j hjL hne) hi hj
 have hPT : Disjoint P T := by
  rw [Finset.disjoint_left]
  intro ab h1 h2
  obtain ⟨i, hi, hab⟩ := mem_biUnion.mp (hP h1)
  have hi' := mem_range.mp hi
  have := hidx _ _ _ (by omega) le_rfl (mem_product.mp hab).1 (mem_product.mp (hT h2)).1
  omega
 refine ⟨fun e he => ?_, ?_⟩
 · obtain ⟨ab, hab, rfl⟩ := mem_image.mp he
   obtain ⟨i, j, h1, h2, hij⟩ := hmem ab hab
   refine mem_filter.mpr ⟨Finset.mk_mem_sym2_iff.mpr ⟨mem_univ _, mem_univ _⟩, ?_⟩
   rw [Sym2.mk_isDiag_iff]
   intro h
   rw [h] at h1
   have := hidx _ _ _ (by omega) (by omega) h1 h2
   omega
 · rw [show #P + #T = #(P ∪ T) from (card_union_of_disjoint hPT).symm]
   refine card_image_of_injOn fun ab hab ab' hab' h => ?_
   obtain ⟨i, j, h1, h2, hij⟩ := hmem ab hab
   obtain ⟨i', j', h1', h2', hij'⟩ := hmem ab' hab'
   rcases Sym2.eq_iff.mp h with ⟨e1, e2⟩ | ⟨e1, e2⟩
   · exact Prod.ext e1 e2
   · exfalso
     rw [e1] at h1; rw [e2] at h2
     have a1 := hidx _ _ _ (by omega) (by omega) h1 h2'
     have a2 := hidx _ _ _ (by omega) (by omega) h2 h1'
     omega
open Classical in
lemma badClose_sub {α : Type*} [DecidableEq α] (Vl V0 : Finset α) (R : α → Finset α) (d0 k : ℕ) :
  badClose Vl V0 R d0 k ⊆ (Vl ×ˢ V0).powerset := filter_subset _ _
open Classical in
noncomputable def Rcl (V : ℕ → Finset (Fin N)) (P : Finset (Fin N × Fin N)) (ν : ℝ) (L : ℕ)
  (v : Fin N) : Finset (Fin N) :=
 if SpC V (EP V P) ν L {v} then reachC V (EP V P) L {v} else V 0
open Classical in
noncomputable def closeBad (V : ℕ → Finset (Fin N)) (L : ℕ) (ν : ℝ) (d0 k M : ℕ) :
  Finset (Finset (Sym2 (Fin N))) :=
 (Epairs N).powerset.filter fun S => ∃ P ∈ (Wlt V L).powerset,
  ∃ T ∈ badClose (V L) (V 0) (Rcl V P ν L) d0 k, #T ≤ M ∧ symE (P ∪ T) ⊆ S
set_option maxHeartbeats 2000000 in
open Classical in
theorem closeBad_wt (V : ℕ → Finset (Fin N)) (L : ℕ)
  (hV : ∀ i ≤ L, ∀ i' ≤ L, i ≠ i' → Disjoint (V i) (V i')) (hL : 2 ≤ L) {ν p q : ℝ} (hq0 : 0 < q) (hqp : q ≤ p) (hp1 : p ≤ 1) (hq1 : q < 1)
  (d0 k M m : ℕ) (hm : ν * #(V 0) < m + 1)
  (hbase : ((m.choose d0 : ℕ) : ℝ) * q ^ d0 ≤ 1) :
  ∑ S ∈ closeBad V L ν d0 k M, wt (Epairs N) p S ≤
   (1 + p) ^ #(Wlt V L) * ((p / q) ^ M * ((1 - q) ^ (#(V L) * #(V 0)))⁻¹ *
    (2 ^ #(V L) * (((m.choose d0 : ℕ) : ℝ) * q ^ d0) ^ k)) := by
 set Bc : ℝ := 2 ^ #(V L) * (((m.choose d0 : ℕ) : ℝ) * q ^ d0) ^ k
 set Kf : ℝ := (p / q) ^ M * ((1 - q) ^ (#(V L) * #(V 0)))⁻¹
 have hp0 : 0 ≤ p := hq0.le.trans hqp
 have hpq : 1 ≤ p / q := by rw [le_div_iff₀ hq0]; linarith
 have hq' : 0 < 1 - q := by linarith
 have hKf : 0 ≤ Kf := by positivity
 have hcover : closeBad V L ν d0 k M ⊆ ((Wlt V L).powerset).biUnion fun P =>
   ((badClose (V L) (V 0) (Rcl V P ν L) d0 k).filter fun T => #T ≤ M).biUnion fun T =>
    (Epairs N).powerset.filter fun S => symE (P ∪ T) ⊆ S := by
  intro S hS
  obtain ⟨hSE, P, hP, T, hT, hTM, hsub⟩ := mem_filter.mp hS
  exact mem_biUnion.mpr ⟨P, hP, mem_biUnion.mpr ⟨T, mem_filter.mpr ⟨hT, hTM⟩, mem_filter.mpr ⟨hSE, hsub⟩⟩⟩
 have hU : #(V L ×ˢ V 0) = #(V L) * #(V 0) := card_product _ _
 have hper : ∀ P ∈ (Wlt V L).powerset,
   ∑ T ∈ (badClose (V L) (V 0) (Rcl V P ν L) d0 k).filter (fun T => #T ≤ M),
    ∑ S ∈ (Epairs N).powerset.filter (fun S => symE (P ∪ T) ⊆ S), wt (Epairs N) p S ≤
   p ^ #P * (Kf * Bc) := by
  intro P hP
  have hP' : P ⊆ Wlt V L := mem_powerset.mp hP
  have hTsub : ∀ T ∈ badClose (V L) (V 0) (Rcl V P ν L) d0 k, T ⊆ V L ×ˢ V 0 := fun T hT =>
   mem_powerset.mp (badClose_sub _ _ _ _ _ hT)
  have hev : ∀ T ∈ (badClose (V L) (V 0) (Rcl V P ν L) d0 k).filter (fun T => #T ≤ M),
    ∑ S ∈ (Epairs N).powerset.filter (fun S => symE (P ∪ T) ⊆ S), wt (Epairs N) p S =
     p ^ #P * p ^ #T := by
   intro T hT
   obtain ⟨hsE, hsc⟩ := symE_cycle V L hV hL P T hP' (hTsub T (mem_filter.mp hT).1)
   rw [DPInherit.wt_superset _ _ hsE, hsc, pow_add]
  rw [sum_congr rfl hev, ← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hp0 _)
  have hpT : ∀ T ∈ (badClose (V L) (V 0) (Rcl V P ν L) d0 k).filter (fun T => #T ≤ M),
    p ^ #T ≤ Kf * wt (V L ×ˢ V 0) q T := by
   intro T hT
   have hTM := (mem_filter.mp hT).2
   have h1 : p ^ #T = (p / q) ^ #T * q ^ #T := by rw [← mul_pow, div_mul_cancel₀ _ hq0.ne']
   have h2 : (p / q) ^ #T ≤ (p / q) ^ M := pow_le_pow_right₀ hpq hTM
   have h3 : q ^ #T ≤ ((1 - q) ^ (#(V L) * #(V 0)))⁻¹ * wt (V L ×ˢ V 0) q T := by
    unfold wt
    have hc : #((V L ×ˢ V 0) \ T) ≤ #(V L) * #(V 0) := (card_le_card sdiff_subset).trans hU.le
    have h4 : (1 - q) ^ (#(V L) * #(V 0)) ≤ (1 - q) ^ #((V L ×ˢ V 0) \ T) :=
     pow_le_pow_of_le_one hq'.le (by linarith) hc
    rw [inv_mul_eq_div, le_div_iff₀ (pow_pos hq' _)]
    exact mul_le_mul_of_nonneg_left h4 (pow_nonneg hq0.le _)
   rw [h1]
   calc (p / q) ^ #T * q ^ #T ≤ (p / q) ^ M * (((1 - q) ^ (#(V L) * #(V 0)))⁻¹ * wt (V L ×ˢ V 0) q T) :=
         mul_le_mul h2 h3 (pow_nonneg hq0.le _) (by positivity)
     _ = Kf * wt (V L ×ˢ V 0) q T := by simp only [Kf]; ring
  refine le_trans (sum_le_sum hpT) ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hKf
  refine le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
   fun T _ _ => wt_nonneg hq0.le hq1.le T) ?_
  refine close_wt (V L) (V 0) (Rcl V P ν L) d0 k m hq0.le hq1.le (fun v _ => ?_) hbase
  unfold Rcl
  split_ifs with hsp
  · rw [SpC_iff_reach] at hsp
    have hsub : reachC V (EP V P) L {v} ⊆ V 0 := reach_sub V (EP V P) L (by omega) _
    have : (#(V 0 \ reachC V (EP V P) L {v}) : ℝ) < m + 1 := by
     rw [card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub)]
     linarith
    have : #(V 0 \ reachC V (EP V P) L {v}) < m + 1 := by exact_mod_cast this
    omega
  · simp
 calc ∑ S ∈ closeBad V L ν d0 k M, wt (Epairs N) p S
     ≤ ∑ S ∈ ((Wlt V L).powerset).biUnion (fun P =>
         ((badClose (V L) (V 0) (Rcl V P ν L) d0 k).filter fun T => #T ≤ M).biUnion fun T =>
           (Epairs N).powerset.filter fun S => symE (P ∪ T) ⊆ S), wt (Epairs N) p S :=
       sum_le_sum_of_subset_of_nonneg hcover fun S _ _ => wt_nonneg hp0 hp1 S
   _ ≤ ∑ P ∈ (Wlt V L).powerset, ∑ T ∈ (badClose (V L) (V 0) (Rcl V P ν L) d0 k).filter (fun T => #T ≤ M),
         ∑ S ∈ (Epairs N).powerset.filter (fun S => symE (P ∪ T) ⊆ S), wt (Epairs N) p S := by
       refine (sum_biUnion_le' _ _ _ (wt_nonneg hp0 hp1)).trans (sum_le_sum fun P _ => ?_)
       exact sum_biUnion_le' _ _ _ (wt_nonneg hp0 hp1)
   _ ≤ ∑ P ∈ (Wlt V L).powerset, p ^ #P * (Kf * Bc) := sum_le_sum hper
   _ = (1 + p) ^ #(Wlt V L) * (Kf * Bc) := by
       rw [← sum_mul]
       congr 1
       have := Finset.sum_pow_mul_eq_add_pow p 1 (Wlt V L)
       simpa [add_comm] using this
end DPKLR
namespace DPKLR
open Finset DPChernoff DPUpper
variable {N : ℕ}
def TG (V : ℕ → Finset (Fin N)) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (L : ℕ) :
  Finset (Fin N × Fin N) :=
 (V L ×ˢ V 0).filter fun ab => G.Adj ab.1 ab.2
open Classical in
lemma mem_badClose_of {α : Type*} [DecidableEq α] (Vl V0 : Finset α) (R : α → Finset α) (d0 k : ℕ)
  (T : Finset (α × α)) (hT : T ⊆ Vl ×ˢ V0) (Y : Finset α) (hY : Y ⊆ Vl) (hk : k ≤ #Y)
  (h : ∀ v ∈ Y, d0 ≤ #(outN V0 T v) ∧ Disjoint (outN V0 T v) (R v)) :
  T ∈ badClose Vl V0 R d0 k :=
 mem_filter.mpr ⟨mem_powerset.mpr hT, Y, hY, hk, h⟩
set_option maxHeartbeats 2000000 in
open Classical in
theorem short_cycle (V : ℕ → Finset (Fin N)) (L : ℕ) (S : Finset (Sym2 (Fin N)))
  (hS : S ∈ (Epairs N).powerset) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
  (hG : G ≤ SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin N)))) {ν δ γ ε q : ℝ} (hε : 0 ≤ ε)
  (X : Finset (Fin N)) (dmax d0 k M : ℕ)
  (hexp : ExpC V (EG V G) ν L X 1 dmax γ δ) (hdmax : 1 ≤ dmax)
  (hcl : GKRS.LReg (fun a b => (a, b) ∈ TG V G L) ε q (V L) (V 0))
  (hd0 : (d0 : ℝ) ≤ (1 - ε) * q * #(V 0)) (hεV : ε * #(V 0) ≤ #(V 0))
  (hM : #(TG V G L) ≤ M) (hnot : S ∉ closeBad V L ν d0 k M)
  (hbig : δ * #(V L) + γ * #(V L) + ε * #(V L) + k < #(V L)) :
  ∃ w : ℕ → Fin N, (∀ i ≤ L, w i ∈ V i) ∧ (∀ i < L, G.Adj (w i) (w (i + 1))) ∧ G.Adj (w L) (w 0) := by
 set P := (Wlt V L).filter fun ab => G.Adj ab.1 ab.2
 have hEP : ∀ i < L, EP V P i = EG V G i := by
  intro i hi
  ext ab
  simp only [EP, EG, P, mem_filter]
  constructor
  · rintro ⟨⟨-, h⟩, h'⟩; exact ⟨h', h⟩
  · rintro ⟨h', h⟩; exact ⟨⟨mem_biUnion.mpr ⟨i, mem_range.mpr hi, h'⟩, h⟩, h'⟩
 have hSpEq : SpC V (EP V P) ν L = SpC V (EG V G) ν L := SpC_congr V _ _ ν L hEP
 have hadjS : ∀ a b, G.Adj a b → s(a, b) ∈ S := by
  intro a b h
  have := hG h
  rw [SimpleGraph.fromEdgeSet_adj] at this
  exact this.1
 obtain ⟨hXV, hXc, hXcount⟩ := hexp
 set NS := ((V L \ X).powersetCard 1).filter fun Q => ¬ SpC V (EG V G) ν L Q
 have hNS : (#NS : ℝ) ≤ γ * #(V L) := by
  have := hXcount 1 le_rfl hdmax
  simpa using this
 set LD := (V L).filter fun v => (#((V 0).filter fun a => (v, a) ∈ TG V G L) : ℝ) < (1 - ε) * q * #(V 0)
 have hLD : (#LD : ℝ) ≤ ε * #(V L) := GKRS.lowdeg_left _ hε hcl (V 0) subset_rfl hεV
 set R := Rcl V P ν L
 set Y := (V L).filter fun v => d0 ≤ #(outN (V 0) (TG V G L) v) ∧ Disjoint (outN (V 0) (TG V G L) v) (R v)
 have hY : #Y < k := by
  by_contra hk
  push_neg at hk
  apply hnot
  refine mem_filter.mpr ⟨hS, P, mem_powerset.mpr (filter_subset _ _), TG V G L, ?_, hM, ?_⟩
  · exact mem_badClose_of _ _ _ _ _ _ (filter_subset _ _) Y (filter_subset _ _) hk
     fun v hv => (mem_filter.mp hv).2
  · intro e he
    obtain ⟨ab, hab, rfl⟩ := mem_image.mp he
    rcases mem_union.mp hab with h | h
    · exact hadjS _ _ (mem_filter.mp h).2
    · exact hadjS _ _ (mem_filter.mp h).2
 have hex : ∃ v ∈ V L, v ∉ X ∧ SpC V (EG V G) ν L {v} ∧ v ∉ LD ∧ v ∉ Y := by
  by_contra hno
  push_neg at hno
  have hsub : V L ⊆ X ∪ (NS.biUnion id) ∪ LD ∪ Y := by
   intro v hv
   by_cases hX : v ∈ X
   · exact mem_union_left _ (mem_union_left _ (mem_union_left _ hX))
   by_cases hsp : SpC V (EG V G) ν L {v}
   · by_cases hld : v ∈ LD
     · exact mem_union_left _ (mem_union_right _ hld)
     · exact mem_union_right _ (hno v hv hX hsp hld)
   · refine mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨{v}, ?_, mem_singleton_self _⟩)))
     exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hv, hX⟩),
      card_singleton _⟩, hsp⟩
  have h1 := card_le_card hsub
  have h2 : #(NS.biUnion id) ≤ #NS := by
   refine card_biUnion_le.trans (le_of_eq ?_)
   rw [card_eq_sum_ones]
   exact sum_congr rfl fun Q hQ => (mem_powersetCard.mp (mem_filter.mp hQ).1).2
  have h3 := card_union_le (X ∪ NS.biUnion id ∪ LD) Y
  have h4 := card_union_le (X ∪ NS.biUnion id) LD
  have h5 := card_union_le X (NS.biUnion id)
  have : (#(V L) : ℝ) ≤ #X + #NS + #LD + #Y := by
   have : #(V L) ≤ #X + #NS + #LD + #Y := by omega
   exact_mod_cast this
  have hYk : (#Y : ℝ) < k := by exact_mod_cast hY
  linarith
 obtain ⟨v, hvV, -, hvsp, hvLD, hvY⟩ := hex
 have hdeg : d0 ≤ #(outN (V 0) (TG V G L) v) := by
  have : ¬ (#((V 0).filter fun a => (v, a) ∈ TG V G L) : ℝ) < (1 - ε) * q * #(V 0) := fun h =>
   hvLD (mem_filter.mpr ⟨hvV, h⟩)
  push_neg at this
  have : (d0 : ℝ) ≤ #(outN (V 0) (TG V G L) v) := hd0.trans this
  exact_mod_cast this
 have hnd : ¬ Disjoint (outN (V 0) (TG V G L) v) (R v) := fun h => hvY (mem_filter.mpr ⟨hvV, hdeg, h⟩)
 rw [Finset.not_disjoint_iff] at hnd
 obtain ⟨a, haout, haR⟩ := hnd
 have hRv : R v = reachC V (EP V P) L {v} := by
  simp only [R, Rcl]; rw [if_pos (by rw [hSpEq]; exact hvsp)]
 rw [hRv] at haR
 obtain ⟨w, hw0, hwL, hw⟩ := reach_path V (EP V P) L {v} a haR
 have hwL' : w L = v := mem_singleton.mp hwL
 refine ⟨w, fun i hi => ?_, fun i hi => ?_, ?_⟩
 · rcases Nat.lt_or_ge i L with h | h
   · exact (hw i h).1
   · obtain rfl : i = L := by omega
     rw [hwL']; exact hvV
 · have := (hw i hi).2
   rw [hEP i hi] at this
   exact (mem_filter.mp this).2
 · rw [hwL', hw0]
   exact (mem_filter.mp (mem_filter.mp haout).2).2
end DPKLR
namespace DPPath
open Finset
variable {α : Type*} [DecidableEq α]
theorem glue_cycle (G : SimpleGraph α) (D : ℕ → Finset α) (t L : ℕ) (hL : 1 ≤ L) (htL : 2 * L + 1 ≤ t)
  (hspec : ∀ r < t, ∀ r' < t, r ≠ r' → (r ≤ L ∨ t - L ≤ r) → Disjoint (D r) (D r'))
  (fw mid bw : ℕ → α)
  (hfw0 : fw 0 = bw 0) (hfwD : ∀ r ≤ L, fw r ∈ D r) (hfwA : ∀ r < L, G.Adj (fw r) (fw (r + 1)))
  (hmid0 : mid 0 = fw L) (hmidm : mid (t - 2 * L) = bw L)
  (hmidD : ∀ k ≤ t - 2 * L, mid k ∈ D (L + k))
  (hmidA : ∀ k < t - 2 * L, G.Adj (mid k) (mid (k + 1)))
  (hmidI : ∀ a ≤ t - 2 * L, ∀ b ≤ t - 2 * L, mid a = mid b → a = b)
  (hbwD : ∀ r, 1 ≤ r → r ≤ L → bw r ∈ D (t - r)) (hbwA : ∀ r < L, G.Adj (bw (r + 1)) (bw r)) :
  ∃ f : ℕ → α, (∀ r < t, f r ∈ D r) ∧ (∀ r, r + 1 < t → G.Adj (f r) (f (r + 1))) ∧
   G.Adj (f (t - 1)) (f 0) ∧ (∀ r < t, ∀ r' < t, f r = f r' → r = r') := by
 set f : ℕ → α := fun r => if r ≤ L then fw r else if r ≤ t - L then mid (r - L) else bw (t - r)
 have hf1 : ∀ r ≤ L, f r = fw r := fun r hr => by simp [f, hr]
 have hf2 : ∀ r, L ≤ r → r ≤ t - L → f r = mid (r - L) := by
  intro r h1 h2
  by_cases h : r ≤ L
  · have : r = L := by omega
    subst this; simp [f, hmid0]
  · simp [f, h, h2]
 have hf3 : ∀ r, t - L ≤ r → r ≤ t → f r = bw (t - r) := by
  intro r h1 h2
  by_cases h : r ≤ L
  · omega
  by_cases h' : r ≤ t - L
  · have : r = t - L := by omega
    subst this
    simp only [f, h, h', if_false, if_true]
    rw [show t - L - L = t - 2 * L by omega, hmidm, show t - (t - L) = L by omega]
  · simp [f, h, h']
 have hD : ∀ r < t, f r ∈ D r := by
  intro r hr
  by_cases h1 : r ≤ L
  · rw [hf1 r h1]; exact hfwD r h1
  by_cases h2 : r ≤ t - L
  · rw [hf2 r (by omega) h2]
    have := hmidD (r - L) (by omega)
    rwa [show L + (r - L) = r by omega] at this
  · rw [hf3 r (by omega) hr.le]
    have := hbwD (t - r) (by omega) (by omega)
    rwa [show t - (t - r) = r by omega] at this
 refine ⟨f, hD, ?_, ?_, ?_⟩
 · intro r hr
   by_cases h1 : r + 1 ≤ L
   · rw [hf1 r (by omega), hf1 (r + 1) h1]; exact hfwA r (by omega)
   by_cases h2 : r + 1 ≤ t - L
   · rw [hf2 r (by omega) (by omega), hf2 (r + 1) (by omega) h2,
      show r + 1 - L = (r - L) + 1 by omega]
     exact hmidA (r - L) (by omega)
   · rw [hf3 r (by omega) (by omega), hf3 (r + 1) (by omega) (by omega),
      show t - r = (t - (r + 1)) + 1 by omega]
     exact hbwA (t - (r + 1)) (by omega)
 · rw [hf3 (t - 1) (by omega) (by omega), hf1 0 (by omega), show t - (t - 1) = 0 + 1 by omega, hfw0]
   exact hbwA 0 hL
 · intro r hr r' hr' heq
   by_contra hne
   by_cases hs : r ≤ L ∨ t - L ≤ r
   · exact Finset.disjoint_left.mp (hspec r hr r' hr' hne hs) (hD r hr) (heq ▸ hD r' hr')
   by_cases hs' : r' ≤ L ∨ t - L ≤ r'
   · exact Finset.disjoint_left.mp (hspec r' hr' r hr (Ne.symm hne) hs') (hD r' hr') (heq ▸ hD r hr)
   push_neg at hs hs'
   rw [hf2 r (by omega) (by omega), hf2 r' (by omega) (by omega)] at heq
   have := hmidI (r - L) (by omega) (r' - L) (by omega) heq
   omega
end DPPath
namespace DPPath
open Finset DPChernoff
variable {α : Type*} [Fintype α] [DecidableEq α]
theorem good_buckets (z : ℕ) {ι : Type*} [DecidableEq ι] (Ev : Finset ι) (A : ι → Finset α)
  {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (a0 : ℝ) (hA : ∀ e ∈ Ev, a0 ≤ #(A e))
  (hsum : (z + 1) * #Ev * Real.exp (-(γ ^ 2 * (1 / (z + 1)) * a0 / 4)) < 1) :
  ∃ ℓ : α → Fin (z + 1), ∀ e ∈ Ev, ∀ j : Fin (z + 1),
   (1 - γ) * (1 / (z + 1)) * #(A e) < #((A e).filter fun x => ℓ x = j) := by
 classical
 set p : ℝ := 1 / (z + 1)
 have hp0 : 0 ≤ p := by positivity
 have hp1 : p ≤ 1 := by
  simp only [p]; rw [div_le_one (by positivity)]; have : (0 : ℝ) ≤ z := Nat.cast_nonneg z; linarith
 set k : ι → ℕ := fun e => ⌊(1 - γ) * p * #(A e)⌋₊
 set Bad : ι × Fin (z + 1) → Finset (Finset α) := fun ej =>
  (univ : Finset α).powerset.filter fun T => #(T ∩ A ej.1) ≤ k ej.1
 have hbound : ∀ ej ∈ Ev ×ˢ (univ : Finset (Fin (z + 1))),
   ∑ T ∈ Bad ej, wt (univ : Finset α) p T ≤ Real.exp (-(γ ^ 2 * p * a0 / 4)) := by
  intro ej hej
  have he := (mem_product.mp hej).1
  have h1 := markov_lower (univ : Finset α) (A ej.1) (subset_univ _) hp0 hp1
   (l := 1 - γ / 2) (by linarith) (by linarith) (k ej.1)
  have hk : (k ej.1 : ℝ) ≤ (1 - γ) * p * #(A ej.1) := Nat.floor_le (by
   have : 0 ≤ 1 - γ := by linarith
   positivity)
  have h2 := tail_lower p γ #(A ej.1) (k ej.1) hp0 hp1 hγ0 hγ1 hk
  have h3 : Real.exp (-(γ ^ 2 * p * #(A ej.1) / 4)) ≤ Real.exp (-(γ ^ 2 * p * a0 / 4)) := by
   apply Real.exp_le_exp.mpr
   have := hA ej.1 he
   have : 0 ≤ γ ^ 2 * p := by positivity
   nlinarith
  exact h1.trans (h2.trans h3)
 have htot : ∑ ej ∈ Ev ×ˢ (univ : Finset (Fin (z + 1))), ∑ T ∈ Bad ej, wt (univ : Finset α) (1 / (z + 1)) T < 1 := by
  refine lt_of_le_of_lt (sum_le_sum hbound) ?_
  rw [sum_const, card_product, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  calc (#Ev * (z + 1) : ℝ) * Real.exp (-(γ ^ 2 * p * a0 / 4))
      = (z + 1) * #Ev * Real.exp (-(γ ^ 2 * (1 / (z + 1)) * a0 / 4)) := by ring
    _ < 1 := hsum
 obtain ⟨ℓ, hℓ⟩ := exists_good_labels z (Ev ×ˢ univ) (fun ej => ej.2) Bad htot
 refine ⟨ℓ, fun e he j => ?_⟩
 have h := hℓ (e, j) (mem_product.mpr ⟨he, mem_univ _⟩)
 have hnot : ¬ #(univ.filter (fun x => ℓ x = j) ∩ A e) ≤ k e := fun hc =>
  h (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), hc⟩)
 push_neg at hnot
 have heq : univ.filter (fun x => ℓ x = j) ∩ A e = (A e).filter fun x => ℓ x = j := by
  ext x; simp [and_comm]
 rw [heq] at hnot
 have : ((k e + 1 : ℕ) : ℝ) ≤ #((A e).filter fun x => ℓ x = j) := by exact_mod_cast hnot
 have hlt := Nat.lt_floor_add_one ((1 - γ) * p * #(A e))
 push_cast at this
 linarith
end DPPath
namespace DPPath
open Finset
variable {α : Type*} [DecidableEq α]
theorem disjoint_sublists (n x : ℕ) (S : ℕ → Finset α) (hS : ∀ i < n, n * x ≤ #(S i)) :
  ∃ T : ℕ → Finset α, (∀ i < n, T i ⊆ S i ∧ #(T i) = x) ∧
   ∀ i < n, ∀ j < n, i ≠ j → Disjoint (T i) (T j) := by
 have key : ∀ k ≤ n, ∃ T : ℕ → Finset α, (∀ i < k, T i ⊆ S i ∧ #(T i) = x) ∧
   ∀ i < k, ∀ j < k, i ≠ j → Disjoint (T i) (T j) := by
  intro k
  induction k with
  | zero => intro _; exact ⟨fun _ => ∅, fun i hi => absurd hi (Nat.not_lt_zero _), fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ k ih =>
   intro hk
   obtain ⟨T, hT, hTd⟩ := ih (by omega)
   set U := (range k).biUnion T
   have hU : #U ≤ k * x := by
    refine card_biUnion_le.trans (le_of_eq ?_)
    rw [sum_congr rfl fun i hi => (hT i (mem_range.mp hi)).2, sum_const, card_range, smul_eq_mul]
   have hroom : x ≤ #(S k \ U) := by
    have h1 := hS k (by omega)
    have h2 : #(S k) ≤ #(S k \ U) + #U := by
     have := card_sdiff_add_card_inter (S k) U
     have := card_le_card (inter_subset_right (s₁ := S k) (s₂ := U))
     omega
    have : k * x + x ≤ n * x := by nlinarith
    omega
   obtain ⟨Tk, hTk, hTkc⟩ := exists_subset_card_eq hroom
   refine ⟨Function.update T k Tk, fun i hi => ?_, fun i hi j hj hij => ?_⟩
   · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
     · rw [Function.update_of_ne (by omega)]; exact hT i hi
     · rw [Function.update_self]; exact ⟨hTk.trans sdiff_subset, hTkc⟩
   · have hdk : ∀ i < k, Disjoint (T i) Tk := by
      intro i hi
      rw [Finset.disjoint_left]
      intro y hy hy'
      exact (mem_sdiff.mp (hTk hy')).2 (mem_biUnion.mpr ⟨i, mem_range.mpr hi, hy⟩)
     rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl <;>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
     · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
       exact hTd i hi' j hj' hij
     · rw [Function.update_of_ne (by omega), Function.update_self]; exact hdk i hi'
     · rw [Function.update_self, Function.update_of_ne (by omega)]; exact (hdk j hj').symm
     · exact absurd rfl hij
 exact key n le_rfl
end DPPath
namespace DPList
open Finset
variable {α : Type*} [DecidableEq α]
theorem to_fin_cycle (G : SimpleGraph α) (t : ℕ) [NeZero t] (S : Fin t → Finset α) (f : ℕ → α)
  (hS : ∀ r : Fin t, f r.val ∈ S r) (hA : ∀ r, r + 1 < t → G.Adj (f r) (f (r + 1)))
  (hC : G.Adj (f (t - 1)) (f 0)) (hI : ∀ r < t, ∀ r' < t, f r = f r' → r = r') :
  ∃ g : Fin t ↪ α, (∀ r, g r ∈ S r) ∧ ∀ r, G.Adj (g r) (g (r + 1)) := by
 refine ⟨⟨fun r => f r.val, fun r r' h => Fin.ext (hI r.val r.isLt r'.val r'.isLt h)⟩, hS, fun r => ?_⟩
 show G.Adj (f r.val) (f (r + 1).val)
 have hv : ((r + 1 : Fin t) : ℕ) = (r.val + 1) % t := by
  rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]
 rw [hv]
 by_cases hlt : r.val + 1 < t
 · rw [Nat.mod_eq_of_lt hlt]; exact hA r.val hlt
 · have heq : r.val + 1 = t := by have := r.isLt; omega
   rw [heq, Nat.mod_self, show r.val = t - 1 by omega]
   exact hC
end DPList
namespace DPPath
open Finset
variable {α : Type*} [DecidableEq α]
theorem disjoint_sublists_on (x : ℕ) (S : ℕ → Finset α) :
  ∀ P : Finset ℕ, (∀ i ∈ P, #P * x ≤ #(S i)) →
   ∃ T : ℕ → Finset α, (∀ i ∈ P, T i ⊆ S i ∧ #(T i) = x) ∧
    ∀ i ∈ P, ∀ j ∈ P, i ≠ j → Disjoint (T i) (T j) := by
 intro P
 induction P using Finset.induction_on with
 | empty => intro _; exact ⟨fun _ => ∅, by simp, by simp⟩
 | insert a P ha ih =>
  intro hS
  obtain ⟨T, hT, hTd⟩ := ih fun i hi => le_trans (Nat.mul_le_mul_right _ (card_le_card (subset_insert _ _)))
   (hS i (mem_insert_of_mem hi))
  set U := P.biUnion T
  have hU : #U ≤ #P * x := by
   refine card_biUnion_le.trans (le_of_eq ?_)
   rw [sum_congr rfl fun i hi => (hT i hi).2, sum_const, smul_eq_mul]
  have hroom : x ≤ #(S a \ U) := by
   have h1 := hS a (mem_insert_self _ _)
   rw [card_insert_of_notMem ha] at h1
   have h2 : #(S a) ≤ #(S a \ U) + #U := by
    have := card_sdiff_add_card_inter (S a) U
    have := card_le_card (inter_subset_right (s₁ := S a) (s₂ := U))
    omega
   have : (#P + 1) * x = #P * x + x := by ring
   omega
  obtain ⟨Ta, hTa, hTac⟩ := exists_subset_card_eq hroom
  refine ⟨Function.update T a Ta, fun i hi => ?_, fun i hi j hj hij => ?_⟩
  · rcases mem_insert.mp hi with rfl | hi'
    · rw [Function.update_self]; exact ⟨hTa.trans sdiff_subset, hTac⟩
    · rw [Function.update_of_ne (by rintro rfl; exact ha hi')]; exact hT i hi'
  · have hda : ∀ i ∈ P, Disjoint (T i) Ta := by
     intro i hi
     rw [Finset.disjoint_left]
     intro y hy hy'
     exact (mem_sdiff.mp (hTa hy')).2 (mem_biUnion.mpr ⟨i, hi, hy⟩)
    rcases mem_insert.mp hi with rfl | hi' <;> rcases mem_insert.mp hj with rfl | hj'
    · exact absurd rfl hij
    · rw [Function.update_self, Function.update_of_ne (by rintro rfl; exact ha hj')]; exact (hda j hj').symm
    · rw [Function.update_of_ne (by rintro rfl; exact ha hi'), Function.update_self]; exact hda i hi'
    · rw [Function.update_of_ne (by rintro rfl; exact ha hi'), Function.update_of_ne (by rintro rfl; exact ha hj')]
      exact hTd i hi' j hj' hij
end DPPath
namespace DPList
open Finset
variable {α : Type*} [DecidableEq α]
set_option maxHeartbeats 4000000 in
open Classical in
theorem list_long (G : SimpleGraph α) (t x L : ℕ) (hL : 1 ≤ L) (htL : 2 * L + 1 ≤ t)
  (S : ℕ → Finset α) (hbig : ∀ r < t, (2 * L + 2) * x ≤ #(S r)) (GoodP : Finset α → Finset α → Prop)
  {β ν : ℝ} (hβ : 2 * β * x < x)
  (hI1 : ∀ r < t, ∀ A ⊆ S r, ∀ B ⊆ S ((r + 1) % t), #A = x → #B = x → GoodP A B ∧ GoodP B A)
  (hI2 : ∀ C : ℕ → Finset α, (∀ j ≤ L, #(C j) = x) → (∀ i ≤ L, ∀ j ≤ L, i ≠ j → Disjoint (C i) (C j)) →
   (∀ j < L, GoodP (C j) (C (j + 1))) →
   ∃ X ⊆ C L, (#X : ℝ) ≤ β * x ∧ ∀ v ∈ C L \ X, ∃ R ⊆ C 0, (1 - ν) * x ≤ #R ∧
    ∀ a ∈ R, ∃ w : ℕ → α, w L = v ∧ w 0 = a ∧ (∀ j ≤ L, w j ∈ C j) ∧ ∀ j < L, G.Adj (w j) (w (j + 1)))
  (hI5 : ∀ (A B : Finset α) (M : ℕ → Finset α), A ⊆ S L → (1 - ν) * x ≤ #A → B ⊆ S (t - L) →
   (1 - ν) * x ≤ #B → (∀ k, 0 < k → k < t - 2 * L → M k ⊆ S (L + k) ∧ #(M k) = x) →
   ∃ mid : ℕ → α, mid 0 ∈ A ∧ mid (t - 2 * L) ∈ B ∧ (∀ k, 0 < k → k < t - 2 * L → mid k ∈ M k) ∧
    (∀ k < t - 2 * L, G.Adj (mid k) (mid (k + 1))) ∧
    ∀ a ≤ t - 2 * L, ∀ b ≤ t - 2 * L, mid a = mid b → a = b) :
  ∃ f : ℕ → α, (∀ r < t, f r ∈ S r) ∧ (∀ r, r + 1 < t → G.Adj (f r) (f (r + 1))) ∧
   G.Adj (f (t - 1)) (f 0) ∧ (∀ r < t, ∀ r' < t, f r = f r' → r = r') := by
 set P : Finset ℕ := range (L + 1) ∪ Ico (t - L) t
 have hPcard : #P ≤ 2 * L + 1 := by
  refine (card_union_le _ _).trans ?_
  rw [card_range, Nat.card_Ico]; omega
 have hmemP : ∀ r, r ∈ P ↔ r ≤ L ∨ (t - L ≤ r ∧ r < t) := by
  intro r; simp only [P, mem_union, mem_range, mem_Ico]; omega
 obtain ⟨T, hT, hTd⟩ := DPPath.disjoint_sublists_on x S P fun i hi => by
  have hit : i < t := by rcases (hmemP i).mp hi with h | h <;> omega
  exact le_trans (Nat.mul_le_mul_right _ (by omega)) (hbig i hit)
 set U := P.biUnion T
 have hU : #U ≤ (2 * L + 1) * x := by
  refine card_biUnion_le.trans ?_
  rw [sum_congr rfl fun i hi => (hT i hi).2, sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right _ hPcard
 have hMex : ∀ r < t, ∃ Mr ⊆ S r \ U, #Mr = x := by
  intro r hr
  refine exists_subset_card_eq ?_
  have h1 := hbig r hr
  have h2 : #(S r) ≤ #(S r \ U) + #U := by
   have := card_sdiff_add_card_inter (S r) U
   have := card_le_card (inter_subset_right (s₁ := S r) (s₂ := U))
   omega
  have : (2 * L + 2) * x = (2 * L + 1) * x + x := by ring
  omega
 set M' : ℕ → Finset α := fun r => if h : r < t then (hMex r h).choose else ∅
 have hM' : ∀ r < t, M' r ⊆ S r \ U ∧ #(M' r) = x := by
  intro r hr; simp only [M', dif_pos hr]; exact (hMex r hr).choose_spec
 set D : ℕ → Finset α := fun r => if r ∈ P then T r else M' r
 set CF : ℕ → Finset α := fun j => T (L - j)
 set CB : ℕ → Finset α := fun j => if j < L then T (t - L + j) else T 0
 have hP0 : 0 ∈ P := (hmemP 0).mpr (Or.inl (Nat.zero_le _))
 have hCF : ∀ j ≤ L, L - j ∈ P := fun j hj => (hmemP _).mpr (Or.inl (by omega))
 have hCBP : ∀ j < L, t - L + j ∈ P := fun j hj => (hmemP _).mpr (Or.inr ⟨by omega, by omega⟩)
 obtain ⟨XF, hXF, hXFc, hXFr⟩ := hI2 CF (fun j hj => (hT _ (hCF j hj)).2)
  (fun i hi j hj hij => hTd _ (hCF i hi) _ (hCF j hj) (by omega)) (fun j hj => by
   have hr : L - (j + 1) < t := by omega
   have hmod : (L - (j + 1) + 1) % t = L - j := by rw [Nat.mod_eq_of_lt (by omega)]; omega
   have := hI1 (L - (j + 1)) hr (T (L - (j + 1))) (hT _ (hCF (j + 1) hj)).1 (T (L - j))
    (by rw [hmod]; exact (hT _ (hCF j hj.le)).1) (hT _ (hCF (j + 1) hj)).2 (hT _ (hCF j hj.le)).2
   exact this.2)
 obtain ⟨XB, hXB, hXBc, hXBr⟩ := hI2 CB
  (fun j hj => by
   simp only [CB]; split_ifs with h
   · exact (hT _ (hCBP j h)).2
   · exact (hT _ hP0).2)
  (fun i hi j hj hij => by
   simp only [CB]
   split_ifs with h1 h2 h2
   · exact hTd _ (hCBP i h1) _ (hCBP j h2) (by omega)
   · exact hTd _ (hCBP i h1) _ hP0 (by omega)
   · exact hTd _ hP0 _ (hCBP j h2) (by omega)
   · omega)
  (fun j hj => by
   simp only [CB]
   by_cases hj1 : j + 1 < L
   · rw [if_pos (by omega : j < L), if_pos hj1]
     have hr : t - L + j < t := by omega
     have hmod : (t - L + j + 1) % t = t - L + (j + 1) := by rw [Nat.mod_eq_of_lt (by omega)]; omega
     exact (hI1 _ hr _ (hT _ (hCBP j (by omega))).1 _ (by rw [hmod]; exact (hT _ (hCBP (j + 1) hj1)).1)
      (hT _ (hCBP j (by omega))).2 (hT _ (hCBP (j + 1) hj1)).2).1
   · rw [if_pos (by omega : j < L), if_neg hj1]
     have hr : t - L + j < t := by omega
     have hmod : (t - L + j + 1) % t = 0 := by rw [show t - L + j + 1 = t by omega, Nat.mod_self]
     exact (hI1 _ hr _ (hT _ (hCBP j (by omega))).1 _ (by rw [hmod]; exact (hT _ hP0).1)
      (hT _ (hCBP j (by omega))).2 (hT _ hP0).2).1)
 have hCFL : CF L = T 0 := by simp [CF]
 have hCBL : CB L = T 0 := by simp [CB]
 have hv : ∃ v ∈ T 0, v ∉ XF ∧ v ∉ XB := by
  by_contra hno
  push_neg at hno
  have hsub : T 0 ⊆ XF ∪ XB := fun v hv => by
   by_cases h : v ∈ XF
   · exact mem_union_left _ h
   · exact mem_union_right _ (hno v hv h)
  have h1 := (card_le_card hsub).trans (card_union_le _ _)
  have h2 : (#(T 0) : ℝ) = x := by exact_mod_cast (hT 0 hP0).2
  have : (#(T 0) : ℝ) ≤ #XF + #XB := by exact_mod_cast h1
  linarith
 obtain ⟨v, hvT, hvF, hvB⟩ := hv
 obtain ⟨RF, hRF, hRFc, hRFp⟩ := hXFr v (mem_sdiff.mpr ⟨hCFL ▸ hvT, hvF⟩)
 obtain ⟨RB, hRB, hRBc, hRBp⟩ := hXBr v (mem_sdiff.mpr ⟨hCBL ▸ hvT, hvB⟩)
 have hCF0 : CF 0 = T L := by simp [CF]
 have hCB0 : CB 0 = T (t - L) := by simp only [CB, if_pos (show 0 < L by omega), add_zero]
 rw [hCF0] at hRF; rw [hCB0] at hRB
 set Mk : ℕ → Finset α := fun k => M' (L + k)
 obtain ⟨mid, hm0, hmm, hmk, hmA, hmI⟩ := hI5 RF RB Mk (hRF.trans (hT L ((hmemP L).mpr (Or.inl le_rfl))).1)
  hRFc (hRB.trans (hT _ ((hmemP _).mpr (Or.inr ⟨le_rfl, by omega⟩))).1) hRBc
  (fun k hk1 hk2 => ⟨(hM' (L + k) (by omega)).1.trans sdiff_subset, (hM' (L + k) (by omega)).2⟩)
 obtain ⟨w, hwL, hw0, hwC, hwA⟩ := hRFp (mid 0) hm0
 obtain ⟨w', hw'L, hw'0, hw'C, hw'A⟩ := hRBp (mid (t - 2 * L)) hmm
 have hDP : ∀ r ∈ P, D r = T r := fun r hr => by simp [D, hr]
 have hDnP : ∀ r, r ∉ P → D r = M' r := fun r hr => by simp [D, hr]
 obtain ⟨f, hfD, hfA, hfC, hfI⟩ := DPPath.glue_cycle G D t L hL htL
  (fun r hr r' hr' hne hs => by
   have hrP : r ∈ P := (hmemP r).mpr (by omega)
   rw [hDP r hrP]
   by_cases hr'P : r' ∈ P
   · rw [hDP r' hr'P]; exact hTd r hrP r' hr'P hne
   · rw [hDnP r' hr'P]
     refine disjoint_of_subset_right (hM' r' hr').1 ?_
     rw [Finset.disjoint_left]
     intro y hy hy'
     exact (mem_sdiff.mp hy').2 (mem_biUnion.mpr ⟨r, hrP, hy⟩))
  (fun r => w (L - r)) mid (fun r => w' (L - r))
  (by simp [hwL, hw'L])
  (fun r hr => by
   have hrP : r ∈ P := (hmemP r).mpr (Or.inl hr)
   rw [hDP r hrP]
   have := hwC (L - r) (by omega)
   simp only [CF, show L - (L - r) = r by omega] at this
   exact this)
  (fun r hr => by
   have := hwA (L - (r + 1)) (by omega)
   rw [show L - (r + 1) + 1 = L - r by omega] at this
   exact this.symm)
  (by simp [hw0])
  (by simp [hw'0])
  (fun k hk => by
   rcases Nat.eq_zero_or_pos k with rfl | hk0
   · rw [add_zero, hDP L ((hmemP L).mpr (Or.inl le_rfl))]; exact hRF hm0
   rcases Nat.lt_or_ge k (t - 2 * L) with hk' | hk'
   · have hnP : L + k ∉ P := fun h => by rcases (hmemP _).mp h with h | h <;> omega
     rw [hDnP _ hnP]; exact hmk k hk0 hk'
   · obtain rfl : k = t - 2 * L := by omega
     rw [show L + (t - 2 * L) = t - L by omega, hDP _ ((hmemP _).mpr (Or.inr ⟨le_rfl, by omega⟩))]
     exact hRB hmm)
  hmA hmI
  (fun r hr1 hr => by
   have hrP : t - r ∈ P := (hmemP _).mpr (Or.inr ⟨by omega, by omega⟩)
   rw [hDP _ hrP]
   have := hw'C (L - r) (by omega)
   simp only [CB, show L - r < L by omega, if_true, show t - L + (L - r) = t - r by omega] at this
   exact this)
  (fun r hr => by
   have := hw'A (L - (r + 1)) (by omega)
   rw [show L - (r + 1) + 1 = L - r by omega] at this
   exact this)
 refine ⟨f, fun r hr => ?_, hfA, hfC, hfI⟩
 have := hfD r hr
 by_cases hrP : r ∈ P
 · rw [hDP r hrP] at this; exact (hT r hrP).1 this
 · rw [hDnP r hrP] at this; exact (mem_sdiff.mp ((hM' r hr).1 this)).1
end DPList
namespace DPPath
open Finset
variable {α : Type*} [Fintype α] [DecidableEq α]
set_option maxHeartbeats 4000000 in
open Classical in
theorem mid_path (G : SimpleGraph α) [DecidableRel G.Adj] (cn : α → α → Finset α) (m : ℕ)
  (N : ℕ → Finset α) (s : ℕ → α) {ε q γ : ℝ} (hε : 0 ≤ ε) (hq : 0 ≤ q) (hε3 : 3 * ε ≤ 1)
  (hhalf : 1 / 2 ≤ (1 - ε) * (1 - 2 * ε)) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
  (hreg : ∀ k < m, GKRS.LReg G.Adj ε q (N k) (N (k + 1)) ∧ GKRS.LReg G.Adj ε q (N (k + 1)) (N k))
  (a0 : ℝ) (ha0 : ∀ k ≤ m, a0 ≤ q * #(N k) / 2) (ha00 : a0 ≤ (1 - 2 * ε) * #(N 0)) (ha0p : 0 < a0)
  (z Δ : ℕ) (U1 L1 Fmax : ℝ)
  (hbuck : (z + 1) * (#(univ : Finset (Option (Fin (m + 1) × α))) : ℝ) *
   Real.exp (-(γ ^ 2 * (1 / (z + 1)) * a0 / 4)) < 1)
  (hcn : ∀ k, 1 ≤ k → k < m + 1 → ∀ y ∈ N (k - 1), ∀ x ∈ N k, G.Adj y x → x ∈ cn y (s k))
  (hU1 : ∀ k, 1 ≤ k → k < m + 1 → ∀ y ∈ N (k - 1), (#(cn y (s k)) : ℝ) ≤ U1)
  (hL1 : ∀ F : Finset (α × α), (#F : ℝ) ≤ Fmax →
   (∀ e ∈ F, e.1 ≠ e.2) → (∀ e ∈ F, ∀ e' ∈ F, e ≠ e' →
    e.1 ≠ e'.1 ∧ e.1 ≠ e'.2 ∧ e.2 ≠ e'.1 ∧ e.2 ≠ e'.2) →
   L1 * #F ≤ #(F.biUnion fun e => cn e.1 e.2))
  (hmult : ∀ x, #((range (m + 1)).filter (s · = x)) ≤ Δ)
  (hsN : ∀ k, 1 ≤ k → k < m + 1 → s k ∉ N (k - 1))
  (hD1 : 1 ≤ (1 - γ) * (1 / (z + 1)) * a0)
  (hgap : U1 - L1 ≤ (1 - γ) * (1 / (z + 1)) * a0 / 2)
  (hr : 2 * (2 * Δ + 2) / ((1 - γ) * (1 / (z + 1)) * a0) ≤ 1)
  (hFmax : ((m + 1 : ℕ) : ℝ) + (1 - γ) * (1 / (z + 1)) * a0 / 2 ≤ Fmax * ((1 - γ) * (1 / (z + 1)) * a0) / 2)
  (hF0 : 0 ≤ Fmax)
  (hz : ((m + 1 : ℕ) : ℝ) * (2 * (2 * Δ + 2) / ((1 - γ) * (1 / (z + 1)) * a0)) ^ z < 1) :
  ∃ mid : ℕ → α, (∀ k ≤ m, mid k ∈ N k) ∧ (∀ k < m, G.Adj (mid k) (mid (k + 1))) ∧
   ∀ a ≤ m, ∀ b ≤ m, mid a = mid b → a = b := by
 set Dd := (1 - γ) * (1 / (z + 1)) * a0
 set H : SimpleGraph (Fin (m + 1)) := SimpleGraph.fromRel fun i j => i.val + 1 = j.val
 have hHadj : ∀ i j : Fin (m + 1), H.Adj i j ↔ i ≠ j ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val) := by
  intro i j; simp [H, SimpleGraph.fromRel_adj]
 have hΔ : ∀ i, #(univ.filter (H.Adj i)) ≤ 2 := by
  intro i
  have hsub : univ.filter (H.Adj i) ⊆ (univ.filter fun j : Fin (m + 1) => j.val = i.val + 1) ∪
    (univ.filter fun j : Fin (m + 1) => j.val + 1 = i.val) := by
   intro j hj
   obtain ⟨-, h⟩ := (hHadj i j).mp (mem_filter.mp hj).2
   rcases h with h | h
   · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h.symm⟩)
   · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h⟩)
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  have h1 : #(univ.filter fun j : Fin (m + 1) => j.val = i.val + 1) ≤ 1 := by
   rw [card_le_one]; intro a ha b hb
   exact Fin.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  have h2 : #(univ.filter fun j : Fin (m + 1) => j.val + 1 = i.val) ≤ 1 := by
   rw [card_le_one]; intro a ha b hb
   exact Fin.ext (by have := (mem_filter.mp ha).2; have := (mem_filter.mp hb).2; omega)
  omega
 obtain ⟨U, hUV, hUc, hUdeg⟩ := DPCleanSys.clean_system H 2 hΔ G.Adj (fun i => N i.val) ε q hε hq
  (by push_cast; linarith) (by push_cast; linarith)
  (fun i j hij => by
   obtain ⟨-, h⟩ := (hHadj i j).mp hij
   rcases h with h | h
   · rw [← h]; exact (hreg i.val (by omega)).1
   · rw [← h]; exact (hreg j.val (by omega)).2)
 set N' : ℕ → Finset α := fun k => if h : k < m + 1 then U ⟨k, h⟩ else ∅
 have hN'0 : N' 0 = U ⟨0, by omega⟩ := by simp [N']
 have hN'sub : ∀ k, N' k ⊆ N k := by
  intro k; simp only [N']; split_ifs with h
  · exact hUV ⟨k, h⟩
  · exact empty_subset _
 set A : Option (Fin (m + 1) × α) → Finset α := fun e => match e with
  | none => N' 0
  | some (k, u) => if 1 ≤ k.val ∧ u ∈ N' (k.val - 1) then (N' k.val).filter (G.Adj u) else N' 0
 have hU0 : a0 ≤ #(N' 0) := by
  rw [hN'0]
  have h1 := hUc ⟨0, by omega⟩
  have h2 : #(N 0 \ U ⟨0, by omega⟩) + #(U ⟨0, by omega⟩) = #(N 0) :=
   card_sdiff_add_card_eq_card (hUV ⟨0, by omega⟩)
  have : ((#(N 0 \ U ⟨0, by omega⟩) : ℕ) : ℝ) + #(U ⟨0, by omega⟩) = #(N 0) := by exact_mod_cast h2
  simp only at h1
  push_cast at h1
  linarith
 have hA : ∀ e ∈ (univ : Finset (Option (Fin (m + 1) × α))), a0 ≤ #(A e) := by
  intro e _
  rcases e with _ | ⟨⟨k, hkk⟩, u⟩
  · exact hU0
  · simp only [A]
    split_ifs with h
    · obtain ⟨hk1, hu⟩ := h
      have hkm : k ≤ m := by omega
      have hkm' : k < m + 1 := hkk
      have hk1' : k - 1 < m + 1 := by omega
      simp only [N', dif_pos hkm', dif_pos hk1'] at hu ⊢
      have hadj : H.Adj ⟨k - 1, hk1'⟩ ⟨k, hkm'⟩ := (hHadj _ _).mpr ⟨fun h => by
       have := congrArg Fin.val h; simp at this; omega, Or.inl (by simp; omega)⟩
      have := hUdeg _ _ hadj u hu
      simp only at this
      exact (ha0 k hkm).trans this
    · exact hU0
 obtain ⟨ℓ, hℓ⟩ := good_buckets z univ A hγ0 hγ1.le a0 hA hbuck
 set bucket : α → ℕ := fun x => (ℓ x).val
 have hbk : ∀ (B : Finset α) (j : ℕ) (hj : j ≤ z), (B.filter fun x => bucket x = j) =
   B.filter fun x => ℓ x = ⟨j, by omega⟩ := by
  intro B j hj; ext x; simp only [mem_filter, bucket]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, Fin.ext h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h2]⟩
 have hdeg : ∀ k, 1 ≤ k → k < m + 1 → ∀ u ∈ N' (k - 1), ∀ j ≤ z,
   Dd ≤ #((N' k).filter fun x => G.Adj u x ∧ bucket x = j) := by
  intro k hk1 hk u hu j hj
  have hev := hℓ (some (⟨k, hk⟩, u)) (mem_univ _) ⟨j, by omega⟩
  simp only [A, if_pos (⟨hk1, hu⟩ : 1 ≤ k ∧ u ∈ N' (k - 1))] at hev
  have heq : (N' k).filter (fun x => G.Adj u x ∧ bucket x = j) =
    ((N' k).filter (G.Adj u)).filter fun x => ℓ x = ⟨j, by omega⟩ := by
   rw [filter_filter]
   ext x; simp only [mem_filter, bucket, Fin.ext_iff]
  rw [heq]
  have hAk : a0 ≤ #((N' k).filter (G.Adj u)) := by
   have := hA (some (⟨k, hk⟩, u)) (mem_univ _)
   simpa [A, show 1 ≤ k ∧ u ∈ N' (k - 1) from ⟨hk1, hu⟩] using this
  have : (1 - γ) * (1 / (z + 1)) * a0 ≤ (1 - γ) * (1 / (z + 1)) * #((N' k).filter (G.Adj u)) :=
   mul_le_mul_of_nonneg_left hAk (by have h' : 0 < 1 - γ := (by linarith); positivity)
  linarith
 have h0 : ((N' 0).filter fun x => bucket x = 0).Nonempty := by
  have hev := hℓ none (mem_univ _) ⟨0, by omega⟩
  simp only [A] at hev
  rw [hbk _ 0 (Nat.zero_le _)]
  rw [← card_pos]
  have : 0 < (1 - γ) * (1 / (z + 1)) * (#(N' 0) : ℝ) := by
   have : 0 < (#(N' 0) : ℝ) := lt_of_lt_of_le ha0p hU0
   have h' : 0 < 1 - γ := (by linarith)
   positivity
  have := lt_trans this hev
  exact_mod_cast this
 obtain ⟨mid, hinj, hmem, hadj⟩ := path_embed G cn N' s bucket (m + 1) Δ z Dd U1 L1 Fmax
  (fun k hk1 hk y hy x hx hxy => hcn k hk1 hk y (hN'sub (k - 1) hy) x (hN'sub k hx) hxy)
  (fun k hk1 hk y hy => hU1 k hk1 hk y (hN'sub (k - 1) hy)) hL1 hmult
  (fun k hk1 hk => fun h => hsN k hk1 hk (hN'sub _ h)) hdeg hD1 hgap hr hFmax hF0 hz (by omega) h0
 exact ⟨mid, fun k hk => hN'sub k (hmem k (by omega)), fun k hk => by
  have := hadj (k + 1) (by omega) (by omega); simpa using this,
  fun a ha b hb h => hinj a (by omega) b (by omega) h⟩
end DPPath
namespace DPKLR
open Finset DPChernoff DPUpper
variable {N : ℕ}
set_option maxHeartbeats 2000000 in
open Classical in
theorem chain_reach (V : ℕ → Finset (Fin N)) (S : Finset (Sym2 (Fin N)))
  (hS : S ∈ (Epairs N).powerset) (ν q δ g ε0 : ℝ) (Cs : ℕ → ℕ) (dmax t1 L M : ℕ)
  (hg0 : 0 ≤ g) (hg1 : g ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
  (hε0 : 0 < ε0) (hε8 : 2 * ε0 ≤ 1 / 8) (hεg : 2 * ε0 ≤ (g ^ 2 / 4) ^ 8) (hδ : δ ≤ 1 / 2)
  (ht1q : (t1 : ℝ) * q ≤ 1 / 12) (ht1d : t1 ≤ dmax)
  (hCs : ∀ j, 1 ≤ Cs j) (hCt : ∀ j, 2 ≤ j → Cs j ≤ t1)
  (hCc : ∀ j, 4 * (Cs j : ℝ) ≤ Cs (j + 1) * q * #(V j))
  (hthr : ∀ j, max (t1 * q * #(V j) / 2) (Cs j : ℝ) ≤ dmax)
  (hdmax : ∀ j, 2 * dmax ≤ #(V j)) (γs : ℕ → ℝ) (hγs : ∀ j, 2 ≤ j → γs j = 2 * g)
  (hM : ∀ j, j < L → #((V j ×ˢ V (j + 1)).filter fun ab => s(ab.1, ab.2) ∈ S) ≤ M)
  (hnot : ∀ j, 1 ≤ j → j < L → S ∉ lvlBad V j ν q δ (Cs j) dmax (γs j) M)
  (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
  (hG : G ≤ SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin N))))
  (hbase : ∃ X, ExpC V (EG V G) ν 1 X (Cs 1) dmax (γs 1) δ)
  (hreg : ∀ j, 1 ≤ j → j < L → GKRS.LReg (fun a b => (a, b) ∈ EG V G j) ε0 q (V j) (V (j + 1)))
  (hL : 1 ≤ L) (hCsL : Cs L = 1) (hdm1 : 1 ≤ dmax) :
  ∃ X ⊆ V L, (#X : ℝ) ≤ (δ + γs L) * #(V L) ∧ ∀ v ∈ V L \ X, ∃ R ⊆ V 0, (1 - ν) * #(V 0) ≤ #R ∧
   ∀ a ∈ R, ∃ w : ℕ → Fin N, w L = v ∧ w 0 = a ∧ (∀ j ≤ L, w j ∈ V j) ∧
    ∀ j < L, G.Adj (w j) (w (j + 1)) := by
 obtain ⟨X0, hX0V, hX0c, hX0cnt⟩ := host_chain V S hS ν q δ g ε0 Cs dmax t1 L M hg0 hg1 hq0 hq1 hε0 hε8
  hεg hδ ht1q ht1d hCs hCt hCc hthr hdmax γs hγs hM hnot G hG hbase hreg L hL le_rfl
 set NS := (V L \ X0).filter fun v => ¬ SpC V (EG V G) ν L {v}
 have hNS : (#NS : ℝ) ≤ γs L * #(V L) := by
  have h1 := hX0cnt 1 (by rw [hCsL]) hdm1
  have h2 : #NS ≤ #(((V L \ X0).powersetCard 1).filter fun Q => ¬ SpC V (EG V G) ν L Q) := by
   refine card_le_card_of_injOn (fun v => {v}) (fun v hv => ?_) (fun a _ b _ h => singleton_injective h)
   obtain ⟨hv1, hv2⟩ := mem_filter.mp hv
   exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨singleton_subset_iff.mpr hv1, card_singleton _⟩, hv2⟩
  have : (#NS : ℝ) ≤ #(((V L \ X0).powersetCard 1).filter fun Q => ¬ SpC V (EG V G) ν L Q) := by
   exact_mod_cast h2
  simpa using this.trans h1
 refine ⟨X0 ∪ NS, union_subset hX0V ((filter_subset _ _).trans sdiff_subset), ?_, fun v hv => ?_⟩
 · have : (#(X0 ∪ NS) : ℝ) ≤ #X0 + #NS := by exact_mod_cast card_union_le _ _
   linarith
 · obtain ⟨hvL, hvX⟩ := mem_sdiff.mp hv
   have hvX0 : v ∉ X0 := fun h => hvX (mem_union_left _ h)
   have hsp : SpC V (EG V G) ν L {v} := by
    by_contra h
    exact hvX (mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hvL, hvX0⟩, h⟩))
   rw [SpC_iff_reach] at hsp
   refine ⟨reachC V (EG V G) L {v}, reach_sub V (EG V G) L hL _, hsp, fun a ha => ?_⟩
   obtain ⟨w, hw0, hwL, hw⟩ := reach_path V (EG V G) L {v} a ha
   refine ⟨w, mem_singleton.mp hwL, hw0, fun j hj => ?_, fun j hj => ?_⟩
   · rcases Nat.lt_or_ge j L with h | h
     · exact (hw j h).1
     · obtain rfl : j = L := by omega
       rw [mem_singleton.mp hwL]; exact hvL
   · exact (mem_filter.mp (hw j hj).2).2
end DPKLR
namespace DPKLR
open Finset DPChernoff DPUpper
variable {N : ℕ}
set_option maxHeartbeats 2000000 in
open Classical in
theorem short_iface (V : ℕ → Finset (Fin N)) (S : Finset (Sym2 (Fin N)))
  (hS : S ∈ (Epairs N).powerset) (ν q δ g ε0 εc : ℝ) (Cs : ℕ → ℕ) (dmax t1 L M d0 k : ℕ)
  (hg0 : 0 ≤ g) (hg1 : g ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
  (hε0 : 0 < ε0) (hε8 : 2 * ε0 ≤ 1 / 8) (hεg : 2 * ε0 ≤ (g ^ 2 / 4) ^ 8) (hδ : δ ≤ 1 / 2)
  (ht1q : (t1 : ℝ) * q ≤ 1 / 12) (ht1d : t1 ≤ dmax)
  (hCs : ∀ j, 1 ≤ Cs j) (hCt : ∀ j, 2 ≤ j → Cs j ≤ t1)
  (hCc : ∀ j, 4 * (Cs j : ℝ) ≤ Cs (j + 1) * q * #(V j))
  (hthr : ∀ j, max (t1 * q * #(V j) / 2) (Cs j : ℝ) ≤ dmax)
  (hdmax : ∀ j, 2 * dmax ≤ #(V j)) (γs : ℕ → ℝ) (hγs : ∀ j, 2 ≤ j → γs j = 2 * g)
  (hM : ∀ j, j < L → #((V j ×ˢ V (j + 1)).filter fun ab => s(ab.1, ab.2) ∈ S) ≤ M)
  (hnot : ∀ j, 1 ≤ j → j < L → S ∉ lvlBad V j ν q δ (Cs j) dmax (γs j) M)
  (hnotc : S ∉ closeBad V L ν d0 k M)
  (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
  (hG : G ≤ SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin N))))
  (hbase : ∃ X, ExpC V (EG V G) ν 1 X (Cs 1) dmax (γs 1) δ)
  (hreg : ∀ j, 1 ≤ j → j < L → GKRS.LReg (fun a b => (a, b) ∈ EG V G j) ε0 q (V j) (V (j + 1)))
  (hL : 1 ≤ L) (hCsL : Cs L = 1) (hdm1 : 1 ≤ dmax) (hεc : 0 ≤ εc)
  (hcl : GKRS.LReg (fun a b => (a, b) ∈ TG V G L) εc q (V L) (V 0))
  (hd0 : (d0 : ℝ) ≤ (1 - εc) * q * #(V 0)) (hεV : εc * #(V 0) ≤ #(V 0))
  (hMc : #((V L ×ˢ V 0).filter fun ab => s(ab.1, ab.2) ∈ S) ≤ M)
  (hbig : δ * #(V L) + γs L * #(V L) + εc * #(V L) + k < #(V L)) :
  ∃ w : ℕ → Fin N, (∀ i ≤ L, w i ∈ V i) ∧ (∀ i < L, G.Adj (w i) (w (i + 1))) ∧ G.Adj (w L) (w 0) := by
 obtain ⟨X0, hexp⟩ := host_chain V S hS ν q δ g ε0 Cs dmax t1 L M hg0 hg1 hq0 hq1 hε0 hε8
  hεg hδ ht1q ht1d hCs hCt hCc hthr hdmax γs hγs hM hnot G hG hbase hreg L hL le_rfl
 rw [hCsL] at hexp
 have hTG : #(TG V G L) ≤ M := by
  refine le_trans (card_le_card fun ab hab => ?_) hMc
  obtain ⟨h1, h2⟩ := mem_filter.mp hab
  have := hG h2
  rw [SimpleGraph.fromEdgeSet_adj] at this
  exact mem_filter.mpr ⟨h1, this.1⟩
 exact short_cycle V L S hS G hG hεc X0 dmax d0 k M hexp hdm1 hcl hd0 hεV hTG hnotc hbig
end DPKLR
namespace DPKLR
noncomputable def CsSeq (C q x : ℝ) : ℕ → ℕ
 | 0 => ⌈C / q⌉₊
 | 1 => ⌈C / q⌉₊
 | j + 2 => max 1 ⌈4 * (CsSeq C q x (j + 1) : ℝ) / (q * x)⌉₊
theorem CsSeq_succ (C q x : ℝ) (j : ℕ) (hj : 1 ≤ j) :
  CsSeq C q x (j + 1) = max 1 ⌈4 * (CsSeq C q x j : ℝ) / (q * x)⌉₊ := by
 obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
 rfl
theorem CsSeq_pos (C q x : ℝ) (hC : 0 < C) (hq : 0 < q) : ∀ j, 1 ≤ CsSeq C q x j := by
 intro j
 match j with
 | 0 => exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (div_pos hC hq)).ne'
 | 1 => exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (div_pos hC hq)).ne'
 | j + 2 => exact le_max_left _ _
theorem CsSeq_step (C q x : ℝ) (hq : 0 < q) (hx : 0 < x) (j : ℕ) (hj : 1 ≤ j) :
  4 * (CsSeq C q x j : ℝ) ≤ CsSeq C q x (j + 1) * q * x := by
 rw [CsSeq_succ C q x j hj]
 have h1 := Nat.le_ceil (4 * (CsSeq C q x j : ℝ) / (q * x))
 have h2 : (⌈4 * (CsSeq C q x j : ℝ) / (q * x)⌉₊ : ℝ) ≤ (max 1 ⌈4 * (CsSeq C q x j : ℝ) / (q * x)⌉₊ : ℕ) := by
  exact_mod_cast le_max_right _ _
 have hqx : 0 < q * x := mul_pos hq hx
 rw [div_le_iff₀ hqx] at h1
 nlinarith
theorem CsSeq_one (C q x : ℝ) (hC : 0 < C) (hq : 0 < q) (hx : 0 < x) (h4 : 4 ≤ q * x) (j : ℕ)
  (hj : 1 ≤ j) (hsmall : 4 * (CsSeq C q x j : ℝ) ≤ q * x) : ∀ i, j < i → CsSeq C q x i = 1 := by
 have hqx : 0 < q * x := mul_pos hq hx
 have hnext : ∀ i, 1 ≤ i → 4 * (CsSeq C q x i : ℝ) ≤ q * x → CsSeq C q x (i + 1) = 1 := by
  intro i hi hs
  rw [CsSeq_succ C q x i hi]
  have : ⌈4 * (CsSeq C q x i : ℝ) / (q * x)⌉₊ ≤ 1 :=
   Nat.ceil_le.mpr (by rw [div_le_iff₀ hqx]; push_cast; linarith)
  omega
 intro i hi
 induction i with
 | zero => omega
 | succ i ih =>
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
  · have hi1 := ih h
    exact hnext i (by omega) (by rw [hi1]; push_cast; linarith)
  · subst h; exact hnext j hj hsmall
theorem CsSeq_anti (C q x : ℝ) (hC : 0 < C) (hq : 0 < q) (hx : 0 < x) (h8 : 8 ≤ q * x) :
  ∀ j, 1 ≤ j → CsSeq C q x (j + 1) ≤ CsSeq C q x j := by
 intro j hj
 rw [CsSeq_succ C q x j hj]
 have hpos := CsSeq_pos C q x hC hq j
 refine max_le hpos (Nat.ceil_le.mpr ?_)
 have hqx : 0 < q * x := mul_pos hq hx
 rw [div_le_iff₀ hqx]
 have : (1 : ℝ) ≤ CsSeq C q x j := by exact_mod_cast hpos
 nlinarith
end DPKLR
namespace DPKLR
theorem CsSeq_bound (C q x : ℝ) (hC : 0 < C) (hq : 0 < q) (hx : 0 < x) (h8 : 8 ≤ q * x) :
  ∀ j, 1 ≤ j → (CsSeq C q x j : ℝ) ≤ max 1 ((8 / (q * x)) ^ (j - 1) * CsSeq C q x 1) := by
 have hqx : 0 < q * x := mul_pos hq hx
 have hr0 : 0 ≤ 8 / (q * x) := by positivity
 intro j hj
 induction j with
 | zero => omega
 | succ j ih =>
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · simp
  have ih := ih hjpos
  rw [CsSeq_succ C q x j hjpos]
  push_cast
  refine max_le (le_max_left _ _) ?_
  set y := 4 * (CsSeq C q x j : ℝ) / (q * x)
  have hy0 : 0 ≤ y := by positivity
  by_cases hy : y ≤ 1
  · have hc1 : (⌈y⌉₊ : ℝ) ≤ 1 := by
     have : ⌈y⌉₊ ≤ 1 := Nat.ceil_le.mpr (by exact_mod_cast hy)
     exact_mod_cast this
    exact le_trans hc1 (le_max_left _ _)
  · push_neg at hy
    have hc : (⌈y⌉₊ : ℝ) ≤ 2 * y := by
     have := Nat.ceil_lt_add_one hy0; linarith
    have h2y : 2 * y = (8 / (q * x)) * CsSeq C q x j := by simp only [y]; ring
    have hmono : (8 / (q * x)) * (CsSeq C q x j : ℝ) ≤
      (8 / (q * x)) * max 1 ((8 / (q * x)) ^ (j - 1) * CsSeq C q x 1) := mul_le_mul_of_nonneg_left ih hr0
    have hfinal : (8 / (q * x)) * max 1 ((8 / (q * x)) ^ (j - 1) * CsSeq C q x 1) ≤
      max 1 ((8 / (q * x)) ^ j * CsSeq C q x 1) := by
     have hr1 : 8 / (q * x) ≤ 1 := by rw [div_le_one hqx]; exact h8
     rcases le_total 1 ((8 / (q * x)) ^ (j - 1) * CsSeq C q x 1) with h | h
     · rw [max_eq_right h]
       refine le_trans (le_of_eq ?_) (le_max_right _ _)
       conv_rhs => rw [show j = (j - 1) + 1 by omega]
       rw [pow_succ]; ring
     · rw [max_eq_left h]
       exact le_trans (by linarith) (le_max_left _ _)
    linarith
end DPKLR
namespace DPInherit
open Finset DPChernoff DPUpper
variable {N : ℕ}
lemma eC_graph_symm (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (A B : Finset (Fin N)) :
  GKRS.eC G.Adj A B = GKRS.eC G.Adj B A := by
 unfold GKRS.eC
 refine card_bij (fun p _ => p.swap) ?_ ?_ ?_
 · intro p hp
   simp only [mem_filter, mem_product] at hp ⊢
   exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩
 · intro p _ q _ h
   exact Prod.swap_injective h
 · intro q hq
   refine ⟨q.swap, ?_, Prod.swap_swap q⟩
   simp only [mem_filter, mem_product] at hq ⊢
   exact ⟨⟨hq.1.2, hq.1.1⟩, hq.2.symm⟩
lemma lreg_graph_symm (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] {ε p : ℝ}
  {V1 V2 : Finset (Fin N)} (h : GKRS.LReg G.Adj ε p V1 V2) : GKRS.LReg G.Adj ε p V2 V1 := by
 intro B hB A hA hB' hA'
 have h1 := h A hA B hB hA' hB'
 rw [eC_graph_symm] at h1
 have e : (1 - ε) * p * (#B : ℝ) * #A = (1 - ε) * p * #A * #B := by ring
 rw [e]; exact h1
theorem good_pairs (ε ε' d : ℝ) (x k : ℕ) (S : Finset (Sym2 (Fin N))) (V1 V2 : Finset (Fin N))
  (hdisj : Disjoint V1 V2) (hS : S ∈ (Epairs N).powerset) (hnot : S ∉ badEv ε ε' d x k V1 V2)
  (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
  (hG : G ≤ SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin N)))) (hreg : GKRS.LReg G.Adj ε d V1 V2) :
  ∃ B : Finset (Fin N), #B < 2 * k ∧ ∀ v w, v ∉ B → w ∉ B → v ∉ V1 ∪ V2 → w ∉ V1 ∪ V2 →
   ∀ Nv ⊆ V1, ∀ Nw ⊆ V2, (∀ a ∈ Nv, G.Adj v a) → (∀ b ∈ Nw, G.Adj w b) →
    #Nv = x → #Nw = x → GKRS.LReg G.Adj ε' d Nv Nw ∧ GKRS.LReg G.Adj ε' d Nw Nv := by
 obtain ⟨B, hB, h⟩ := host_inherit ε ε' d x k S V1 V2 hdisj hS hnot G hG hreg
 have hS' : ∀ a b, G.Adj a b → s(a, b) ∈ S := by
  intro a b hab
  have := hG hab
  rw [SimpleGraph.fromEdgeSet_adj] at this
  exact this.1
 refine ⟨B, hB, fun v w hv hw hv' hw' Nv hNv Nw hNw hav hbw hx1 hx2 => ?_⟩
 have h1 := h v w hv hw hv' hw' Nv hNv Nw hNw (fun a ha => hS' _ _ (hav a ha))
  (fun b hb => hS' _ _ (hbw b hb)) hx1 hx2
 exact ⟨h1, lreg_graph_symm G h1⟩
end DPInherit
namespace DPKLR
open Finset DPChernoff DPUpper
variable {N : ℕ}
def padC {L : ℕ} (τ : Fin (L + 1) → Finset (Fin N)) : ℕ → Finset (Fin N) :=
 fun j => τ ⟨min j L, Nat.lt_succ_of_le (min_le_right _ _)⟩
set_option maxHeartbeats 2000000 in
open Classical in
theorem iface_I2 (S : Finset (Sym2 (Fin N))) (hS : S ∈ (Epairs N).powerset)
  (ν q δ g ε0 : ℝ) (Cs : ℕ → ℕ) (dmax t1 L M x : ℕ)
  (hg0 : 0 ≤ g) (hg1 : g ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
  (hε0 : 0 < ε0) (hε8 : 2 * ε0 ≤ 1 / 8) (hεg : 2 * ε0 ≤ (g ^ 2 / 4) ^ 8) (hδ : δ ≤ 1 / 2)
  (ht1q : (t1 : ℝ) * q ≤ 1 / 12) (ht1d : t1 ≤ dmax)
  (hCs : ∀ j, 1 ≤ Cs j) (hCt : ∀ j, 2 ≤ j → Cs j ≤ t1)
  (hCc : ∀ j, 4 * (Cs j : ℝ) ≤ Cs (j + 1) * q * x)
  (hthr : ∀ j, max (t1 * q * x / 2) (Cs j : ℝ) ≤ dmax)
  (hdmax : 2 * dmax ≤ x) (γs : ℕ → ℝ) (hγs : ∀ j, 2 ≤ j → γs j = 2 * g)
  (hL : 1 ≤ L) (hCsL : Cs L = 1) (hdm1 : 1 ≤ dmax)
  (hbaseC : ∀ (V : ℕ → Finset (Fin N)) (E : ℕ → Finset (Fin N × Fin N)),
   GKRS.LReg (fun a b => (a, b) ∈ E 0) ε0 q (V 0) (V 1) → ∃ X, ExpC V E ν 1 X (Cs 1) dmax (γs 1) δ)
  (hhost : ∀ τ : Fin (L + 1) → Finset (Fin N), (∀ i, #(τ i) = x) →
   (∀ i i', i ≠ i' → Disjoint (τ i) (τ i')) →
   (∀ j, 1 ≤ j → j < L → S ∉ lvlBad (padC τ) j ν q δ (Cs j) dmax (γs j) M) ∧
    ∀ j < L, #((padC τ j ×ˢ padC τ (j + 1)).filter fun ab => s(ab.1, ab.2) ∈ S) ≤ M)
  (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
  (hG : G ≤ SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin N))))
  (C : ℕ → Finset (Fin N)) (hCx : ∀ j ≤ L, #(C j) = x)
  (hCd : ∀ i ≤ L, ∀ j ≤ L, i ≠ j → Disjoint (C i) (C j))
  (hCr : ∀ j < L, GKRS.LReg G.Adj ε0 q (C j) (C (j + 1))) :
  ∃ X ⊆ C L, (#X : ℝ) ≤ (δ + γs L) * x ∧ ∀ v ∈ C L \ X, ∃ R ⊆ C 0, (1 - ν) * x ≤ #R ∧
   ∀ a ∈ R, ∃ w : ℕ → Fin N, w L = v ∧ w 0 = a ∧ (∀ j ≤ L, w j ∈ C j) ∧
    ∀ j < L, G.Adj (w j) (w (j + 1)) := by
 set τ : Fin (L + 1) → Finset (Fin N) := fun i => C i.val with hτ
 set V : ℕ → Finset (Fin N) := padC τ with hVdef
 have hVj : ∀ j ≤ L, V j = C j := fun j hj => by simp only [V, padC, τ, min_eq_left hj]
 have hVx : ∀ j, #(V j) = x := fun j => hCx _ (min_le_right _ _)
 have hτx : ∀ i, #(τ i) = x := fun i => hCx i.val (Nat.lt_succ_iff.mp i.isLt)
 have hτd : ∀ i i', i ≠ i' → Disjoint (τ i) (τ i') := fun i i' h =>
  hCd i.val (Nat.lt_succ_iff.mp i.isLt) i'.val (Nat.lt_succ_iff.mp i'.isLt) (fun e => h (Fin.ext e))
 obtain ⟨hnot, hM⟩ := hhost τ hτx hτd
 have hreg : ∀ j < L, GKRS.LReg (fun a b => (a, b) ∈ EG V G j) ε0 q (V j) (V (j + 1)) := by
  intro j hj
  rw [hVj j hj.le, hVj (j + 1) hj]
  refine (DPInherit.lreg_congr G.Adj (fun a b => (a, b) ∈ EG V G j) (C j) (C (j + 1)) ?_
   (C j) (C (j + 1)) subset_rfl subset_rfl).mp (hCr j hj)
  intro a ha b hb
  simp only [EG, mem_filter, mem_product, hVj j hj.le, hVj (j + 1) hj]
  exact ⟨fun h => ⟨⟨ha, hb⟩, h⟩, fun h => h.2⟩
 have hbase := hbaseC V (EG V G) (hreg 0 (by omega))
 obtain ⟨X, hXV, hXc, hX⟩ := chain_reach V S hS ν q δ g ε0 Cs dmax t1 L M hg0 hg1 hq0 hq1 hε0 hε8
  hεg hδ ht1q ht1d hCs hCt (fun j => by rw [hVx]; exact hCc j) (fun j => by rw [hVx]; exact hthr j)
  (fun j => by rw [hVx]; exact hdmax) γs hγs hM hnot G hG hbase (fun j hj1 hj => hreg j hj) hL hCsL hdm1
 rw [hVj L le_rfl] at hXV hX
 rw [hVx L] at hXc
 refine ⟨X, hXV, hXc, fun v hv => ?_⟩
 obtain ⟨R, hR0, hRc, hR⟩ := hX v hv
 rw [hVj 0 (by omega)] at hR0
 rw [hVx 0] at hRc
 refine ⟨R, hR0, hRc, fun a ha => ?_⟩
 obtain ⟨w, h1, h2, h3, h4⟩ := hR a ha
 exact ⟨w, h1, h2, fun j hj => hVj j hj ▸ h3 j hj, h4⟩
end DPKLR
namespace DPKLR
open Finset DPChernoff DPUpper
variable {N : ℕ}
set_option maxHeartbeats 2000000 in
open Classical in
theorem iface_short (S : Finset (Sym2 (Fin N))) (hS : S ∈ (Epairs N).powerset)
  (ν q δ g ε0 εc : ℝ) (Cs : ℕ → ℕ) (dmax t1 L M x d0 k : ℕ)
  (hg0 : 0 ≤ g) (hg1 : g ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
  (hε0 : 0 < ε0) (hε8 : 2 * ε0 ≤ 1 / 8) (hεg : 2 * ε0 ≤ (g ^ 2 / 4) ^ 8) (hδ : δ ≤ 1 / 2)
  (ht1q : (t1 : ℝ) * q ≤ 1 / 12) (ht1d : t1 ≤ dmax)
  (hCs : ∀ j, 1 ≤ Cs j) (hCt : ∀ j, 2 ≤ j → Cs j ≤ t1)
  (hCc : ∀ j, 4 * (Cs j : ℝ) ≤ Cs (j + 1) * q * x)
  (hthr : ∀ j, max (t1 * q * x / 2) (Cs j : ℝ) ≤ dmax)
  (hdmax : 2 * dmax ≤ x) (γs : ℕ → ℝ) (hγs : ∀ j, 2 ≤ j → γs j = 2 * g)
  (hL : 1 ≤ L) (hCsL : Cs L = 1) (hdm1 : 1 ≤ dmax) (hεc : 0 ≤ εc) (hεc1 : εc ≤ 1)
  (hd0 : (d0 : ℝ) ≤ (1 - εc) * q * x) (hbig : δ * x + γs L * x + εc * x + k < x)
  (hbaseC : ∀ (V : ℕ → Finset (Fin N)) (E : ℕ → Finset (Fin N × Fin N)),
   GKRS.LReg (fun a b => (a, b) ∈ E 0) ε0 q (V 0) (V 1) → ∃ X, ExpC V E ν 1 X (Cs 1) dmax (γs 1) δ)
  (hhost : ∀ τ : Fin (L + 1) → Finset (Fin N), (∀ i, #(τ i) = x) →
   (∀ i i', i ≠ i' → Disjoint (τ i) (τ i')) →
   ((∀ j, 1 ≤ j → j < L → S ∉ lvlBad (padC τ) j ν q δ (Cs j) dmax (γs j) M) ∧
    ∀ j < L, #((padC τ j ×ˢ padC τ (j + 1)).filter fun ab => s(ab.1, ab.2) ∈ S) ≤ M) ∧
   S ∉ closeBad (padC τ) L ν d0 k M ∧
    #((padC τ L ×ˢ padC τ 0).filter fun ab => s(ab.1, ab.2) ∈ S) ≤ M)
  (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
  (hG : G ≤ SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin N))))
  (C : ℕ → Finset (Fin N)) (hCx : ∀ j ≤ L, #(C j) = x)
  (hCd : ∀ i ≤ L, ∀ j ≤ L, i ≠ j → Disjoint (C i) (C j))
  (hCr : ∀ j < L, GKRS.LReg G.Adj ε0 q (C j) (C (j + 1)))
  (hCl : GKRS.LReg G.Adj εc q (C L) (C 0)) :
  ∃ w : ℕ → Fin N, (∀ i ≤ L, w i ∈ C i) ∧ (∀ i < L, G.Adj (w i) (w (i + 1))) ∧
   G.Adj (w L) (w 0) := by
 set τ : Fin (L + 1) → Finset (Fin N) := fun i => C i.val with hτ
 set V : ℕ → Finset (Fin N) := padC τ with hVdef
 have hVj : ∀ j ≤ L, V j = C j := fun j hj => by simp only [V, padC, τ, min_eq_left hj]
 have hVx : ∀ j, #(V j) = x := fun j => hCx _ (min_le_right _ _)
 have hτx : ∀ i, #(τ i) = x := fun i => hCx i.val (Nat.lt_succ_iff.mp i.isLt)
 have hτd : ∀ i i', i ≠ i' → Disjoint (τ i) (τ i') := fun i i' h =>
  hCd i.val (Nat.lt_succ_iff.mp i.isLt) i'.val (Nat.lt_succ_iff.mp i'.isLt) (fun e => h (Fin.ext e))
 obtain ⟨⟨hnot, hM⟩, hnotc, hMc⟩ := hhost τ hτx hτd
 have hreg : ∀ j < L, GKRS.LReg (fun a b => (a, b) ∈ EG V G j) ε0 q (V j) (V (j + 1)) := by
  intro j hj
  rw [hVj j hj.le, hVj (j + 1) hj]
  refine (DPInherit.lreg_congr G.Adj (fun a b => (a, b) ∈ EG V G j) (C j) (C (j + 1)) ?_
   (C j) (C (j + 1)) subset_rfl subset_rfl).mp (hCr j hj)
  intro a ha b hb
  simp only [EG, mem_filter, mem_product, hVj j hj.le, hVj (j + 1) hj]
  exact ⟨fun h => ⟨⟨ha, hb⟩, h⟩, fun h => h.2⟩
 have hcl : GKRS.LReg (fun a b => (a, b) ∈ TG V G L) εc q (V L) (V 0) := by
  rw [hVj L le_rfl, hVj 0 (by omega)]
  refine (DPInherit.lreg_congr G.Adj (fun a b => (a, b) ∈ TG V G L) (C L) (C 0) ?_
   (C L) (C 0) subset_rfl subset_rfl).mp hCl
  intro a ha b hb
  simp only [TG, mem_filter, mem_product, hVj L le_rfl, hVj 0 (by omega : 0 ≤ L)]
  exact ⟨fun h => ⟨⟨ha, hb⟩, h⟩, fun h => h.2⟩
 have hbase := hbaseC V (EG V G) (hreg 0 (by omega))
 have hεV : εc * #(V 0) ≤ #(V 0) := by
  have : (0 : ℝ) ≤ #(V 0) := Nat.cast_nonneg _
  nlinarith
 obtain ⟨w, hw1, hw2, hw3⟩ := short_iface V S hS ν q δ g ε0 εc Cs dmax t1 L M d0 k hg0 hg1 hq0 hq1
  hε0 hε8 hεg hδ ht1q ht1d hCs hCt (fun j => by rw [hVx]; exact hCc j)
  (fun j => by rw [hVx]; exact hthr j) (fun j => by rw [hVx]; exact hdmax) γs hγs hM hnot hnotc G hG
  hbase (fun j hj1 hj => hreg j hj) hL hCsL hdm1 hεc hcl (by rw [hVx]; exact hd0) hεV hMc
  (by rw [hVx]; exact hbig)
 exact ⟨w, fun i hi => hVj i hi ▸ hw1 i hi, hw2, hw3⟩
end DPKLR
namespace DPList
open Finset
variable {α : Type*} [DecidableEq α]
theorem short_host (G : SimpleGraph α) [DecidableRel G.Adj] (t x : ℕ) (ht : 2 ≤ t) (S : ℕ → Finset α)
  (hbig : ∀ r < t, t * x ≤ #(S r)) {ε q : ℝ}
  (hI1 : ∀ r < t, ∀ A ⊆ S r, ∀ B ⊆ S ((r + 1) % t), #A = x → #B = x → GKRS.LReg G.Adj ε q A B)
  (hcyc : ∀ T : ℕ → Finset α, (∀ j ≤ t - 1, #(T j) = x) →
   (∀ i ≤ t - 1, ∀ j ≤ t - 1, i ≠ j → Disjoint (T i) (T j)) →
   (∀ j < t - 1, GKRS.LReg G.Adj ε q (T j) (T (j + 1))) → GKRS.LReg G.Adj ε q (T (t - 1)) (T 0) →
   ∃ w : ℕ → α, (∀ i ≤ t - 1, w i ∈ T i) ∧ (∀ i < t - 1, G.Adj (w i) (w (i + 1))) ∧
    G.Adj (w (t - 1)) (w 0)) :
  ∃ f : ℕ → α, (∀ r < t, f r ∈ S r) ∧ (∀ r, r + 1 < t → G.Adj (f r) (f (r + 1))) ∧
   G.Adj (f (t - 1)) (f 0) ∧ (∀ r < t, ∀ r' < t, f r = f r' → r = r') := by
 obtain ⟨T, hT, hTd⟩ := DPPath.disjoint_sublists t x S hbig
 have hCr : ∀ j < t - 1, GKRS.LReg G.Adj ε q (T j) (T (j + 1)) := by
  intro j hj
  have hmod : (j + 1) % t = j + 1 := Nat.mod_eq_of_lt (by omega)
  refine hI1 j (by omega) (T j) (hT j (by omega)).1 (T (j + 1)) ?_ (hT j (by omega)).2
   (hT (j + 1) (by omega)).2
  rw [hmod]; exact (hT (j + 1) (by omega)).1
 have hCl : GKRS.LReg G.Adj ε q (T (t - 1)) (T 0) := by
  have hmod : (t - 1 + 1) % t = 0 := by rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
  refine hI1 (t - 1) (by omega) (T (t - 1)) (hT (t - 1) (by omega)).1 (T 0) ?_
   (hT (t - 1) (by omega)).2 (hT 0 (by omega)).2
  rw [hmod]; exact (hT 0 (by omega)).1
 obtain ⟨w, hw1, hw2, hw3⟩ := hcyc T (fun j hj => (hT j (by omega)).2)
  (fun i hi j hj hij => hTd i (by omega) j (by omega) hij) hCr hCl
 refine ⟨w, fun r hr => (hT r hr).1 (hw1 r (by omega)), fun r hr => hw2 r (by omega), hw3, ?_⟩
 intro r hr r' hr' h
 by_contra hne
 exact Finset.disjoint_left.mp (hTd r hr r' hr' hne) (hw1 r (by omega)) (h ▸ hw1 r' (by omega))
end DPList
namespace DPList
open Finset
variable {α : Type*} [DecidableEq α]
theorem list_cycle (G : SimpleGraph α) [DecidableRel G.Adj] (t x L0 : ℕ) (hL0 : 1 ≤ L0) (ht : 2 ≤ t)
  (S : ℕ → Finset α) (hbig : ∀ r < t, (2 * L0 + 2) * x ≤ #(S r)) {ε q β ν : ℝ}
  (hβ : 2 * β * x < x)
  (hI1 : ∀ r < t, ∀ A ⊆ S r, ∀ B ⊆ S ((r + 1) % t), #A = x → #B = x →
   GKRS.LReg G.Adj ε q A B ∧ GKRS.LReg G.Adj ε q B A)
  (hcyc : t ≤ 2 * L0 → ∀ T : ℕ → Finset α, (∀ j ≤ t - 1, #(T j) = x) →
   (∀ i ≤ t - 1, ∀ j ≤ t - 1, i ≠ j → Disjoint (T i) (T j)) →
   (∀ j < t - 1, GKRS.LReg G.Adj ε q (T j) (T (j + 1))) → GKRS.LReg G.Adj ε q (T (t - 1)) (T 0) →
   ∃ w : ℕ → α, (∀ i ≤ t - 1, w i ∈ T i) ∧ (∀ i < t - 1, G.Adj (w i) (w (i + 1))) ∧
    G.Adj (w (t - 1)) (w 0))
  (hI2 : 2 * L0 + 1 ≤ t → ∀ C : ℕ → Finset α, (∀ j ≤ L0, #(C j) = x) →
   (∀ i ≤ L0, ∀ j ≤ L0, i ≠ j → Disjoint (C i) (C j)) →
   (∀ j < L0, GKRS.LReg G.Adj ε q (C j) (C (j + 1))) →
   ∃ X ⊆ C L0, (#X : ℝ) ≤ β * x ∧ ∀ v ∈ C L0 \ X, ∃ R ⊆ C 0, (1 - ν) * x ≤ #R ∧
    ∀ a ∈ R, ∃ w : ℕ → α, w L0 = v ∧ w 0 = a ∧ (∀ j ≤ L0, w j ∈ C j) ∧
     ∀ j < L0, G.Adj (w j) (w (j + 1)))
  (hI5 : 2 * L0 + 1 ≤ t → ∀ (A B : Finset α) (M : ℕ → Finset α), A ⊆ S L0 → (1 - ν) * x ≤ #A →
   B ⊆ S (t - L0) → (1 - ν) * x ≤ #B →
   (∀ k, 0 < k → k < t - 2 * L0 → M k ⊆ S (L0 + k) ∧ #(M k) = x) →
   ∃ mid : ℕ → α, mid 0 ∈ A ∧ mid (t - 2 * L0) ∈ B ∧ (∀ k, 0 < k → k < t - 2 * L0 → mid k ∈ M k) ∧
    (∀ k < t - 2 * L0, G.Adj (mid k) (mid (k + 1))) ∧
    ∀ a ≤ t - 2 * L0, ∀ b ≤ t - 2 * L0, mid a = mid b → a = b) :
  ∃ f : ℕ → α, (∀ r < t, f r ∈ S r) ∧ (∀ r, r + 1 < t → G.Adj (f r) (f (r + 1))) ∧
   G.Adj (f (t - 1)) (f 0) ∧ (∀ r < t, ∀ r' < t, f r = f r' → r = r') := by
 rcases Nat.lt_or_ge t (2 * L0 + 1) with hts | htl
 · refine short_host G t x ht S (fun r hr => le_trans (Nat.mul_le_mul_right _ (by omega)) (hbig r hr))
    (fun r hr A hA B hB hA' hB' => (hI1 r hr A hA B hB hA' hB').1) (hcyc (by omega))
 · exact list_long G t x L0 hL0 htl S hbig (fun A B => GKRS.LReg G.Adj ε q A B) hβ hI1
    (hI2 htl) (hI5 htl)
end DPList
namespace DPKLR
open Finset DPChernoff DPUpper
variable {N : ℕ}
open Classical in
noncomputable def Tup (N L x : ℕ) : Finset (Fin (L + 1) → Finset (Fin N)) :=
 (Fintype.piFinset fun _ => (univ : Finset (Fin N)).powersetCard x).filter
  fun τ => ∀ i i', i ≠ i' → Disjoint (τ i) (τ i')
lemma mem_Tup {L x : ℕ} {τ : Fin (L + 1) → Finset (Fin N)} (h : τ ∈ Tup N L x) :
  (∀ i, #(τ i) = x) ∧ ∀ i i', i ≠ i' → Disjoint (τ i) (τ i') := by
 classical
 unfold Tup at h
 obtain ⟨h1, h2⟩ := mem_filter.mp h
 refine ⟨fun i => ?_, h2⟩
 have := Fintype.mem_piFinset.mp h1 i
 exact (mem_powersetCard.mp this).2
lemma card_Tup_le (L x : ℕ) : (#(Tup N L x) : ℝ) ≤ (N : ℝ) ^ (x * (L + 1)) := by
 classical
 have h1 : #(Tup N L x) ≤ (N.choose x) ^ (L + 1) := by
  unfold Tup
  refine (card_filter_le _ _).trans (le_of_eq ?_)
  rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, card_powersetCard, card_univ,
   Fintype.card_fin]
 have h2 : (N.choose x) ^ (L + 1) ≤ (N ^ x) ^ (L + 1) := Nat.pow_le_pow_left (Nat.choose_le_pow N x) _
 rw [pow_mul]
 exact_mod_cast h1.trans h2
lemma padC_card {L x : ℕ} {τ : Fin (L + 1) → Finset (Fin N)} (h : ∀ i, #(τ i) = x) (j : ℕ) :
  #(padC τ j) = x := h _
lemma padC_disj {L : ℕ} {τ : Fin (L + 1) → Finset (Fin N)}
  (h : ∀ i i', i ≠ i' → Disjoint (τ i) (τ i')) (J : ℕ) (hJ : J ≤ L) :
  ∀ i ≤ J, ∀ i' ≤ J, i ≠ i' → Disjoint (padC τ i) (padC τ i') := by
 intro i hi i' hi' hne
 refine h _ _ fun e => hne ?_
 have := congrArg Fin.val e
 simp only at this
 omega
lemma card_Wlt_le (V : ℕ → Finset (Fin N)) (j x : ℕ) (hV : ∀ i ≤ j, #(V i) = x) :
  #(Wlt V j) ≤ j * (x * x) := by
 unfold Wlt
 refine card_biUnion_le.trans (le_of_eq ?_)
 calc ∑ i ∈ range j, #(V i ×ˢ V (i + 1)) = ∑ i ∈ range j, x * x := sum_congr rfl fun i hi => by
       have := mem_range.mp hi; rw [card_product, hV i (by omega), hV (i + 1) (by omega)]
   _ = j * (x * x) := by rw [sum_const, card_range, smul_eq_mul]
set_option maxHeartbeats 2000000 in
open Classical in
theorem lvl_union (L x j : ℕ) (hj : j < L) {ν p q δ γ : ℝ} (hq0 : 0 < q) (hqp : q ≤ p) (hp1 : p ≤ 1)
  (hq1 : q < 1) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2) (hγ : 0 ≤ γ) (hr : 4 * Real.exp 1 * γ ≤ 1 / 2)
  (Cj dmax : ℕ) (hCj : 1 ≤ Cj) (M K : ℕ) (hK : (K : ℝ) ≤ δ * q * x * x / 4) :
  ∑ τ ∈ Tup N L x, ∑ S ∈ lvlBad (padC τ) j ν q δ Cj dmax γ M, wt (Epairs N) p S ≤
   (#(Tup N L x) : ℝ) * ((1 + p) ^ (j * (x * x)) * ((p / q) ^ M * ((1 - q) ^ (x * x))⁻¹ *
    ((((x + 1) ^ x : ℕ) : ℝ) * 2 ^ x * (4 * Real.exp 1 * γ) ^ K))) := by
 have hp0 : 0 ≤ p := hq0.le.trans hqp
 rw [← nsmul_eq_mul]
 refine sum_le_card_nsmul _ _ _ fun τ hτ => ?_
 obtain ⟨hτx, hτd⟩ := mem_Tup hτ
 have hsz := padC_card hτx
 have hV := padC_disj hτd (j + 1) (by omega)
 have h := lvl_wt (padC τ) j hV (ν := ν) hq0 hqp hp1 hq1 hδ0 hδ hγ hr Cj dmax hCj M K
  (by rw [hsz, hsz]; exact hK)
 simp only [hsz] at h
 refine h.trans (mul_le_mul_of_nonneg_right ?_ ?_)
 · exact pow_le_pow_right₀ (by linarith) (card_Wlt_le _ j x fun i _ => hsz i)
 · have h1 : 0 ≤ (p / q) ^ M := pow_nonneg (div_nonneg hp0 hq0.le) _
   have h2 : 0 ≤ ((1 - q) ^ (x * x))⁻¹ := inv_nonneg.mpr (pow_nonneg (by linarith) _)
   have h3 : 0 ≤ (4 * Real.exp 1 * γ) ^ K := pow_nonneg (mul_nonneg (by positivity) hγ) _
   have h4 : (0 : ℝ) ≤ (((x + 1) ^ x : ℕ) : ℝ) * 2 ^ x := by positivity
   exact mul_nonneg (mul_nonneg h1 h2) (mul_nonneg h4 h3)
set_option maxHeartbeats 2000000 in
open Classical in
theorem close_union (L x : ℕ) (hL : 2 ≤ L) {ν p q : ℝ} (hq0 : 0 < q) (hqp : q ≤ p) (hp1 : p ≤ 1)
  (hq1 : q < 1) (d0 k M m : ℕ) (hm : ν * x < m + 1)
  (hbase : ((m.choose d0 : ℕ) : ℝ) * q ^ d0 ≤ 1) :
  ∑ τ ∈ Tup N L x, ∑ S ∈ closeBad (padC τ) L ν d0 k M, wt (Epairs N) p S ≤
   (#(Tup N L x) : ℝ) * ((1 + p) ^ (L * (x * x)) * ((p / q) ^ M * ((1 - q) ^ (x * x))⁻¹ *
    (2 ^ x * (((m.choose d0 : ℕ) : ℝ) * q ^ d0) ^ k))) := by
 have hp0 : 0 ≤ p := hq0.le.trans hqp
 rw [← nsmul_eq_mul]
 refine sum_le_card_nsmul _ _ _ fun τ hτ => ?_
 obtain ⟨hτx, hτd⟩ := mem_Tup hτ
 have hsz := padC_card hτx
 have hV := padC_disj hτd L le_rfl
 have h := closeBad_wt (padC τ) L hV hL hq0 hqp hp1 hq1 d0 k M m (by rw [hsz]; exact hm) hbase
 simp only [hsz] at h
 refine h.trans (mul_le_mul_of_nonneg_right ?_ ?_)
 · exact pow_le_pow_right₀ (by linarith) (card_Wlt_le _ L x fun i _ => hsz i)
 · have h1 : 0 ≤ (p / q) ^ M := pow_nonneg (div_nonneg hp0 hq0.le) _
   have h2 : 0 ≤ ((1 - q) ^ (x * x))⁻¹ := inv_nonneg.mpr (pow_nonneg (by linarith) _)
   have h3 : 0 ≤ (((m.choose d0 : ℕ) : ℝ) * q ^ d0) ^ k := pow_nonneg (by positivity) _
   exact mul_nonneg (mul_nonneg h1 h2) (mul_nonneg (by positivity) h3)
end DPKLR
namespace DPKLR
open Finset DPChernoff DPUpper
variable {N : ℕ}
lemma pair_count_eq (A B : Finset (Fin N)) (hAB : Disjoint A B) (S : Finset (Sym2 (Fin N))) :
  #((A ×ˢ B).filter fun ab => s(ab.1, ab.2) ∈ S) = #(S ∩ Qpairs A B) := by
 refine card_bij (fun ab _ => s(ab.1, ab.2)) ?_ ?_ ?_
 · intro ab hab
   obtain ⟨h1, h2⟩ := mem_filter.mp hab
   exact mem_inter.mpr ⟨h2, mem_image.mpr ⟨ab, h1, rfl⟩⟩
 · intro ab hab ab' hab' e
   obtain ⟨h1, -⟩ := mem_filter.mp hab
   obtain ⟨h1', -⟩ := mem_filter.mp hab'
   obtain ⟨ha, hb⟩ := mem_product.mp h1
   obtain ⟨ha', hb'⟩ := mem_product.mp h1'
   rcases Sym2.eq_iff.mp e with ⟨e1, e2⟩ | ⟨e1, e2⟩
   · exact Prod.ext e1 e2
   · exact absurd (e1 ▸ ha) (Finset.disjoint_left.mp hAB · hb')
 · intro e he
   obtain ⟨heS, heQ⟩ := mem_inter.mp he
   obtain ⟨ab, hab, rfl⟩ := mem_image.mp heQ
   exact ⟨ab, mem_filter.mpr ⟨hab, heS⟩, rfl⟩
theorem pair_edges_wt (A B : Finset (Fin N)) (hAB : Disjoint A B) {p γ : ℝ} (hp0 : 0 ≤ p)
  (hp1 : p ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (M : ℕ)
  (hM : (1 + γ) * p * ((#A : ℝ) * #B) ≤ M + 1) :
  ∑ S ∈ (Epairs N).powerset.filter (fun S => M < #((A ×ˢ B).filter fun ab => s(ab.1, ab.2) ∈ S)),
   wt (Epairs N) p S ≤ Real.exp (-(γ ^ 2 * p * ((#A : ℝ) * #B) / 6)) := by
 have hQ : Qpairs A B ⊆ Epairs N := Qpairs_subset hAB
 have hsub : (Epairs N).powerset.filter (fun S => M < #((A ×ˢ B).filter fun ab => s(ab.1, ab.2) ∈ S)) ⊆
   (Epairs N).powerset.filter (fun S => M + 1 ≤ #(S ∩ Qpairs A B)) := by
  intro S hS
  obtain ⟨h1, h2⟩ := mem_filter.mp hS
  rw [pair_count_eq A B hAB S] at h2
  exact mem_filter.mpr ⟨h1, h2⟩
 refine (sum_le_sum_of_subset_of_nonneg hsub fun S _ _ => wt_nonneg hp0 hp1 S).trans ?_
 refine (markov_upper (Epairs N) (Qpairs A B) hQ hp0 hp1 (l := 1 + γ / 2) (by linarith) (M + 1)).trans ?_
 have hc : ((#(Qpairs A B) : ℕ) : ℝ) = (#A : ℝ) * #B := by rw [card_Qpairs hAB]; push_cast; ring
 have h := tail_upper p γ (#(Qpairs A B)) (M + 1) hp0 hγ0 hγ1 (by rw [hc]; push_cast; linarith)
 rw [hc] at h
 exact h
open Classical in
noncomputable def Prs (N x : ℕ) : Finset (Finset (Fin N) × Finset (Fin N)) :=
 ((univ.powersetCard x) ×ˢ (univ.powersetCard x)).filter fun AB => Disjoint AB.1 AB.2
lemma card_Prs_le (x : ℕ) : (#(Prs N x) : ℝ) ≤ (N : ℝ) ^ (2 * x) := by
 classical
 have h1 : #(Prs N x) ≤ N.choose x * N.choose x := by
  unfold Prs
  refine (card_filter_le _ _).trans (le_of_eq ?_)
  rw [card_product, card_powersetCard, card_univ, Fintype.card_fin]
 have h2 : N.choose x * N.choose x ≤ N ^ x * N ^ x :=
  Nat.mul_le_mul (Nat.choose_le_pow N x) (Nat.choose_le_pow N x)
 rw [two_mul, pow_add]
 exact_mod_cast h1.trans h2
open Classical in
theorem prs_union (x : ℕ) {p γ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (M : ℕ)
  (hM : (1 + γ) * p * ((x : ℝ) * x) ≤ M + 1) :
  ∑ AB ∈ Prs N x, ∑ S ∈ (Epairs N).powerset.filter
    (fun S => M < #((AB.1 ×ˢ AB.2).filter fun ab => s(ab.1, ab.2) ∈ S)), wt (Epairs N) p S ≤
   (#(Prs N x) : ℝ) * Real.exp (-(γ ^ 2 * p * ((x : ℝ) * x) / 6)) := by
 rw [← nsmul_eq_mul]
 refine sum_le_card_nsmul _ _ _ fun AB hAB => ?_
 obtain ⟨h1, h2⟩ := mem_filter.mp hAB
 obtain ⟨hA, hB⟩ := mem_product.mp h1
 have hAx := (mem_powersetCard.mp hA).2
 have hBx := (mem_powersetCard.mp hB).2
 have h := pair_edges_wt AB.1 AB.2 h2 hp0 hp1 hγ0 hγ1 M (by rw [hAx, hBx]; exact hM)
 rw [hAx, hBx] at h
 convert h using 3
end DPKLR
namespace DPKLR
open Finset DPChernoff DPUpper
variable {N : ℕ}
def cnS (S : Finset (Sym2 (Fin N))) (y w : Fin N) : Finset (Fin N) :=
 ((univ : Finset (Fin N)) \ {y, w}).filter fun x => s(x, y) ∈ S ∧ s(x, w) ∈ S
lemma card_sdiff_ends_ge (F : Finset (Fin N × Fin N)) :
  (N : ℝ) - 2 * #F ≤ #((univ : Finset (Fin N)) \ ends F) := by
 have h1 := card_sdiff_add_card_eq_card (subset_univ (ends F))
 rw [card_univ, Fintype.card_fin] at h1
 have h2 : #(ends F) ≤ 2 * #F := by
  unfold ends
  refine (card_union_le _ _).trans ?_
  have := card_image_le (s := F) (f := Prod.fst)
  have := card_image_le (s := F) (f := Prod.snd)
  omega
 have h1' : ((#((univ : Finset (Fin N)) \ ends F) : ℕ) : ℝ) + #(ends F) = N := by exact_mod_cast h1
 have h2' : ((#(ends F) : ℕ) : ℝ) ≤ 2 * #F := by exact_mod_cast h2
 linarith
open Classical in
noncomputable def Fam (N f : ℕ) : Finset (Finset (Fin N × Fin N)) :=
 ((univ : Finset (Fin N × Fin N)).powersetCard f).filter fun F => (∀ e ∈ F, e.1 ≠ e.2) ∧
  ∀ e ∈ F, ∀ e' ∈ F, e ≠ e' → e.1 ≠ e'.1 ∧ e.1 ≠ e'.2 ∧ e.2 ≠ e'.1 ∧ e.2 ≠ e'.2
lemma card_Fam_le (f : ℕ) : (#(Fam N f) : ℝ) ≤ (N : ℝ) ^ (2 * f) := by
 classical
 have h1 : #(Fam N f) ≤ (N * N).choose f := by
  unfold Fam
  refine (card_filter_le _ _).trans (le_of_eq ?_)
  rw [card_powersetCard, card_univ, Fintype.card_prod, Fintype.card_fin]
 have h2 : (N * N).choose f ≤ (N * N) ^ f := Nat.choose_le_pow _ _
 rw [pow_mul, sq]
 exact_mod_cast h1.trans h2
set_option maxHeartbeats 2000000 in
open Classical in
theorem codegL_union (f : ℕ) {p γ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
  (m : ℕ) (hm : (m : ℝ) ≤ (1 - γ) * (1 - (1 - p ^ 2) ^ f) * (N - 2 * f)) :
  ∑ F ∈ Fam N f, ∑ S ∈ (Epairs N).powerset.filter (fun S =>
    #(((univ : Finset (Fin N)) \ ends F).filter fun x => ∃ e ∈ F, s(x, e.1) ∈ S ∧ s(x, e.2) ∈ S) ≤ m),
   wt (Epairs N) p S ≤
   (#(Fam N f) : ℝ) * Real.exp (-(γ ^ 2 * (1 - (1 - p ^ 2) ^ f) * (N - 2 * f) / 4)) := by
 rw [← nsmul_eq_mul]
 refine sum_le_card_nsmul _ _ _ fun F hF => ?_
 obtain ⟨hF0, hF1, hF2⟩ := by unfold Fam at hF; exact
  (⟨(mem_powersetCard.mp (mem_filter.mp hF).1).2, (mem_filter.mp hF).2.1, (mem_filter.mp hF).2.2⟩ :
   #F = f ∧ _ ∧ _)
 have hπ0 : 0 ≤ 1 - (1 - p ^ 2) ^ #F := by
  have : (1 - p ^ 2) ^ #F ≤ 1 := pow_le_one₀ (by nlinarith) (by nlinarith)
  linarith
 have hI := card_sdiff_ends_ge F
 rw [hF0] at hπ0 hI
 have hm' : (m : ℝ) ≤ (1 - γ) * (1 - (1 - p ^ 2) ^ #F) * #((univ : Finset (Fin N)) \ ends F) := by
  rw [hF0]
  exact hm.trans (mul_le_mul_of_nonneg_left hI (mul_nonneg (by linarith) hπ0))
 refine (codeg_family F hF1 hF2 hp0 hp1 hγ0 hγ1 m hm').trans ?_
 rw [hF0]
 refine Real.exp_le_exp.mpr (neg_le_neg ?_)
 have : 0 ≤ γ ^ 2 * (1 - (1 - p ^ 2) ^ f) := mul_nonneg (sq_nonneg _) hπ0
 have := mul_le_mul_of_nonneg_left hI this
 linarith
set_option maxHeartbeats 2000000 in
open Classical in
theorem codegU_union {p γ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (m : ℕ)
  (hm : (1 + γ) * p ^ 2 * (N - 2) ≤ m) :
  ∑ ab ∈ (univ : Finset (Fin N × Fin N)).filter (fun ab => ab.1 ≠ ab.2),
   ∑ S ∈ (Epairs N).powerset.filter (fun S =>
    m ≤ #(((univ : Finset (Fin N)) \ {ab.1, ab.2}).filter fun x => s(x, ab.1) ∈ S ∧ s(x, ab.2) ∈ S)),
   wt (Epairs N) p S ≤ (N : ℝ) ^ 2 * Real.exp (-(γ ^ 2 * p ^ 2 * (N - 2) / 6)) := by
 have hcard : (#((univ : Finset (Fin N × Fin N)).filter (fun ab => ab.1 ≠ ab.2)) : ℝ) ≤ (N : ℝ) ^ 2 := by
  have : #((univ : Finset (Fin N × Fin N)).filter (fun ab => ab.1 ≠ ab.2)) ≤ N * N := by
   refine (card_filter_le _ _).trans (le_of_eq ?_)
   rw [card_univ, Fintype.card_prod, Fintype.card_fin]
  rw [sq]; exact_mod_cast this
 refine le_trans ?_ (mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le)
 rw [← nsmul_eq_mul]
 refine sum_le_card_nsmul _ _ _ fun ab hab => ?_
 have hne := (mem_filter.mp hab).2
 have hc : (#((univ : Finset (Fin N)) \ {ab.1, ab.2}) : ℝ) = N - 2 := by
  have h1 := card_sdiff_add_card_eq_card (subset_univ ({ab.1, ab.2} : Finset (Fin N)))
  rw [card_univ, Fintype.card_fin, card_pair hne] at h1
  have : ((#((univ : Finset (Fin N)) \ {ab.1, ab.2}) : ℕ) : ℝ) + 2 = N := by exact_mod_cast h1
  linarith
 have h := codeg_pair ab.1 ab.2 hne hp0 hp1 hγ0 hγ1 m (by rw [hc]; exact hm)
 rw [hc] at h
 exact h
theorem cn_mem (S : Finset (Sym2 (Fin N))) (hS : S ⊆ Epairs N) (G : SimpleGraph (Fin N))
  (hG : G ≤ SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin N)))) {y w x : Fin N}
  (hyx : G.Adj y x) (hxw : s(x, w) ∈ S) : x ∈ cnS S y w := by
 have h1 := hG hyx
 rw [SimpleGraph.fromEdgeSet_adj] at h1
 have hxw' : x ≠ w := by
  intro h; subst h
  have := (mem_filter.mp (hS hxw)).2
  exact this (Sym2.mk_isDiag_iff.mpr rfl)
 refine mem_filter.mpr ⟨?_, by rw [Sym2.eq_swap]; exact h1.1, hxw⟩
 simp only [mem_sdiff, mem_univ, mem_insert, mem_singleton, true_and, not_or]
 exact ⟨fun h => hyx.ne h.symm, hxw'⟩
open Classical in
theorem codeg_hL1 (S : Finset (Sym2 (Fin N))) (Fmax L1 : ℝ) (m : ℕ → ℕ)
  (hLm : ∀ f : ℕ, 1 ≤ f → (f : ℝ) ≤ Fmax → L1 * f ≤ m f + 1)
  (hhost : ∀ F : Finset (Fin N × Fin N), F.Nonempty → (#F : ℝ) ≤ Fmax → (∀ e ∈ F, e.1 ≠ e.2) →
   (∀ e ∈ F, ∀ e' ∈ F, e ≠ e' → e.1 ≠ e'.1 ∧ e.1 ≠ e'.2 ∧ e.2 ≠ e'.1 ∧ e.2 ≠ e'.2) →
   m #F < #(((univ : Finset (Fin N)) \ ends F).filter fun x => ∃ e ∈ F, s(x, e.1) ∈ S ∧ s(x, e.2) ∈ S)) :
  ∀ F : Finset (Fin N × Fin N), (#F : ℝ) ≤ Fmax →
   (∀ e ∈ F, e.1 ≠ e.2) → (∀ e ∈ F, ∀ e' ∈ F, e ≠ e' →
    e.1 ≠ e'.1 ∧ e.1 ≠ e'.2 ∧ e.2 ≠ e'.1 ∧ e.2 ≠ e'.2) →
   L1 * #F ≤ #(F.biUnion fun e => cnS S e.1 e.2) := by
 intro F hF hF1 hF2
 rcases F.eq_empty_or_nonempty with h0 | h0
 · subst h0; simp
 have h1 := hhost F h0 hF hF1 hF2
 have hsub : (((univ : Finset (Fin N)) \ ends F).filter fun x => ∃ e ∈ F, s(x, e.1) ∈ S ∧ s(x, e.2) ∈ S) ⊆
   F.biUnion fun e => cnS S e.1 e.2 := by
  intro x hx
  obtain ⟨hx1, e, he, h1, h2⟩ := mem_filter.mp hx
  have hxe : x ∉ ends F := (mem_sdiff.mp hx1).2
  refine mem_biUnion.mpr ⟨e, he, mem_filter.mpr ⟨?_, h1, h2⟩⟩
  simp only [mem_sdiff, mem_univ, mem_insert, mem_singleton, true_and, not_or]
  refine ⟨fun h => hxe ?_, fun h => hxe ?_⟩
  · unfold ends; exact mem_union_left _ (mem_image.mpr ⟨e, he, h.symm⟩)
  · unfold ends; exact mem_union_right _ (mem_image.mpr ⟨e, he, h.symm⟩)
 have h2 := card_le_card hsub
 have h3 := hLm #F h0.card_pos hF
 have : ((m #F : ℕ) : ℝ) + 1 ≤ #(F.biUnion fun e => cnS S e.1 e.2) := by exact_mod_cast h1.trans_le h2
 linarith
end DPKLR
namespace DPKLR
open Finset DPChernoff DPUpper
variable {N : ℕ}
theorem pair_edges_lower (A B : Finset (Fin N)) (hAB : Disjoint A B) {p γ : ℝ} (hp0 : 0 ≤ p)
  (hp1 : p ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (M : ℕ) (hM : (M : ℝ) ≤ (1 - γ) * p * ((#A : ℝ) * #B)) :
  ∑ S ∈ (Epairs N).powerset.filter (fun S => #((A ×ˢ B).filter fun ab => s(ab.1, ab.2) ∈ S) ≤ M),
   wt (Epairs N) p S ≤ Real.exp (-(γ ^ 2 * p * ((#A : ℝ) * #B) / 4)) := by
 have hQ : Qpairs A B ⊆ Epairs N := Qpairs_subset hAB
 have hsub : (Epairs N).powerset.filter (fun S => #((A ×ˢ B).filter fun ab => s(ab.1, ab.2) ∈ S) ≤ M) ⊆
   (Epairs N).powerset.filter (fun S => #(S ∩ Qpairs A B) ≤ M) := by
  intro S hS
  obtain ⟨h1, h2⟩ := mem_filter.mp hS
  rw [pair_count_eq A B hAB S] at h2
  exact mem_filter.mpr ⟨h1, h2⟩
 refine (sum_le_sum_of_subset_of_nonneg hsub fun S _ _ => wt_nonneg hp0 hp1 S).trans ?_
 refine (markov_lower (Epairs N) (Qpairs A B) hQ hp0 hp1 (l := 1 - γ / 2) (by linarith) (by linarith)
  M).trans ?_
 have hc : ((#(Qpairs A B) : ℕ) : ℝ) = (#A : ℝ) * #B := by rw [card_Qpairs hAB]; push_cast; ring
 have h := tail_lower p γ (#(Qpairs A B)) M hp0 hp1 hγ0 hγ1 (by rw [hc]; linarith)
 rw [hc] at h
 exact h
def cnt (S : Finset (Sym2 (Fin N))) (A B : Finset (Fin N)) : ℕ :=
 #((A ×ˢ B).filter fun ab => s(ab.1, ab.2) ∈ S)
def Unif (S : Finset (Sym2 (Fin N))) (m₀ : ℕ) (θ p : ℝ) : Prop :=
 ∀ A B : Finset (Fin N), Disjoint A B → m₀ ≤ #A → m₀ ≤ #B →
  (1 - θ) * p * ((#A : ℝ) * #B) ≤ cnt S A B ∧ (cnt S A B : ℝ) ≤ (1 + θ) * p * ((#A : ℝ) * #B)
open Classical in
noncomputable def PrsGe (N m₀ : ℕ) : Finset (Finset (Fin N) × Finset (Fin N)) :=
 ((univ : Finset (Fin N)).powerset ×ˢ (univ : Finset (Fin N)).powerset).filter
  fun AB => Disjoint AB.1 AB.2 ∧ m₀ ≤ #AB.1 ∧ m₀ ≤ #AB.2
open Classical in
noncomputable def unifBad (m₀ : ℕ) (θ p : ℝ) (AB : Finset (Fin N) × Finset (Fin N)) :
  Finset (Finset (Sym2 (Fin N))) :=
 (Epairs N).powerset.filter fun S =>
  cnt S AB.1 AB.2 ≤ ⌊(1 - θ) * p * ((#AB.1 : ℝ) * #AB.2)⌋₊ ∨
   ⌊(1 + θ) * p * ((#AB.1 : ℝ) * #AB.2)⌋₊ < cnt S AB.1 AB.2
set_option maxHeartbeats 1000000 in
theorem unif_union (m₀ : ℕ) {p θ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
  ∑ AB ∈ PrsGe N m₀, ∑ S ∈ unifBad m₀ θ p AB, wt (Epairs N) p S ≤
   (#(PrsGe N m₀) : ℝ) * (2 * Real.exp (-(θ ^ 2 * p * ((m₀ : ℝ) * m₀) / 6))) := by
 classical
 rw [← nsmul_eq_mul]
 refine sum_le_card_nsmul _ _ _ fun AB hAB => ?_
 obtain ⟨-, hd, hA, hB⟩ := by unfold PrsGe at hAB; exact (mem_filter.mp hAB)
 set a : ℝ := (#AB.1 : ℝ) * #AB.2
 have ha : (m₀ : ℝ) * m₀ ≤ a := by
  have h1 : (m₀ : ℝ) ≤ #AB.1 := by exact_mod_cast hA
  have h2 : (m₀ : ℝ) ≤ #AB.2 := by exact_mod_cast hB
  exact mul_le_mul h1 h2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
 have hsplit : unifBad m₀ θ p AB ⊆
   (Epairs N).powerset.filter (fun S => cnt S AB.1 AB.2 ≤ ⌊(1 - θ) * p * a⌋₊) ∪
   (Epairs N).powerset.filter (fun S => ⌊(1 + θ) * p * a⌋₊ < cnt S AB.1 AB.2) := by
  intro S hS
  unfold unifBad at hS
  obtain ⟨h1, h2⟩ := mem_filter.mp hS
  rcases h2 with h | h
  · exact mem_union_left _ (mem_filter.mpr ⟨h1, h⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨h1, h⟩)
 have hwt : ∀ S, 0 ≤ wt (Epairs N) p S := wt_nonneg hp0 hp1
 refine (sum_le_sum_of_subset_of_nonneg hsplit fun S _ _ => hwt S).trans ?_
 set L1 := (Epairs N).powerset.filter (fun S => cnt S AB.1 AB.2 ≤ ⌊(1 - θ) * p * a⌋₊)
 set L2 := (Epairs N).powerset.filter (fun S => ⌊(1 + θ) * p * a⌋₊ < cnt S AB.1 AB.2)
 have hui := sum_union_inter (s₁ := L1) (s₂ := L2) (f := fun S => wt (Epairs N) p S)
 have hin0 : 0 ≤ ∑ S ∈ L1 ∩ L2, wt (Epairs N) p S := sum_nonneg fun S _ => hwt S
 have hlow : ∑ S ∈ L1, wt (Epairs N) p S ≤ Real.exp (-(θ ^ 2 * p * a / 4)) :=
  pair_edges_lower AB.1 AB.2 hd hp0 hp1 hθ0 hθ1 ⌊(1 - θ) * p * a⌋₊ (by
   have h1 : 0 ≤ 1 - θ := by linarith
   have h2 : 0 ≤ a := by positivity
   exact Nat.floor_le (by positivity))
 have hup : ∑ S ∈ L2, wt (Epairs N) p S ≤ Real.exp (-(θ ^ 2 * p * a / 6)) :=
  pair_edges_wt AB.1 AB.2 hd hp0 hp1 hθ0 hθ1 ⌊(1 + θ) * p * a⌋₊ (Nat.lt_floor_add_one _).le
 have e1 : Real.exp (-(θ ^ 2 * p * a / 4)) ≤ Real.exp (-(θ ^ 2 * p * ((m₀ : ℝ) * m₀) / 6)) := by
  refine Real.exp_le_exp.mpr (neg_le_neg ?_)
  have h0 : 0 ≤ θ ^ 2 * p := mul_nonneg (sq_nonneg _) hp0
  have h1 : 0 ≤ (m₀ : ℝ) * m₀ := by positivity
  have := mul_le_mul_of_nonneg_left ha h0
  nlinarith
 have e2 : Real.exp (-(θ ^ 2 * p * a / 6)) ≤ Real.exp (-(θ ^ 2 * p * ((m₀ : ℝ) * m₀) / 6)) := by
  refine Real.exp_le_exp.mpr (neg_le_neg ?_)
  have h0 : 0 ≤ θ ^ 2 * p := mul_nonneg (sq_nonneg _) hp0
  have := mul_le_mul_of_nonneg_left ha h0
  linarith
 linarith
theorem unif_of_avoid (S : Finset (Sym2 (Fin N))) (m₀ : ℕ) (θ p : ℝ) (hp0 : 0 ≤ p) (hθ0 : 0 ≤ θ)
  (hS : ∀ AB ∈ PrsGe N m₀, S ∉ unifBad m₀ θ p AB) (hSE : S ⊆ Epairs N) : Unif S m₀ θ p := by
 classical
 intro A B hAB hA hB
 have hmem : (A, B) ∈ PrsGe N m₀ := by
  unfold PrsGe
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_powerset.mpr (subset_univ _),
   mem_powerset.mpr (subset_univ _)⟩, hAB, hA, hB⟩
 have h := hS _ hmem
 unfold unifBad at h
 simp only [mem_filter, mem_powerset, not_and, not_or, not_le, not_lt] at h
 obtain ⟨h1, h2⟩ := h hSE
 refine ⟨?_, ?_⟩
 · have h3 := Nat.lt_floor_add_one ((1 - θ) * p * ((#A : ℝ) * #B))
   have h4 : ((⌊(1 - θ) * p * ((#A : ℝ) * #B)⌋₊ : ℕ) : ℝ) + 1 ≤ cnt S A B := by exact_mod_cast h1
   linarith
 · have h3 : (cnt S A B : ℝ) ≤ ⌊(1 + θ) * p * ((#A : ℝ) * #B)⌋₊ := by exact_mod_cast h2
   have h4 : ((⌊(1 + θ) * p * ((#A : ℝ) * #B)⌋₊ : ℕ) : ℝ) ≤ (1 + θ) * p * ((#A : ℝ) * #B) := by
    apply Nat.floor_le
    have : (0 : ℝ) ≤ (#A : ℝ) * #B := by positivity
    have : 0 ≤ 1 + θ := by linarith
    positivity
   linarith
end DPKLR
namespace DPKLR
open Finset DPChernoff DPUpper
variable {N : ℕ}
abbrev gS (S : Finset (Sym2 (Fin N))) : SimpleGraph (Fin N) := SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin N)))
open Classical in
lemma interedges_gS (S : Finset (Sym2 (Fin N))) (A B : Finset (Fin N)) (hAB : Disjoint A B) :
  #((gS S).interedges A B) = cnt S A B := by
 unfold SimpleGraph.interedges Rel.interedges cnt
 congr 1
 refine filter_congr fun ab hab => ?_
 obtain ⟨ha, hb⟩ := mem_product.mp hab
 rw [SimpleGraph.fromEdgeSet_adj]
 simp only [mem_coe]
 exact ⟨fun h => h.1, fun h => ⟨h, fun e => Finset.disjoint_left.mp hAB ha (e ▸ hb)⟩⟩
open Classical in
theorem bounded_of_unif (S : Finset (Sym2 (Fin N))) (m₀ : ℕ) {θ p : ℝ} (hU : Unif S m₀ θ p) :
  DPEnergy.Bounded (gS S) ((1 + θ) * p) m₀ := by
 intro X Y hXY hX hY
 have hX' : m₀ ≤ #X := by exact_mod_cast hX
 have hY' : m₀ ≤ #Y := by exact_mod_cast hY
 rw [interedges_gS S X Y hXY]
 have := (hU X Y hXY hX' hY').2
 linarith
end DPKLR
namespace DPKLR
open Finset DPChernoff DPUpper DPEnergy
variable {N : ℕ}
lemma bounded_mono {α : Type*} [DecidableEq α] {G H : SimpleGraph α} [DecidableRel G.Adj]
  [DecidableRel H.Adj] (hGH : G ≤ H) {q q' m₀ m₀' : ℝ} (hq : q ≤ q') (hm : m₀' ≤ m₀)
  (hb : Bounded H q m₀') : Bounded G q' m₀ := by
 intro X Y hXY hX hY
 have h1 : #(G.interedges X Y) ≤ #(H.interedges X Y) := by
  refine card_le_card fun e he => ?_
  rw [SimpleGraph.interedges, Rel.mem_interedges_iff] at he ⊢
  exact ⟨he.1, he.2.1, hGH he.2.2⟩
 have h2 := hb X Y hXY (hm.trans hX) (hm.trans hY)
 have h3 : (0 : ℝ) ≤ #X * #Y := by positivity
 calc (#(G.interedges X Y) : ℝ) ≤ #(H.interedges X Y) := by exact_mod_cast h1
   _ ≤ q * #X * #Y := h2
   _ ≤ q' * #X * #Y := by nlinarith
end DPKLR
namespace DPKLR
open Finset DPEnergy
lemma eC_eq_interedges {α : Type*} [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
  (A B : Finset α) : GKRS.eC G.Adj A B = #(G.interedges A B) := by
 unfold GKRS.eC SimpleGraph.interedges Rel.interedges
 rfl
end DPKLR
namespace DPIterClean
open Finset DPEnergy
variable {α ι : Type*} [DecidableEq α] [Fintype ι] [DecidableEq ι]
 (G : SimpleGraph α) [DecidableRel G.Adj] (P : ι → Finset α) (Z₀ : Finset α) (D : ℝ)
def Heavy (Z : Finset α) (v : α) : Prop :=
 ∃ i j, i ≠ j ∧ v ∈ P i ∧ D ≤ #((P j ∩ Z).filter (G.Adj v))
inductive Valid : List α → Prop
 | nil : Valid []
 | snoc (l : List α) (v : α) : Valid l → v ∉ Z₀ ∪ l.toFinset → Heavy G P D (Z₀ ∪ l.toFinset) v →
   Valid (l ++ [v])
variable {G P Z₀ D}
lemma heavy_mono {Z Z' : Finset α} (h : Z ⊆ Z') {v : α} (hv : Heavy G P D Z v) : Heavy G P D Z' v := by
 obtain ⟨i, j, hij, hvi, hD⟩ := hv
 refine ⟨i, j, hij, hvi, hD.trans ?_⟩
 exact_mod_cast card_le_card (filter_subset_filter _ (inter_subset_inter_left h))
lemma valid_heavy {l : List α} (hl : Valid G P Z₀ D l) : ∀ v ∈ l, Heavy G P D (Z₀ ∪ l.toFinset) v := by
 induction hl with
 | nil => intro v hv; simp at hv
 | snoc l v hl hv hH ih =>
  intro w hw
  have hsub : Z₀ ∪ l.toFinset ⊆ Z₀ ∪ (l ++ [v]).toFinset := by
   intro x hx; simp only [mem_union, List.mem_toFinset, List.mem_append] at hx ⊢; tauto
  rcases List.mem_append.mp hw with hw | hw
  · exact heavy_mono hsub (ih w hw)
  · rw [List.mem_singleton.mp hw]; exact heavy_mono hsub hH
lemma valid_nodup {l : List α} (hl : Valid G P Z₀ D l) : l.Nodup := by
 induction hl with
 | nil => exact List.nodup_nil
 | snoc l v hl hv hH ih =>
  rw [List.nodup_append]
  refine ⟨ih, List.nodup_singleton v, ?_⟩
  intro a ha b hb hab
  rw [List.mem_singleton.mp hb] at hab
  exact hv (mem_union_right _ (List.mem_toFinset.mpr (hab ▸ ha)))
set_option maxHeartbeats 2000000 in
theorem valid_bound (hPd : ∀ i j, i ≠ j → Disjoint (P i) (P j)) {q : ℝ} (hq : 0 ≤ q) (m₀ : ℕ)
  (hm₀ : 1 ≤ m₀) (hb : Bounded G q m₀) (hPm : ∀ j, m₀ ≤ #(P j))
  (hD : ∀ j, q * ((#(Z₀ ∩ P j) : ℝ) + Fintype.card ι * m₀ + m₀) < D) :
  ∀ l, Valid G P Z₀ D l → ∀ i, #(l.toFinset ∩ P i) ≤ Fintype.card ι * m₀ := by
 intro l hl
 induction hl with
 | nil => intro i; simp
 | snoc l v hl hv hH ih =>
  set l' := l ++ [v]
  set Z := Z₀ ∪ l'.toFinset
  have hZj : ∀ j, (#(P j ∩ Z) : ℝ) ≤ #(Z₀ ∩ P j) + Fintype.card ι * m₀ + 1 := by
   intro j
   have h1 : P j ∩ Z ⊆ (Z₀ ∩ P j) ∪ ((l.toFinset ∩ P j) ∪ {v}) := by
    intro x hx
    obtain ⟨hxP, hxZ⟩ := mem_inter.mp hx
    simp only [Z, l', mem_union, List.mem_toFinset, List.mem_append, List.mem_singleton] at hxZ
    simp only [mem_union, mem_inter, List.mem_toFinset, mem_singleton]
    tauto
   have h2 := (card_le_card h1).trans ((card_union_le _ _).trans (Nat.add_le_add_left
    ((card_union_le _ _).trans (Nat.add_le_add_right (ih j) _)) _))
   rw [card_singleton] at h2
   exact_mod_cast h2
  have hcls : ∀ i j, i ≠ j →
    #((l'.toFinset ∩ P i).filter fun w => D ≤ #((P j ∩ Z).filter (G.Adj w))) < m₀ := by
   intro i j hij
   by_contra hcon
   push_neg at hcon
   obtain ⟨A, hAsub, hAc⟩ := exists_subset_card_eq hcon
   obtain ⟨B, hB1, hB2, hBc⟩ : ∃ B, P j ∩ Z ⊆ B ∧ B ⊆ P j ∧ #B = max #(P j ∩ Z) m₀ := by
    obtain ⟨B, h1, h2, h3⟩ := exists_subsuperset_card_eq (inter_subset_left : P j ∩ Z ⊆ P j)
     (le_max_left _ _) (max_le (card_le_card inter_subset_left) (hPm j))
    exact ⟨B, h1, h2, h3⟩
   have hAP : A ⊆ P i := fun x hx => (mem_inter.mp (mem_filter.mp (hAsub hx)).1).2
   have hAB : Disjoint A B := disjoint_of_subset_left hAP (disjoint_of_subset_right hB2 (hPd i j hij))
   have hup := hb A B hAB (by rw [hAc]) (by rw [hBc]; exact_mod_cast le_max_right _ _)
   have hlow : D * m₀ ≤ (#(G.interedges A B) : ℝ) := by
    rw [← DPKLR.eC_eq_interedges G A B, GKRS.eC_eq_sum]
    push_cast
    calc D * m₀ = ∑ _w ∈ A, D := by rw [sum_const, hAc, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ w ∈ A, (#(B.filter (G.Adj w)) : ℝ) := by
        refine sum_le_sum fun w hw => ?_
        have h1 := (mem_filter.mp (hAsub hw)).2
        exact h1.trans (by exact_mod_cast card_le_card (filter_subset_filter _ hB1))
   have hBle : (#B : ℝ) ≤ #(Z₀ ∩ P j) + Fintype.card ι * m₀ + m₀ := by
    rw [hBc]
    rcases le_total #(P j ∩ Z) m₀ with h | h
    · rw [max_eq_right h]; push_cast; have : (0 : ℝ) ≤ #(Z₀ ∩ P j) + Fintype.card ι * m₀ := by positivity
      linarith
    · rw [max_eq_left h]; have := hZj j; have : (1 : ℝ) ≤ m₀ := by exact_mod_cast hm₀
      linarith
   have hm0 : (0 : ℝ) < m₀ := by exact_mod_cast hm₀
   have := hD j
   rw [hAc] at hup
   have : q * m₀ * #B ≤ q * m₀ * ((#(Z₀ ∩ P j) : ℝ) + Fintype.card ι * m₀ + m₀) :=
    mul_le_mul_of_nonneg_left hBle (by positivity)
   nlinarith
  intro i
  have hcover : l'.toFinset ∩ P i ⊆ (univ.filter (· ≠ i)).biUnion fun j =>
    (l'.toFinset ∩ P i).filter fun w => D ≤ #((P j ∩ Z).filter (G.Adj w)) := by
   intro w hw
   obtain ⟨i', j', hij', hwi', hD'⟩ := valid_heavy (Valid.snoc l v hl hv hH) w
    (List.mem_toFinset.mp (mem_inter.mp hw).1)
   have hii : i' = i := by
    by_contra hne
    exact Finset.disjoint_left.mp (hPd i' i hne) hwi' (mem_inter.mp hw).2
   subst hii
   exact mem_biUnion.mpr ⟨j', mem_filter.mpr ⟨mem_univ _, hij'.symm⟩, mem_filter.mpr ⟨hw, hD'⟩⟩
  refine (card_le_card hcover).trans (card_biUnion_le.trans ?_)
  calc ∑ j ∈ univ.filter (· ≠ i), #((l'.toFinset ∩ P i).filter fun w => D ≤ #((P j ∩ Z).filter (G.Adj w)))
      ≤ ∑ _j ∈ univ.filter (· ≠ i), m₀ := sum_le_sum fun j hj => (hcls i j (mem_filter.mp hj).2.symm).le
    _ ≤ Fintype.card ι * m₀ := by
        rw [sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ ((card_le_card (filter_subset _ _)).trans card_univ.le)
end DPIterClean
namespace DPIterClean
open Finset DPEnergy
variable {α ι : Type*} [DecidableEq α] [Fintype ι] [DecidableEq ι]
 {G : SimpleGraph α} [DecidableRel G.Adj] {P : ι → Finset α} {Z₀ : Finset α} {D : ℝ}
lemma valid_length (hPd : ∀ i j, i ≠ j → Disjoint (P i) (P j)) {q : ℝ} (hq : 0 ≤ q) (m₀ : ℕ)
  (hm₀ : 1 ≤ m₀) (hb : Bounded G q m₀) (hPm : ∀ j, m₀ ≤ #(P j))
  (hD : ∀ j, q * ((#(Z₀ ∩ P j) : ℝ) + Fintype.card ι * m₀ + m₀) < D) {l : List α}
  (hl : Valid G P Z₀ D l) : l.length ≤ Fintype.card ι * (Fintype.card ι * m₀) := by
 have hnd := valid_nodup hl
 rw [← List.toFinset_card_of_nodup hnd]
 have hsub : l.toFinset ⊆ univ.biUnion fun i => l.toFinset ∩ P i := by
  intro w hw
  obtain ⟨i, -, -, hwi, -⟩ := valid_heavy hl w (List.mem_toFinset.mp hw)
  exact mem_biUnion.mpr ⟨i, mem_univ _, mem_inter.mpr ⟨hw, hwi⟩⟩
 refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
 calc ∑ i, #(l.toFinset ∩ P i) ≤ ∑ _i : ι, Fintype.card ι * m₀ :=
       sum_le_sum fun i _ => valid_bound hPd hq m₀ hm₀ hb hPm hD l hl i
   _ = Fintype.card ι * (Fintype.card ι * m₀) := by rw [sum_const, card_univ, smul_eq_mul]
open Classical in
theorem exists_closed (hPd : ∀ i j, i ≠ j → Disjoint (P i) (P j)) {q : ℝ} (hq : 0 ≤ q) (m₀ : ℕ)
  (hm₀ : 1 ≤ m₀) (hb : Bounded G q m₀) (hPm : ∀ j, m₀ ≤ #(P j))
  (hD : ∀ j, q * ((#(Z₀ ∩ P j) : ℝ) + Fintype.card ι * m₀ + m₀) < D) :
  ∃ Z, Z₀ ⊆ Z ∧ (∀ j, #((Z \ Z₀) ∩ P j) ≤ Fintype.card ι * m₀) ∧
   ∀ i j, i ≠ j → ∀ v ∈ P i, v ∉ Z → (#((P j ∩ Z).filter (G.Adj v)) : ℝ) < D := by
 set Lmax := Fintype.card ι * (Fintype.card ι * m₀)
 set Q : ℕ → Prop := fun n => ∃ l, Valid G P Z₀ D l ∧ l.length = n
 have hQ0 : Q 0 := ⟨[], Valid.nil, rfl⟩
 set n := Nat.findGreatest Q Lmax
 have hQn : Q n := Nat.findGreatest_spec (Nat.zero_le _) hQ0
 obtain ⟨l, hl, hln⟩ := hQn
 refine ⟨Z₀ ∪ l.toFinset, subset_union_left, fun j => ?_, fun i j hij v hv hvZ => ?_⟩
 · have hs : (Z₀ ∪ l.toFinset) \ Z₀ ∩ P j ⊆ l.toFinset ∩ P j := by
    intro x hx
    simp only [mem_inter, mem_sdiff, mem_union] at hx ⊢
    tauto
   exact (card_le_card hs).trans (valid_bound hPd hq m₀ hm₀ hb hPm hD l hl j)
 · by_contra hcon
   push_neg at hcon
   have hv' : Valid G P Z₀ D (l ++ [v]) := Valid.snoc l v hl hvZ ⟨i, j, hij, hv, hcon⟩
   have hlen := valid_length hPd hq m₀ hm₀ hb hPm hD hv'
   rw [List.length_append, List.length_singleton, hln] at hlen
   have hQ1 : Q (n + 1) := ⟨l ++ [v], hv', by rw [List.length_append, hln]; rfl⟩
   have h2 : n + 1 ≤ n := Nat.le_findGreatest (P := Q) hlen hQ1
   omega
end DPIterClean
namespace DPIterClean
open Finset DPEnergy DPSparseRegular DPClean
variable {α ι : Type*} [DecidableEq α] [Fintype ι] [DecidableEq ι]
set_option maxHeartbeats 1000000 in
theorem clean_iter (F : SimpleGraph α) [DecidableRel F.Adj] (P : ι → Finset α) (ε p d : ℝ)
  (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hreg : ∀ i j, i ≠ j → SparseRegular F ε p (P i) (P j))
  (hd : ∀ i j, i ≠ j → d ≤ (F.edgeDensity (P i) (P j) : ℝ))
  (hPd : ∀ i j, i ≠ j → Disjoint (P i) (P j)) (X : Finset α) {q D : ℝ} (hq : 0 ≤ q) (m₀ : ℕ)
  (hm₀ : 1 ≤ m₀) (hb : Bounded F q m₀) (hPm : ∀ j, m₀ ≤ #(P j))
  (hD : ∀ j, q * ((Fintype.card ι * ε * #(P j) + #(X ∩ P j) : ℝ) + Fintype.card ι * m₀ + m₀) < D) :
  ∃ Z, X ⊆ Z ∧
   (∀ j, (#(Z ∩ P j) : ℝ) ≤ Fintype.card ι * ε * #(P j) + #(X ∩ P j) + Fintype.card ι * m₀) ∧
   ∀ i j, i ≠ j → ∀ v ∈ P i, v ∉ Z → (d - ε * p) * #(P j) - D ≤ #((P j \ Z).filter (F.Adj v)) := by
 classical
 set Z₀ := X ∪ univ.biUnion fun i => bad F P ε p i
 have hZ₀P : ∀ j, (#(Z₀ ∩ P j) : ℝ) ≤ Fintype.card ι * ε * #(P j) + #(X ∩ P j) := by
  intro j
  have h1 : Z₀ ∩ P j ⊆ bad F P ε p j ∪ (X ∩ P j) := by
   intro v hv
   obtain ⟨hvZ, hvP⟩ := mem_inter.mp hv
   rcases mem_union.mp hvZ with h | h
   · exact mem_union_right _ (mem_inter.mpr ⟨h, hvP⟩)
   · obtain ⟨i, -, hi⟩ := mem_biUnion.mp h
     by_cases hij : i = j
     · subst hij; exact mem_union_left _ hi
     · exact absurd hvP (Finset.disjoint_left.mp (hPd i j hij) (bad_subset i hi))
  have h2 := card_le_card h1
  have h3 := card_bad_le hε0 hε1 hreg j
  have h4 : (#(bad F P ε p j ∪ (X ∩ P j)) : ℝ) ≤ #(bad F P ε p j) + #(X ∩ P j) := by
   exact_mod_cast card_union_le _ _
  have h5 : (#(Z₀ ∩ P j) : ℝ) ≤ #(bad F P ε p j ∪ (X ∩ P j)) := by exact_mod_cast h2
  linarith
 have hD' : ∀ j, q * ((#(Z₀ ∩ P j) : ℝ) + Fintype.card ι * m₀ + m₀) < D := by
  intro j
  refine lt_of_le_of_lt ?_ (hD j)
  have := hZ₀P j
  exact mul_le_mul_of_nonneg_left (by linarith) hq
 obtain ⟨Z, hZ₀Z, hZc, hZcl⟩ := exists_closed (G := F) (P := P) (Z₀ := Z₀) hPd hq m₀ hm₀ hb hPm hD'
 refine ⟨Z, subset_union_left.trans hZ₀Z, fun j => ?_, fun i j hij v hv hvZ => ?_⟩
 · have h1 : Z ∩ P j ⊆ (Z₀ ∩ P j) ∪ ((Z \ Z₀) ∩ P j) := by
    intro x hx
    by_cases h : x ∈ Z₀
    · exact mem_union_left _ (mem_inter.mpr ⟨h, (mem_inter.mp hx).2⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨(mem_inter.mp hx).1, h⟩, (mem_inter.mp hx).2⟩)
   have h2 : (#(Z ∩ P j) : ℝ) ≤ #(Z₀ ∩ P j) + #((Z \ Z₀) ∩ P j) := by
    exact_mod_cast (card_le_card h1).trans (card_union_le _ _)
   have h3 : (#((Z \ Z₀) ∩ P j) : ℝ) ≤ Fintype.card ι * m₀ := by exact_mod_cast hZc j
   linarith [hZ₀P j]
 ·
  have hvbad : v ∉ bad F P ε p i := fun h => hvZ (hZ₀Z (mem_union_right _ (mem_biUnion.mpr ⟨i, mem_univ _, h⟩)))
  have hdeg : ((F.edgeDensity (P i) (P j) : ℝ) - ε * p) * #(P j) ≤ #((P j).filter (F.Adj v)) := by
   by_contra hlt
   push_neg at hlt
   exact hvbad (mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, fun h => hij h.symm⟩,
    mem_filter.mpr ⟨hv, hlt⟩⟩)
  have hcl := hZcl i j hij v hv hvZ
  have hsplit : (P j).filter (F.Adj v) ⊆ (P j \ Z).filter (F.Adj v) ∪ (P j ∩ Z).filter (F.Adj v) := by
   intro x hx
   obtain ⟨hxP, hxa⟩ := mem_filter.mp hx
   by_cases hxZ : x ∈ Z
   · exact mem_union_right _ (mem_filter.mpr ⟨mem_inter.mpr ⟨hxP, hxZ⟩, hxa⟩)
   · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxP, hxZ⟩, hxa⟩)
  have h1 : (#((P j).filter (F.Adj v)) : ℝ) ≤
    #((P j \ Z).filter (F.Adj v)) + #((P j ∩ Z).filter (F.Adj v)) := by
   exact_mod_cast (card_le_card hsplit).trans (card_union_le _ _)
  have h2 : (d - ε * p) * #(P j) ≤ ((F.edgeDensity (P i) (P j) : ℝ) - ε * p) * #(P j) :=
   mul_le_mul_of_nonneg_right (by linarith [hd i j hij]) (Nat.cast_nonneg _)
  linarith
end DPIterClean
namespace DPChernoff
open Finset
variable {β : Type*} [DecidableEq β]
theorem tail2 (E Q : Finset β) (hQ : Q ⊆ E) {p μ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
  (hμ : p * #Q ≤ μ) (k : ℕ) (hk : 2 * μ ≤ k) :
  ∑ S ∈ E.powerset.filter (fun S => k ≤ #(S ∩ Q)), wt E p S ≤ Real.exp (-(μ / 4)) := by
 refine (markov_upper E Q hQ hp0 hp1 (l := 2) (by norm_num) k).trans ?_
 have h1 : (1 - p + p * 2) ^ #Q ≤ Real.exp μ := by
  rw [show (1 - p + p * 2) = 1 + p by ring]
  calc (1 + p) ^ #Q ≤ Real.exp p ^ #Q :=
        pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp p]) _
    _ = Real.exp (p * #Q) := by rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ Real.exp μ := Real.exp_le_exp.mpr hμ
 have hμ0 : 0 ≤ μ := le_trans (by positivity) hμ
 have hlog : (5 : ℝ) / 8 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
 have h2 : Real.exp (2 * μ * Real.log 2) ≤ (2 : ℝ) ^ k := by
  rw [show (2 : ℝ) ^ k = Real.exp (k * Real.log 2) by
   rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_nat_mul, Real.exp_log (by norm_num)]]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hk (Real.log_nonneg (by norm_num)))
 rw [div_le_iff₀ (by positivity)]
 calc (1 - p + p * 2) ^ #Q ≤ Real.exp μ := h1
   _ ≤ Real.exp (-(μ / 4)) * Real.exp (2 * μ * Real.log 2) := by
       rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
   _ ≤ Real.exp (-(μ / 4)) * 2 ^ k := mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
end DPChernoff
namespace DPKLR
open Finset DPChernoff DPUpper
variable {N : ℕ}
lemma cnt_split (S : Finset (Sym2 (Fin N))) (U X : Finset (Fin N)) :
  cnt S U X ≤ cnt S (U \ X) X + cnt S (U ∩ X) (X \ U) + cnt S (U ∩ X) (U ∩ X) := by
 unfold cnt
 have hsub : (U ×ˢ X).filter (fun ab => s(ab.1, ab.2) ∈ S) ⊆
   ((U \ X) ×ˢ X).filter (fun ab => s(ab.1, ab.2) ∈ S) ∪
   (((U ∩ X) ×ˢ (X \ U)).filter (fun ab => s(ab.1, ab.2) ∈ S) ∪
    ((U ∩ X) ×ˢ (U ∩ X)).filter (fun ab => s(ab.1, ab.2) ∈ S)) := by
  rintro ⟨a, b⟩ h
  simp only [mem_filter, mem_product, mem_union, mem_sdiff, mem_inter] at h ⊢
  tauto
 refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
 have := card_union_le (((U ∩ X) ×ˢ (X \ U)).filter (fun ab => s(ab.1, ab.2) ∈ S))
  (((U ∩ X) ×ˢ (U ∩ X)).filter (fun ab => s(ab.1, ab.2) ∈ S))
 omega
lemma cnt_self_le (S : Finset (Sym2 (Fin N))) (A : Finset (Fin N)) :
  cnt S A A ≤ 2 * #(S ∩ A.sym2) := by
 unfold cnt
 refine (card_le_mul_card_image (f := fun ab : Fin N × Fin N => s(ab.1, ab.2)) _ 2 ?_).trans
  (Nat.mul_le_mul_left _ (card_le_card ?_))
 · intro e he
   obtain ⟨⟨a, b⟩, -, rfl⟩ := mem_image.mp he
   calc #(((A ×ˢ A).filter fun ab => s(ab.1, ab.2) ∈ S).filter fun x => s(x.1, x.2) = s(a, b))
       ≤ #({(a, b), (b, a)} : Finset (Fin N × Fin N)) := by
         refine card_le_card fun x hx => ?_
         obtain ⟨-, hx⟩ := mem_filter.mp hx
         rcases Sym2.eq_iff.mp hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
         · simp [Prod.ext_iff, h1, h2]
         · simp [Prod.ext_iff, h1, h2]
     _ ≤ 2 := card_le_two
 · intro e he
   obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.mp he
   obtain ⟨h1, h2⟩ := mem_filter.mp hab
   obtain ⟨ha, hb⟩ := mem_product.mp h1
   exact mem_inter.mpr ⟨h2, Finset.mk_mem_sym2_iff.mpr ⟨ha, hb⟩⟩
lemma card_sym2_le (A : Finset (Fin N)) : (#(A.sym2) : ℝ) ≤ ((#A : ℝ) ^ 2 + #A) / 2 := by
 rw [card_sym2, Nat.choose_two_right]
 have h := Nat.cast_div_le (α := ℝ) (m := (#A + 1) * (#A + 1 - 1)) (n := 2)
 refine h.trans (le_of_eq ?_)
 simp only [Nat.add_sub_cancel]
 push_cast; ring
open Classical in
noncomputable def uuBadP (κ p : ℝ) (AB : Finset (Fin N) × Finset (Fin N)) : Finset (Finset (Sym2 (Fin N))) :=
 (Epairs N).powerset.filter fun S =>
  ⌈2 * (p * ((#AB.1 : ℝ) * #AB.2) + κ)⌉₊ ≤ cnt S AB.1 AB.2
open Classical in
noncomputable def uuBadS (κ p : ℝ) (A : Finset (Fin N)) : Finset (Finset (Sym2 (Fin N))) :=
 (Epairs N).powerset.filter fun S =>
  ⌈2 * (p * (((#A : ℝ) ^ 2 + #A) / 2) + κ / 2)⌉₊ ≤ #(S ∩ A.sym2)
open Classical in
noncomputable def DPairs (N : ℕ) : Finset (Finset (Fin N) × Finset (Fin N)) :=
 ((univ : Finset (Fin N)).powerset ×ˢ (univ : Finset (Fin N)).powerset).filter
  fun AB => Disjoint AB.1 AB.2
set_option maxHeartbeats 1000000 in
open Classical in
theorem uu_union {p κ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hκ : 0 ≤ κ) :
  ∑ AB ∈ DPairs N, ∑ S ∈ uuBadP κ p AB, wt (Epairs N) p S +
   ∑ A ∈ (univ : Finset (Fin N)).powerset, ∑ S ∈ uuBadS κ p A, wt (Epairs N) p S ≤
   4 ^ N * Real.exp (-(κ / 4)) + 2 ^ N * Real.exp (-(κ / 8)) := by
 have hc1 : (#(DPairs N) : ℝ) ≤ 4 ^ N := by
  have : #(DPairs N) ≤ 2 ^ N * 2 ^ N := by
   unfold DPairs
   refine (card_filter_le _ _).trans (le_of_eq ?_)
   rw [card_product, card_powerset, card_univ, Fintype.card_fin]
  have h4 : (4 : ℝ) ^ N = 2 ^ N * 2 ^ N := by rw [← mul_pow]; norm_num
  rw [h4]; exact_mod_cast this
 have hc2 : (#((univ : Finset (Fin N)).powerset) : ℝ) = 2 ^ N := by
  rw [card_powerset, card_univ, Fintype.card_fin]; push_cast; rfl
 have h1 : ∑ AB ∈ DPairs N, ∑ S ∈ uuBadP κ p AB, wt (Epairs N) p S ≤
   (#(DPairs N) : ℝ) * Real.exp (-(κ / 4)) := by
  rw [← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun AB hAB => ?_
  have hd : Disjoint AB.1 AB.2 := by unfold DPairs at hAB; exact (mem_filter.mp hAB).2
  have hsub : uuBadP κ p AB ⊆ (Epairs N).powerset.filter
    (fun S => ⌈2 * (p * ((#AB.1 : ℝ) * #AB.2) + κ)⌉₊ ≤ #(S ∩ Qpairs AB.1 AB.2)) := by
   intro S hS
   unfold uuBadP at hS
   obtain ⟨h1, h2⟩ := mem_filter.mp hS
   unfold cnt at h2
   rw [pair_count_eq _ _ hd] at h2
   exact mem_filter.mpr ⟨h1, h2⟩
  refine (sum_le_sum_of_subset_of_nonneg hsub fun S _ _ => wt_nonneg hp0 hp1 S).trans ?_
  refine (tail2 (Epairs N) (Qpairs AB.1 AB.2) (Qpairs_subset hd) hp0 hp1
   (μ := p * ((#AB.1 : ℝ) * #AB.2) + κ) ?_ _ (Nat.le_ceil _)).trans ?_
  · rw [card_Qpairs hd]; push_cast; linarith
  · refine Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right ?_ (by norm_num)))
    have : 0 ≤ p * ((#AB.1 : ℝ) * #AB.2) := by positivity
    linarith
 have h2 : ∑ A ∈ (univ : Finset (Fin N)).powerset, ∑ S ∈ uuBadS κ p A, wt (Epairs N) p S ≤
   (#((univ : Finset (Fin N)).powerset) : ℝ) * Real.exp (-(κ / 8)) := by
  rw [← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun A _ => ?_
  set Q := A.sym2.filter fun e => ¬ e.IsDiag
  have hQ : Q ⊆ Epairs N := fun e he => mem_filter.mpr ⟨Finset.sym2_mono (subset_univ A)
   (mem_filter.mp he).1, (mem_filter.mp he).2⟩
  have hsub : uuBadS κ p A ⊆ (Epairs N).powerset.filter
    (fun S => ⌈2 * (p * (((#A : ℝ) ^ 2 + #A) / 2) + κ / 2)⌉₊ ≤ #(S ∩ Q)) := by
   intro S hS
   unfold uuBadS at hS
   obtain ⟨h1, h2⟩ := mem_filter.mp hS
   refine mem_filter.mpr ⟨h1, h2.trans (card_le_card fun e he => ?_)⟩
   obtain ⟨heS, heA⟩ := mem_inter.mp he
   have hE := (mem_powerset.mp h1) heS
   exact mem_inter.mpr ⟨heS, mem_filter.mpr ⟨heA, (mem_filter.mp hE).2⟩⟩
  refine (sum_le_sum_of_subset_of_nonneg hsub fun S _ _ => wt_nonneg hp0 hp1 S).trans ?_
  refine (tail2 (Epairs N) Q hQ hp0 hp1 (μ := p * (((#A : ℝ) ^ 2 + #A) / 2) + κ / 2) ?_ _
   (Nat.le_ceil _)).trans ?_
  · have h1 : (#Q : ℝ) ≤ ((#A : ℝ) ^ 2 + #A) / 2 :=
     le_trans (by exact_mod_cast card_le_card (filter_subset _ _)) (card_sym2_le A)
    have := mul_le_mul_of_nonneg_left h1 hp0
    linarith
  · refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    have : 0 ≤ p * (((#A : ℝ) ^ 2 + #A) / 2) := by positivity
    linarith
 have e1 := mul_le_mul_of_nonneg_right hc1 (Real.exp_pos (-(κ / 4))).le
 rw [hc2] at h2
 linarith
theorem uu_clause (S : Finset (Sym2 (Fin N))) {p κ cN : ℝ} (hp0 : 0 ≤ p) (hκ0 : 0 ≤ κ) (hcN : 2 ≤ cN)
  (hP : ∀ A B : Finset (Fin N), Disjoint A B → S ∉ uuBadP κ p (A, B))
  (hS : ∀ A : Finset (Fin N), S ∉ uuBadS κ p A) (hSE : S ⊆ Epairs N)
  (F₀ : SimpleGraph (Fin N)) [DecidableRel F₀.Adj] (U' X' : Finset (Fin N))
  (hF : ∀ u x, x ∈ X' → F₀.Adj u x → s(u, x) ∈ S) (hX : (#X' : ℝ) ≤ cN)
  (hκ : 6 * κ ≤ #U' * cN * p) :
  (#((U' ×ˢ X').filter fun e => F₀.Adj e.1 e.2) : ℝ) ≤ 4 * #U' * cN * p := by
 classical
 have hlt : ∀ A B : Finset (Fin N), Disjoint A B → (cnt S A B : ℝ) < 2 * (p * ((#A : ℝ) * #B) + κ) := by
  intro A B hAB
  have h := hP A B hAB
  unfold uuBadP at h
  simp only [mem_filter, mem_powerset, not_and, not_le] at h
  have h1 := h hSE
  have hv : (0 : ℝ) ≤ 2 * (p * ((#A : ℝ) * #B) + κ) := by positivity
  have h2 := Nat.ceil_lt_add_one hv
  have h3 : (cnt S A B : ℝ) + 1 ≤ ⌈2 * (p * ((#A : ℝ) * #B) + κ)⌉₊ := by exact_mod_cast h1
  linarith
 have hself : ∀ A : Finset (Fin N), (cnt S A A : ℝ) < 2 * (p * ((#A : ℝ) ^ 2 + #A) + κ) := by
  intro A
  have h := hS A
  unfold uuBadS at h
  simp only [mem_filter, mem_powerset, not_and, not_le] at h
  have h1 := h hSE
  have hv : (0 : ℝ) ≤ 2 * (p * (((#A : ℝ) ^ 2 + #A) / 2) + κ / 2) := by positivity
  have h2 := Nat.ceil_lt_add_one hv
  have h3 : (#(S ∩ A.sym2) : ℝ) + 1 ≤ ⌈2 * (p * (((#A : ℝ) ^ 2 + #A) / 2) + κ / 2)⌉₊ := by
   exact_mod_cast h1
  have h4 : (cnt S A A : ℝ) ≤ 2 * #(S ∩ A.sym2) := by exact_mod_cast cnt_self_le S A
  nlinarith
 have hle : #((U' ×ˢ X').filter fun e => F₀.Adj e.1 e.2) ≤ cnt S U' X' := by
  unfold cnt
  refine card_le_card fun e he => ?_
  obtain ⟨h1, h2⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨h1, hF e.1 e.2 (mem_product.mp h1).2 h2⟩
 have hsp := cnt_split S U' X'
 set A := U' ∩ X'
 have hd1 : Disjoint (U' \ X') X' := disjoint_sdiff_self_left
 have hd2 : Disjoint A (X' \ U') := disjoint_of_subset_left inter_subset_left disjoint_sdiff
 have b1 := hlt _ _ hd1
 have b2 := hlt _ _ hd2
 have b3 := hself A
 have hsz1 : (#(U' \ X') : ℝ) + #A = #U' := by
  have := card_sdiff_add_card_inter U' X'; exact_mod_cast this
 have hsz2 : (#(X' \ U') : ℝ) + #A = #X' := by
  have h := card_sdiff_add_card_inter X' U'
  rw [inter_comm] at h; exact_mod_cast h
 have hAU : (#A : ℝ) ≤ #U' := by exact_mod_cast card_le_card inter_subset_left
 have hAX : (#A : ℝ) ≤ #X' := by exact_mod_cast card_le_card inter_subset_right
 have hle' : (#((U' ×ˢ X').filter fun e => F₀.Adj e.1 e.2) : ℝ) ≤
   cnt S (U' \ X') X' + cnt S A (X' \ U') + cnt S A A := by exact_mod_cast hle.trans hsp
 have hU0 : (0 : ℝ) ≤ #U' := Nat.cast_nonneg _
 have hX0 : (0 : ℝ) ≤ #X' := Nat.cast_nonneg _
 have hA0 : (0 : ℝ) ≤ #A := Nat.cast_nonneg _
 have key : p * ((#(U' \ X') : ℝ) * #X') + p * ((#A : ℝ) * #(X' \ U')) + p * ((#A : ℝ) ^ 2 + #A)
   ≤ p * (#U' * cN) + p * #U' := by
  have e : (#(U' \ X') : ℝ) * #X' + #A * #(X' \ U') + (#A ^ 2 + #A) = #U' * #X' + #A := by
   have : (#(U' \ X') : ℝ) = #U' - #A := by linarith
   have : (#(X' \ U') : ℝ) = #X' - #A := by linarith
   subst_vars; nlinarith
  have h1 : (#U' : ℝ) * #X' + #A ≤ #U' * cN + #U' := by nlinarith
  nlinarith
 have hpU : p * #U' ≤ p * #U' * cN / 2 := by
  have : 0 ≤ p * #U' := by positivity
  nlinarith
 nlinarith
end DPKLR
namespace DPKLR
open Finset DPEnergy DPSparseRegular
variable {α : Type*} [DecidableEq α]
lemma sparse_of_reg (G : SimpleGraph α) [DecidableRel G.Adj] {ε p : ℝ} {x y : Finset α}
  (h : Reg G ε p x y) : SparseRegular G ε p x y := by
 intro x' hx' y' hy' h1 h2
 by_contra hc
 push_neg at hc
 exact h ⟨x', hx', y', hy', h1, h2, hc.le⟩
end DPKLR
namespace DPEqualize
open Finset DPChernoff
variable {α : Type*} [DecidableEq α] {ι : Type*} [DecidableEq ι]
set_option maxHeartbeats 1000000 in
theorem equalize2 (P : Finset α) (I : Finset ι) (Nb : ι → Finset α) (hN : ∀ i ∈ I, Nb i ⊆ P)
  {π γ : ℝ} (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) {γ' : ℝ} (hγ'0 : 0 ≤ γ') (hγ'1 : γ' ≤ 1) (nt e k : ℕ) (hnt : 1 ≤ nt)
  (hk : ∀ i ∈ I, (k : ℝ) ≤ (1 - γ) * π * #(Nb i))
  (hlo : ((nt - 1 : ℕ) : ℝ) ≤ (1 - γ') * π * #P)
  (hhi : (1 + γ') * π * #P ≤ ((nt + e + 1 : ℕ) : ℝ))
  (hsum : ∑ i ∈ I, Real.exp (-(γ ^ 2 * π * #(Nb i) / 4)) + Real.exp (-(γ' ^ 2 * π * #P / 4)) +
   Real.exp (-(γ' ^ 2 * π * #P / 6)) < 1) :
  ∃ T ⊆ P, #T = nt ∧ ∀ i ∈ I, k + 1 ≤ #(Nb i ∩ T) + e := by
 classical
 set Bad : Option (Option ι) → Finset (Finset α) := fun o => match o with
  | none => P.powerset.filter fun S => #(S ∩ P) ≤ nt - 1
  | some none => P.powerset.filter fun S => nt + e + 1 ≤ #(S ∩ P)
  | some (some i) => P.powerset.filter fun S => #(S ∩ Nb i) ≤ k
 set J : Finset (Option (Option ι)) := insert none (insert (some none) (I.image fun i => some (some i)))
 have hwt : ∀ S, 0 ≤ wt P π S := wt_nonneg hπ0 hπ1
 have hJsum : ∑ o ∈ J, ∑ S ∈ Bad o, wt P π S < 1 := by
  have hn1 : none ∉ insert (some none) (I.image fun i => some (some i)) := by simp
  have hn2 : (some none : Option (Option ι)) ∉ I.image fun i => some (some i) := by simp
  rw [sum_insert hn1, sum_insert hn2, sum_image (fun a _ b _ h => by simpa using h)]
  have b1 : ∑ S ∈ Bad none, wt P π S ≤ Real.exp (-(γ' ^ 2 * π * #P / 4)) := by
   refine (markov_lower P P subset_rfl hπ0 hπ1 (l := 1 - γ' / 2) (by linarith) (by linarith)
    (nt - 1)).trans ?_
   exact tail_lower π γ' #P (nt - 1) hπ0 hπ1 hγ'0 hγ'1 (by linarith)
  have b2 : ∑ S ∈ Bad (some none), wt P π S ≤ Real.exp (-(γ' ^ 2 * π * #P / 6)) := by
   refine (markov_upper P P subset_rfl hπ0 hπ1 (l := 1 + γ' / 2) (by linarith) (nt + e + 1)).trans ?_
   exact tail_upper π γ' #P (nt + e + 1) hπ0 hγ'0 hγ'1 (by linarith)
  have b3 : ∀ i ∈ I, ∑ S ∈ Bad (some (some i)), wt P π S ≤ Real.exp (-(γ ^ 2 * π * #(Nb i) / 4)) := by
   intro i hi
   refine (markov_lower P (Nb i) (hN i hi) hπ0 hπ1 (l := 1 - γ / 2) (by linarith) (by linarith)
    k).trans ?_
   exact tail_lower π γ #(Nb i) k hπ0 hπ1 hγ0 hγ1 (by linarith [hk i hi])
  have b3' := sum_le_sum b3
  linarith
 obtain ⟨S, hSP, hS⟩ := exists_avoid_wt P hπ0 hπ1 J Bad hJsum
 have hSP' : S ⊆ P := mem_powerset.mp hSP
 have hSc : #(S ∩ P) = #S := by rw [inter_eq_left.mpr hSP']
 have hlow : nt ≤ #S := by
  have := hS none (mem_insert_self _ _)
  simp only [Bad, mem_filter, hSP, true_and, not_le] at this
  omega
 have hhigh : #S ≤ nt + e := by
  have := hS (some none) (mem_insert_of_mem (mem_insert_self _ _))
  simp only [Bad, mem_filter, hSP, true_and, not_le] at this
  omega
 have hdeg : ∀ i ∈ I, k + 1 ≤ #(S ∩ Nb i) := by
  intro i hi
  have := hS (some (some i)) (mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ hi)))
  simp only [Bad, mem_filter, hSP, true_and, not_le] at this
  omega
 obtain ⟨T, hTS, hTc⟩ := exists_subset_card_eq hlow
 refine ⟨T, hTS.trans hSP', hTc, fun i hi => ?_⟩
 have h1 : S ∩ Nb i ⊆ (Nb i ∩ T) ∪ (S \ T) := by
  intro x hx
  obtain ⟨hxS, hxN⟩ := mem_inter.mp hx
  by_cases hxT : x ∈ T
  · exact mem_union_left _ (mem_inter.mpr ⟨hxN, hxT⟩)
  · exact mem_union_right _ (mem_sdiff.mpr ⟨hxS, hxT⟩)
 have h2 := (card_le_card h1).trans (card_union_le _ _)
 have h3 : #(S \ T) = #S - nt := by rw [card_sdiff_of_subset hTS, hTc]
 have := hdeg i hi
 omega
end DPEqualize
namespace DPEqualize
open Finset DPChernoff
variable {α : Type*} [DecidableEq α] {ι : Type*} [DecidableEq ι]
theorem equalize3 (P : Finset α) (I : Finset ι) (Nb : ι → Finset α) (hN : ∀ i ∈ I, Nb i ⊆ P)
  {γ γ' δ₀ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hγ'0 : 0 ≤ γ') (hγ'1 : γ' ≤ 1) (hδ0 : 0 ≤ δ₀)
  (nt h : ℕ) (hnt : 1 ≤ nt) (hP : nt + h ≤ #P) (hh : γ' * ((nt : ℝ) + h) ≤ h)
  (hδ : ∀ i ∈ I, δ₀ * #P ≤ #(Nb i))
  (hI : (#I : ℝ) * Real.exp (-(γ ^ 2 * ((nt : ℝ) + h) * δ₀ / 4)) ≤ 1 / 2)
  (hs : Real.exp (-(γ' ^ 2 * ((nt : ℝ) + h) / 6)) < 1 / 4) :
  ∃ T ⊆ P, #T = nt ∧ ∀ i ∈ I, (1 - γ) * ((nt : ℝ) + h) * δ₀ ≤ #(Nb i ∩ T) + 2 * h + 1 := by
 have hPpos : (0 : ℝ) < #P := by
  have : (1 : ℝ) ≤ #P := by exact_mod_cast (show 1 ≤ #P by omega)
  linarith
 set π : ℝ := ((nt : ℝ) + h) / #P with hπ
 have hπ0 : 0 ≤ π := by positivity
 have hπ1 : π ≤ 1 := by
  rw [hπ, div_le_one hPpos]; exact_mod_cast hP
 have hπP : π * #P = (nt : ℝ) + h := by rw [hπ]; field_simp
 set k : ℕ := ⌊(1 - γ) * ((nt : ℝ) + h) * δ₀⌋₊ with hkdef
 have hk : ∀ i ∈ I, (k : ℝ) ≤ (1 - γ) * π * #(Nb i) := by
  intro i hi
  have h1 : (k : ℝ) ≤ (1 - γ) * ((nt : ℝ) + h) * δ₀ := Nat.floor_le (by
   have : 0 ≤ 1 - γ := by linarith
   positivity)
  have h2 : ((nt : ℝ) + h) * δ₀ ≤ π * #(Nb i) := by
   have := hδ i hi
   calc ((nt : ℝ) + h) * δ₀ = π * (δ₀ * #P) := by rw [← hπP]; ring
     _ ≤ π * #(Nb i) := mul_le_mul_of_nonneg_left this hπ0
  have h3 : 0 ≤ 1 - γ := by linarith
  nlinarith
 have hlo : ((nt - 1 : ℕ) : ℝ) ≤ (1 - γ') * π * #P := by
  rw [mul_assoc, hπP]
  have : ((nt - 1 : ℕ) : ℝ) = (nt : ℝ) - 1 := by
   rw [Nat.cast_sub hnt]; simp
  rw [this]; nlinarith
 have hhi : (1 + γ') * π * #P ≤ ((nt + 2 * h + 1 : ℕ) : ℝ) := by
  rw [mul_assoc, hπP]; push_cast; nlinarith
 have hsum : ∑ i ∈ I, Real.exp (-(γ ^ 2 * π * #(Nb i) / 4)) + Real.exp (-(γ' ^ 2 * π * #P / 4)) +
   Real.exp (-(γ' ^ 2 * π * #P / 6)) < 1 := by
  have e1 : ∑ i ∈ I, Real.exp (-(γ ^ 2 * π * #(Nb i) / 4)) ≤
    ∑ _i ∈ I, Real.exp (-(γ ^ 2 * ((nt : ℝ) + h) * δ₀ / 4)) := by
   refine sum_le_sum fun i hi => Real.exp_le_exp.mpr ?_
   have h2 : ((nt : ℝ) + h) * δ₀ ≤ π * #(Nb i) := by
    have := hδ i hi
    calc ((nt : ℝ) + h) * δ₀ = π * (δ₀ * #P) := by rw [← hπP]; ring
      _ ≤ π * #(Nb i) := mul_le_mul_of_nonneg_left this hπ0
   have hg : 0 ≤ γ ^ 2 := sq_nonneg γ
   nlinarith
  rw [sum_const, nsmul_eq_mul] at e1
  have e2 : Real.exp (-(γ' ^ 2 * π * #P / 4)) ≤ Real.exp (-(γ' ^ 2 * ((nt : ℝ) + h) / 6)) := by
   refine Real.exp_le_exp.mpr ?_
   rw [mul_assoc, hπP]
   have : 0 ≤ γ' ^ 2 * ((nt : ℝ) + h) := by positivity
   linarith
  have e3 : Real.exp (-(γ' ^ 2 * π * #P / 6)) = Real.exp (-(γ' ^ 2 * ((nt : ℝ) + h) / 6)) := by
   rw [mul_assoc, hπP]
  linarith
 obtain ⟨T, hTP, hTc, hT⟩ := equalize2 P I Nb hN hπ0 hπ1 hγ0 hγ1 hγ'0 hγ'1 nt (2 * h) k hnt hk hlo
  hhi hsum
 refine ⟨T, hTP, hTc, fun i hi => ?_⟩
 have h1 := hT i hi
 have h2 : (1 - γ) * ((nt : ℝ) + h) * δ₀ < k + 1 := Nat.lt_floor_add_one _
 have h3 : ((k + 1 : ℕ) : ℝ) ≤ ((#(Nb i ∩ T) + 2 * h : ℕ) : ℝ) := by exact_mod_cast h1
 push_cast at h3
 linarith
end DPEqualize
namespace DPCaseI
open Finset DPEnergy DPSparseRegular DPIterClean DPEqualize
def idx (a : Fin 10) (b : Fin 2) : Fin 21 := ⟨2 * a.val + b.val, by omega⟩
lemma idx_ne_last (a : Fin 10) (b : Fin 2) : idx a b ≠ Fin.last 20 := by
 intro h
 have := congrArg Fin.val h
 simp only [idx, Fin.val_last] at this
 omega
lemma idx_inj {a₁ a₂ : Fin 10} {b₁ b₂ : Fin 2} (h : idx a₁ b₁ = idx a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
 have := congrArg Fin.val h
 simp only [idx] at this
 constructor <;> ext <;> omega
variable {α : Type*} [Fintype α] [DecidableEq α]
set_option maxHeartbeats 1000000 in
theorem caseI_blocks (F : SimpleGraph α) [DecidableRel F.Adj] (P : Fin 21 → Finset α)
  (ε p d₁ : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
  (hreg : ∀ i j, i ≠ j → SparseRegular F ε p (P i) (P j))
  (hd : ∀ i j, i ≠ j → d₁ ≤ (F.edgeDensity (P i) (P j) : ℝ))
  (hPd : ∀ i j, i ≠ j → Disjoint (P i) (P j)) (X : Finset α) {q D : ℝ} (hq : 0 ≤ q)
  (m₀ m : ℕ) (hm₀ : 1 ≤ m₀) (hb : Bounded F q m₀) (hPm : ∀ j, #(P j) = m) (hm₀m : m₀ ≤ m)
  (hD : q * ((21 * ε * m + #X : ℝ) + 21 * m₀ + m₀) < D)
  {γ γ' : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hγ'0 : 0 ≤ γ') (hγ'1 : γ' ≤ 1)
  (nt h : ℕ) (hnt : 1 ≤ nt)
  (hsz : (nt : ℝ) + h + (21 * ε * m + #X + 21 * m₀) ≤ m) (hh : γ' * ((nt : ℝ) + h) ≤ h)
  (hδ : 0 ≤ (d₁ - ε * p) * m - D)
  (hI : (Fintype.card α : ℝ) *
   Real.exp (-(γ ^ 2 * ((nt : ℝ) + h) * (((d₁ - ε * p) * m - D) / m) / 4)) ≤ 1 / 2)
  (hs : Real.exp (-(γ' ^ 2 * ((nt : ℝ) + h) / 6)) < 1 / 4) :
  ∃ Z : Finset α, X ⊆ Z ∧ ∃ V : Fin 10 → Fin 2 → Finset α,
   (∀ j, (m : ℝ) - (21 * ε * m + #X + 21 * m₀) ≤ #(P j \ Z)) ∧
   (∀ a b, V a b ⊆ P (idx a b) \ Z ∧ #(V a b) = nt) ∧
   ∀ a b j, j ≠ idx a b → ∀ u ∈ P j \ Z,
    (1 - γ) * ((nt : ℝ) + h) * (((d₁ - ε * p) * m - D) / m) ≤
     #((V a b).filter (F.Adj u)) + 2 * h + 1 := by
 have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
 have hD' : ∀ j, q * ((Fintype.card (Fin 21) * ε * #(P j) + #(X ∩ P j) : ℝ) +
   Fintype.card (Fin 21) * m₀ + m₀) < D := by
  intro j
  rw [Fintype.card_fin, hPm j]
  have : (#(X ∩ P j) : ℝ) ≤ #X := by exact_mod_cast card_le_card inter_subset_left
  push_cast
  nlinarith
 obtain ⟨Z, hXZ, hZsz, hZdeg⟩ := clean_iter F P ε p d₁ hε0 hε1 hreg hd hPd X hq m₀ hm₀ hb
  (fun j => (hPm j).symm ▸ hm₀m) hD'
 have hsize : ∀ j, (m : ℝ) - (21 * ε * m + #X + 21 * m₀) ≤ #(P j \ Z) := by
  intro j
  have h1 : P j ⊆ (P j \ Z) ∪ (Z ∩ P j) := by
   intro v hv
   by_cases hvZ : v ∈ Z
   · exact mem_union_right _ (mem_inter.mpr ⟨hvZ, hv⟩)
   · exact mem_union_left _ (mem_sdiff.mpr ⟨hv, hvZ⟩)
  have h2 : (#(P j) : ℝ) ≤ #(P j \ Z) + #(Z ∩ P j) := by
   exact_mod_cast (card_le_card h1).trans (card_union_le _ _)
  have h3 := hZsz j
  rw [Fintype.card_fin, hPm j] at h3
  rw [hPm j] at h2
  have : (#(X ∩ P j) : ℝ) ≤ #X := by exact_mod_cast card_le_card inter_subset_left
  push_cast at h3
  linarith
 set δ₀ : ℝ := ((d₁ - ε * p) * m - D) / m with hδ₀
 have hδ₀0 : 0 ≤ δ₀ := div_nonneg hδ hmpos.le
 have hex : ∀ a b, ∃ T ⊆ P (idx a b) \ Z, #T = nt ∧
   ∀ u ∈ univ.filter (fun u => ∃ j, j ≠ idx a b ∧ u ∈ P j \ Z),
    (1 - γ) * ((nt : ℝ) + h) * δ₀ ≤
     #(((P (idx a b) \ Z).filter (F.Adj u)) ∩ T) + 2 * h + 1 := by
  intro a b
  refine equalize3 (P (idx a b) \ Z) _ (fun u => (P (idx a b) \ Z).filter (F.Adj u))
   (fun _ _ => filter_subset _ _) hγ0 hγ1 hγ'0 hγ'1 hδ₀0 nt h hnt ?_ hh ?_ ?_ hs
  · have := hsize (idx a b)
    have h2 : ((nt + h : ℕ) : ℝ) ≤ #(P (idx a b) \ Z) := by push_cast; linarith
    exact_mod_cast h2
  · intro u hu
    obtain ⟨j, hj, hjZ⟩ := (mem_filter.mp hu).2
    obtain ⟨hjP, hjZ'⟩ := mem_sdiff.mp hjZ
    have h1 := hZdeg j (idx a b) hj u hjP hjZ'
    rw [hPm] at h1
    have h2 : (#(P (idx a b) \ Z) : ℝ) ≤ m := by
     rw [← hPm (idx a b)]; exact_mod_cast card_le_card sdiff_subset
    have h3 : δ₀ * m = (d₁ - ε * p) * m - D := by rw [hδ₀]; field_simp
    calc δ₀ * #(P (idx a b) \ Z) ≤ δ₀ * m := mul_le_mul_of_nonneg_left h2 hδ₀0
      _ = (d₁ - ε * p) * m - D := h3
      _ ≤ _ := h1
  · have h1 : (#(univ.filter (fun u => ∃ j, j ≠ idx a b ∧ u ∈ P j \ Z)) : ℝ) ≤
      Fintype.card α := by exact_mod_cast card_filter_le _ _
    have h2 : 0 ≤ Real.exp (-(γ ^ 2 * ((nt : ℝ) + h) * δ₀ / 4)) := (Real.exp_pos _).le
    nlinarith
 choose V hVP hVc hVdeg using hex
 refine ⟨Z, hXZ, V, hsize, fun a b => ⟨hVP a b, hVc a b⟩, fun a b j hj u hu => ?_⟩
 have h1 := hVdeg a b u (mem_filter.mpr ⟨mem_univ _, j, hj, hu⟩)
 have h2 : #(((P (idx a b) \ Z).filter (F.Adj u)) ∩ V a b) ≤ #((V a b).filter (F.Adj u)) := by
  refine card_le_card fun x hx => ?_
  obtain ⟨hx1, hx2⟩ := mem_inter.mp hx
  exact mem_filter.mpr ⟨hx2, (mem_filter.mp hx1).2⟩
 have h3 : (#(((P (idx a b) \ Z).filter (F.Adj u)) ∩ V a b) : ℝ) ≤ #((V a b).filter (F.Adj u)) := by
  exact_mod_cast h2
 linarith
end DPCaseI
namespace DPList
open Finset
lemma lreg_shrink {α : Type*} [DecidableEq α] (E : α → α → Prop) [DecidableRel E] {ε ε' q : ℝ}
  {A A' B B' : Finset α} (h : GKRS.LReg E ε q A' B') (hA : A ⊆ A') (hB : B ⊆ B')
  (hAs : ε * #A' ≤ ε' * #A) (hBs : ε * #B' ≤ ε' * #B) (hεε : ε ≤ ε') (hq : 0 ≤ q) :
  GKRS.LReg E ε' q A B := by
 intro X hX Y hY hX' hY'
 have h1 := h X (hX.trans hA) Y (hY.trans hB) (hAs.trans hX') (hBs.trans hY')
 have h2 : (0 : ℝ) ≤ q * #X * #Y := by positivity
 have h3 := mul_nonneg (sub_nonneg.mpr hεε) h2
 nlinarith
end DPList
namespace DPKLR
open Finset DPChernoff DPUpper
variable {N : ℕ}
set_option maxHeartbeats 2000000 in
open Classical in
theorem iface_I5 (Sh : Finset (Sym2 (Fin N))) (hSh : Sh ⊆ Epairs N) (G : SimpleGraph (Fin N))
  [DecidableRel G.Adj] (hG : G ≤ SimpleGraph.fromEdgeSet (Sh : Set (Sym2 (Fin N))))
  (t x L0 : ℕ) (hL0 : 1 ≤ L0) (htl : 2 * L0 + 1 ≤ t) (S : ℕ → Finset (Fin N)) (u : ℕ → Fin N)
  (hSx : ∀ r < t, x ≤ #(S r)) (hanc : ∀ r < t, ∀ y ∈ S r, s(y, u r) ∈ Sh)
  (hsN : ∀ r, 1 ≤ r → r < t → u r ∉ S (r - 1))
  (Δ : ℕ) (hmult : ∀ y, #((range t).filter (u · = y)) ≤ Δ)
  {ε ε₂ q ν γ : ℝ} (hε₂ : 0 ≤ ε₂) (hεε : ε ≤ ε₂ * (1 - ν)) (hν0 : 0 ≤ ν) (hν1 : ν < 1)
  (hq : 0 < q) (hε3 : 3 * ε₂ ≤ 1) (hhalf : 1 / 2 ≤ (1 - ε₂) * (1 - 2 * ε₂)) (hγ0 : 0 ≤ γ)
  (hγ1 : γ < 1) (hx : 1 ≤ x) (hq2 : q / 2 ≤ 1 - 2 * ε₂)
  (hI1 : ∀ r, r + 1 < t → ∀ A ⊆ S r, ∀ B ⊆ S (r + 1), #A = x → #B = x →
   GKRS.LReg G.Adj ε q A B ∧ GKRS.LReg G.Adj ε q B A)
  (z : ℕ) (U1 L1 Fmax : ℝ)
  (hbuck : (z + 1) * (#(univ : Finset (Option (Fin (t - 2 * L0 + 1) × Fin N))) : ℝ) *
   Real.exp (-(γ ^ 2 * (1 / (z + 1)) * (q * ((1 - ν) * x) / 2) / 4)) < 1)
  (hU1 : ∀ y w, y ≠ w → (#(cnS Sh y w) : ℝ) ≤ U1)
  (hL1 : ∀ F : Finset (Fin N × Fin N), (#F : ℝ) ≤ Fmax →
   (∀ e ∈ F, e.1 ≠ e.2) → (∀ e ∈ F, ∀ e' ∈ F, e ≠ e' →
    e.1 ≠ e'.1 ∧ e.1 ≠ e'.2 ∧ e.2 ≠ e'.1 ∧ e.2 ≠ e'.2) →
   L1 * #F ≤ #(F.biUnion fun e => cnS Sh e.1 e.2))
  (hD1 : 1 ≤ (1 - γ) * (1 / (z + 1)) * (q * ((1 - ν) * x) / 2))
  (hgap : U1 - L1 ≤ (1 - γ) * (1 / (z + 1)) * (q * ((1 - ν) * x) / 2) / 2)
  (hr : 2 * (2 * Δ + 2) / ((1 - γ) * (1 / (z + 1)) * (q * ((1 - ν) * x) / 2)) ≤ 1)
  (hFmax : ((t - 2 * L0 + 1 : ℕ) : ℝ) + (1 - γ) * (1 / (z + 1)) * (q * ((1 - ν) * x) / 2) / 2 ≤
   Fmax * ((1 - γ) * (1 / (z + 1)) * (q * ((1 - ν) * x) / 2)) / 2)
  (hF0 : 0 ≤ Fmax)
  (hz : ((t - 2 * L0 + 1 : ℕ) : ℝ) *
   (2 * (2 * Δ + 2) / ((1 - γ) * (1 / (z + 1)) * (q * ((1 - ν) * x) / 2))) ^ z < 1) :
  ∀ (A B : Finset (Fin N)) (M : ℕ → Finset (Fin N)), A ⊆ S L0 → (1 - ν) * x ≤ #A →
   B ⊆ S (t - L0) → (1 - ν) * x ≤ #B →
   (∀ k, 0 < k → k < t - 2 * L0 → M k ⊆ S (L0 + k) ∧ #(M k) = x) →
   ∃ mid : ℕ → Fin N, mid 0 ∈ A ∧ mid (t - 2 * L0) ∈ B ∧
    (∀ k, 0 < k → k < t - 2 * L0 → mid k ∈ M k) ∧
    (∀ k < t - 2 * L0, G.Adj (mid k) (mid (k + 1))) ∧
    ∀ a ≤ t - 2 * L0, ∀ b ≤ t - 2 * L0, mid a = mid b → a = b := by
 intro A B M hA hAc hB hBc hM
 have hxR : (1 : ℝ) ≤ x := by exact_mod_cast hx
 have hn₁x : ⌈(1 - ν) * x⌉₊ ≤ x := Nat.ceil_le.mpr (by nlinarith)
 have hn₁A : ⌈(1 - ν) * x⌉₊ ≤ #A := Nat.ceil_le.mpr hAc
 have hn₁B : ⌈(1 - ν) * x⌉₊ ≤ #B := Nat.ceil_le.mpr hBc
 have hn₁R : (1 - ν) * x ≤ (⌈(1 - ν) * x⌉₊ : ℝ) := Nat.le_ceil _
 obtain ⟨A₀, hA₀A, hA₀c⟩ := exists_subset_card_eq hn₁A
 obtain ⟨B₀, hB₀B, hB₀c⟩ := exists_subset_card_eq hn₁B
 obtain ⟨A₁, hA₀A₁, hA₁S, hA₁c⟩ := exists_subsuperset_card_eq (hA₀A.trans hA)
  (by rw [hA₀c]; exact hn₁x) (hSx L0 (by omega))
 obtain ⟨B₁, hB₀B₁, hB₁S, hB₁c⟩ := exists_subsuperset_card_eq (hB₀B.trans hB)
  (by rw [hB₀c]; exact hn₁x) (hSx (t - L0) (by omega))
 have hm1 : 1 ≤ t - 2 * L0 := by omega
 have hLm : L0 + (t - 2 * L0) = t - L0 := by omega
 set Nf : ℕ → Finset (Fin N) := fun k => if k = 0 then A₀ else if k = t - 2 * L0 then B₀ else M k
  with hNf
 set Np : ℕ → Finset (Fin N) := fun k => if k = 0 then A₁ else if k = t - 2 * L0 then B₁ else M k
  with hNp
 have hNsub : ∀ k ≤ t - 2 * L0, Nf k ⊆ Np k := by
  intro k hk
  simp only [hNf, hNp]
  split_ifs
  · exact hA₀A₁
  · exact hB₀B₁
  · exact subset_rfl
 have hNpS : ∀ k ≤ t - 2 * L0, Np k ⊆ S (L0 + k) := by
  intro k hk
  simp only [hNp]
  split_ifs with h0 h1
  · subst h0; simpa using hA₁S
  · subst h1; rw [hLm]; exact hB₁S
  · exact (hM k (by omega) (by omega)).1
 have hNpc : ∀ k ≤ t - 2 * L0, #(Np k) = x := by
  intro k hk
  simp only [hNp]
  split_ifs with h0 h1
  · exact hA₁c
  · exact hB₁c
  · exact (hM k (by omega) (by omega)).2
 have hNfc : ∀ k ≤ t - 2 * L0, (1 - ν) * x ≤ #(Nf k) := by
  intro k hk
  simp only [hNf]
  split_ifs with h0 h1
  · rw [hA₀c]; exact hn₁R
  · rw [hB₀c]; exact hn₁R
  · rw [(hM k (by omega) (by omega)).2]; nlinarith
 have hsh : ∀ k ≤ t - 2 * L0, ε * #(Np k) ≤ ε₂ * #(Nf k) := by
  intro k hk
  rw [hNpc k hk]
  have := hNfc k hk
  nlinarith
 have hεε₂ : ε ≤ ε₂ := by nlinarith
 have hreg : ∀ k < t - 2 * L0, GKRS.LReg G.Adj ε₂ q (Nf k) (Nf (k + 1)) ∧
   GKRS.LReg G.Adj ε₂ q (Nf (k + 1)) (Nf k) := by
  intro k hk
  have h1 := hI1 (L0 + k) (by omega) (Np k) (hNpS k hk.le) (Np (k + 1))
   (by rw [show L0 + k + 1 = L0 + (k + 1) by ring]; exact hNpS (k + 1) hk) (hNpc k hk.le)
   (hNpc (k + 1) hk)
  exact ⟨DPList.lreg_shrink G.Adj h1.1 (hNsub k hk.le) (hNsub (k + 1) hk) (hsh k hk.le)
    (hsh (k + 1) hk) hεε₂ hq.le,
   DPList.lreg_shrink G.Adj h1.2 (hNsub (k + 1) hk) (hNsub k hk.le) (hsh (k + 1) hk)
    (hsh k hk.le) hεε₂ hq.le⟩
 have hNfS : ∀ k ≤ t - 2 * L0, Nf k ⊆ S (L0 + k) := fun k hk => (hNsub k hk).trans (hNpS k hk)
 have ha0 : ∀ k ≤ t - 2 * L0, q * ((1 - ν) * x) / 2 ≤ q * #(Nf k) / 2 := by
  intro k hk
  have := hNfc k hk
  have : q * ((1 - ν) * x) ≤ q * #(Nf k) := mul_le_mul_of_nonneg_left this hq.le
  linarith
 have ha00 : q * ((1 - ν) * x) / 2 ≤ (1 - 2 * ε₂) * #(Nf 0) := by
  have h1 := hNfc 0 (Nat.zero_le _)
  have h2 : 0 ≤ (1 - ν) * (x : ℝ) := by nlinarith
  have h3 : q / 2 * ((1 - ν) * x) ≤ (1 - 2 * ε₂) * ((1 - ν) * x) :=
   mul_le_mul_of_nonneg_right hq2 h2
  have h4 : 0 ≤ 1 - 2 * ε₂ := by linarith
  nlinarith
 have ha0p : 0 < q * ((1 - ν) * x) / 2 := by
  have : 0 < (1 - ν) * (x : ℝ) := by nlinarith
  positivity
 have hcn : ∀ k, 1 ≤ k → k < t - 2 * L0 + 1 → ∀ y ∈ Nf (k - 1), ∀ w ∈ Nf k, G.Adj y w →
   w ∈ cnS Sh y (u (L0 + k)) := by
  intro k hk1 hk2 y _ w hw hyw
  exact cn_mem Sh hSh G hG hyw (hanc (L0 + k) (by omega) w (hNfS k (by omega) hw))
 have hmult' : ∀ y, #((range (t - 2 * L0 + 1)).filter (fun k => u (L0 + k) = y)) ≤ Δ := by
  intro y
  refine le_trans ?_ (hmult y)
  refine card_le_card_of_injOn (fun k => L0 + k) ?_ ?_
  · intro k hk
    rw [mem_coe, mem_filter, mem_range] at hk ⊢
    dsimp only
    exact ⟨by omega, hk.2⟩
  · intro a _ b _ h
    simpa using h
 have hsN' : ∀ k, 1 ≤ k → k < t - 2 * L0 + 1 → u (L0 + k) ∉ Nf (k - 1) := by
  intro k hk1 hk2 hmem
  have h1 := hNfS (k - 1) (by omega) hmem
  rw [show L0 + (k - 1) = L0 + k - 1 by omega] at h1
  exact hsN (L0 + k) (by omega) (by omega) h1
 have hU1' : ∀ k, 1 ≤ k → k < t - 2 * L0 + 1 → ∀ y ∈ Nf (k - 1),
   (#(cnS Sh y (u (L0 + k))) : ℝ) ≤ U1 := fun k hk1 hk2 y hy =>
  hU1 _ _ (fun h => hsN' k hk1 hk2 (h ▸ hy))
 obtain ⟨mid, hmid1, hmid2, hmid3⟩ := DPPath.mid_path G (cnS Sh) (t - 2 * L0) Nf
  (fun k => u (L0 + k)) hε₂ hq.le hε3 hhalf hγ0 hγ1 hreg (q * ((1 - ν) * x) / 2) ha0 ha00 ha0p
  z Δ U1 L1 Fmax hbuck hcn hU1' hL1 hmult' hsN' hD1 hgap hr hFmax hF0 hz
 refine ⟨mid, ?_, ?_, ?_, hmid2, hmid3⟩
 · have := hmid1 0 (Nat.zero_le _)
   simp only [hNf, if_pos rfl] at this
   exact hA₀A this
 · have := hmid1 (t - 2 * L0) le_rfl
   simp only [hNf, if_neg (show t - 2 * L0 ≠ 0 by omega)] at this
   exact hB₀B this
 · intro k hk0 hk
   have := hmid1 k hk.le
   simp only [hNf, if_neg (show k ≠ 0 by omega), if_neg (show k ≠ t - 2 * L0 by omega)] at this
   exact this
end DPKLR
namespace DPCaseI
open Finset
variable {N : ℕ}
lemma anchor_out (P : Fin 21 → Finset (Fin N)) (hPd : ∀ i j, i ≠ j → Disjoint (P i) (P j))
  (V : Fin 10 → Fin 2 → Finset (Fin N)) (V₂₁ : Finset (Fin N))
  (hVP : ∀ a b, V a b ⊆ P (idx a b)) (hV21 : V₂₁ ⊆ P (Fin.last 20)) {u : Fin N} {c : Fin 10}
  (h : u ∈ V₂₁ ∨ ∃ a' b', a' ≠ c ∧ u ∈ V a' b') (b : Fin 2) : u ∉ P (idx c b) := by
 intro hu
 rcases h with h | ⟨a', b', hne, hmem⟩
 · exact Finset.disjoint_left.mp (hPd _ _ (idx_ne_last c b).symm) (hV21 h) hu
 · have hne' : idx a' b' ≠ idx c b := fun e => hne (idx_inj e).1
   exact Finset.disjoint_left.mp (hPd _ _ hne') (hVP a' b' hmem) hu
set_option maxHeartbeats 4000000 in
theorem list_final (G F₀ : SimpleGraph (Fin N)) [DecidableRel G.Adj] [DecidableRel F₀.Adj]
  (Sh : Finset (Sym2 (Fin N))) (hG : G ≤ SimpleGraph.fromEdgeSet (Sh : Set (Sym2 (Fin N))))
  (P : Fin 21 → Finset (Fin N)) (hPd : ∀ i j, i ≠ j → Disjoint (P i) (P j))
  (V : Fin 10 → Fin 2 → Finset (Fin N)) (V₂₁ X : Finset (Fin N))
  (hVP : ∀ a b, V a b ⊆ P (idx a b)) (hV21 : V₂₁ ⊆ P (Fin.last 20))
  (hVX : ∀ a b, Disjoint (V a b) X) (hV21X : Disjoint V₂₁ X)
  (hF₀ : ∀ a b, b ∉ V₂₁ → F₀.Adj a b → G.Adj a b) (hGF : G ≤ F₀)
  (x L0 ℓ : ℕ) (hL0 : 1 ≤ L0) (hℓ : 2 ≤ ℓ) {ε q β ν nd cN : ℝ} (hβ : 2 * β * x < x)
  (hbig : ((2 * L0 + 2) * x : ℝ) ≤ nd)
  (hgood : ∀ i j, i ≠ j → ∀ v w, v ∉ X → w ∉ X → v ∉ P i ∪ P j → w ∉ P i ∪ P j →
   ∀ Nv ⊆ P i, ∀ Nw ⊆ P j, (∀ a ∈ Nv, G.Adj v a) → (∀ b ∈ Nw, G.Adj w b) →
    #Nv = x → #Nw = x → GKRS.LReg G.Adj ε q Nv Nw ∧ GKRS.LReg G.Adj ε q Nw Nv)
  (hcyc : ∀ t, ℓ ≤ t → t ≤ 2 * L0 → ∀ T : ℕ → Finset (Fin N), (∀ j ≤ t - 1, #(T j) = x) →
   (∀ i ≤ t - 1, ∀ j ≤ t - 1, i ≠ j → Disjoint (T i) (T j)) →
   (∀ j < t - 1, GKRS.LReg G.Adj ε q (T j) (T (j + 1))) → GKRS.LReg G.Adj ε q (T (t - 1)) (T 0) →
   ∃ w : ℕ → Fin N, (∀ i ≤ t - 1, w i ∈ T i) ∧ (∀ i < t - 1, G.Adj (w i) (w (i + 1))) ∧
    G.Adj (w (t - 1)) (w 0))
  (hI2 : ∀ C : ℕ → Finset (Fin N), (∀ j ≤ L0, #(C j) = x) →
   (∀ i ≤ L0, ∀ j ≤ L0, i ≠ j → Disjoint (C i) (C j)) →
   (∀ j < L0, GKRS.LReg G.Adj ε q (C j) (C (j + 1))) →
   ∃ X ⊆ C L0, (#X : ℝ) ≤ β * x ∧ ∀ v ∈ C L0 \ X, ∃ R ⊆ C 0, (1 - ν) * x ≤ #R ∧
    ∀ a ∈ R, ∃ w : ℕ → Fin N, w L0 = v ∧ w 0 = a ∧ (∀ j ≤ L0, w j ∈ C j) ∧
     ∀ j < L0, G.Adj (w j) (w (j + 1)))
  (hI5 : ∀ (t : ℕ) (S : ℕ → Finset (Fin N)) (u : ℕ → Fin N), 2 * L0 + 1 ≤ t → (t : ℝ) ≤ cN →
   (∀ r < t, x ≤ #(S r)) → (∀ r < t, ∀ y ∈ S r, s(y, u r) ∈ Sh) →
   (∀ r, 1 ≤ r → r < t → u r ∉ S (r - 1)) → (∀ y, #((range t).filter (u · = y)) ≤ 3) →
   (∀ r, r + 1 < t → ∀ A ⊆ S r, ∀ B ⊆ S (r + 1), #A = x → #B = x →
    GKRS.LReg G.Adj ε q A B ∧ GKRS.LReg G.Adj ε q B A) →
   ∀ (A B : Finset (Fin N)) (M : ℕ → Finset (Fin N)), A ⊆ S L0 → (1 - ν) * x ≤ #A →
    B ⊆ S (t - L0) → (1 - ν) * x ≤ #B →
    (∀ k, 0 < k → k < t - 2 * L0 → M k ⊆ S (L0 + k) ∧ #(M k) = x) →
    ∃ mid : ℕ → Fin N, mid 0 ∈ A ∧ mid (t - 2 * L0) ∈ B ∧
     (∀ k, 0 < k → k < t - 2 * L0 → mid k ∈ M k) ∧
     (∀ k < t - 2 * L0, G.Adj (mid k) (mid (k + 1))) ∧
     ∀ a ≤ t - 2 * L0, ∀ b ≤ t - 2 * L0, mid a = mid b → a = b) :
  ∀ (L : ℕ) [NeZero L], ℓ ≤ L → (L : ℝ) ≤ cN →
   ∀ (col : Fin L → Fin 10) (bit : Fin L → Fin 2) (u : Fin L → Fin N)
    (S : Fin L → Finset (Fin N)),
    (∀ r, col r ≠ col (r + 1)) →
    (∀ y, (Finset.univ.filter (u · = y)).card ≤ 3) →
    (∀ r, u r ∈ V₂₁ ∨ ∃ a' b', a' ≠ col r ∧ a' ≠ col (r + 1) ∧ a' ≠ col (r - 1) ∧ u r ∈ V a' b') →
    (∀ r, S r ⊆ (V (col r) (bit r)).filter (F₀.Adj (u r)) ∧ nd ≤ (S r).card) →
    ∃ f : Fin L ↪ Fin N, (∀ r, f r ∈ S r) ∧ ∀ r, F₀.Adj (f r) (f (r + 1)) := by
 intro L _ hℓL hLc col bit u S hcol hmul hanc hS
 have hL2 : 2 ≤ L := le_trans hℓ hℓL
 have hout : ∀ ρ : Fin L, ∀ ρ' : Fin L, (ρ' = ρ ∨ ρ' = ρ + 1 ∨ ρ' = ρ - 1) →
   ∀ b, u ρ ∉ P (idx (col ρ') b) := by
  intro ρ ρ' hρ' b
  refine anchor_out P hPd V V₂₁ hVP hV21 ?_ b
  rcases hanc ρ with h | ⟨a', b', h1, h2, h3, h4⟩
  · exact Or.inl h
  · refine Or.inr ⟨a', b', ?_, h4⟩
    rcases hρ' with rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact h3
 have hX : ∀ ρ : Fin L, u ρ ∉ X := by
  intro ρ
  rcases hanc ρ with h | ⟨a', b', -, -, -, h4⟩
  · exact Finset.disjoint_left.mp hV21X h
  · exact Finset.disjoint_left.mp (hVX a' b') h4
 have hSP : ∀ ρ : Fin L, S ρ ⊆ P (idx (col ρ) (bit ρ)) :=
  fun ρ => ((hS ρ).1.trans (filter_subset _ _)).trans (hVP _ _)
 have hnot21 : ∀ ρ : Fin L, ∀ y ∈ S ρ, y ∉ V₂₁ := by
  intro ρ y hy hy21
  exact Finset.disjoint_left.mp (hPd _ _ (idx_ne_last (col ρ) (bit ρ)).symm) (hV21 hy21) (hSP ρ hy)
 have hadj : ∀ ρ : Fin L, ∀ y ∈ S ρ, G.Adj (u ρ) y := by
  intro ρ y hy
  exact hF₀ _ _ (hnot21 ρ y hy) (mem_filter.mp ((hS ρ).1 hy)).2
 have hpair : ∀ ρ : Fin L, ∀ A ⊆ S ρ, ∀ B ⊆ S (ρ + 1), #A = x → #B = x →
   GKRS.LReg G.Adj ε q A B ∧ GKRS.LReg G.Adj ε q B A := by
  intro ρ A hA B hB hAx hBx
  have hij : idx (col ρ) (bit ρ) ≠ idx (col (ρ + 1)) (bit (ρ + 1)) :=
   fun e => hcol ρ (idx_inj e).1
  have hv : u ρ ∉ P (idx (col ρ) (bit ρ)) ∪ P (idx (col (ρ + 1)) (bit (ρ + 1))) := by
   rw [mem_union, not_or]
   exact ⟨hout ρ ρ (Or.inl rfl) _, hout ρ (ρ + 1) (Or.inr (Or.inl rfl)) _⟩
  have hw : u (ρ + 1) ∉ P (idx (col ρ) (bit ρ)) ∪ P (idx (col (ρ + 1)) (bit (ρ + 1))) := by
   rw [mem_union, not_or]
   exact ⟨hout (ρ + 1) ρ (Or.inr (Or.inr (add_sub_cancel_right ρ 1).symm)) _, hout (ρ + 1) (ρ + 1) (Or.inl rfl) _⟩
  exact hgood _ _ hij (u ρ) (u (ρ + 1)) (hX ρ) (hX (ρ + 1)) hv hw A (hA.trans (hSP ρ)) B
   (hB.trans (hSP (ρ + 1))) (fun a ha => hadj ρ a (hA ha)) (fun b hb => hadj (ρ + 1) b (hB hb))
   hAx hBx
 have hLpos : 0 < L := by omega
 set fi : ℕ → Fin L := fun r => ⟨r % L, Nat.mod_lt _ hLpos⟩ with hfi
 have hfi_val : ∀ ρ : Fin L, fi ρ.val = ρ := fun ρ => Fin.ext (Nat.mod_eq_of_lt ρ.isLt)
 have hfi_mod : ∀ r, fi ((r + 1) % L) = fi (r + 1) := fun r => Fin.ext (by simp [hfi, Nat.mod_mod])
 have hfi_succ : ∀ r, fi (r + 1) = fi r + 1 := by
  intro r
  ext
  rw [Fin.val_add]
  simp only [hfi]
  rw [Nat.add_mod, Fin.val_one']
 have hfi_pred : ∀ r, 1 ≤ r → fi (r - 1) = fi r - 1 := by
  intro r hr
  have h1 := hfi_succ (r - 1)
  rw [Nat.sub_add_cancel hr] at h1
  rw [h1, add_sub_cancel_right]
 set S' : ℕ → Finset (Fin N) := fun r => S (fi r) with hS'
 set u' : ℕ → Fin N := fun r => u (fi r) with hu'
 have hbigN : ∀ r < L, (2 * L0 + 2) * x ≤ #(S' r) := by
  intro r _
  have h1 := (hS (fi r)).2
  have h2 : (((2 * L0 + 2) * x : ℕ) : ℝ) ≤ #(S' r) := by push_cast; linarith
  exact_mod_cast h2
 have hpair' : ∀ r : ℕ, ∀ A ⊆ S' r, ∀ B ⊆ S' (r + 1), #A = x → #B = x →
   GKRS.LReg G.Adj ε q A B ∧ GKRS.LReg G.Adj ε q B A := by
  intro r A hA B hB hAx hBx
  refine hpair (fi r) A hA B ?_ hAx hBx
  have : S' (r + 1) = S (fi r + 1) := by simp only [hS', hfi_succ]
  rw [← this]; exact hB
 have hI1 : ∀ r < L, ∀ A ⊆ S' r, ∀ B ⊆ S' ((r + 1) % L), #A = x → #B = x →
   GKRS.LReg G.Adj ε q A B ∧ GKRS.LReg G.Adj ε q B A := by
  intro r _ A hA B hB hAx hBx
  have : S' ((r + 1) % L) = S' (r + 1) := by simp only [hS', hfi_mod]
  rw [this] at hB
  exact hpair' r A hA B hB hAx hBx
 have hI5' : 2 * L0 + 1 ≤ L → ∀ (A B : Finset (Fin N)) (M : ℕ → Finset (Fin N)), A ⊆ S' L0 →
   (1 - ν) * x ≤ #A → B ⊆ S' (L - L0) → (1 - ν) * x ≤ #B →
   (∀ k, 0 < k → k < L - 2 * L0 → M k ⊆ S' (L0 + k) ∧ #(M k) = x) →
   ∃ mid : ℕ → Fin N, mid 0 ∈ A ∧ mid (L - 2 * L0) ∈ B ∧
    (∀ k, 0 < k → k < L - 2 * L0 → mid k ∈ M k) ∧
    (∀ k < L - 2 * L0, G.Adj (mid k) (mid (k + 1))) ∧
    ∀ a ≤ L - 2 * L0, ∀ b ≤ L - 2 * L0, mid a = mid b → a = b := by
  intro htl
  refine hI5 L S' u' htl hLc ?_ ?_ ?_ ?_ (fun r _ => hpair' r)
  · intro r hr
    have := hbigN r hr
    exact le_trans (by nlinarith) this
  · intro r _ y hy
    rw [Sym2.eq_swap]
    have := hG (hadj (fi r) y hy)
    rw [SimpleGraph.fromEdgeSet_adj] at this
    exact this.1
  · intro r hr1 _ hmem
    have h1 : S' (r - 1) = S (fi r - 1) := by simp only [hS', hfi_pred r hr1]
    rw [h1] at hmem
    exact hout (fi r) (fi r - 1) (Or.inr (Or.inr rfl)) _ (hSP _ hmem)
  · intro y
    refine le_trans ?_ (hmul y)
    refine card_le_card_of_injOn fi ?_ ?_
    · intro r hr
      rw [mem_coe, mem_filter] at hr ⊢
      exact ⟨mem_univ _, hr.2⟩
    · intro a ha b hb hab
      rw [mem_coe, mem_filter, mem_range] at ha hb
      have := congrArg Fin.val hab
      simp only [hfi] at this
      rwa [Nat.mod_eq_of_lt ha.1, Nat.mod_eq_of_lt hb.1] at this
 obtain ⟨f, hf1, hf2, hf3, hf4⟩ := DPList.list_cycle G L x L0 hL0 hL2 S' hbigN hβ hI1
  (fun ht => hcyc L hℓL ht) (fun _ => hI2) hI5'
 obtain ⟨g, hg1, hg2⟩ := DPList.to_fin_cycle G L S f
  (fun r => by
   have := hf1 r.val r.isLt
   simp only [hS', hfi_val] at this
   exact this) hf2 hf3 hf4
 exact ⟨g, hg1, fun r => hGF (hg2 r)⟩
end DPCaseI
namespace DPCaseI
open Finset DPEnergy DPSparseRegular DPKLR DPChernoff DPUpper
variable {N : ℕ}
open Classical in
def TreeProp (ℓ : ℕ) (cN : ℝ) (C : SimpleGraph (Fin N)) (U : Finset (Fin N)) : Prop :=
 ∀ (m : ℕ) (T : SimpleGraph (Fin m)), 1 ≤ m → (m : ℝ) ≤ cN → T.IsTree → T.maxDegree ≤ 400 * ℓ →
  ∃ ψ : Fin m × Fin (400 * ℓ) ↪ U,
   ∀ x y, ((x.1 = y.1 ∧ x.2 ≠ y.2) ∨ T.Adj x.1 y.1) → C.Adj (ψ x).1 (ψ y).1
open Classical in
def H2Body (ℓ : ℕ) (c : ℝ) (Γ R : SimpleGraph (Fin N)) : Prop :=
 ∃ (F₀ : SimpleGraph (Fin N)) (V : Fin 10 → Fin 2 → Finset (Fin N)) (V₂₁ : Finset (Fin N))
  (nt : ℕ) (p d K₀ : ℝ),
  (F₀ ≤ R ∨ F₀ ≤ Γ \ R) ∧ 0 < p ∧ 0 < d ∧ 0 < K₀ ∧
  16 * c * N * p < nt * d ∧ 3 * K₀ / p ≤ nt * d / 4 ∧ 1 ≤ nt * d / 20 ∧
  2 * c * N ≤ V₂₁.card ∧ (∀ a b, (V a b).card = nt ∧ Disjoint (V a b) V₂₁) ∧
  (∀ a₁ b₁ a₂ b₂, (a₁, b₁) ≠ (a₂, b₂) → Disjoint (V a₁ b₁) (V a₂ b₂)) ∧
  (∀ (m : ℕ) (T : SimpleGraph (Fin m)), 1 ≤ m → (m : ℝ) ≤ c * N →
   T.IsTree → T.maxDegree ≤ 400 * ℓ →
   ∃ ψ : Fin m × Fin (400 * ℓ) ↪ V₂₁,
    ∀ x y, ((x.1 = y.1 ∧ x.2 ≠ y.2) ∨ T.Adj x.1 y.1) → F₀.Adj (ψ x).1 (ψ y).1) ∧
  (∀ u a b, (u ∈ V₂₁ ∨ ∃ a' b', a' ≠ a ∧ u ∈ V a' b') →
   nt * d / 2 ≤ ((V a b).filter (F₀.Adj u)).card) ∧
  (∀ U' X' : Finset (Fin N), K₀ / p ≤ U'.card → (X'.card : ℝ) ≤ c * N →
   Disjoint X' V₂₁ →
   ((U' ×ˢ X').filter (fun e => F₀.Adj e.1 e.2)).card ≤ 4 * U'.card * (c * N) * p) ∧
  (∀ (L : ℕ) [NeZero L], ℓ ≤ L → (L : ℝ) ≤ c * N →
   ∀ (col : Fin L → Fin 10) (bit : Fin L → Fin 2) (u : Fin L → Fin N)
    (S : Fin L → Finset (Fin N)),
    (∀ r, col r ≠ col (r + 1)) →
    (∀ x, (Finset.univ.filter (u · = x)).card ≤ 3) →
    (∀ r, u r ∈ V₂₁ ∨ ∃ a' b', a' ≠ col r ∧ a' ≠ col (r + 1) ∧ a' ≠ col (r - 1) ∧ u r ∈ V a' b') →
    (∀ r, S r ⊆ (V (col r) (bit r)).filter (F₀.Adj (u r)) ∧ nt * d / 20 ≤ (S r).card) →
    ∃ f : Fin L ↪ Fin N, (∀ r, f r ∈ S r) ∧ ∀ r, F₀.Adj (f r) (f (r + 1)))
end DPCaseI
namespace DPKLR
open Finset DPChernoff DPUpper
variable {N : ℕ}
set_option maxHeartbeats 4000000 in
open Classical in
theorem host_cyc_I2 (S : Finset (Sym2 (Fin N))) (hS : S ∈ (Epairs N).powerset)
  (ν q δ g ε0 : ℝ) (Cs : ℕ → ℕ) (dmax t1 M x d0 k L0 ℓ : ℕ)
  (hg0 : 0 ≤ g) (hg1 : g ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
  (hε0 : 0 < ε0) (hε8 : 2 * ε0 ≤ 1 / 8) (hεg : 2 * ε0 ≤ (g ^ 2 / 4) ^ 8) (hδ : δ ≤ 1 / 2)
  (ht1q : (t1 : ℝ) * q ≤ 1 / 12) (ht1d : t1 ≤ dmax)
  (hCs : ∀ j, 1 ≤ Cs j) (hCt : ∀ j, 2 ≤ j → Cs j ≤ t1)
  (hCc : ∀ j, 4 * (Cs j : ℝ) ≤ Cs (j + 1) * q * x)
  (hthr : ∀ j, max (t1 * q * x / 2) (Cs j : ℝ) ≤ dmax)
  (hdmax : 2 * dmax ≤ x) (γs : ℕ → ℝ) (hγs : ∀ j, 2 ≤ j → γs j = 2 * g)
  (hdm1 : 1 ≤ dmax) (hℓ : 3 ≤ ℓ) (hL0 : ℓ - 1 ≤ L0) (hCs1 : ∀ j, ℓ - 1 ≤ j → Cs j = 1)
  (hd0 : (d0 : ℝ) ≤ (1 - ε0) * q * x) (hbig : δ * x + 2 * g * x + ε0 * x + k < x)
  (hbaseC : ∀ (V : ℕ → Finset (Fin N)) (E : ℕ → Finset (Fin N × Fin N)),
   GKRS.LReg (fun a b => (a, b) ∈ E 0) ε0 q (V 0) (V 1) → ∃ X, ExpC V E ν 1 X (Cs 1) dmax (γs 1) δ)
  (hhostS : ∀ L, ℓ - 1 ≤ L → L + 1 ≤ 2 * L0 → ∀ τ : Fin (L + 1) → Finset (Fin N),
   (∀ i, #(τ i) = x) → (∀ i i', i ≠ i' → Disjoint (τ i) (τ i')) →
   ((∀ j, 1 ≤ j → j < L → S ∉ lvlBad (padC τ) j ν q δ (Cs j) dmax (γs j) M) ∧
    ∀ j < L, #((padC τ j ×ˢ padC τ (j + 1)).filter fun ab => s(ab.1, ab.2) ∈ S) ≤ M) ∧
   S ∉ closeBad (padC τ) L ν d0 k M ∧
    #((padC τ L ×ˢ padC τ 0).filter fun ab => s(ab.1, ab.2) ∈ S) ≤ M)
  (hhostI : ∀ τ : Fin (L0 + 1) → Finset (Fin N), (∀ i, #(τ i) = x) →
   (∀ i i', i ≠ i' → Disjoint (τ i) (τ i')) →
   (∀ j, 1 ≤ j → j < L0 → S ∉ lvlBad (padC τ) j ν q δ (Cs j) dmax (γs j) M) ∧
    ∀ j < L0, #((padC τ j ×ˢ padC τ (j + 1)).filter fun ab => s(ab.1, ab.2) ∈ S) ≤ M) :
  (∀ G : SimpleGraph (Fin N), G ≤ gS S →
   ∀ t, ℓ ≤ t → t ≤ 2 * L0 → ∀ T : ℕ → Finset (Fin N), (∀ j ≤ t - 1, #(T j) = x) →
   (∀ i ≤ t - 1, ∀ j ≤ t - 1, i ≠ j → Disjoint (T i) (T j)) →
   (∀ j < t - 1, GKRS.LReg G.Adj ε0 q (T j) (T (j + 1))) →
   GKRS.LReg G.Adj ε0 q (T (t - 1)) (T 0) →
   ∃ w : ℕ → Fin N, (∀ i ≤ t - 1, w i ∈ T i) ∧ (∀ i < t - 1, G.Adj (w i) (w (i + 1))) ∧
    G.Adj (w (t - 1)) (w 0)) ∧
  (∀ G : SimpleGraph (Fin N), G ≤ gS S →
   ∀ C : ℕ → Finset (Fin N), (∀ j ≤ L0, #(C j) = x) →
   (∀ i ≤ L0, ∀ j ≤ L0, i ≠ j → Disjoint (C i) (C j)) →
   (∀ j < L0, GKRS.LReg G.Adj ε0 q (C j) (C (j + 1))) →
   ∃ X ⊆ C L0, (#X : ℝ) ≤ (δ + γs L0) * x ∧ ∀ v ∈ C L0 \ X, ∃ R ⊆ C 0, (1 - ν) * x ≤ #R ∧
    ∀ a ∈ R, ∃ w : ℕ → Fin N, w L0 = v ∧ w 0 = a ∧ (∀ j ≤ L0, w j ∈ C j) ∧
     ∀ j < L0, G.Adj (w j) (w (j + 1))) := by
 refine ⟨fun G hG t hℓt ht2 T hTx hTd hTr hTl => ?_, fun G hG C hCx hCd hCr => ?_⟩
 · have hL1 : 1 ≤ t - 1 := by omega
   have hγL : γs (t - 1) = 2 * g := hγs _ (by omega)
   exact iface_short S hS ν q δ g ε0 ε0 Cs dmax t1 (t - 1) M x d0 k hg0 hg1 hq0 hq1 hε0 hε8 hεg
    hδ ht1q ht1d hCs hCt hCc hthr hdmax γs hγs hL1 (hCs1 _ (by omega)) hdm1 hε0.le
    (by linarith) hd0 (by rw [hγL]; linarith) hbaseC
    (fun τ h1 h2 => hhostS (t - 1) (by omega) (by omega) τ h1 h2) G hG T hTx hTd hTr hTl
 · exact iface_I2 S hS ν q δ g ε0 Cs dmax t1 L0 M x hg0 hg1 hq0 hq1 hε0 hε8 hεg hδ ht1q ht1d hCs
    hCt hCc hthr hdmax γs hγs (by omega) (hCs1 _ hL0) hdm1 hbaseC hhostI G hG C hCx hCd hCr
end DPKLR
namespace DPKLR
open Finset DPChernoff DPUpper
variable {N : ℕ}
set_option maxHeartbeats 4000000 in
open Classical in
theorem host_I5 (Sh : Finset (Sym2 (Fin N))) (hSh : Sh ⊆ Epairs N) (x L0 : ℕ) (hL0 : 1 ≤ L0)
  {ε ε₂ q ν γ cN : ℝ} (hε₂ : 0 ≤ ε₂) (hεε : ε ≤ ε₂ * (1 - ν)) (hν0 : 0 ≤ ν) (hν1 : ν < 1)
  (hq : 0 < q) (hε3 : 3 * ε₂ ≤ 1) (hhalf : 1 / 2 ≤ (1 - ε₂) * (1 - 2 * ε₂)) (hγ0 : 0 ≤ γ)
  (hγ1 : γ < 1) (hx : 1 ≤ x) (hq2 : q / 2 ≤ 1 - 2 * ε₂) (hcN : 0 ≤ cN)
  (z : ℕ) (U1 L1 Fmax : ℝ)
  (hbuck : (z + 1) * (1 + cN * N) *
   Real.exp (-(γ ^ 2 * (1 / (z + 1)) * (q * ((1 - ν) * x) / 2) / 4)) < 1)
  (hU1 : ∀ y w, y ≠ w → (#(cnS Sh y w) : ℝ) ≤ U1)
  (hL1 : ∀ F : Finset (Fin N × Fin N), (#F : ℝ) ≤ Fmax →
   (∀ e ∈ F, e.1 ≠ e.2) → (∀ e ∈ F, ∀ e' ∈ F, e ≠ e' →
    e.1 ≠ e'.1 ∧ e.1 ≠ e'.2 ∧ e.2 ≠ e'.1 ∧ e.2 ≠ e'.2) →
   L1 * #F ≤ #(F.biUnion fun e => cnS Sh e.1 e.2))
  (hD1 : 1 ≤ (1 - γ) * (1 / (z + 1)) * (q * ((1 - ν) * x) / 2))
  (hgap : U1 - L1 ≤ (1 - γ) * (1 / (z + 1)) * (q * ((1 - ν) * x) / 2) / 2)
  (hr : 2 * (2 * ((3 : ℕ) : ℝ) + 2) / ((1 - γ) * (1 / (z + 1)) * (q * ((1 - ν) * x) / 2)) ≤ 1)
  (hFmax : cN + (1 - γ) * (1 / (z + 1)) * (q * ((1 - ν) * x) / 2) / 2 ≤
   Fmax * ((1 - γ) * (1 / (z + 1)) * (q * ((1 - ν) * x) / 2)) / 2)
  (hF0 : 0 ≤ Fmax)
  (hz : cN * (2 * (2 * ((3 : ℕ) : ℝ) + 2) / ((1 - γ) * (1 / (z + 1)) * (q * ((1 - ν) * x) / 2))) ^ z < 1) :
  ∀ G : SimpleGraph (Fin N), G ≤ gS Sh →
   ∀ (t : ℕ) (Sl : ℕ → Finset (Fin N)) (u : ℕ → Fin N), 2 * L0 + 1 ≤ t → (t : ℝ) ≤ cN →
   (∀ r < t, x ≤ #(Sl r)) → (∀ r < t, ∀ y ∈ Sl r, s(y, u r) ∈ Sh) →
   (∀ r, 1 ≤ r → r < t → u r ∉ Sl (r - 1)) → (∀ y, #((range t).filter (u · = y)) ≤ 3) →
   (∀ r, r + 1 < t → ∀ A ⊆ Sl r, ∀ B ⊆ Sl (r + 1), #A = x → #B = x →
    GKRS.LReg G.Adj ε q A B ∧ GKRS.LReg G.Adj ε q B A) →
   ∀ (A B : Finset (Fin N)) (M : ℕ → Finset (Fin N)), A ⊆ Sl L0 → (1 - ν) * x ≤ #A →
    B ⊆ Sl (t - L0) → (1 - ν) * x ≤ #B →
    (∀ k, 0 < k → k < t - 2 * L0 → M k ⊆ Sl (L0 + k) ∧ #(M k) = x) →
    ∃ mid : ℕ → Fin N, mid 0 ∈ A ∧ mid (t - 2 * L0) ∈ B ∧
     (∀ k, 0 < k → k < t - 2 * L0 → mid k ∈ M k) ∧
     (∀ k < t - 2 * L0, G.Adj (mid k) (mid (k + 1))) ∧
     ∀ a ≤ t - 2 * L0, ∀ b ≤ t - 2 * L0, mid a = mid b → a = b := by
 intro G hG t Sl u htl htc hSx hanc hsN hmult hI1
 have hT : ((t - 2 * L0 + 1 : ℕ) : ℝ) ≤ cN := by
  have : t - 2 * L0 + 1 ≤ t := by omega
  exact le_trans (by exact_mod_cast this) htc
 set A0 : ℝ := (1 - γ) * (1 / (z + 1)) * (q * ((1 - ν) * x) / 2) with hA0
 have hA0p : 0 < A0 := by linarith
 have hcard : (#(univ : Finset (Option (Fin (t - 2 * L0 + 1) × Fin N))) : ℝ) ≤ 1 + cN * N := by
  rw [card_univ, Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  push_cast
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have : ((t - 2 * L0 + 1 : ℕ) : ℝ) * N ≤ cN * N := mul_le_mul_of_nonneg_right hT hN
  push_cast at this
  linarith
 have hbuck' : (z + 1) * (#(univ : Finset (Option (Fin (t - 2 * L0 + 1) × Fin N))) : ℝ) *
   Real.exp (-(γ ^ 2 * (1 / (z + 1)) * (q * ((1 - ν) * x) / 2) / 4)) < 1 := by
  have he := Real.exp_pos (-(γ ^ 2 * (1 / (z + 1)) * (q * ((1 - ν) * x) / 2) / 4))
  have hz1 : (0 : ℝ) < z + 1 := by positivity
  have : (z + 1) * (#(univ : Finset (Option (Fin (t - 2 * L0 + 1) × Fin N))) : ℝ) ≤
    (z + 1) * (1 + cN * N) := mul_le_mul_of_nonneg_left hcard hz1.le
  nlinarith
 have hFmax' : ((t - 2 * L0 + 1 : ℕ) : ℝ) + A0 / 2 ≤ Fmax * A0 / 2 := by linarith
 have hr0 : 0 ≤ 2 * (2 * ((3 : ℕ) : ℝ) + 2) / A0 := by positivity
 have hz' : ((t - 2 * L0 + 1 : ℕ) : ℝ) * (2 * (2 * ((3 : ℕ) : ℝ) + 2) / A0) ^ z < 1 := by
  have := mul_le_mul_of_nonneg_right hT (pow_nonneg hr0 z)
  linarith
 exact iface_I5 Sh hSh G hG t x L0 hL0 htl Sl u hSx hanc hsN 3 hmult hε₂ hεε hν0 hν1 hq hε3 hhalf
  hγ0 hγ1 hx hq2 hI1 z U1 L1 Fmax hbuck' hU1 hL1 hD1 hgap hr hFmax' hF0 hz'
end DPKLR
namespace DPNibble
lemma pow_le_exp {π : ℝ} (h0 : 0 ≤ π) (h1 : π ≤ 1) (m : ℕ) : (1 - π) ^ m ≤ Real.exp (-(π * m)) := by
 have h : 1 - π ≤ Real.exp (-π) := by linarith [Real.add_one_le_exp (-π)]
 calc (1 - π) ^ m ≤ Real.exp (-π) ^ m := pow_le_pow_left₀ (by linarith) h m
   _ = Real.exp (-(π * m)) := by rw [← Real.exp_nat_mul]; ring_nf
end DPNibble
namespace DPCaseI
open Finset DPEnergy DPSparseRegular DPKLR DPChernoff DPUpper
variable {N : ℕ}
theorem lreg_of_reg_d {α : Type*} [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
  {ε ε1 p d0 : ℝ} (hε : 0 ≤ ε) (hεε : ε ≤ ε1) (hpd : ε * p ≤ ε1 * d0) (x y : Finset α)
  (hreg : DPEnergy.Reg G ε p x y) (hden : d0 ≤ (G.edgeDensity x y : ℝ)) :
  GKRS.LReg G.Adj ε1 d0 x y := by
 intro A hA B hB hA' hB'
 rw [DPKLR.eC_eq_interedges]
 rcases Nat.eq_zero_or_pos #A with h0 | hApos
 · rw [h0]; simp
 rcases Nat.eq_zero_or_pos #B with h0 | hBpos
 · rw [h0]; simp
 have hx : (0 : ℝ) ≤ #x := Nat.cast_nonneg _
 have hy : (0 : ℝ) ≤ #y := Nat.cast_nonneg _
 have hA1 : ε * #x ≤ #A := le_trans (mul_le_mul_of_nonneg_right hεε hx) hA'
 have hB1 : ε * #y ≤ #B := le_trans (mul_le_mul_of_nonneg_right hεε hy) hB'
 have hclose : ¬ ε * p ≤ |(G.edgeDensity A B : ℝ) - G.edgeDensity x y| :=
  fun h => hreg ⟨A, hA, B, hB, hA1, hB1, h⟩
 push_neg at hclose
 have hd : (1 - ε1) * d0 ≤ (G.edgeDensity A B : ℝ) := by
  have := (abs_lt.mp hclose).1
  linarith
 have hpos : (0 : ℝ) < (#A : ℝ) * #B := by
  have : (0 : ℝ) < #A := by exact_mod_cast hApos
  have : (0 : ℝ) < #B := by exact_mod_cast hBpos
  positivity
 rw [SimpleGraph.edgeDensity_def] at hd
 push_cast at hd
 rw [le_div_iff₀ hpos] at hd
 linarith
set_option maxHeartbeats 8000000 in
open Classical in
theorem caseII_assemble (S : Finset (Sym2 (Fin N))) (hSE : S ⊆ Epairs N)
  (Γ R C F : SimpleGraph (Fin N)) (hC : C = R ∨ C = Γ \ R) (hFS : F ≤ gS S) (hFC : F ≤ C)
  (P : Fin 21 → Finset (Fin N)) (m : ℕ) (hPd : ∀ i j, i ≠ j → Disjoint (P i) (P j))
  (hPm : ∀ i, #(P i) = m) {ε₂ p d0 : ℝ} (hp : 0 < p) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1)
  (hreg : ∀ i j, i ≠ j → Reg F ε₂ p (P i) (P j) ∧ d0 ≤ (F.edgeDensity (P i) (P j) : ℝ))
  {q D : ℝ} (hq : 0 ≤ q) (m₀ : ℕ) (hm₀ : 1 ≤ m₀) (hm₀m : m₀ ≤ m) (hb : Bounded (gS S) q m₀)
  {εI ε' : ℝ} (x k : ℕ) (hlreg : ∀ i j, i ≠ j → GKRS.LReg F.Adj εI d0 (P i) (P j))
  (hinh : ∀ i j, i ≠ j → S ∉ DPInherit.badEv εI ε' d0 x k (P i) (P j))
  (hD : q * ((21 * ε₂ * m + 882 * k : ℝ) + 21 * m₀ + m₀) < D)
  {γ γ' : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hγ'0 : 0 ≤ γ') (hγ'1 : γ' ≤ 1)
  (nt h : ℕ) (hnt : 1 ≤ nt)
  (hsz : (nt : ℝ) + h + (21 * ε₂ * m + 882 * k + 21 * m₀) ≤ m) (hh : γ' * ((nt : ℝ) + h) ≤ h)
  (hδ : 0 ≤ (d0 - ε₂ * p) * m - D)
  (hI : (N : ℝ) * Real.exp (-(γ ^ 2 * ((nt : ℝ) + h) * (((d0 - ε₂ * p) * m - D) / m) / 4)) ≤ 1 / 2)
  (hs : Real.exp (-(γ' ^ 2 * ((nt : ℝ) + h) / 6)) < 1 / 4)
  (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (c bT : ℝ) (hT : ∀ U ⊆ P (Fin.last 20), bT ≤ #U → TreeProp ℓ (c * N) C U)
  (hbT : bT ≤ m - (21 * ε₂ * m + 882 * k + 21 * m₀))
  {dH K₀ κ : ℝ} (hK₀ : 0 < K₀) (hdH : 0 < dH) (h16 : 16 * c * N * p < nt * dH)
  (h3K : 3 * K₀ / p ≤ nt * dH / 4) (h1 : 1 ≤ nt * dH / 20)
  (h2c : 2 * c * N ≤ m - (21 * ε₂ * m + 882 * k + 21 * m₀))
  (hdeg : nt * dH / 2 + 2 * h + 1 ≤ (1 - γ) * ((nt : ℝ) + h) * (((d0 - ε₂ * p) * m - D) / m))
  (hκ0 : 0 ≤ κ) (hcN : 2 ≤ c * N) (h6κ : 6 * κ ≤ K₀ * (c * N))
  (huuP : ∀ A B : Finset (Fin N), Disjoint A B → S ∉ uuBadP κ p (A, B))
  (huuS : ∀ A : Finset (Fin N), S ∉ uuBadS κ p A)
  (L0 : ℕ) (hL0 : 1 ≤ L0) {β ν : ℝ} (hβ : 2 * β * x < x)
  (hbig : ((2 * L0 + 2) * x : ℝ) ≤ nt * dH / 20)
  (hcyc : ∀ G : SimpleGraph (Fin N), G ≤ gS S →
   ∀ t, ℓ ≤ t → t ≤ 2 * L0 → ∀ T : ℕ → Finset (Fin N), (∀ j ≤ t - 1, #(T j) = x) →
   (∀ i ≤ t - 1, ∀ j ≤ t - 1, i ≠ j → Disjoint (T i) (T j)) →
   (∀ j < t - 1, GKRS.LReg G.Adj ε' (d0) (T j) (T (j + 1))) →
   GKRS.LReg G.Adj ε' (d0) (T (t - 1)) (T 0) →
   ∃ w : ℕ → Fin N, (∀ i ≤ t - 1, w i ∈ T i) ∧ (∀ i < t - 1, G.Adj (w i) (w (i + 1))) ∧
    G.Adj (w (t - 1)) (w 0))
  (hI2 : ∀ G : SimpleGraph (Fin N), G ≤ gS S →
   ∀ C : ℕ → Finset (Fin N), (∀ j ≤ L0, #(C j) = x) →
   (∀ i ≤ L0, ∀ j ≤ L0, i ≠ j → Disjoint (C i) (C j)) →
   (∀ j < L0, GKRS.LReg G.Adj ε' (d0) (C j) (C (j + 1))) →
   ∃ X ⊆ C L0, (#X : ℝ) ≤ β * x ∧ ∀ v ∈ C L0 \ X, ∃ R ⊆ C 0, (1 - ν) * x ≤ #R ∧
    ∀ a ∈ R, ∃ w : ℕ → Fin N, w L0 = v ∧ w 0 = a ∧ (∀ j ≤ L0, w j ∈ C j) ∧
     ∀ j < L0, G.Adj (w j) (w (j + 1)))
  (hI5 : ∀ G : SimpleGraph (Fin N), G ≤ gS S →
   ∀ (t : ℕ) (Sl : ℕ → Finset (Fin N)) (u : ℕ → Fin N), 2 * L0 + 1 ≤ t → (t : ℝ) ≤ c * N →
   (∀ r < t, x ≤ #(Sl r)) → (∀ r < t, ∀ y ∈ Sl r, s(y, u r) ∈ S) →
   (∀ r, 1 ≤ r → r < t → u r ∉ Sl (r - 1)) → (∀ y, #((range t).filter (u · = y)) ≤ 3) →
   (∀ r, r + 1 < t → ∀ A ⊆ Sl r, ∀ B ⊆ Sl (r + 1), #A = x → #B = x →
    GKRS.LReg G.Adj ε' (d0) A B ∧ GKRS.LReg G.Adj ε' (d0) B A) →
   ∀ (A B : Finset (Fin N)) (M : ℕ → Finset (Fin N)), A ⊆ Sl L0 → (1 - ν) * x ≤ #A →
    B ⊆ Sl (t - L0) → (1 - ν) * x ≤ #B →
    (∀ k, 0 < k → k < t - 2 * L0 → M k ⊆ Sl (L0 + k) ∧ #(M k) = x) →
    ∃ mid : ℕ → Fin N, mid 0 ∈ A ∧ mid (t - 2 * L0) ∈ B ∧
     (∀ k, 0 < k → k < t - 2 * L0 → mid k ∈ M k) ∧
     (∀ k < t - 2 * L0, G.Adj (mid k) (mid (k + 1))) ∧
     ∀ a ≤ t - 2 * L0, ∀ b ≤ t - 2 * L0, mid a = mid b → a = b) :
  H2Body ℓ c Γ R := by
 have hsreg : ∀ i j, i ≠ j → SparseRegular F ε₂ p (P i) (P j) :=
  fun i j hij => sparse_of_reg F (hreg i j hij).1
 have hden : ∀ i j, i ≠ j → d0 ≤ (F.edgeDensity (P i) (P j) : ℝ) := fun i j hij => (hreg i j hij).2
 have hbF : Bounded F q m₀ := bounded_mono hFS le_rfl le_rfl hb
 have hBex : ∀ i j : Fin 21, ∃ B : Finset (Fin N), i ≠ j → (#B < 2 * k ∧
   ∀ v w, v ∉ B → w ∉ B → v ∉ P i ∪ P j → w ∉ P i ∪ P j →
   ∀ Nv ⊆ P i, ∀ Nw ⊆ P j, (∀ a ∈ Nv, F.Adj v a) → (∀ b ∈ Nw, F.Adj w b) →
    #Nv = x → #Nw = x → GKRS.LReg F.Adj ε' (d0) Nv Nw ∧ GKRS.LReg F.Adj ε' (d0) Nw Nv) := by
  intro i j
  by_cases hij : i = j
  · exact ⟨∅, fun h => absurd hij h⟩
  · obtain ⟨B, hB1, hB2⟩ := DPInherit.good_pairs εI ε' (d0) x k S (P i) (P j) (hPd i j hij)
     (mem_powerset.mpr hSE) (hinh i j hij) F hFS (hlreg i j hij)
    exact ⟨B, fun _ => ⟨hB1, hB2⟩⟩
 choose B hB using hBex
 set X : Finset (Fin N) :=
  (univ.filter (fun ij : Fin 21 × Fin 21 => ij.1 ≠ ij.2)).biUnion (fun ij => B ij.1 ij.2) with hXdef
 have hXc : (#X : ℝ) ≤ 882 * k := by
  have h1 : #X ≤ ∑ ij ∈ univ.filter (fun ij : Fin 21 × Fin 21 => ij.1 ≠ ij.2), #(B ij.1 ij.2) :=
   card_biUnion_le
  have h2 : ∑ ij ∈ univ.filter (fun ij : Fin 21 × Fin 21 => ij.1 ≠ ij.2), #(B ij.1 ij.2) ≤
    ∑ _ij ∈ univ.filter (fun ij : Fin 21 × Fin 21 => ij.1 ≠ ij.2), 2 * k :=
   sum_le_sum fun ij hij => ((hB ij.1 ij.2 (mem_filter.mp hij).2).1).le
  have h3 : ∑ _ij ∈ univ.filter (fun ij : Fin 21 × Fin 21 => ij.1 ≠ ij.2), 2 * k ≤ 441 * (2 * k) := by
   rw [sum_const, smul_eq_mul]
   refine Nat.mul_le_mul_right _ ((card_filter_le _ _).trans ?_)
   simp
  have : #X ≤ 882 * k := by omega
  exact_mod_cast this
 have hD' : q * ((21 * ε₂ * m + #X : ℝ) + 21 * m₀ + m₀) < D := by
  have := mul_le_mul_of_nonneg_left
   (show (21 * ε₂ * m + #X : ℝ) + 21 * m₀ + m₀ ≤ (21 * ε₂ * m + 882 * k : ℝ) + 21 * m₀ + m₀ by
    linarith) hq
  linarith
 have hsz' : (nt : ℝ) + h + (21 * ε₂ * m + #X + 21 * m₀) ≤ m := by linarith
 have hI' : (Fintype.card (Fin N) : ℝ) *
   Real.exp (-(γ ^ 2 * ((nt : ℝ) + h) * (((d0 - ε₂ * p) * m - D) / m) / 4)) ≤ 1 / 2 := by
  rw [Fintype.card_fin]; exact hI
 obtain ⟨Z, hXZ, V, hsize, hV, hVdeg⟩ := caseI_blocks F P ε₂ p (d0) hε₂0 hε₂1 hsreg hden hPd X
  hq m₀ m hm₀ hbF hPm hm₀m hD' hγ0 hγ1 hγ'0 hγ'1 nt h hnt hsz' hh hδ hI' hs
 set V₂₁ : Finset (Fin N) := P (Fin.last 20) \ Z with hV21def
 have hV21size : m - (21 * ε₂ * m + 882 * k + 21 * m₀) ≤ (#V₂₁ : ℝ) := by
  have := hsize (Fin.last 20); linarith
 obtain ⟨F₀, hF₀def⟩ : ∃ F₀ : SimpleGraph (Fin N),
   F₀ = F ⊔ SimpleGraph.fromRel (fun a b => a ∈ V₂₁ ∧ b ∈ V₂₁ ∧ C.Adj a b) := ⟨_, rfl⟩
 have hF₀C : F₀ ≤ C := by
  intro a b hab
  rw [hF₀def, SimpleGraph.sup_adj] at hab
  rcases hab with h' | h'
  · exact hFC h'
  · rw [SimpleGraph.fromRel_adj] at h'
    rcases h'.2 with ⟨-, -, hc⟩ | ⟨-, -, hc⟩
    · exact hc
    · exact hc.symm
 have hF₀F : ∀ a b, b ∉ V₂₁ → F₀.Adj a b → F.Adj a b := by
  intro a b hb hab
  rw [hF₀def, SimpleGraph.sup_adj] at hab
  rcases hab with h' | h'
  · exact h'
  · rw [SimpleGraph.fromRel_adj] at h'
    rcases h'.2 with ⟨-, hb', -⟩ | ⟨hb', -, -⟩
    · exact absurd hb' hb
    · exact absurd hb' hb
 have hFF₀ : F ≤ F₀ := by rw [hF₀def]; exact le_sup_left
 have hC21 : ∀ a b, a ∈ V₂₁ → b ∈ V₂₁ → C.Adj a b → F₀.Adj a b := by
  intro a b ha hb hab
  rw [hF₀def, SimpleGraph.sup_adj, SimpleGraph.fromRel_adj]
  exact Or.inr ⟨C.ne_of_adj hab, Or.inl ⟨ha, hb, hab⟩⟩
 have hVP : ∀ a b, V a b ⊆ P (idx a b) := fun a b => (hV a b).1.trans sdiff_subset
 have hV21P : V₂₁ ⊆ P (Fin.last 20) := sdiff_subset
 have hVX : ∀ a b, Disjoint (V a b) X := fun a b =>
  Finset.disjoint_left.mpr fun v hv hvX => (mem_sdiff.mp ((hV a b).1 hv)).2 (hXZ hvX)
 have hV21X : Disjoint V₂₁ X :=
  Finset.disjoint_left.mpr fun v hv hvX => (mem_sdiff.mp hv).2 (hXZ hvX)
 have hgood : ∀ i j, i ≠ j → ∀ v w, v ∉ X → w ∉ X → v ∉ P i ∪ P j → w ∉ P i ∪ P j →
   ∀ Nv ⊆ P i, ∀ Nw ⊆ P j, (∀ a ∈ Nv, F.Adj v a) → (∀ b ∈ Nw, F.Adj w b) →
    #Nv = x → #Nw = x → GKRS.LReg F.Adj ε' (d0) Nv Nw ∧ GKRS.LReg F.Adj ε' (d0) Nw Nv := by
  intro i j hij v w hv hw
  have hvB : v ∉ B i j := fun hb =>
   hv (mem_biUnion.mpr ⟨(i, j), mem_filter.mpr ⟨mem_univ _, hij⟩, hb⟩)
  have hwB : w ∉ B i j := fun hb =>
   hw (mem_biUnion.mpr ⟨(i, j), mem_filter.mpr ⟨mem_univ _, hij⟩, hb⟩)
  exact (hB i j hij).2 v w hvB hwB
 refine ⟨F₀, V, V₂₁, nt, p, dH, K₀, ?_, hp, hdH, hK₀, h16, h3K, h1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
 · rcases hC with rfl | rfl
   · exact Or.inl hF₀C
   · exact Or.inr hF₀C
 · linarith
 · intro a b
   refine ⟨(hV a b).2, ?_⟩
   exact disjoint_of_subset_left (hVP a b)
    (disjoint_of_subset_right hV21P (hPd _ _ (idx_ne_last a b)))
 · intro a₁ b₁ a₂ b₂ hne
   have hidx : idx a₁ b₁ ≠ idx a₂ b₂ := by
    intro e
    obtain ⟨e1, e2⟩ := idx_inj e
    exact hne (by rw [e1, e2])
   exact disjoint_of_subset_left (hVP a₁ b₁) (disjoint_of_subset_right (hVP a₂ b₂) (hPd _ _ hidx))
 · intro mm T hm hmc hT' hdeg'
   obtain ⟨ψ, hψ⟩ := hT V₂₁ hV21P (by linarith) mm T hm hmc hT' hdeg'
   exact ⟨ψ, fun x y hxy => hC21 _ _ (ψ x).2 (ψ y).2 (hψ x y hxy)⟩
 · intro u a b hu
   obtain ⟨j, hj, hmem⟩ : ∃ j, j ≠ idx a b ∧ u ∈ P j \ Z := by
    rcases hu with hu | ⟨a', b', ha', hu'⟩
    · exact ⟨Fin.last 20, (idx_ne_last a b).symm, hu⟩
    · exact ⟨idx a' b', fun e => ha' (idx_inj e).1, (hV a' b').1 hu'⟩
   have h1' := hVdeg a b j hj u hmem
   have h2' : #((V a b).filter (F.Adj u)) ≤ #((V a b).filter (F₀.Adj u)) := by
    refine card_le_card fun v hv => ?_
    rw [mem_filter] at hv ⊢
    exact ⟨hv.1, hFF₀ hv.2⟩
   have h3' : (#((V a b).filter (F.Adj u)) : ℝ) ≤ #((V a b).filter (F₀.Adj u)) := by
    exact_mod_cast h2'
   linarith
 · intro U' X' hU' hX' hdisj
   have hκ : 6 * κ ≤ #U' * (c * N) * p := by
    have h1' : K₀ ≤ #U' * p := (div_le_iff₀ hp).mp hU'
    have h2' : K₀ * (c * N) ≤ #U' * p * (c * N) := mul_le_mul_of_nonneg_right h1' (by linarith)
    linarith
   refine uu_clause S hp.le hκ0 hcN huuP huuS hSE F₀ U' X' (fun u y hy huy => ?_) hX' hκ
   have hy21 : y ∉ V₂₁ := fun h' => Finset.disjoint_left.mp hdisj hy h'
   have := hFS (hF₀F u y hy21 huy)
   rw [SimpleGraph.fromEdgeSet_adj] at this
   exact this.1
 · intro L _ hℓL hLc
   exact list_final F F₀ S hFS P hPd V V₂₁ X hVP hV21P hVX hV21X hF₀F hFF₀ x L0 ℓ hL0 hℓ hβ hbig hgood
    (hcyc F hFS) (hI2 F hFS) (hI5 F hFS) L hℓL hLc
end DPCaseI
namespace DPHost
open Finset DPChernoff DPUpper
theorem unif_host (N m₀ : ℕ) {p θ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
  (h : 18 * (N : ℝ) ≤ θ ^ 2 * p * ((m₀ : ℝ) * m₀)) :
  ∑ AB ∈ DPKLR.PrsGe N m₀, ∑ S ∈ DPKLR.unifBad m₀ θ p AB, wt (Epairs N) p S ≤
   2 * Real.exp (-(N : ℝ)) := by
 refine (DPKLR.unif_union m₀ hp0 hp1 hθ0 hθ1).trans ?_
 have hc : (#(DPKLR.PrsGe N m₀) : ℝ) ≤ Real.exp (2 * N) := by
  have h1 : #(DPKLR.PrsGe N m₀) ≤ #((univ : Finset (Fin N)).powerset ×ˢ (univ : Finset (Fin N)).powerset) := by
   unfold DPKLR.PrsGe; exact card_filter_le _ _
  rw [card_product, card_powerset, card_univ, Fintype.card_fin, ← mul_pow] at h1
  have h2 : (#(DPKLR.PrsGe N m₀) : ℝ) ≤ 4 ^ N := by
   have : #(DPKLR.PrsGe N m₀) ≤ 4 ^ N := by simpa using h1
   exact_mod_cast this
  refine h2.trans ?_
  have : (4 : ℝ) ≤ Real.exp 2 := by
   have h1 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
   have h2 := Real.exp_one_gt_d9
   rw [h1]; nlinarith
  calc (4 : ℝ) ^ N ≤ Real.exp 2 ^ N := pow_le_pow_left₀ (by norm_num) this N
    _ = Real.exp (2 * N) := by rw [← Real.exp_nat_mul]; ring_nf
 calc (#(DPKLR.PrsGe N m₀) : ℝ) * (2 * Real.exp (-(θ ^ 2 * p * ((m₀ : ℝ) * m₀) / 6)))
     ≤ Real.exp (2 * N) * (2 * Real.exp (-(3 * N))) := by
       refine mul_le_mul hc (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
         (by positivity) (Real.exp_pos _).le
       linarith
   _ = 2 * Real.exp (-(N : ℝ)) := by
       rw [mul_left_comm, ← Real.exp_add]; ring_nf
set_option maxHeartbeats 2000000 in
theorem uu_host (N : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
  ∑ AB ∈ DPKLR.DPairs N, ∑ S ∈ DPKLR.uuBadP (16 * N) p AB, wt (Epairs N) p S +
   ∑ A ∈ (univ : Finset (Fin N)).powerset, ∑ S ∈ DPKLR.uuBadS (16 * N) p A, wt (Epairs N) p S ≤
   2 * Real.exp (-(N : ℝ)) := by
 refine (DPKLR.uu_union hp0 hp1 (by positivity)).trans ?_
 have h4 : (4 : ℝ) ^ N ≤ Real.exp (2 * N) := by
  have : (4 : ℝ) ≤ Real.exp 2 := by
   have h1 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
   have h2 := Real.exp_one_gt_d9
   rw [h1]; nlinarith
  calc (4 : ℝ) ^ N ≤ Real.exp 2 ^ N := pow_le_pow_left₀ (by norm_num) this N
    _ = Real.exp (2 * N) := by rw [← Real.exp_nat_mul]; ring_nf
 have h2 : (2 : ℝ) ^ N ≤ Real.exp (N : ℝ) := by
  have : (2 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
  calc (2 : ℝ) ^ N ≤ Real.exp 1 ^ N := pow_le_pow_left₀ (by norm_num) this N
    _ = Real.exp (N : ℝ) := by rw [← Real.exp_nat_mul]; ring_nf
 have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
 have a1 : (4 : ℝ) ^ N * Real.exp (-(16 * (N : ℝ) / 4)) ≤ Real.exp (-(N : ℝ)) := by
  calc _ ≤ Real.exp (2 * N) * Real.exp (-(16 * (N : ℝ) / 4)) :=
        mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
    _ = Real.exp (2 * N + -(16 * (N : ℝ) / 4)) := by rw [← Real.exp_add]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
 have a2 : (2 : ℝ) ^ N * Real.exp (-(16 * (N : ℝ) / 8)) ≤ Real.exp (-(N : ℝ)) := by
  calc _ ≤ Real.exp (N : ℝ) * Real.exp (-(16 * (N : ℝ) / 8)) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = Real.exp (N + -(16 * (N : ℝ) / 8)) := by rw [← Real.exp_add]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
 linarith
end DPHost
namespace DPKLR
open Finset
theorem base_exp_u (ν η : ℝ) (hν0 : 0 < ν) (hν1 : ν < 1) (hη0 : 0 < η) (hη1 : η ≤ 1) :
  ∃ ε₀ > 0, ∃ C > 0, ∀ (α : Type) [DecidableEq α] [LinearOrder α] (V : ℕ → Finset α) (E : ℕ → Finset (α × α)) (ε : ℝ), 0 < ε → ε ≤ ε₀ →
   ∀ q : ℝ, 0 < q → q ≤ 1 → GKRS.LReg (fun a b => (a, b) ∈ E 0) ε q (V 0) (V 1) →
    ∀ (C1 dmax : ℕ) (δ : ℝ), 0 ≤ δ → C / q ≤ C1 → ExpC V E ν 1 ∅ C1 dmax η δ := by
 obtain ⟨ε₀, hε₀, C, hC, h⟩ := GKRS.lreg_inherit_u ν η hν0 hν1.le hη0 hη1
 refine ⟨ε₀, hε₀, C, hC, ?_⟩
 intro α _ _ V E ε hε hεε q hq0 hq1 hreg C1 dmax δ hδ hC1
 have hregs : GKRS.LReg (fun b a => (a, b) ∈ E 0) ε q (V 1) (V 0) :=
  (GKRS.lreg_swap (fun a b => (a, b) ∈ E 0)).mpr hreg
 refine ⟨empty_subset _, by simp; positivity, fun t ht hdt => ?_⟩
 have hC1pos : (0 : ℝ) < C1 := lt_of_lt_of_le (div_pos hC hq0) hC1
 have htpos : 0 < t := by
  have : (0 : ℝ) < t := lt_of_lt_of_le hC1pos (by exact_mod_cast ht)
  exact_mod_cast this
 have hcount := h (fun (b a : α) => (a, b) ∈ E 0) ε hε hεε q hq0 hq1 (V 1) (V 0) hregs t
  (le_trans hC1 (by exact_mod_cast ht))
 rw [sdiff_empty]
 refine le_trans ?_ hcount
 exact_mod_cast card_le_card fun Q hQ => by
  obtain ⟨hQ1, hQsp⟩ := mem_filter.mp hQ
  refine mem_filter.mpr ⟨hQ1, fun hl => hQsp ?_⟩
  obtain ⟨hQV, hQt⟩ := mem_powersetCard.mp hQ1
  show (1 - ν) * #(V 0) ≤ #(nbS (V 0) (E 0) Q)
  by_contra hlt
  push_neg at hlt
  set B := V 0 \ nbS (V 0) (E 0) Q
  have hBc : (#B : ℝ) = #(V 0) - #(nbS (V 0) (E 0) Q) := by
   have hsub : nbS (V 0) (E 0) Q ⊆ V 0 := filter_subset _ _
   rw [card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub)]
  have hBbig : ν * #(V 0) < #B := by rw [hBc]; linarith
  have hQs : ν * #Q ≤ #Q := by
   have : (0 : ℝ) ≤ #Q := Nat.cast_nonneg _
   nlinarith
  have hl' := hl Q subset_rfl B sdiff_subset hQs hBbig.le
  have he : GKRS.eC (fun b a => (a, b) ∈ E 0) Q B = 0 := by
   rw [GKRS.eC_eq_sum]
   refine sum_eq_zero fun b hb => ?_
   rw [card_eq_zero, filter_eq_empty_iff]
   intro a ha hab
   exact (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨(mem_sdiff.mp ha).1, b, hb, hab⟩)
  rw [he] at hl'
  have hQpos : (0 : ℝ) < #Q := by rw [hQt]; exact_mod_cast htpos
  have hBpos : (0 : ℝ) < #B := lt_of_le_of_lt (by positivity) hBbig
  have : 0 < (1 - ν) * q * #Q * #B := by
   have : 0 < 1 - ν := by linarith
   positivity
  push_cast at hl'
  linarith
end DPKLR
namespace DPHost
open Finset DPChernoff DPUpper DPKLR
lemma exp_parts {N p q τ : ℝ} {x L M : ℕ} (hN : 2 ≤ N) (hp : 0 < p) (hp2 : p ≤ 1 / 2) (hτ : 0 < τ)
  (hτ1 : τ ≤ 1) (hq : q = τ * p) (hx : 1 ≤ x) (hxN : (x : ℝ) + 1 ≤ N) (hlog : 24 * Real.log N ≤ p * x)
  (hM : (M : ℝ) ≤ 2 * (p * ((x : ℝ) * x))) (j : ℕ) (hj : j ≤ L) :
  N ^ (x * (L + 1)) * (1 + p) ^ (j * (x * x)) * ((p / q) ^ M * ((1 - q) ^ (x * x))⁻¹) *
   (((x + 1) ^ x : ℕ) : ℝ) * 2 ^ x ≤
  Real.exp ((2 * L + 5 + 2 * Real.log (1 / τ)) * (p * ((x : ℝ) * x))) := by
 have hxR : (1 : ℝ) ≤ x := by exact_mod_cast hx
 have hN0 : 0 < N := by linarith
 set w : ℝ := p * ((x : ℝ) * x) with hw
 have hw0 : 0 < w := by positivity
 have hlN : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
 have hxl : (x : ℝ) * Real.log N ≤ w / 24 := by
  have := mul_le_mul_of_nonneg_left hlog (by linarith : (0 : ℝ) ≤ x)
  rw [hw]; linarith
 have hq0 : 0 < q := by rw [hq]; positivity
 have hqp : q ≤ p := by rw [hq]; nlinarith
 have a1 : N ^ (x * (L + 1)) ≤ Real.exp ((L + 1) * w) := by
  have : N ^ (x * (L + 1)) = Real.exp ((x * (L + 1) : ℕ) * Real.log N) := by
   rw [Real.exp_nat_mul, Real.exp_log hN0]
  rw [this]
  refine Real.exp_le_exp.mpr ?_
  push_cast
  have : (L + 1 : ℝ) * (x * Real.log N) ≤ (L + 1) * w :=
   mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith
 have a2 : (1 + p) ^ (j * (x * x)) ≤ Real.exp (L * w) := by
  have h1 : 1 + p ≤ Real.exp p := by have := Real.add_one_le_exp p; linarith
  calc (1 + p) ^ (j * (x * x)) ≤ Real.exp p ^ (j * (x * x)) := pow_le_pow_left₀ (by linarith) h1 _
    _ = Real.exp (j * w) := by rw [← Real.exp_nat_mul, hw]; push_cast; ring_nf
    _ ≤ Real.exp (L * w) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hw0.le)
 have a3 : (p / q) ^ M ≤ Real.exp (2 * Real.log (1 / τ) * w) := by
  have e : p / q = 1 / τ := by rw [hq]; field_simp
  have hl0 : 0 ≤ Real.log (1 / τ) := Real.log_nonneg (by rw [le_div_iff₀ hτ]; linarith)
  have : (p / q) ^ M = Real.exp (M * Real.log (1 / τ)) := by
   rw [Real.exp_nat_mul, Real.exp_log (by positivity), e]
  rw [this]
  refine Real.exp_le_exp.mpr ?_
  have := mul_le_mul_of_nonneg_right hM hl0
  linarith
 have a4 : ((1 - q) ^ (x * x))⁻¹ ≤ Real.exp (2 * w) := by
  have h1 : Real.exp (-(2 * q)) ≤ 1 - q := by
   have := DPWeighted.exp_neg_le_half (x := 2 * q) (by positivity) (by linarith)
   linarith
  have h2 : Real.exp (-(2 * w)) ≤ (1 - q) ^ (x * x) := by
   calc Real.exp (-(2 * w)) ≤ Real.exp (-(2 * q)) ^ (x * x) := by
         rw [← Real.exp_nat_mul]
         refine Real.exp_le_exp.mpr ?_
         push_cast
         have : q * ((x : ℝ) * x) ≤ w := by
           rw [hw]; exact mul_le_mul_of_nonneg_right hqp (by positivity)
         linarith
     _ ≤ (1 - q) ^ (x * x) := pow_le_pow_left₀ (Real.exp_pos _).le h1 _
  rw [inv_le_comm₀ (pow_pos (by linarith) _) (Real.exp_pos _), ← Real.exp_neg]
  exact h2
 have a5 : (((x + 1) ^ x : ℕ) : ℝ) * 2 ^ x ≤ Real.exp w := by
  have h1 : (((x + 1) ^ x : ℕ) : ℝ) * 2 ^ x = (((x : ℝ) + 1) * 2) ^ x := by
   push_cast; rw [mul_pow]
  have h2 : ((x : ℝ) + 1) * 2 ≤ N * N := mul_le_mul hxN hN (by norm_num) hN0.le
  rw [h1]
  calc (((x : ℝ) + 1) * 2) ^ x ≤ (N * N) ^ x := pow_le_pow_left₀ (by positivity) h2 x
    _ = Real.exp (x * (2 * Real.log N)) := by
        rw [Real.exp_nat_mul, two_mul, Real.exp_add, Real.exp_log hN0]
    _ ≤ Real.exp w := Real.exp_le_exp.mpr (by linarith)
 have hq1 : 0 ≤ 1 - q := by linarith
 calc N ^ (x * (L + 1)) * (1 + p) ^ (j * (x * x)) * ((p / q) ^ M * ((1 - q) ^ (x * x))⁻¹) *
     (((x + 1) ^ x : ℕ) : ℝ) * 2 ^ x
     = N ^ (x * (L + 1)) * (1 + p) ^ (j * (x * x)) * ((p / q) ^ M * ((1 - q) ^ (x * x))⁻¹) *
     ((((x + 1) ^ x : ℕ) : ℝ) * 2 ^ x) := by ring
   _ ≤ Real.exp ((L + 1) * w) * Real.exp (L * w) *
       (Real.exp (2 * Real.log (1 / τ) * w) * Real.exp (2 * w)) * Real.exp w := by
       have b1 := mul_le_mul a1 a2 (by positivity) (Real.exp_pos _).le
       have b2 := mul_le_mul a3 a4 (by positivity) (Real.exp_pos _).le
       have b3 := mul_le_mul b1 b2 (by positivity) (by positivity)
       exact mul_le_mul b3 a5 (by positivity) (by positivity)
   _ = Real.exp ((2 * L + 4 + 2 * Real.log (1 / τ)) * w) := by
       rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
   _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hw0.le)
end DPHost
namespace DPHost
open Finset DPChernoff DPUpper DPKLR
open Classical in
set_option maxHeartbeats 16000000 in
theorem cyc_host (ℓ L0 : ℕ) (hℓ : 3 ≤ ℓ) (hL0 : ℓ - 1 ≤ L0) (τ : ℝ) (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
  ∃ ν : ℝ, 0 < ν ∧ ν ≤ 1 / 16 ∧ ∃ ε0 : ℝ, 0 < ε0 ∧ ε0 ≤ 1 / 16 ∧ ∃ β : ℝ, β ≤ 1 / 4 ∧
   ∃ Cb : ℝ, 0 < Cb ∧ ∀ (N x : ℕ) (p : ℝ), 2 ≤ N → 0 < p → p ≤ 1 / 12 → 1 ≤ x → x + 1 ≤ N →
   24 * Real.log N ≤ p * x → Cb ≤ τ * p * x → Cb ≤ τ * p * (τ * p * x) ^ (ℓ - 2) →
   ∃ Bad : Finset (Finset (Sym2 (Fin N))),
    ∑ S ∈ Bad, wt (Epairs N) p S ≤
     ((2 * L0 + 1) * (2 * L0 + 1) + (2 * L0 + 1) + 1) * Real.exp (-(p * ((x : ℝ) * x) / 12)) ∧
    ∀ S ∈ (Epairs N).powerset, S ∉ Bad →
    (∀ G : SimpleGraph (Fin N), G ≤ gS S →
     ∀ t, ℓ ≤ t → t ≤ 2 * L0 → ∀ T : ℕ → Finset (Fin N), (∀ j ≤ t - 1, #(T j) = x) →
     (∀ i ≤ t - 1, ∀ j ≤ t - 1, i ≠ j → Disjoint (T i) (T j)) →
     (∀ j < t - 1, GKRS.LReg G.Adj ε0 (τ * p) (T j) (T (j + 1))) →
     GKRS.LReg G.Adj ε0 (τ * p) (T (t - 1)) (T 0) →
     ∃ w : ℕ → Fin N, (∀ i ≤ t - 1, w i ∈ T i) ∧ (∀ i < t - 1, G.Adj (w i) (w (i + 1))) ∧
      G.Adj (w (t - 1)) (w 0)) ∧
    (∀ G : SimpleGraph (Fin N), G ≤ gS S →
     ∀ C : ℕ → Finset (Fin N), (∀ j ≤ L0, #(C j) = x) →
     (∀ i ≤ L0, ∀ j ≤ L0, i ≠ j → Disjoint (C i) (C j)) →
     (∀ j < L0, GKRS.LReg G.Adj ε0 (τ * p) (C j) (C (j + 1))) →
     ∃ X ⊆ C L0, (#X : ℝ) ≤ β * x ∧ ∀ v ∈ C L0 \ X, ∃ R ⊆ C 0, (1 - ν) * x ≤ #R ∧
      ∀ a ∈ R, ∃ w : ℕ → Fin N, w L0 = v ∧ w 0 = a ∧ (∀ j ≤ L0, w j ∈ C j) ∧
       ∀ j < L0, G.Adj (w j) (w (j + 1))) := by
 set lg : ℝ := Real.log (1 / τ) with hlg
 have hlg0 : 0 ≤ lg := Real.log_nonneg (by rw [le_div_iff₀ hτ]; linarith)
 set G2 : ℝ := 16 * (4 * L0 + 6 + 2 * lg) / τ with hG2
 have hG20 : 0 < G2 := by positivity
 set G1 : ℝ := 64 * (4 * L0 + 6 + 2 * lg) / τ with hG1
 have hG164 : 64 ≤ G1 := by
  rw [hG1, le_div_iff₀ hτ]
  have : (0 : ℝ) ≤ L0 := Nat.cast_nonneg _
  linarith
 have he0 : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
 have he1 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
 set ν : ℝ := Real.exp (-G2) / (32 * Real.exp 1) with hν
 have hν0 : 0 < ν := by positivity
 have hν16 : ν ≤ 1 / 16 := by
  rw [hν, div_le_div_iff₀ (by positivity) (by norm_num)]
  have : Real.exp (-G2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  linarith
 set γ : ℝ := Real.exp (-G1) / (4 * Real.exp 1) with hγ
 have hγ0 : 0 < γ := by positivity
 have hγe : 4 * Real.exp 1 * γ = Real.exp (-G1) := by rw [hγ]; field_simp
 have hexpG1 : Real.exp (-G1) ≤ 1 / 2 := by
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  have := Real.add_one_le_exp G1
  norm_num; linarith
 have hγ1 : γ ≤ 1 / 16 := by
  rw [hγ, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith
 set g : ℝ := γ / 2 with hg
 obtain ⟨εb, hεb, Cc, hCc, hbase⟩ := base_exp_u ν γ hν0 (by linarith) hγ0 (by linarith)
 set ε0 : ℝ := min (1 / 16) (min ((g ^ 2 / 4) ^ 8 / 2) εb) with hε0
 have hε00 : 0 < ε0 := by
  have : 0 < (g ^ 2 / 4) ^ 8 / 2 := by positivity
  exact lt_min (by norm_num) (lt_min this hεb)
 have hε16 : ε0 ≤ 1 / 16 := min_le_left _ _
 refine ⟨ν, hν0, hν16, ε0, hε00, hε16, 1 / 8 + γ, by linarith,
  max 64 (max (384 * (Cc + 1)) (8 * (Cc + 1) * 8 ^ ℓ)), by positivity, ?_⟩
 intro N x p hN2 hp hp12 hx hxN hlog hCb1 hCb2
 have hp2 : p ≤ 1 / 2 := by linarith
 set q : ℝ := τ * p with hq
 have hq0 : 0 < q := by positivity
 have hqp : q ≤ p := by rw [hq]; nlinarith
 have hq2 : q ≤ 1 / 2 := by linarith
 have hxR : (1 : ℝ) ≤ x := by exact_mod_cast hx
 have hx0 : (0 : ℝ) < x := by linarith
 have hN2R : (2 : ℝ) ≤ N := by exact_mod_cast hN2
 have hxNR : (x : ℝ) + 1 ≤ N := by exact_mod_cast hxN
 have hqx64 : 64 ≤ q * x := (le_max_left _ _).trans hCb1
 have hqxC : 384 * (Cc + 1) ≤ q * x := ((le_max_left _ _).trans (le_max_right _ _)).trans hCb1
 have hgrow : 8 * (Cc + 1) * 8 ^ ℓ ≤ q * (q * x) ^ (ℓ - 2) :=
  ((le_max_right _ _).trans (le_max_right _ _)).trans hCb2
 set w : ℝ := p * ((x : ℝ) * x) with hw
 have hw0 : 0 < w := by positivity
 have hqw : q * ((x : ℝ) * x) = τ * w := by rw [hq, hw]; ring
 have hx64 : 64 ≤ (x : ℝ) := by
  have : q * x ≤ 1 * x := mul_le_mul_of_nonneg_right (by linarith) hx0.le
  linarith
 set M : ℕ := ⌊2 * w⌋₊ with hM
 have hMle : (M : ℝ) ≤ 2 * w := Nat.floor_le (by positivity)
 have hMlt : 2 * w < M + 1 := Nat.lt_floor_add_one _
 set K : ℕ := ⌊(1 / 8 : ℝ) * q * x * x / 4⌋₊ with hK
 have hKle : (K : ℝ) ≤ 1 / 8 * q * x * x / 4 := Nat.floor_le (by positivity)
 have hKge : τ * w / 64 ≤ K := by
  have h1 := Nat.lt_floor_add_one ((1 / 8 : ℝ) * q * x * x / 4)
  have e : (1 / 8 : ℝ) * q * x * x / 4 = τ * w / 32 := by rw [← hqw]; ring
  have h1' : τ * w / 32 < K + 1 := by rw [← e]; exact h1
  have h2 : 64 ≤ τ * w := by
   rw [← hqw]
   have := mul_le_mul_of_nonneg_left hxR (by linarith : (0 : ℝ) ≤ q * x)
   linarith
  linarith
 set d0 : ℕ := ⌊(1 - ε0) * q * x⌋₊ with hd0
 have hd0le : (d0 : ℝ) ≤ (1 - ε0) * q * x := Nat.floor_le (by
  have : 0 ≤ 1 - ε0 := by linarith
  positivity)
 have hd0ge : q * x / 2 ≤ d0 := by
  have h1 := Nat.lt_floor_add_one ((1 - ε0) * q * x)
  have h2 : 15 / 16 * (q * x) ≤ (1 - ε0) * q * x := by
   have : (15 / 16 : ℝ) ≤ 1 - ε0 := by linarith
   have := mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ q * x)
   linarith
  linarith
 have hd0pos : 0 < d0 := by
  have : (0 : ℝ) < d0 := by linarith
  exact_mod_cast this
 set k : ℕ := ⌊(x : ℝ) / 4⌋₊ with hk
 have hkle : (k : ℝ) ≤ x / 4 := Nat.floor_le (by positivity)
 have hkge : (x : ℝ) / 8 ≤ k := by have := Nat.lt_floor_add_one ((x : ℝ) / 4); linarith
 set mν : ℕ := ⌊ν * x⌋₊ with hmν
 have hmνle : (mν : ℝ) ≤ ν * x := Nat.floor_le (by positivity)
 set dmax : ℕ := ⌊(x : ℝ) / 2⌋₊ with hdmax
 have hdmle : (dmax : ℝ) ≤ x / 2 := Nat.floor_le (by positivity)
 have hdmge : (x : ℝ) / 3 ≤ dmax := by have := Nat.lt_floor_add_one ((x : ℝ) / 2); linarith
 set t1 : ℕ := ⌊1 / (12 * q)⌋₊ with ht1
 have ht1le : (t1 : ℝ) ≤ 1 / (12 * q) := Nat.floor_le (by positivity)
 have ht1q : (t1 : ℝ) * q ≤ 1 / 12 := by
  have := mul_le_mul_of_nonneg_right ht1le hq0.le
  have e : 1 / (12 * q) * q = 1 / 12 := by field_simp
  linarith
 have hiq : 1 ≤ 1 / (12 * q) * 6 := by
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
 set Cs : ℕ → ℕ := CsSeq (Cc + 1) q x with hCs
 have hCc1 : 0 < Cc + 1 := by linarith
 have hC1le : (Cs 1 : ℝ) ≤ 2 * (Cc + 1) / q := by
  have h1 : (Cs 1 : ℝ) < (Cc + 1) / q + 1 := Nat.ceil_lt_add_one (by positivity)
  have h2 : 1 ≤ (Cc + 1) / q := by rw [le_div_iff₀ hq0]; linarith
  have e : 2 * (Cc + 1) / q = (Cc + 1) / q + (Cc + 1) / q := by ring
  linarith
 have hC1x : (Cs 1 : ℝ) ≤ x / 3 := by
  refine hC1le.trans ?_
  rw [div_le_iff₀ hq0]; linarith
 have hanti : ∀ j, 1 ≤ j → Cs j ≤ Cs 1 := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih => exact (CsSeq_anti (Cc + 1) q x hCc1 hq0 hx0 (by linarith) j hj).trans ih
 have hanti2 : ∀ j, 2 ≤ j → Cs j ≤ Cs 2 := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih => exact (CsSeq_anti (Cc + 1) q x hCc1 hq0 hx0 (by linarith) j (by omega)).trans ih
 have hC2t : Cs 2 ≤ t1 := by
  refine Nat.le_floor ?_
  have hb := CsSeq_bound (Cc + 1) q x hCc1 hq0 hx0 (by linarith) 2 (by norm_num)
  refine hb.trans (max_le ?_ ?_)
  · rw [le_div_iff₀ (by positivity)]
    linarith
  · have h1 : (8 / (q * x)) ^ (2 - 1) * (Cs 1 : ℝ) ≤ 8 / (q * x) * (2 * (Cc + 1) / q) := by
     have : (8 / (q * x)) ^ (2 - 1) = 8 / (q * x) := by norm_num
     rw [this]
     exact mul_le_mul_of_nonneg_left hC1le (by positivity)
    refine h1.trans ?_
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_right hqxC hq0.le
    nlinarith
 have hCsl : ∀ j, ℓ - 1 ≤ j → Cs j = 1 := by
  intro j hj
  refine CsSeq_one (Cc + 1) q x hCc1 hq0 hx0 (by linarith) (ℓ - 2) (by omega) ?_ j (by omega)
  have hb := CsSeq_bound (Cc + 1) q x hCc1 hq0 hx0 (by linarith) (ℓ - 2) (by omega)
  have h1 : (8 / (q * x)) ^ (ℓ - 2 - 1) * (CsSeq (Cc + 1) q x 1 : ℝ) ≤ q * x / 4 := by
   have hqx0 : 0 < q * x := by positivity
   refine (mul_le_mul_of_nonneg_left hC1le (by positivity)).trans ?_
   rw [div_pow, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by norm_num)]
   have e : q * x * ((q * x) ^ (ℓ - 2 - 1) * q) = q * (q * x) ^ (ℓ - 2) := by
    have : ℓ - 2 = (ℓ - 2 - 1) + 1 := by omega
    rw [this, pow_succ]
    have h' : ℓ - 2 - 1 + 1 - 1 = ℓ - 2 - 1 := by omega
    rw [h']; ring
   rw [e]
   refine le_trans ?_ hgrow
   have h8 : (8 : ℝ) ^ (ℓ - 2 - 1) ≤ 8 ^ ℓ := pow_le_pow_right₀ (by norm_num) (by omega)
   have := mul_le_mul_of_nonneg_left h8 (by positivity : 0 ≤ 8 * (Cc + 1))
   linarith
  have h2 := hb.trans (max_le (by linarith : (1 : ℝ) ≤ q * x / 4) h1)
  linarith
 set B1 := (range (2 * L0 + 1)).biUnion fun L => (range L).biUnion fun j => (Tup N L x).biUnion fun τ' =>
  lvlBad (padC τ') j ν q (1 / 8) (Cs j) dmax γ M with hB1
 set B2 := (Icc 2 (2 * L0)).biUnion fun L => (Tup N L x).biUnion fun τ' =>
  closeBad (padC τ') L ν d0 k M with hB2
 set B3 := (Prs N x).biUnion fun AB => (Epairs N).powerset.filter
  (fun S => M < #((AB.1 ×ˢ AB.2).filter fun ab => s(ab.1, ab.2) ∈ S)) with hB3
 have hw' : ∀ S, 0 ≤ wt (Epairs N) p S := wt_nonneg hp.le (by linarith)
 have hq1' : 0 < 1 - q := by linarith
 have hfin : ∀ L : ℕ, L ≤ 2 * L0 → (2 * (L : ℝ) + 5 + 2 * lg) * w ≤ (4 * L0 + 5 + 2 * lg) * w := by
  intro L hL
  have : (L : ℝ) ≤ 2 * L0 := by exact_mod_cast hL
  exact mul_le_mul_of_nonneg_right (by linarith) hw0.le
 have hTupc : ∀ L : ℕ, (#(Tup N L x) : ℝ) ≤ (N : ℝ) ^ (x * (L + 1)) := fun L => card_Tup_le L x
 have hA1 : (1 : ℝ) ≤ (((x + 1) ^ x : ℕ) : ℝ) := by
  exact_mod_cast Nat.one_le_pow _ _ (by omega)
 have hlvl : ∀ L ∈ range (2 * L0 + 1), ∀ j ∈ range L, ∑ S ∈ (Tup N L x).biUnion (fun τ' =>
   lvlBad (padC τ') j ν q (1 / 8) (Cs j) dmax γ M), wt (Epairs N) p S ≤ Real.exp (-w) := by
  intro L hL j hj
  have hLr : L ≤ 2 * L0 := by have := mem_range.mp hL; omega
  have hjL := mem_range.mp hj
  refine (sum_biUnion_le' _ _ _ hw').trans ?_
  refine (lvl_union L x j hjL hq0 hqp (by linarith) (by linarith) (by norm_num) (by norm_num) hγ0.le
   (by rw [hγe]; exact hexpG1) (Cs j) dmax (CsSeq_pos (Cc + 1) q x hCc1 hq0 j) M K hKle).trans ?_
  have hE := exp_parts (N := (N : ℝ)) (p := p) (q := q) (τ := τ) (x := x) (L := L) (M := M) hN2R hp hp2 hτ
   hτ1 hq hx hxNR hlog hMle j hjL.le
  have hKe : (4 * Real.exp 1 * γ) ^ K ≤ Real.exp (-((4 * L0 + 6 + 2 * lg) * w)) := by
   rw [hγe, ← Real.exp_nat_mul]
   refine Real.exp_le_exp.mpr ?_
   have h1 := mul_le_mul_of_nonneg_right hKge (by linarith : (0 : ℝ) ≤ G1)
   have e : τ * w / 64 * G1 = (4 * L0 + 6 + 2 * lg) * w := by rw [hG1]; field_simp
   linarith
  calc (#(Tup N L x) : ℝ) * ((1 + p) ^ (j * (x * x)) * ((p / q) ^ M * ((1 - q) ^ (x * x))⁻¹ *
        ((((x + 1) ^ x : ℕ) : ℝ) * 2 ^ x * (4 * Real.exp 1 * γ) ^ K)))
      ≤ (N : ℝ) ^ (x * (L + 1)) * ((1 + p) ^ (j * (x * x)) * ((p / q) ^ M * ((1 - q) ^ (x * x))⁻¹ *
        ((((x + 1) ^ x : ℕ) : ℝ) * 2 ^ x * (4 * Real.exp 1 * γ) ^ K))) := by
        refine mul_le_mul_of_nonneg_right (hTupc L) ?_
        have := pow_pos hq1' (x * x)
        positivity
    _ = ((N : ℝ) ^ (x * (L + 1)) * (1 + p) ^ (j * (x * x)) * ((p / q) ^ M * ((1 - q) ^ (x * x))⁻¹) *
        (((x + 1) ^ x : ℕ) : ℝ) * 2 ^ x) * (4 * Real.exp 1 * γ) ^ K := by ring
    _ ≤ Real.exp ((4 * L0 + 5 + 2 * lg) * w) * Real.exp (-((4 * L0 + 6 + 2 * lg) * w)) :=
        mul_le_mul (hE.trans (Real.exp_le_exp.mpr (hfin L hLr))) hKe (by positivity) (Real.exp_pos _).le
    _ = Real.exp (-w) := by rw [← Real.exp_add]; congr 1; ring
 have hcl : ∀ L ∈ Icc 2 (2 * L0), ∑ S ∈ (Tup N L x).biUnion (fun τ' => closeBad (padC τ') L ν d0 k M),
   wt (Epairs N) p S ≤ Real.exp (-w) := by
  intro L hL
  obtain ⟨hL2, hLr⟩ := mem_Icc.mp hL
  refine (sum_biUnion_le' _ _ _ hw').trans ?_
  have hX : ((mν.choose d0 : ℕ) : ℝ) * q ^ d0 ≤ Real.exp (-(G2 * d0)) := by
   have h1 := mul_le_mul_of_nonneg_right (choose_le_epow mν d0 hd0pos) (by positivity : 0 ≤ q ^ d0)
   refine h1.trans ?_
   rw [← mul_pow]
   have hd0R : (0 : ℝ) < d0 := by exact_mod_cast hd0pos
   have h2 : Real.exp 1 * mν / d0 * q ≤ Real.exp (-G2) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hd0R]
    have a1 : Real.exp 1 * mν * q ≤ Real.exp 1 * (ν * x) * q :=
     mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmνle he0.le) hq0.le
    have e : Real.exp 1 * (ν * x) * q = Real.exp (-G2) / 32 * (q * x) := by
     rw [hν]; field_simp
    have a2 : Real.exp (-G2) / 32 * (q * x) ≤ Real.exp (-G2) * d0 := by
     have hE0 : 0 < Real.exp (-G2) := Real.exp_pos _
     have := mul_le_mul_of_nonneg_left hd0ge hE0.le
     have : 0 ≤ Real.exp (-G2) * (q * x) := by positivity
     linarith
    linarith
   calc (Real.exp 1 * mν / d0 * q) ^ d0 ≤ Real.exp (-G2) ^ d0 := pow_le_pow_left₀ (by positivity) h2 _
     _ = Real.exp (-(G2 * d0)) := by rw [← Real.exp_nat_mul]; ring_nf
  have hX1 : ((mν.choose d0 : ℕ) : ℝ) * q ^ d0 ≤ 1 := by
   refine hX.trans (Real.exp_le_one_iff.mpr ?_)
   have : 0 ≤ G2 * d0 := by positivity
   linarith
  refine (close_union L x hL2 hq0 hqp (by linarith) (by linarith) d0 k M mν
   (Nat.lt_floor_add_one _) hX1).trans ?_
  have hE := exp_parts (N := (N : ℝ)) (p := p) (q := q) (τ := τ) (x := x) (L := L) (M := M) hN2R hp hp2 hτ
   hτ1 hq hx hxNR hlog hMle L le_rfl
  have hXk : (((mν.choose d0 : ℕ) : ℝ) * q ^ d0) ^ k ≤ Real.exp (-((4 * L0 + 6 + 2 * lg) * w)) := by
   calc _ ≤ Real.exp (-(G2 * d0)) ^ k := pow_le_pow_left₀ (by positivity) hX k
     _ = Real.exp (-(G2 * (d0 * k))) := by rw [← Real.exp_nat_mul]; ring_nf
     _ ≤ _ := by
         refine Real.exp_le_exp.mpr (neg_le_neg ?_)
         have h1 : q * x / 2 * (x / 8) ≤ d0 * k := mul_le_mul hd0ge hkge (by positivity) (by positivity)
         have e1 : q * x / 2 * (x / 8) = τ * w / 16 := by rw [← hqw]; ring
         rw [e1] at h1
         have h2 := mul_le_mul_of_nonneg_left h1 hG20.le
         have e2 : G2 * (τ * w / 16) = (4 * L0 + 6 + 2 * lg) * w := by rw [hG2]; field_simp
         linarith
  calc (#(Tup N L x) : ℝ) * ((1 + p) ^ (L * (x * x)) * ((p / q) ^ M * ((1 - q) ^ (x * x))⁻¹ *
        (2 ^ x * (((mν.choose d0 : ℕ) : ℝ) * q ^ d0) ^ k)))
      ≤ (N : ℝ) ^ (x * (L + 1)) * ((1 + p) ^ (L * (x * x)) * ((p / q) ^ M * ((1 - q) ^ (x * x))⁻¹ *
        (2 ^ x * (((mν.choose d0 : ℕ) : ℝ) * q ^ d0) ^ k))) := by
        refine mul_le_mul_of_nonneg_right (hTupc L) ?_
        have := pow_pos hq1' (x * x)
        positivity
    _ = ((N : ℝ) ^ (x * (L + 1)) * (1 + p) ^ (L * (x * x)) * ((p / q) ^ M * ((1 - q) ^ (x * x))⁻¹) *
        1 * 2 ^ x) * (((mν.choose d0 : ℕ) : ℝ) * q ^ d0) ^ k := by ring
    _ ≤ ((N : ℝ) ^ (x * (L + 1)) * (1 + p) ^ (L * (x * x)) * ((p / q) ^ M * ((1 - q) ^ (x * x))⁻¹) *
        (((x + 1) ^ x : ℕ) : ℝ) * 2 ^ x) * (((mν.choose d0 : ℕ) : ℝ) * q ^ d0) ^ k := by
        have := pow_pos hq1' (x * x)
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hA1 (by positivity)) (by positivity)) (by positivity)
    _ ≤ Real.exp ((4 * L0 + 5 + 2 * lg) * w) * Real.exp (-((4 * L0 + 6 + 2 * lg) * w)) :=
        mul_le_mul (hE.trans (Real.exp_le_exp.mpr (hfin L hLr))) hXk (by positivity) (Real.exp_pos _).le
    _ = Real.exp (-w) := by rw [← Real.exp_add]; congr 1; ring
 have hpr : ∑ S ∈ B3, wt (Epairs N) p S ≤ Real.exp (-(w / 12)) := by
  refine (sum_biUnion_le' _ _ _ hw').trans ?_
  refine (prs_union x hp.le (by linarith) (γ := 1) (by norm_num) le_rfl M (by
   have e : (1 + 1) * p * ((x : ℝ) * x) = 2 * w := by rw [hw]; ring
   rw [e]; exact hMlt.le)).trans ?_
  have h1 : (#(Prs N x) : ℝ) ≤ Real.exp (w / 12) := by
   refine (card_Prs_le x).trans ?_
   have : (N : ℝ) ^ (2 * x) = Real.exp ((2 * x : ℕ) * Real.log N) := by
    rw [Real.exp_nat_mul, Real.exp_log (by linarith)]
   rw [this]
   refine Real.exp_le_exp.mpr ?_
   have := mul_le_mul_of_nonneg_left hlog hx0.le
   rw [hw]; push_cast; linarith
  calc (#(Prs N x) : ℝ) * Real.exp (-(1 ^ 2 * p * ((x : ℝ) * x) / 6))
      ≤ Real.exp (w / 12) * Real.exp (-(1 ^ 2 * p * ((x : ℝ) * x) / 6)) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = Real.exp (-(w / 12)) := by rw [← Real.exp_add, hw]; congr 1; ring
 refine ⟨B1 ∪ (B2 ∪ B3), ?_, ?_⟩
 · have hww : Real.exp (-w) ≤ Real.exp (-(w / 12)) := Real.exp_le_exp.mpr (by linarith)
   have hun : ∀ A B : Finset (Finset (Sym2 (Fin N))), ∑ S ∈ A ∪ B, wt (Epairs N) p S ≤
     ∑ S ∈ A, wt (Epairs N) p S + ∑ S ∈ B, wt (Epairs N) p S := by
    intro A B
    rw [← sum_union_inter]
    have : 0 ≤ ∑ S ∈ A ∩ B, wt (Epairs N) p S := sum_nonneg fun S _ => hw' S
    linarith
   have b1 : ∑ S ∈ B1, wt (Epairs N) p S ≤ (2 * L0 + 1) * (2 * L0 + 1) * Real.exp (-w) := by
    refine (sum_biUnion_le' _ _ _ hw').trans ?_
    have h1 : ∀ L ∈ range (2 * L0 + 1), ∑ S ∈ (range L).biUnion (fun j => (Tup N L x).biUnion fun τ' =>
      lvlBad (padC τ') j ν q (1 / 8) (Cs j) dmax γ M), wt (Epairs N) p S ≤
      (2 * L0 + 1) * Real.exp (-w) := by
     intro L hL
     refine (sum_biUnion_le' _ _ _ hw').trans ((sum_le_sum (hlvl L hL)).trans ?_)
     rw [sum_const, card_range, nsmul_eq_mul]
     refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
     have : L ≤ 2 * L0 + 1 := (mem_range.mp hL).le
     exact_mod_cast this
    refine (sum_le_sum h1).trans (le_of_eq ?_)
    rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
   have b2 : ∑ S ∈ B2, wt (Epairs N) p S ≤ (2 * L0 + 1) * Real.exp (-w) := by
    refine (sum_biUnion_le' _ _ _ hw').trans ((sum_le_sum hcl).trans ?_)
    rw [sum_const, Nat.card_Icc, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have : 2 * L0 + 1 - 2 ≤ 2 * L0 + 1 := Nat.sub_le _ _
    exact_mod_cast this
   have h1 := hun B1 (B2 ∪ B3)
   have h2 := hun B2 B3
   have hL0' : (0 : ℝ) ≤ L0 := Nat.cast_nonneg _
   have c1 := mul_le_mul_of_nonneg_left hww (by positivity : (0 : ℝ) ≤ (2 * L0 + 1) * (2 * L0 + 1))
   have c2 := mul_le_mul_of_nonneg_left hww (by positivity : (0 : ℝ) ≤ 2 * L0 + 1)
   linarith
 · intro S hS hbad
   have n1 : S ∉ B1 := fun h => hbad (mem_union_left _ h)
   have n2 : S ∉ B2 := fun h => hbad (mem_union_right _ (mem_union_left _ h))
   have n3 : S ∉ B3 := fun h => hbad (mem_union_right _ (mem_union_right _ h))
   have hTm : ∀ (L : ℕ) (τ' : Fin (L + 1) → Finset (Fin N)), (∀ i, #(τ' i) = x) →
     (∀ i i', i ≠ i' → Disjoint (τ' i) (τ' i')) → τ' ∈ Tup N L x := by
    intro L τ' h1 h2
    unfold Tup
    exact mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => mem_powersetCard.mpr ⟨subset_univ _, h1 i⟩, h2⟩
   have hcount : ∀ A B : Finset (Fin N), #A = x → #B = x → Disjoint A B →
     #((A ×ˢ B).filter fun ab => s(ab.1, ab.2) ∈ S) ≤ M := by
    intro A B hA hB hAB
    by_contra hlt
    refine n3 (mem_biUnion.mpr ⟨(A, B), ?_, mem_filter.mpr ⟨hS, not_le.mp hlt⟩⟩)
    unfold Prs
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hA⟩,
     mem_powersetCard.mpr ⟨subset_univ _, hB⟩⟩, hAB⟩
   have hpairs : ∀ (L : ℕ) (τ' : Fin (L + 1) → Finset (Fin N)), (∀ i, #(τ' i) = x) →
     (∀ i i', i ≠ i' → Disjoint (τ' i) (τ' i')) → ∀ j < L,
     #((padC τ' j ×ˢ padC τ' (j + 1)).filter fun ab => s(ab.1, ab.2) ∈ S) ≤ M := by
    intro L τ' h1 h2 j hj
    exact hcount _ _ (padC_card h1 j) (padC_card h1 (j + 1))
     (padC_disj h2 L le_rfl j (by omega) (j + 1) (by omega) (by omega))
   have hlv : ∀ (L : ℕ), L ≤ 2 * L0 → ∀ (τ' : Fin (L + 1) → Finset (Fin N)), (∀ i, #(τ' i) = x) →
     (∀ i i', i ≠ i' → Disjoint (τ' i) (τ' i')) → ∀ j, 1 ≤ j → j < L →
     S ∉ lvlBad (padC τ') j ν q (1 / 8) (Cs j) dmax γ M := by
    intro L hL τ' h1 h2 j _ hjL hmem
    exact n1 (mem_biUnion.mpr ⟨L, mem_range.mpr (by omega), mem_biUnion.mpr ⟨j, mem_range.mpr hjL,
     mem_biUnion.mpr ⟨τ', hTm L τ' h1 h2, hmem⟩⟩⟩)
   refine host_cyc_I2 S hS ν q (1 / 8) g ε0 Cs dmax t1 M x d0 k L0 ℓ (by positivity) (by rw [hg]; linarith)
    hq0.le (by linarith) hε00 (by linarith) ?_ (by norm_num) ht1q ?_
    (CsSeq_pos (Cc + 1) q x hCc1 hq0) (fun j hj => (hanti2 j hj).trans hC2t) ?_ ?_ ?_ (fun _ => γ)
    (fun j _ => by simp only [hg]; ring) ?_ hℓ hL0 hCsl hd0le ?_ ?_ ?_ ?_
   · have : ε0 ≤ (g ^ 2 / 4) ^ 8 / 2 := (min_le_right _ _).trans (min_le_left _ _)
     linarith
   · have h1 : (t1 : ℝ) ≤ dmax := by
      refine ht1le.trans (le_trans ?_ hdmge)
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
     exact_mod_cast h1
   · intro j
     rcases Nat.eq_zero_or_pos j with rfl | hj
     · have e : Cs 0 = Cs 1 := rfl
       have h1 : (1 : ℝ) ≤ Cs 1 := by exact_mod_cast CsSeq_pos (Cc + 1) q x hCc1 hq0 1
       have e2 : (Cs (0 + 1) : ℝ) * q * x = Cs 1 * (q * x) := by rw [zero_add]; ring
       rw [e2, e]
       have := mul_le_mul_of_nonneg_left hqx64 (by linarith : (0 : ℝ) ≤ Cs 1)
       linarith
     · exact CsSeq_step (Cc + 1) q x hq0 hx0 j hj
   · intro j
     refine max_le ?_ ?_
     · have := mul_le_mul_of_nonneg_right ht1q hx0.le
       linarith
     · have h1 : Cs j ≤ Cs 1 := by
        rcases Nat.eq_zero_or_pos j with rfl | hj
        · exact le_rfl
        · exact hanti j hj
       have h2 : (Cs j : ℝ) ≤ Cs 1 := by exact_mod_cast h1
       linarith
   · have : (2 : ℝ) * dmax ≤ x := by linarith
     exact_mod_cast this
   · have : (1 : ℝ) ≤ dmax := by linarith
     exact_mod_cast this
   · have h1 : 2 * g * x ≤ 1 / 16 * x := mul_le_mul_of_nonneg_right (by rw [hg]; linarith) hx0.le
     have h2 : ε0 * x ≤ 1 / 16 * x := mul_le_mul_of_nonneg_right hε16 hx0.le
     linarith
   · intro V E hreg
     refine ⟨∅, hbase (Fin N) V E ε0 hε00 ((min_le_right _ _).trans (min_le_right _ _)) q hq0 (by linarith)
      hreg (Cs 1) dmax (1 / 8) (by norm_num) ?_⟩
     have h1 : (Cc + 1) / q ≤ (Cs 1 : ℝ) := Nat.le_ceil _
     have h2 : Cc / q ≤ (Cc + 1) / q := div_le_div_of_nonneg_right (by linarith) hq0.le
     linarith
   · intro L hL1 hL2 τ' h1 h2
     refine ⟨⟨hlv L (by omega) τ' h1 h2, hpairs L τ' h1 h2⟩, ?_, ?_⟩
     · intro hmem
       exact n2 (mem_biUnion.mpr ⟨L, mem_Icc.mpr ⟨by omega, by omega⟩,
        mem_biUnion.mpr ⟨τ', hTm L τ' h1 h2, hmem⟩⟩)
     · exact hcount _ _ (padC_card h1 L) (padC_card h1 0)
        (padC_disj h2 L le_rfl L le_rfl 0 (by omega) (by omega))
   · intro τ' h1 h2
     exact ⟨hlv L0 (by omega) τ' h1 h2, hpairs L0 τ' h1 h2⟩
end DPHost
namespace DPCaseI
open Finset DPEnergy DPSparseRegular DPKLR DPChernoff DPUpper
variable {N : ℕ}
set_option maxHeartbeats 16000000 in
open Classical in
theorem host_final2 (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (τ η c : ℝ) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hη : 0 < η) (hη1 : η ≤ 1)
  (hc : 0 < c) (hcη : c ≤ η * τ / 1000)
  (S : Finset (Sym2 (Fin N))) (hSE : S ⊆ Epairs N)
  (Γ R C F : SimpleGraph (Fin N)) (hC : C = R ∨ C = Γ \ R) (hFS : F ≤ gS S) (hFC : F ≤ C)
  (P : Fin 21 → Finset (Fin N)) (m : ℕ) (hPd : ∀ i j, i ≠ j → Disjoint (P i) (P j))
  (hPm : ∀ i, #(P i) = m) (hm : η * N ≤ m) {ε₂ p : ℝ} (hp : 0 < p) (hε₂0 : 0 ≤ ε₂)
  (hε₂ : ε₂ ≤ τ / 4000)
  (hreg : ∀ i j, i ≠ j → Reg F ε₂ p (P i) (P j) ∧ τ * p ≤ (F.edgeDensity (P i) (P j) : ℝ))
  (hN : 1000000 ≤ η ^ 2 * τ ^ 2 * N) (hpN : 10000000000 ≤ c ^ 2 * η ^ 2 * τ ^ 2 * (p ^ 2 * N))
  (hexp : (N : ℝ) * Real.exp (-(η * τ / 1000 * (p * N))) ≤ 1 / 2) (hcN : 2 ≤ c * N)
  (m₀ : ℕ) (hm₀ : 1 ≤ m₀) (hm₀N : 22 * (m₀ : ℝ) ≤ τ * η * N / 100) (hb : Bounded (gS S) (2 * p) m₀)
  {ε' : ℝ} (x k : ℕ) (hk : 882 * (k : ℝ) ≤ τ * m / 100)
  (hinh : ∀ i j, i ≠ j → S ∉ DPInherit.badEv (ε₂ / τ) ε' (τ * p) x k (P i) (P j))
  (hT : ∀ U ⊆ P (Fin.last 20), η * N / 2 ≤ #U → TreeProp ℓ (c * N) C U)
  (huuP : ∀ A B : Finset (Fin N), Disjoint A B → S ∉ uuBadP (16 * N) p (A, B))
  (huuS : ∀ A : Finset (Fin N), S ∉ uuBadS (16 * N) p A)
  (L0 : ℕ) (hL0 : 1 ≤ L0) {β ν : ℝ} (hβ : 2 * β * x < x)
  (hbig : ((2 * L0 + 2) * x : ℝ) ≤ m * (τ * p) / 400)
  (hcyc : ∀ G : SimpleGraph (Fin N), G ≤ gS S →
   ∀ t, ℓ ≤ t → t ≤ 2 * L0 → ∀ T : ℕ → Finset (Fin N), (∀ j ≤ t - 1, #(T j) = x) →
   (∀ i ≤ t - 1, ∀ j ≤ t - 1, i ≠ j → Disjoint (T i) (T j)) →
   (∀ j < t - 1, GKRS.LReg G.Adj ε' ((τ * p)) (T j) (T (j + 1))) →
   GKRS.LReg G.Adj ε' ((τ * p)) (T (t - 1)) (T 0) →
   ∃ w : ℕ → Fin N, (∀ i ≤ t - 1, w i ∈ T i) ∧ (∀ i < t - 1, G.Adj (w i) (w (i + 1))) ∧
    G.Adj (w (t - 1)) (w 0))
  (hI2 : ∀ G : SimpleGraph (Fin N), G ≤ gS S →
   ∀ C : ℕ → Finset (Fin N), (∀ j ≤ L0, #(C j) = x) →
   (∀ i ≤ L0, ∀ j ≤ L0, i ≠ j → Disjoint (C i) (C j)) →
   (∀ j < L0, GKRS.LReg G.Adj ε' ((τ * p)) (C j) (C (j + 1))) →
   ∃ X ⊆ C L0, (#X : ℝ) ≤ β * x ∧ ∀ v ∈ C L0 \ X, ∃ R ⊆ C 0, (1 - ν) * x ≤ #R ∧
    ∀ a ∈ R, ∃ w : ℕ → Fin N, w L0 = v ∧ w 0 = a ∧ (∀ j ≤ L0, w j ∈ C j) ∧
     ∀ j < L0, G.Adj (w j) (w (j + 1)))
  (hI5 : ∀ G : SimpleGraph (Fin N), G ≤ gS S →
   ∀ (t : ℕ) (Sl : ℕ → Finset (Fin N)) (u : ℕ → Fin N), 2 * L0 + 1 ≤ t → (t : ℝ) ≤ c * N →
   (∀ r < t, x ≤ #(Sl r)) → (∀ r < t, ∀ y ∈ Sl r, s(y, u r) ∈ S) →
   (∀ r, 1 ≤ r → r < t → u r ∉ Sl (r - 1)) → (∀ y, #((range t).filter (u · = y)) ≤ 3) →
   (∀ r, r + 1 < t → ∀ A ⊆ Sl r, ∀ B ⊆ Sl (r + 1), #A = x → #B = x →
    GKRS.LReg G.Adj ε' ((τ * p)) A B ∧ GKRS.LReg G.Adj ε' ((τ * p)) B A) →
   ∀ (A B : Finset (Fin N)) (M : ℕ → Finset (Fin N)), A ⊆ Sl L0 → (1 - ν) * x ≤ #A →
    B ⊆ Sl (t - L0) → (1 - ν) * x ≤ #B →
    (∀ k, 0 < k → k < t - 2 * L0 → M k ⊆ Sl (L0 + k) ∧ #(M k) = x) →
    ∃ mid : ℕ → Fin N, mid 0 ∈ A ∧ mid (t - 2 * L0) ∈ B ∧
     (∀ k, 0 < k → k < t - 2 * L0 → mid k ∈ M k) ∧
     (∀ k < t - 2 * L0, G.Adj (mid k) (mid (k + 1))) ∧
     ∀ a ≤ t - 2 * L0, ∀ b ≤ t - 2 * L0, mid a = mid b → a = b) :
  H2Body ℓ c Γ R := by
 have hητ0 : 0 < η * τ := by positivity
 have hητ1 : η * τ ≤ 1 := mul_le_one₀ hη1 hτ.le hτ1
 have hN0 : (0 : ℝ) < N := by
  by_contra h
  have h0 : (N : ℝ) ≤ 0 := not_lt.mp h
  have : η ^ 2 * τ ^ 2 * N ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h0
  linarith
 set sq : ℝ := Real.sqrt N with hsq
 have hsq2 : sq * sq = N := Real.mul_self_sqrt hN0.le
 have hsq0 : 0 < sq := Real.sqrt_pos.mpr hN0
 have hsqη : 1000 ≤ η * τ * sq := by
  by_contra hcon
  have hlt : η * τ * sq < 1000 := not_le.mp hcon
  have h1 : (η * τ * sq) * (η * τ * sq) < 1000 * 1000 :=
   mul_lt_mul'' hlt hlt (by positivity) (by positivity)
  have e : (η * τ * sq) * (η * τ * sq) = η ^ 2 * τ ^ 2 * N := by rw [← hsq2]; ring
  rw [e] at h1; linarith
 have hsq1 : 1000 ≤ sq := by
  have := mul_le_mul_of_nonneg_right hητ1 hsq0.le
  linarith
 have hητN : 1000 * sq ≤ η * τ * N := by
  have := mul_le_mul_of_nonneg_right hsqη hsq0.le
  have e : η * τ * sq * sq = η * τ * N := by rw [← hsq2]; ring
  linarith
 have hηN : 1000 * sq ≤ η * N := by
  have h1 : η * τ * N ≤ η * N := by
   have := mul_le_mul_of_nonneg_left hτ1 (by positivity : 0 ≤ η * N)
   linarith
  linarith
 have hmR : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hm
 have hε₂1 : ε₂ ≤ 1 := by linarith
 have hτpN : τ * η * N ≤ τ * m := by
  have := mul_le_mul_of_nonneg_left hm hτ.le
  linarith
 have hτm : τ * m ≤ m := by
  have := mul_le_mul_of_nonneg_right hτ1 hmR.le
  linarith
 have hε₂m : ε₂ * m ≤ τ * m / 4000 := by
  have := mul_le_mul_of_nonneg_right hε₂ hmR.le
  linarith
 set nt : ℕ := ⌊(m : ℝ) / 2⌋₊ with hnt
 have hntle : (nt : ℝ) ≤ m / 2 := Nat.floor_le (by positivity)
 have hmbig : 1000 * sq ≤ (m : ℝ) := by linarith
 have hntge' : (m : ℝ) / 4 ≤ nt := by
  have := Nat.lt_floor_add_one ((m : ℝ) / 2)
  linarith
 have hntge : η * N / 4 ≤ nt := by linarith
 have hnt0 : (0 : ℝ) < nt := lt_of_lt_of_le (by positivity) hntge
 set h : ℕ := ⌈5 * sq⌉₊ with hh
 have hhge : 5 * sq ≤ h := Nat.le_ceil _
 have hhlt : (h : ℝ) < 5 * sq + 1 := Nat.ceil_lt_add_one (by positivity)
 have hh0 : (0 : ℝ) < h := lt_of_lt_of_le (by positivity) hhge
 have hhN : (h : ℝ) ≤ m / 100 := by linarith
 have hc1 : c ≤ 1 := by linarith
 have hpsq : 100000 ≤ c * η * τ * (p * sq) := by
  by_contra hcon
  have hlt : c * η * τ * (p * sq) < 100000 := not_le.mp hcon
  have h1 : (c * η * τ * (p * sq)) * (c * η * τ * (p * sq)) < 100000 * 100000 :=
   mul_lt_mul'' hlt hlt (by positivity) (by positivity)
  have e : (c * η * τ * (p * sq)) * (c * η * τ * (p * sq)) = c ^ 2 * η ^ 2 * τ ^ 2 * (p ^ 2 * N) := by
   rw [← hsq2]; ring
  rw [e] at h1; linarith
 have hpsq1 : 100000 ≤ η * τ * (p * sq) := by
  have h0 : 0 ≤ η * τ * (p * sq) := by positivity
  have := mul_le_mul_of_nonneg_right hc1 h0
  linarith
 have hpηN : 100000 * sq ≤ τ * p * (η * N) := by
  have := mul_le_mul_of_nonneg_right hpsq1 hsq0.le
  have e : η * τ * (p * sq) * sq = τ * p * (η * N) := by rw [← hsq2]; ring
  linarith
 have hntp : τ * p * (η * N) / 4 ≤ τ * p * nt := by
  have := mul_le_mul_of_nonneg_left hntge (by positivity : 0 ≤ τ * p)
  linarith
 have hhp : 2 * (h : ℝ) + 1 ≤ τ * p * nt / 16 := by linarith
 have hnth : (0 : ℝ) < (nt : ℝ) + h := by linarith
 have hmN' : (m : ℝ) ≤ N := by
  have h1 : #(P 0) ≤ Fintype.card (Fin N) := card_le_univ _
  rw [hPm, Fintype.card_fin] at h1
  exact_mod_cast h1
 have hnthN : (nt : ℝ) + h ≤ N := by
  linarith
 have hnthN_old : (nt : ℝ) + h ≤ N := by
  have : η * N ≤ N := by
   have := mul_le_mul_of_nonneg_right hη1 hN0.le
   linarith
  linarith
 set D : ℝ := τ * p * m / 8 with hD
 have hloss : 21 * ε₂ * m + 882 * (k : ℝ) + 21 * m₀ ≤ τ * m / 20 := by
  have h1 : 21 * (m₀ : ℝ) ≤ τ * η * N / 100 := by
   have : (0 : ℝ) ≤ m₀ := Nat.cast_nonneg _
   linarith
  linarith
 have ha : τ * p * (86 / 100) ≤ ((τ * p - ε₂ * p) * m - D) / m := by
  rw [le_div_iff₀ hmR, hD]
  have h1 : ε₂ * m * p ≤ τ * m / 4000 * p := mul_le_mul_of_nonneg_right hε₂m hp.le
  have : 0 < τ * m * p := by positivity
  linarith
 have ha0 : 0 < ((τ * p - ε₂ * p) * m - D) / m := lt_of_lt_of_le (by positivity) ha
 refine caseII_assemble S hSE Γ R C F hC hFS hFC P m hPd hPm (ε₂ := ε₂) (p := p) (d0 := τ * p) hp hε₂0
  hε₂1 hreg (q := 2 * p) (D := D) (by positivity) m₀ hm₀ ?_ hb (εI := ε₂ / τ) (ε' := ε') x k ?_ hinh ?_
  (γ := 1 / 4) (γ' := h / ((nt : ℝ) + h)) (by norm_num) (by norm_num) (by positivity) ?_ nt h ?_ ?_ ?_
  ?_ ?_ ?_ ℓ hℓ c (η * N / 2) hT ?_ (dH := τ * p / 4) (K₀ := 96 / c) (κ := 16 * N) (by positivity)
  (by positivity) ?_ ?_ ?_ ?_ ?_ (by positivity) hcN ?_ huuP huuS L0 hL0 (β := β) (ν := ν) hβ ?_ hcyc hI2 hI5
 ·
  have : (m₀ : ℝ) ≤ m := by
   have : (0 : ℝ) ≤ m₀ := Nat.cast_nonneg _
   linarith
  exact_mod_cast this
 · intro i j hij
   refine lreg_of_reg_d F hε₂0 ?_ ?_ _ _ (hreg i j hij).1 (hreg i j hij).2
   · rw [le_div_iff₀ hτ]
     have := mul_le_mul_of_nonneg_left hτ1 hε₂0
     linarith
   · have e : ε₂ / τ * (τ * p) = ε₂ * p := by field_simp
     rw [e]
 ·
  have h1 : 21 * ε₂ * m + 882 * (k : ℝ) + 21 * m₀ + m₀ ≤ τ * m / 20 := by linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * p)
  rw [hD]
  have : 0 < τ * p * m := by positivity
  linarith
 · rw [div_le_one hnth]; linarith
 · have : (1 : ℝ) ≤ nt := by linarith
   exact_mod_cast this
 · linarith
 · rw [div_mul_cancel₀ _ hnth.ne']
 · have h2 := mul_nonneg ha0.le hmR.le
   rw [div_mul_cancel₀ _ hmR.ne'] at h2
   exact h2
 ·
  refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hN0.le) hexp
  have h1 : η * N / 4 * (τ * p * (86 / 100)) ≤ ((nt : ℝ) + h) * (((τ * p - ε₂ * p) * m - D) / m) :=
   mul_le_mul (by linarith) ha (by positivity) hnth.le
  have e : (1 / 4 : ℝ) ^ 2 * ((nt : ℝ) + h) * (((τ * p - ε₂ * p) * m - D) / m) / 4 =
    (((nt : ℝ) + h) * (((τ * p - ε₂ * p) * m - D) / m)) / 64 := by ring
  rw [e]
  have : 0 < η * τ * (p * N) := by positivity
  linarith
 ·
  have h1 : 25 * N ≤ (h : ℝ) ^ 2 := by
   have := pow_le_pow_left₀ (by positivity) hhge 2
   rw [← hsq2]; nlinarith
  have h2 : 4 ≤ (h / ((nt : ℝ) + h)) ^ 2 * ((nt : ℝ) + h) / 6 := by
   have e : (h / ((nt : ℝ) + h)) ^ 2 * ((nt : ℝ) + h) / 6 = (h : ℝ) ^ 2 / (6 * ((nt : ℝ) + h)) := by
    field_simp
   rw [e, le_div_iff₀ (by positivity)]
   linarith
  have h3 : Real.exp (-((h / ((nt : ℝ) + h)) ^ 2 * ((nt : ℝ) + h) / 6)) ≤ Real.exp (-4) :=
   Real.exp_le_exp.mpr (by linarith)
  have h4 : Real.exp (-4) < 1 / 4 := by
   rw [Real.exp_neg, inv_eq_one_div]
   have : (4 : ℝ) < Real.exp 4 := by
    have := Real.add_one_lt_exp (show (4 : ℝ) ≠ 0 by norm_num)
    linarith
   exact one_div_lt_one_div_of_lt (by norm_num) this
  linarith
 · linarith
 ·
  have h1 : 16 * c * N * p ≤ η * τ / 1000 * 16 * N * p := by
   have := mul_le_mul_of_nonneg_right hcη (by positivity : 0 ≤ 16 * N * p)
   linarith
  have : 0 < η * τ * N * p := by positivity
  linarith
 ·
  rw [div_le_iff₀ hp, ← mul_div_assoc, div_le_iff₀ hc]
  have h1 := hpsq
  have h2 : 100000 * (100000 : ℝ) ≤ c * η * τ * (p * sq) * (p * sq) := by
   have a1 : (100000 : ℝ) ≤ p * sq := by
    have b1 : c * η * τ ≤ 1 := by
     have : c * (η * τ) ≤ 1 * 1 := mul_le_mul hc1 hητ1 hητ0.le (by norm_num)
     linarith
    have := mul_le_mul_of_nonneg_right b1 (by positivity : 0 ≤ p * sq)
    linarith
   exact mul_le_mul hpsq a1 (by norm_num) (by positivity)
  have e : c * η * τ * (p * sq) * (p * sq) = τ * p * (η * N) * p * c := by rw [← hsq2]; ring
  rw [e] at h2
  have h3 := mul_le_mul_of_nonneg_right hntp (by positivity : 0 ≤ p * c)
  linarith
 · linarith
 ·
  have h1 : 2 * c * N ≤ 2 * (η * τ / 1000) * N := by
   have := mul_le_mul_of_nonneg_right hcη hN0.le
   linarith
  linarith
 ·
  have h1 : 3 / 4 * ((nt : ℝ) * (τ * p * (86 / 100))) ≤
    (1 - 1 / 4) * (((nt : ℝ) + h) * (((τ * p - ε₂ * p) * m - D) / m)) := by
   have := mul_le_mul (by linarith : (nt : ℝ) ≤ (nt : ℝ) + h) ha (by positivity) hnth.le
   linarith
  have h2 : 0 < τ * p * nt := by positivity
  linarith
 ·
  have e : 96 / c * (c * N) = 96 * N := by field_simp
  rw [e]; linarith
 · have := mul_le_mul_of_nonneg_right hntge' (by positivity : (0 : ℝ) ≤ τ * p)
   linarith
end DPCaseI
namespace DPHost
open Finset DPChernoff DPUpper
set_option maxHeartbeats 2000000 in
theorem inherit_host2 (ε' ξ κ₂ τ : ℝ) (hε'0 : 0 < ε') (hε'1 : ε' ≤ 1) (hξ : 0 < ξ) (hξ1 : ξ ≤ 1)
  (hκ : 0 < κ₂) (hκ1 : κ₂ ≤ 1) (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
  ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ Cd : ℝ, 0 < Cd ∧ ∀ (N : ℕ) (p ε : ℝ) (x k : ℕ → ℕ) (I : Finset ℕ), 1 ≤ N → 0 < ε → ε ≤ ε₀ → 0 < p →
   p ≤ 1 → (∀ n ∈ I, n ≤ N ∧ ξ * (p * n) ≤ x n ∧ κ₂ * n ≤ k n ∧ Cd / (τ * p) ≤ x n ∧
    2 * Real.log (2 * (N : ℝ) ^ 2) ≤ x n ∧ 1 ≤ x n ∧ (N : ℝ) ≤ p * n ^ 2) → I ⊆ range (N + 1) →
   ∑ n ∈ I, ∑ P ∈ DPInherit.pairsI N n,
    ∑ S ∈ DPInherit.badEv ε ε' (τ * p) (x n) (k n) P.1 P.2, wt (Epairs N) p S ≤
    (N + 1) * Real.exp (-(N : ℝ)) := by
 set B : ℝ := 8 / (κ₂ * ξ) with hB
 have hB8 : 8 ≤ B := by
  rw [hB, le_div_iff₀ (by positivity)]
  have : κ₂ * ξ ≤ 1 := by nlinarith
  linarith
 set e1 : ℝ := Real.exp 1 with he1
 have he0 : 0 < e1 := Real.exp_pos 1
 set η : ℝ := min 1 ((ξ / e1) ^ 2 * Real.exp (-B)) with hη
 have hη0 : 0 < η := lt_min one_pos (by positivity)
 obtain ⟨ε₀, hε₀, Cd, hCd, hin⟩ := DPInherit.inherit_union ε' η hε'0 hε'1 hη0 (min_le_left _ _)
 refine ⟨ε₀, hε₀, Cd, hCd, fun N p ε xf kf I hN1 hε hεε hp0 hp1 hI hIr => ?_⟩
 have hterm : ∀ n ∈ I, ∑ P ∈ DPInherit.pairsI N n,
   ∑ S ∈ DPInherit.badEv ε ε' (τ * p) (xf n) (kf n) P.1 P.2, wt (Epairs N) p S ≤ Real.exp (-(N : ℝ)) := by
  intro n hn
  obtain ⟨hnN, hx, hk, hCx, hlog, hx1, hpN⟩ := hI n hn
  set x := xf n
  set k := kf n
  have hxR : (1 : ℝ) ≤ x := by exact_mod_cast hx1
  have hx0 : (0 : ℝ) < x := by linarith
  have hnR : (n : ℝ) ≤ N := by exact_mod_cast hnN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have h := hin N ε hε hεε (τ * p) (by positivity) (by nlinarith) x hCx p hp0.le hp1 n k
  refine h.trans ?_
  have h4 : (4 : ℝ) ^ N ≤ Real.exp (2 * N) := by
   have : (4 : ℝ) ≤ Real.exp 2 := by
    have h1 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have h2 := Real.exp_one_gt_d9
    rw [h1]; nlinarith
   calc (4 : ℝ) ^ N ≤ Real.exp 2 ^ N := pow_le_pow_left₀ (by norm_num) this N
     _ = Real.exp (2 * N) := by rw [← Real.exp_nat_mul]; ring_nf
  have hp' : (1 + p) ^ (n * n) ≤ Real.exp (p * n ^ 2) := by
   have : 1 + p ≤ Real.exp p := by have := Real.add_one_le_exp p; linarith
   calc (1 + p) ^ (n * n) ≤ Real.exp p ^ (n * n) := pow_le_pow_left₀ (by linarith) this _
     _ = Real.exp (p * n ^ 2) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
  have hch : ((n.choose x : ℕ) : ℝ) * p ^ x ≤ (e1 / ξ) ^ x := by
   calc ((n.choose x : ℕ) : ℝ) * p ^ x ≤ (e1 * n / x) ^ x * p ^ x :=
         mul_le_mul_of_nonneg_right (DPKLR.choose_le_epow n x hx1) (by positivity)
     _ = (e1 * n / x * p) ^ x := by rw [mul_pow]
     _ ≤ (e1 / ξ) ^ x := by
         refine pow_le_pow_left₀ (by positivity) ?_ x
         rw [div_mul_eq_mul_div, div_le_div_iff₀ hx0 hξ]
         have h2 : ξ * ((n : ℝ) * p) ≤ x := by rw [mul_comm (n : ℝ) p]; exact hx
         have := mul_le_mul_of_nonneg_left h2 he0.le
         linarith
  have hηx : η ^ x * ((e1 / ξ) ^ x) ^ 2 ≤ Real.exp (-(B * x)) := by
   have h1 : η * (e1 / ξ) ^ 2 ≤ Real.exp (-B) := by
    calc η * (e1 / ξ) ^ 2 ≤ (ξ / e1) ^ 2 * Real.exp (-B) * (e1 / ξ) ^ 2 :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = Real.exp (-B) := by field_simp
   calc η ^ x * ((e1 / ξ) ^ x) ^ 2 = (η * (e1 / ξ) ^ 2) ^ x := by ring
     _ ≤ Real.exp (-B) ^ x := pow_le_pow_left₀ (by positivity) h1 x
     _ = Real.exp (-(B * x)) := by rw [← Real.exp_nat_mul]; ring_nf
  have h2N : (N : ℝ) ^ 2 * 2 ≤ Real.exp (x / 2) := by
   have h1 : Real.log (2 * (N : ℝ) ^ 2) ≤ x / 2 := by linarith
   have h2 := (Real.log_le_iff_le_exp (by positivity)).mp h1
   linarith
  have hin' : (N : ℝ) ^ 2 * (2 * η ^ x * ((n.choose x : ℕ) : ℝ) ^ 2) * p ^ (2 * x) ≤
    Real.exp (-(B / 2 * x)) := by
   have e : (N : ℝ) ^ 2 * (2 * η ^ x * ((n.choose x : ℕ) : ℝ) ^ 2) * p ^ (2 * x) =
     (N : ℝ) ^ 2 * 2 * (η ^ x * (((n.choose x : ℕ) : ℝ) * p ^ x) ^ 2) := by
    rw [mul_comm 2 x, pow_mul]; ring
   rw [e]
   have h1 : η ^ x * (((n.choose x : ℕ) : ℝ) * p ^ x) ^ 2 ≤ Real.exp (-(B * x)) := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hηx
    exact pow_le_pow_left₀ (by positivity) hch 2
   calc (N : ℝ) ^ 2 * 2 * (η ^ x * (((n.choose x : ℕ) : ℝ) * p ^ x) ^ 2)
       ≤ Real.exp (x / 2) * Real.exp (-(B * x)) :=
         mul_le_mul h2N h1 (by positivity) (Real.exp_pos _).le
     _ = Real.exp (x / 2 - B * x) := by rw [← Real.exp_add]; ring_nf
     _ ≤ Real.exp (-(B / 2 * x)) := by
         refine Real.exp_le_exp.mpr ?_
         nlinarith
  have hpow : ((N : ℝ) ^ 2 * (2 * η ^ x * ((n.choose x : ℕ) : ℝ) ^ 2)) ^ k * p ^ (2 * k * x) ≤
    Real.exp (-(4 * (p * n ^ 2))) := by
   have e : ((N : ℝ) ^ 2 * (2 * η ^ x * ((n.choose x : ℕ) : ℝ) ^ 2)) ^ k * p ^ (2 * k * x) =
     ((N : ℝ) ^ 2 * (2 * η ^ x * ((n.choose x : ℕ) : ℝ) ^ 2) * p ^ (2 * x)) ^ k := by
    rw [mul_pow, ← pow_mul]; congr 2; ring
   rw [e]
   calc _ ≤ Real.exp (-(B / 2 * x)) ^ k := pow_le_pow_left₀ (by positivity) hin' k
     _ = Real.exp (-(B / 2 * (x * k))) := by rw [← Real.exp_nat_mul]; ring_nf
     _ ≤ Real.exp (-(4 * (p * n ^ 2))) := by
         refine Real.exp_le_exp.mpr (neg_le_neg ?_)
         have h1 : ξ * (p * n) * (κ₂ * n) ≤ x * k := mul_le_mul hx hk (by positivity) hx0.le
         have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ B / 2)
         have e2 : B / 2 * (ξ * (p * n) * (κ₂ * n)) = 4 * (p * n ^ 2) := by
           rw [hB]; field_simp; ring
         linarith
  calc (4 : ℝ) ^ N * ((1 + p) ^ (n * n) *
        (((N : ℝ) ^ 2 * (2 * η ^ x * ((n.choose x : ℕ) : ℝ) ^ 2)) ^ k * p ^ (2 * k * x)))
      ≤ Real.exp (2 * N) * (Real.exp (p * n ^ 2) * Real.exp (-(4 * (p * n ^ 2)))) := by
        refine mul_le_mul h4 (mul_le_mul hp' hpow (by positivity) (Real.exp_pos _).le) (by positivity)
          (Real.exp_pos _).le
    _ = Real.exp (2 * N + (p * n ^ 2 + -(4 * (p * n ^ 2)))) := by rw [← Real.exp_add, ← Real.exp_add]
    _ ≤ Real.exp (-(N : ℝ)) := by
        refine Real.exp_le_exp.mpr ?_
        linarith
 refine (sum_le_sum hterm).trans ?_
 rw [sum_const, nsmul_eq_mul]
 refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
 have := card_le_card hIr
 rw [card_range] at this
 exact_mod_cast this
end DPHost
namespace DPHost
open Finset DPChernoff DPUpper DPKLR
open Classical in
set_option maxHeartbeats 16000000 in
theorem i5_host2 (L0 : ℕ) (hL0 : 1 ≤ L0) (τ ξ ν ε0 δ₀ : ℝ) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hξ : 0 < ξ)
  (hξ1 : ξ ≤ 1) (hν0 : 0 < ν) (hν1 : ν ≤ 1 / 16) (hε0 : 0 < ε0) (hε1 : ε0 ≤ 1 / 16) (hδ₀ : 0 < δ₀) :
  ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ A : ℝ, 0 < A ∧ ∃ pm : ℝ, 0 < pm ∧ ∃ N₁ : ℕ, ∀ c : ℝ, 0 < c → c ≤ c₁ →
   ∀ (N : ℕ) (p : ℝ), N₁ ≤ N → 0 < p → p ≤ pm → A * Real.log N ≤ p ^ 2 * N →
   (N : ℝ) ^ δ₀ ≤ p ^ 2 * N →
   ∃ Bad : Finset (Finset (Sym2 (Fin N))), ∑ S ∈ Bad, wt (Epairs N) p S ≤ 2 / (N : ℝ) ∧
    ∀ x : ℕ, 1 ≤ x → ξ * (p * N) ≤ x → ∀ S ∈ (Epairs N).powerset, S ∉ Bad → ∀ G : SimpleGraph (Fin N), G ≤ gS S →
    ∀ (t : ℕ) (Sl : ℕ → Finset (Fin N)) (u : ℕ → Fin N), 2 * L0 + 1 ≤ t → (t : ℝ) ≤ c * N →
    (∀ r < t, x ≤ #(Sl r)) → (∀ r < t, ∀ y ∈ Sl r, s(y, u r) ∈ S) →
    (∀ r, 1 ≤ r → r < t → u r ∉ Sl (r - 1)) → (∀ y, #((range t).filter (u · = y)) ≤ 3) →
    (∀ r, r + 1 < t → ∀ A ⊆ Sl r, ∀ B ⊆ Sl (r + 1), #A = x → #B = x →
     GKRS.LReg G.Adj ε0 (τ * p) A B ∧ GKRS.LReg G.Adj ε0 (τ * p) B A) →
    ∀ (A B : Finset (Fin N)) (M : ℕ → Finset (Fin N)), A ⊆ Sl L0 → (1 - ν) * x ≤ #A →
     B ⊆ Sl (t - L0) → (1 - ν) * x ≤ #B →
     (∀ k, 0 < k → k < t - 2 * L0 → M k ⊆ Sl (L0 + k) ∧ #(M k) = x) →
     ∃ mid : ℕ → Fin N, mid 0 ∈ A ∧ mid (t - 2 * L0) ∈ B ∧
      (∀ k, 0 < k → k < t - 2 * L0 → mid k ∈ M k) ∧
      (∀ k < t - 2 * L0, G.Adj (mid k) (mid (k + 1))) ∧
      ∀ a ≤ t - 2 * L0, ∀ b ≤ t - 2 * L0, mid a = mid b → a = b := by
 obtain ⟨z, hz⟩ := exists_nat_ge (2 / δ₀)
 have hzδ : 2 ≤ δ₀ * z := by rw [div_le_iff₀ hδ₀] at hz; linarith
 set κ : ℝ := τ * ξ / (8 * (z + 1)) with hκ
 have hκ0 : 0 < κ := by positivity
 have hκ1 : κ ≤ 1 / 8 := by
  rw [hκ, div_le_div_iff₀ (by positivity) (by norm_num)]
  have : τ * ξ ≤ 1 := mul_le_one₀ hτ1 hξ.le hξ1
  have : (0 : ℝ) ≤ z := Nat.cast_nonneg _
  linarith
 set g : ℝ := κ / 16 with hg
 have hg0 : 0 < g := by positivity
 have hg1 : g ≤ 1 / 128 := by rw [hg]; linarith
 obtain ⟨N₁, hN₁⟩ := exists_nat_ge (max ((16 / κ) ^ z + 2) (z + 8))
 refine ⟨min 1 (κ * g / 4), by positivity, max (64 / g ^ 2) (64 / κ), by positivity,
  min (1 / 12) (g / 2), by positivity, N₁, ?_⟩
 intro c hc hcc N p hN hp hpm hlogA hNδ
 have hc1 : c ≤ 1 := hcc.trans (min_le_left _ _)
 have hc2 : c ≤ κ * g / 4 := hcc.trans (min_le_right _ _)
 have hp12 : p ≤ 1 / 12 := hpm.trans (min_le_left _ _)
 have hpg : p ≤ g / 2 := hpm.trans (min_le_right _ _)
 have hNR : (N₁ : ℝ) ≤ N := by exact_mod_cast hN
 have hNz1 : (16 / κ) ^ z + 2 ≤ (N : ℝ) := ((le_max_left _ _).trans hN₁).trans hNR
 have hNz2 : (z : ℝ) + 8 ≤ N := ((le_max_right _ _).trans hN₁).trans hNR
 have hz0 : (0 : ℝ) ≤ z := Nat.cast_nonneg _
 have hN8 : (8 : ℝ) ≤ N := by linarith
 have hN0 : (0 : ℝ) < N := by linarith
 have hl0 : 0 < Real.log N := Real.log_pos (by linarith)
 have hl1 : 1 ≤ Real.log N := by
  rw [Real.le_log_iff_exp_le hN0]
  have := Real.exp_one_lt_d9
  linarith
 set Λ : ℝ := p ^ 2 * N with hΛ
 have hA1 : 64 / g ^ 2 * Real.log N ≤ Λ :=
  (mul_le_mul_of_nonneg_right (le_max_left _ _) hl0.le).trans hlogA
 have hA2 : 64 / κ * Real.log N ≤ Λ :=
  (mul_le_mul_of_nonneg_right (le_max_right _ _) hl0.le).trans hlogA
 have hgΛ : 64 * Real.log N ≤ g ^ 2 * Λ := by
  have := mul_le_mul_of_nonneg_left hA1 (by positivity : 0 ≤ g ^ 2)
  have e : g ^ 2 * (64 / g ^ 2 * Real.log N) = 64 * Real.log N := by field_simp
  linarith
 have hκΛ : 64 * Real.log N ≤ κ * Λ := by
  have := mul_le_mul_of_nonneg_left hA2 hκ0.le
  have e : κ * (64 / κ * Real.log N) = 64 * Real.log N := by field_simp
  linarith
 have hΛ0 : 0 < Λ := by positivity
 have hΛ64 : 64 ≤ κ * Λ := by linarith
 have hΛ2 : 2 ≤ g * Λ := by rw [hg]; linarith
 set Fmax : ℝ := 1 + 2 * c / (κ * p ^ 2) with hFmax
 have hFp : Fmax * p ^ 2 ≤ g := by
  have e : Fmax * p ^ 2 = p ^ 2 + 2 * c / κ := by rw [hFmax]; field_simp
  have h1 : 2 * c / κ ≤ g / 2 := by rw [div_le_iff₀ hκ0]; linarith
  have h2 : p ^ 2 ≤ g / 2 := by nlinarith only [hp, hp12, hpg]
  linarith
 set mU : ℕ := ⌈(1 + g) * p ^ 2 * (N - 2)⌉₊ with hmU
 set mL : ℕ → ℕ := fun f => ⌊(1 - g) * (1 - (1 - p ^ 2) ^ f) * ((N : ℝ) - 2 * f)⌋₊ with hmL
 set BU := ((univ : Finset (Fin N × Fin N)).filter fun ab => ab.1 ≠ ab.2).biUnion fun ab =>
  (Epairs N).powerset.filter fun S =>
   mU ≤ #(((univ : Finset (Fin N)) \ {ab.1, ab.2}).filter fun x => s(x, ab.1) ∈ S ∧ s(x, ab.2) ∈ S)
  with hBU
 set BL := (Icc 1 ⌊Fmax⌋₊).biUnion fun f => (Fam N f).biUnion fun F => (Epairs N).powerset.filter fun S =>
   #(((univ : Finset (Fin N)) \ ends F).filter fun x => ∃ e ∈ F, s(x, e.1) ∈ S ∧ s(x, e.2) ∈ S) ≤ mL f
  with hBL
 have hw : ∀ S, 0 ≤ wt (Epairs N) p S := wt_nonneg hp.le (by linarith)
 have hNpow : ∀ m : ℕ, (N : ℝ) ^ m = Real.exp (m * Real.log N) := fun m => by
  rw [Real.exp_nat_mul, Real.exp_log hN0]
 have hf : ∀ f : ℕ, 1 ≤ f → (f : ℝ) ≤ Fmax →
   f * Λ * (1 - g) ^ 2 ≤ (1 - (1 - p ^ 2) ^ f) * ((N : ℝ) - 2 * f) ∧ 2 * (f : ℝ) ≤ g * N ∧
   0 ≤ 1 - (1 - p ^ 2) ^ f := by
  intro f hf1 hfF
  have hfR : (1 : ℝ) ≤ f := by exact_mod_cast hf1
  have hfp : (f : ℝ) * p ^ 2 ≤ g := (mul_le_mul_of_nonneg_right hfF (by positivity)).trans hFp
  have h2f : 2 * (f : ℝ) ≤ g * N := by
   have h1 : (f : ℝ) * Λ ≤ g * N := by
    have := mul_le_mul_of_nonneg_right hfp hN0.le
    rw [hΛ]; linarith
   have h2 : 2 ≤ Λ := by nlinarith only [hΛ2, hg1, hg0, hΛ0]
   have := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ f)
   linarith
  have hp21 : p ^ 2 ≤ 1 := by nlinarith only [hp, hp12]
  have hlow : (f : ℝ) * p ^ 2 * (1 - g) ≤ 1 - (1 - p ^ 2) ^ f := by
   have h1 : (1 - p ^ 2) ^ f ≤ Real.exp (-(p ^ 2 * f)) := DPNibble.pow_le_exp (by positivity) hp21 f
   set y : ℝ := p ^ 2 * f with hy
   have hy0 : 0 ≤ y := by positivity
   have hyg : y ≤ g := by rw [hy]; linarith
   have hy1 : |(-y)| ≤ 1 := by rw [abs_neg, abs_of_nonneg hy0]; linarith
   have h2 := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hy1)).2
   have h3 : y * y ≤ y * g := mul_le_mul_of_nonneg_left hyg hy0
   have e : (f : ℝ) * p ^ 2 * (1 - g) = y * (1 - g) := by rw [hy]; ring
   rw [e]; nlinarith only [h1, h2, h3, hy0]
  have hpos : 0 ≤ (f : ℝ) * p ^ 2 * (1 - g) := by
   have : 0 ≤ 1 - g := by linarith
   positivity
  refine ⟨?_, h2f, by linarith⟩
  have h4 : (1 - g) * N ≤ (N : ℝ) - 2 * f := by linarith
  have h5 := mul_le_mul hlow h4 (by
   have : 0 ≤ 1 - g := by linarith
   positivity) (by linarith)
  have e : (f : ℝ) * p ^ 2 * (1 - g) * ((1 - g) * N) = f * Λ * (1 - g) ^ 2 := by rw [hΛ]; ring
  linarith
 have hFmax0 : 0 ≤ Fmax := by positivity
 refine ⟨BU ∪ BL, ?_, ?_⟩
 · have h1 : ∑ S ∈ BU, wt (Epairs N) p S ≤ 1 / N := by
    refine (sum_biUnion_le' _ _ _ hw).trans ?_
    refine (codegU_union (γ := g) hp.le (by linarith) hg0.le (by linarith) mU (Nat.le_ceil _)).trans ?_
    have h2 : 3 * Real.log N ≤ g ^ 2 * p ^ 2 * (N - 2) / 6 := by
     have : (N : ℝ) / 2 ≤ N - 2 := by linarith
     have h3 := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ g ^ 2 * p ^ 2)
     have e : g ^ 2 * p ^ 2 * (N / 2) = g ^ 2 * Λ / 2 := by rw [hΛ]; ring
     linarith
    calc (N : ℝ) ^ 2 * Real.exp (-(g ^ 2 * p ^ 2 * (N - 2) / 6))
        ≤ Real.exp ((2 : ℕ) * Real.log N) * Real.exp (-(3 * Real.log N)) := by
          rw [hNpow 2]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le
      _ = 1 / N := by
          rw [← Real.exp_add]
          have : ((2 : ℕ) : ℝ) * Real.log N + -(3 * Real.log N) = -Real.log N := by push_cast; ring
          rw [this, Real.exp_neg, Real.exp_log hN0, one_div]
   have h2 : ∑ S ∈ BL, wt (Epairs N) p S ≤ 1 / N := by
    refine (sum_biUnion_le' _ _ _ hw).trans ?_
    have hterm : ∀ f ∈ Icc 1 ⌊Fmax⌋₊, ∑ S ∈ (Fam N f).biUnion (fun F => (Epairs N).powerset.filter fun S =>
      #(((univ : Finset (Fin N)) \ ends F).filter fun x => ∃ e ∈ F, s(x, e.1) ∈ S ∧ s(x, e.2) ∈ S) ≤ mL f),
      wt (Epairs N) p S ≤ Real.exp (-(2 * Real.log N)) := by
     intro f hfm
     obtain ⟨hf1, hf2⟩ := mem_Icc.mp hfm
     have hfF : (f : ℝ) ≤ Fmax := le_trans (by exact_mod_cast hf2) (Nat.floor_le hFmax0)
     obtain ⟨k1, k2, k3⟩ := hf f hf1 hfF
     have hfR : (1 : ℝ) ≤ f := by exact_mod_cast hf1
     refine (sum_biUnion_le' _ _ _ hw).trans ?_
     have hNf : 0 ≤ (N : ℝ) - 2 * f := by
      have : g * N ≤ N := by nlinarith only [hg1, hN0]
      linarith
     refine (codegL_union f (γ := g) hp.le (by linarith) hg0.le (by linarith) (mL f)
      (Nat.floor_le (by
       have : 0 ≤ 1 - g := by linarith
       positivity))).trans ?_
     have hgg : 1 / 2 ≤ (1 - g) ^ 2 := by nlinarith only [hg0, hg1]
     have h3 : 8 * f * Real.log N ≤ g ^ 2 * (1 - (1 - p ^ 2) ^ f) * (N - 2 * f) / 4 := by
      have a1 := mul_le_mul_of_nonneg_left k1 (by positivity : 0 ≤ g ^ 2)
      have a2 : (f : ℝ) * (64 * Real.log N) ≤ f * (g ^ 2 * Λ) :=
       mul_le_mul_of_nonneg_left hgΛ (by linarith)
      have a3 : (f : ℝ) * (g ^ 2 * Λ) * (1 / 2) ≤ f * (g ^ 2 * Λ) * (1 - g) ^ 2 :=
       mul_le_mul_of_nonneg_left hgg (by positivity)
      have e : g ^ 2 * (f * Λ * (1 - g) ^ 2) = f * (g ^ 2 * Λ) * (1 - g) ^ 2 := by ring
      have e2 : g ^ 2 * ((1 - (1 - p ^ 2) ^ f) * ((N : ℝ) - 2 * f)) =
       g ^ 2 * (1 - (1 - p ^ 2) ^ f) * (N - 2 * f) := by ring
      linarith
     calc (#(Fam N f) : ℝ) * Real.exp (-(g ^ 2 * (1 - (1 - p ^ 2) ^ f) * (N - 2 * f) / 4))
         ≤ Real.exp ((2 * f : ℕ) * Real.log N) * Real.exp (-(8 * f * Real.log N)) := by
           refine mul_le_mul ((card_Fam_le f).trans (le_of_eq (hNpow _)))
             (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (Real.exp_pos _).le
       _ = Real.exp (-(6 * f * Real.log N)) := by rw [← Real.exp_add]; push_cast; ring_nf
       _ ≤ Real.exp (-(2 * Real.log N)) := by
           refine Real.exp_le_exp.mpr (neg_le_neg ?_)
           have := mul_le_mul_of_nonneg_right hfR hl0.le
           linarith
    refine (sum_le_sum hterm).trans ?_
    rw [sum_const, Nat.card_Icc, nsmul_eq_mul]
    have h3 : ((⌊Fmax⌋₊ + 1 - 1 : ℕ) : ℝ) ≤ N := by
     have e : ⌊Fmax⌋₊ + 1 - 1 = ⌊Fmax⌋₊ := by omega
     rw [e]
     rcases Nat.eq_zero_or_pos ⌊Fmax⌋₊ with h0 | h0
     · rw [h0]; simpa using hN0.le
     · have := (hf ⌊Fmax⌋₊ h0 (Nat.floor_le hFmax0)).2.1
       have : g * N ≤ N := by nlinarith only [hg1, hN0]
       linarith
    have e : Real.exp (-(2 * Real.log N)) = 1 / (N * N) := by
     rw [Real.exp_neg, two_mul, Real.exp_add, Real.exp_log hN0, one_div]
    rw [e]
    calc ((⌊Fmax⌋₊ + 1 - 1 : ℕ) : ℝ) * (1 / (N * N)) ≤ N * (1 / (N * N)) :=
          mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = 1 / N := by field_simp
   have h3 : ∑ S ∈ BU ∪ BL, wt (Epairs N) p S ≤
     ∑ S ∈ BU, wt (Epairs N) p S + ∑ S ∈ BL, wt (Epairs N) p S := by
    rw [← sum_union_inter]
    have : 0 ≤ ∑ S ∈ BU ∩ BL, wt (Epairs N) p S := sum_nonneg fun S _ => hw S
    linarith
   have e : 2 / (N : ℝ) = 1 / N + 1 / N := by ring
   linarith
 · intro x hx hxN S hS hbad
   have hxR : (1 : ℝ) ≤ x := by exact_mod_cast hx
   set D : ℝ := (1 - 1 / 2) * (1 / ((z : ℝ) + 1)) * (τ * p * ((1 - ν) * x) / 2) with hD
   have hDge : κ * Λ ≤ D := by
    have h1 : 15 / 16 * (ξ * (p * N)) ≤ (1 - ν) * x :=
     mul_le_mul (by linarith) hxN (by positivity) (by linarith)
    have h2 : τ * p * (15 / 16 * (ξ * (p * N))) ≤ τ * p * ((1 - ν) * x) :=
     mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : 0 < (1 : ℝ) / ((z : ℝ) + 1) := by positivity
    have h4 := mul_le_mul_of_nonneg_left h2 h3.le
    have e1 : κ * Λ = 1 / ((z : ℝ) + 1) * (τ * p * (ξ * (p * N))) / 8 := by
     rw [hκ, hΛ]; field_simp
    have h5 : 0 ≤ 1 / ((z : ℝ) + 1) * (τ * p * (ξ * (p * N))) := by positivity
    rw [e1, hD]
    nlinarith only [h4, h5]
   have hD0 : 0 < D := by linarith
   have hSE := mem_powerset.mp hS
   have n1 : S ∉ BU := fun h => hbad (mem_union_left _ h)
   have n2 : S ∉ BL := fun h => hbad (mem_union_right _ h)
   have hU1 : ∀ y w, y ≠ w → (#(cnS S y w) : ℝ) ≤ (1 + g) * Λ := by
    intro y w hyw
    have hlt : #(cnS S y w) < mU := by
     by_contra hcon
     refine n1 (mem_biUnion.mpr ⟨(y, w), mem_filter.mpr ⟨mem_univ _, hyw⟩, mem_filter.mpr ⟨hS, ?_⟩⟩)
     have := not_lt.mp hcon
     unfold cnS at this
     exact this
    have h1 : (#(cnS S y w) : ℝ) < (1 + g) * p ^ 2 * (N - 2) := Nat.lt_ceil.mp hlt
    have h2 : (1 + g) * p ^ 2 * ((N : ℝ) - 2) ≤ (1 + g) * p ^ 2 * N :=
     mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    rw [hΛ]; linarith
   have hL1 := codeg_hL1 S Fmax ((1 - 3 * g) * Λ) mL (by
    intro f h0 hfF
    obtain ⟨k1, k2, k3⟩ := hf f h0 hfF
    have hflt := Nat.lt_floor_add_one ((1 - g) * (1 - (1 - p ^ 2) ^ f) * ((N : ℝ) - 2 * f))
    have h1g : 0 ≤ 1 - g := by linarith
    have a1 := mul_le_mul_of_nonneg_left k1 h1g
    have hfΛ : 0 ≤ (f : ℝ) * Λ := by positivity
    have a2 : (1 - 3 * g) * ((f : ℝ) * Λ) ≤ (1 - g) ^ 3 * (f * Λ) := by
     refine mul_le_mul_of_nonneg_right ?_ hfΛ
     have b1 : 0 ≤ g ^ 2 * (3 - g) := mul_nonneg (sq_nonneg g) (by linarith)
     have b2 : (1 - g) ^ 3 = 1 - 3 * g + g ^ 2 * (3 - g) := by ring
     linarith
    have e1 : (1 - g) * (f * Λ * (1 - g) ^ 2) = (1 - g) ^ 3 * (f * Λ) := by ring
    have e2 : (1 - g) * ((1 - (1 - p ^ 2) ^ f) * ((N : ℝ) - 2 * f)) =
     (1 - g) * (1 - (1 - p ^ 2) ^ f) * ((N : ℝ) - 2 * f) := by ring
    have e3 : (1 - 3 * g) * Λ * f = (1 - 3 * g) * ((f : ℝ) * Λ) := by ring
    simp only [hmL]
    linarith) (by
    intro F hF0 hFc hF1 hF2
    by_contra hcon
    have hle := not_lt.mp hcon
    refine n2 (mem_biUnion.mpr ⟨#F, mem_Icc.mpr ⟨hF0.card_pos, Nat.le_floor hFc⟩, mem_biUnion.mpr ⟨F, ?_,
     mem_filter.mpr ⟨hS, hle⟩⟩⟩)
    unfold Fam
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, rfl⟩, hF1, hF2⟩)
   have hDe : D = (1 - 1 / 2) * (1 / ((z : ℝ) + 1)) * (τ * p * ((1 - ν) * x) / 2) := hD
   refine host_I5 S hSE x L0 hL0 (ε := ε0) (ε₂ := 1 / 8) (q := τ * p) (ν := ν) (γ := 1 / 2) (cN := c * N)
    (by norm_num) (by linarith) hν0.le (by linarith) (by positivity) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hx (by
     have : τ * p ≤ 1 * p := mul_le_mul_of_nonneg_right hτ1 hp.le
     linarith) (by positivity) z ((1 + g) * Λ) ((1 - 3 * g) * Λ) Fmax ?_ hU1 hL1 ?_ ?_ ?_ ?_ hFmax0 ?_
   ·
    have e : (1 / 2 : ℝ) ^ 2 * (1 / ((z : ℝ) + 1)) * (τ * p * ((1 - ν) * x) / 2) / 4 = D / 8 := by
     rw [hDe]; ring
    rw [e]
    have h1 : Real.exp (-(D / 8)) ≤ Real.exp (-(8 * Real.log N)) := Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-(8 * Real.log N)) = 1 / (N : ℝ) ^ 8 := by
     rw [Real.exp_neg, one_div, hNpow 8]; push_cast; ring_nf
    rw [h2] at h1
    have h3 : ((z : ℝ) + 1) * (1 + c * N * N) ≤ N * (2 * (N * N)) := by
     refine mul_le_mul (by linarith) ?_ (by positivity) hN0.le
     have : c * N * N ≤ 1 * N * N := by
      have := mul_le_mul_of_nonneg_right hc1 (by positivity : (0 : ℝ) ≤ N * N)
      linarith
     have : (1 : ℝ) ≤ N * N := by nlinarith only [hN8]
     linarith
    have h4 : ((z : ℝ) + 1) * (1 + c * N * N) * Real.exp (-(D / 8)) ≤ N * (2 * (N * N)) * (1 / (N : ℝ) ^ 8) :=
     mul_le_mul h3 h1 (Real.exp_pos _).le (by positivity)
    have h5 : N * (2 * (N * N)) * (1 / (N : ℝ) ^ 8) = 2 / (N : ℝ) ^ 5 := by field_simp
    have h6 : 2 / (N : ℝ) ^ 5 < 1 := by
     rw [div_lt_one (by positivity)]
     have : (8 : ℝ) ^ 5 ≤ N ^ 5 := pow_le_pow_left₀ (by norm_num) hN8 5
     norm_num at this
     linarith
    linarith
   · rw [← hDe]; linarith
   · rw [← hDe]
     have : 4 * g * Λ = κ * Λ / 4 := by rw [hg]; ring
     linarith
   · rw [← hDe, div_le_one hD0]; push_cast; linarith
   · rw [← hDe]
     have h1 : (2 * c / (κ * p ^ 2)) * (κ * Λ) ≤ (2 * c / (κ * p ^ 2)) * D :=
      mul_le_mul_of_nonneg_left hDge (by positivity)
     have e : (2 * c / (κ * p ^ 2)) * (κ * Λ) = 2 * (c * N) := by rw [hΛ]; field_simp
     rw [hFmax]; linarith
   · rw [← hDe]
     have h1 : 2 * (2 * ((3 : ℕ) : ℝ) + 2) / D ≤ 16 / (κ * (N : ℝ) ^ δ₀) := by
      have e : (2 * (2 * ((3 : ℕ) : ℝ) + 2) : ℝ) = 16 := by norm_num
      rw [e]
      refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
      exact (mul_le_mul_of_nonneg_left hNδ hκ0.le).trans hDge
     have h2 : (2 * (2 * ((3 : ℕ) : ℝ) + 2) / D) ^ z ≤ (16 / (κ * (N : ℝ) ^ δ₀)) ^ z :=
      pow_le_pow_left₀ (by positivity) h1 z
     have h3 : (16 / (κ * (N : ℝ) ^ δ₀)) ^ z = (16 / κ) ^ z / ((N : ℝ) ^ δ₀) ^ z := by
      rw [← div_div, div_pow]
     have h4 : (N : ℝ) ^ (2 : ℕ) ≤ ((N : ℝ) ^ δ₀) ^ z := by
      rw [← Real.rpow_natCast ((N : ℝ) ^ δ₀) z, ← Real.rpow_mul hN0.le, ← Real.rpow_natCast (N : ℝ) 2]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
     have h5 : (16 / κ) ^ z / ((N : ℝ) ^ δ₀) ^ z ≤ (16 / κ) ^ z / (N : ℝ) ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) h4
     have h6 : c * N * (2 * (2 * ((3 : ℕ) : ℝ) + 2) / D) ^ z ≤ N * ((16 / κ) ^ z / (N : ℝ) ^ 2) := by
      refine mul_le_mul ?_ (h2.trans (h3.le.trans h5)) (by positivity) hN0.le
      have := mul_le_mul_of_nonneg_right hc1 hN0.le
      linarith
     have h7 : N * ((16 / κ) ^ z / (N : ℝ) ^ 2) < 1 := by
      have e : N * ((16 / κ) ^ z / (N : ℝ) ^ 2) = (16 / κ) ^ z / N := by field_simp
      rw [e, div_lt_one hN0]; linarith
     linarith
end DPHost
namespace DPHost
open Finset DPChernoff DPUpper DPKLR
open Classical in
set_option maxHeartbeats 16000000 in
theorem host_good2 (ℓ : ℕ) (hℓ : 3 ≤ ℓ) (δ₁ τ : ℝ) (hδ₁ : 0 < δ₁) (hδℓ : 1 < δ₁ * (4 * ℓ - 6))
  (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
  ∃ εm : ℝ, 0 < εm ∧ ∀ η : ℝ, 0 < η → η ≤ 1 →
   ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ c : ℝ, 0 < c → c ≤ c₁ → ∃ N₀ : ℕ, ∀ (N : ℕ) (p : ℝ),
   N₀ ≤ N → (N : ℝ) ^ (-(1 / 2 : ℝ) + δ₁) ≤ p → p ≤ (N : ℝ) ^ (-(1 / 4 : ℝ)) →
   ∃ Bad : Finset (Finset (Sym2 (Fin N))), ∑ S ∈ Bad, wt (Epairs N) p S ≤ 1 / 100 ∧
    ∀ S ∈ (Epairs N).powerset, S ∉ Bad →
    ∀ Γ R C F : SimpleGraph (Fin N), (C = R ∨ C = Γ \ R) → F ≤ gS S → F ≤ C →
    ∀ (P : Fin 21 → Finset (Fin N)) (m : ℕ), (∀ i j, i ≠ j → Disjoint (P i) (P j)) →
     (∀ i, #(P i) = m) → η * N ≤ m → ∀ ε₂ : ℝ, 0 < ε₂ → ε₂ ≤ εm →
     (∀ i j, i ≠ j → DPEnergy.Reg F ε₂ p (P i) (P j) ∧ τ * p ≤ (F.edgeDensity (P i) (P j) : ℝ)) →
     (∀ U ⊆ P (Fin.last 20), η * N / 2 ≤ #U → DPCaseI.TreeProp ℓ (c * N) C U) →
     DPCaseI.H2Body ℓ c Γ R := by
 have hℓR : (3 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
 obtain ⟨ν, hν0, hν1, ε0, hε0, hε1, β, hβ, Cb, hCb, hcyc⟩ := cyc_host ℓ ℓ hℓ (by omega) τ hτ hτ1
 set q0 : ℝ := 2 * ℓ + 2 with hq0
 have hq00 : 0 < q0 := by positivity
 have hq08 : 8 ≤ q0 := by rw [hq0]; linarith
 set ξ' : ℝ := τ / (1000 * q0) with hξ'
 have hξ'0 : 0 < ξ' := by positivity
 have hξ'1 : ξ' ≤ 1 / 1000 := by
  rw [hξ', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hτ1, hq08]
 set κ₂ : ℝ := τ / 100000 with hκ₂
 have hκ₂0 : 0 < κ₂ := by positivity
 have hκ₂1 : κ₂ ≤ 1 := by rw [hκ₂]; linarith
 obtain ⟨εh, hεh, Cd, hCd, hinh⟩ := inherit_host2 ε0 ξ' κ₂ τ hε0 (by linarith) hξ'0 (by linarith)
  hκ₂0 hκ₂1 hτ hτ1
 refine ⟨min (τ / 4000) (τ * εh), by positivity, ?_⟩
 intro η hη hη1
 set ξ : ℝ := ξ' * η with hξ
 have hξ0 : 0 < ξ := by positivity
 have hξ1 : ξ ≤ 1 := by
  have : ξ' * η ≤ 1 / 1000 * 1 := mul_le_mul hξ'1 hη1 hη.le (by norm_num)
  linarith
 obtain ⟨c₁, hc₁, A, hA, pm, hpm, N₁, hi5⟩ := i5_host2 ℓ (by omega) τ ξ ν ε0 δ₁ hτ hτ1 hξ0 hξ1 hν0 hν1
  hε0 hε1 hδ₁
 set κ₃ : ℝ := τ * η / 100000 with hκ₃
 have hκ₃0 : 0 < κ₃ := by positivity
 refine ⟨min c₁ (η * τ / 1000), by positivity, ?_⟩
 intro c hc hcc
 have hcc1 : c ≤ c₁ := hcc.trans (min_le_left _ _)
 have hcc2 : c ≤ η * τ / 1000 := hcc.trans (min_le_right _ _)
 set e3 : ℝ := δ₁ * (2 * ℓ - 3) - 1 / 2 with he3
 have he30 : 0 < e3 := by rw [he3]; linarith
 set Kc : ℝ := (2 * (ℓ : ℝ) + 1) * (2 * ℓ + 1) + (2 * ℓ + 1) + 1 with hKc
 have hKc0 : 0 < Kc := by positivity
 set Kb : ℝ := 36 / ξ + 64 / κ₃ ^ 2 + 100 / (c ^ 2 * η ^ 2 * τ ^ 2) * 10 ^ 9 + Cb / (τ * ξ) + A + Cd / (τ * ξ) +
  4000 / (η * τ) + 10 / ξ + 10 / c + 10 ^ 12 / (η ^ 2 * τ ^ 2) + 2000 * Kc +
  Cb / (τ * (τ * ξ) ^ (ℓ - 2)) + 1 / pm + 12 + 100000 / κ₃ + 100000 / (κ₂ * η) + 1 / η ^ 2 with hKb
 obtain ⟨n1, hn1⟩ := ev_pow (2 * δ₁) Kb (by positivity)
 obtain ⟨n2, hn2⟩ := ev_pow (1 / 4) Kb (by norm_num)
 obtain ⟨n3, hn3⟩ := ev_pow e3 Kb he30
 obtain ⟨n4, hn4⟩ := ev_pow (1 / 2) Kb (by norm_num)
 refine ⟨max (max n1 n2) (max n3 (max n4 (max N₁ 1000))), fun N p hN hp1 hp2 => ?_⟩
 have hNn1 : n1 ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
 have hNn2 : n2 ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
 have hNn3 : n3 ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
 have hNr : max n4 (max N₁ 1000) ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
 have hNn4 : n4 ≤ N := (le_max_left _ _).trans hNr
 have hNN1 : N₁ ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hNr
 have hN1000 : 1000 ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hNr
 have hNR : (1000 : ℝ) ≤ N := by exact_mod_cast hN1000
 have hN0 : (0 : ℝ) < N := by linarith
 have hN1 : (1 : ℝ) ≤ N := by linarith
 have hl0 : 0 < Real.log N := Real.log_pos (by linarith)
 have hl1 : 1 ≤ Real.log N := by
  rw [Real.le_log_iff_exp_le hN0]
  have := Real.exp_one_lt_d9
  linarith
 have hℓ0 : (0 : ℝ) ≤ ℓ := by linarith
 have s1 : 0 < 36 / ξ := by positivity
 have s2 : 0 < 64 / κ₃ ^ 2 := by positivity
 have s3 : 0 < 100 / (c ^ 2 * η ^ 2 * τ ^ 2) * 10 ^ 9 := by positivity
 have s4 : 0 < Cb / (τ * ξ) := by positivity
 have s5 : 0 < Cd / (τ * ξ) := by positivity
 have s6 : 0 < 4000 / (η * τ) := by positivity
 have s7 : 0 < 10 / ξ := by positivity
 have s8 : 0 < 10 / c := by positivity
 have s9 : 0 < 10 ^ 12 / (η ^ 2 * τ ^ 2) := by positivity
 have s10 : 0 < 2000 * Kc := by positivity
 have s11 : 0 < Cb / (τ * (τ * ξ) ^ (ℓ - 2)) := by positivity
 have s12 : 0 < 1 / pm := by positivity
 have s13 : 0 < 100000 / κ₃ := by positivity
 have s14 : 0 < 100000 / (κ₂ * η) := by positivity
 have s15 : 0 < 1 / η ^ 2 := by positivity
 have hKb0 : 0 < Kb := by rw [hKb]; linarith
 have hp0 : 0 < p := lt_of_lt_of_le (by positivity) hp1
 have hpN : (N : ℝ) ^ (1 / 2 : ℝ) ≤ p * N := by
  have h1 : (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ p :=
   (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)).trans hp1
  have h2 := mul_le_mul_of_nonneg_right h1 hN0.le
  have h3 : (N : ℝ) ^ (-(1 / 2 : ℝ)) * N = (N : ℝ) ^ (1 / 2 : ℝ) := by
   nth_rewrite 2 [← Real.rpow_one (N : ℝ)]
   rw [← Real.rpow_add hN0]; norm_num
  linarith
 set Λ : ℝ := p ^ 2 * N with hΛ
 have hΛge : (N : ℝ) ^ (2 * δ₁) ≤ Λ := by
  have h1 : ((N : ℝ) ^ (-(1 / 2 : ℝ) + δ₁)) ^ 2 ≤ p ^ 2 := pow_le_pow_left₀ (by positivity) hp1 2
  have h2 := mul_le_mul_of_nonneg_right h1 hN0.le
  have h3 : ((N : ℝ) ^ (-(1 / 2 : ℝ) + δ₁)) ^ 2 * N = (N : ℝ) ^ (2 * δ₁) := by
   rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
   nth_rewrite 2 [← Real.rpow_one (N : ℝ)]
   rw [← Real.rpow_add hN0]; congr 1; push_cast; ring
  rw [h3] at h2; exact h2
 have hΛK : Kb ≤ Λ := (hn1 N hNn1).1.trans hΛge
 have hΛlog : Kb * Real.log N ≤ Λ := (hn1 N hNn1).2.trans hΛge
 have hsK : Kb ≤ p * N := (hn4 N hNn4).1.trans hpN
 have hslog : Kb * Real.log N ≤ p * N := (hn4 N hNn4).2.trans hpN
 have hNK : Kb ≤ N := by
  have h1 := (hn2 N hNn2).1
  have h2 : (N : ℝ) ^ (1 / 4 : ℝ) ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  rw [Real.rpow_one] at h2; linarith
 have hpsmall : p ≤ 1 / Kb := by
  refine hp2.trans ?_
  rw [Real.rpow_neg hN0.le, inv_eq_one_div]
  exact one_div_le_one_div_of_le hKb0 (hn2 N hNn2).1
 have hp12 : p ≤ 1 / 12 := hpsmall.trans (one_div_le_one_div_of_le (by norm_num) (by rw [hKb]; linarith))
 have hppm : p ≤ pm := by
  refine hpsmall.trans ?_
  rw [div_le_iff₀ hKb0]
  have : 1 / pm ≤ Kb := by rw [hKb]; linarith
  rw [div_le_iff₀ hpm] at this
  linarith
 have hξpN : 36 * Real.log N ≤ ξ * (p * N) := by
  have h1 : 36 / ξ * Real.log N ≤ p * N :=
   (mul_le_mul_of_nonneg_right (by rw [hKb]; linarith) hl0.le).trans hslog
  have := mul_le_mul_of_nonneg_left h1 hξ0.le
  have e : ξ * (36 / ξ * Real.log N) = 36 * Real.log N := by field_simp
  linarith
 have hξpN10 : 10 ≤ ξ * (p * N) := by
  have h1 : 10 / ξ ≤ p * N := le_trans (by rw [hKb]; linarith) hsK
  rw [div_le_iff₀ hξ0] at h1; linarith
 obtain ⟨x, hxdef⟩ : ∃ x : ℕ → ℕ, ∀ n, x n = ⌊(n : ℝ) * (τ * p) / (400 * q0)⌋₊ := ⟨_, fun n => rfl⟩
 obtain ⟨k, hkdef⟩ : ∃ k : ℕ → ℕ, ∀ n, k n = ⌊τ * (n : ℝ) / 88200⌋₊ := ⟨_, fun n => rfl⟩
 set I : Finset ℕ := (range (N + 1)).filter fun n : ℕ => η * N ≤ n with hI
 have hIm : ∀ n ∈ I, η * N ≤ n ∧ (n : ℝ) ≤ N ∧ n ≤ N := by
  intro n hn
  obtain ⟨h1, h2⟩ := mem_filter.mp hn
  have h3 : n ≤ N := Nat.lt_succ_iff.mp (mem_range.mp h1)
  exact ⟨h2, by exact_mod_cast h3, h3⟩
 have hxP : ∀ n ∈ I, ξ * (p * N) ≤ x n ∧ (x n : ℝ) ≤ n * (τ * p) / (400 * q0) ∧ ξ' * (p * n) ≤ x n := by
  intro n hn
  obtain ⟨hn1, hn2, -⟩ := hIm n hn
  have hle : (x n : ℝ) ≤ n * (τ * p) / (400 * q0) := by rw [hxdef]; exact Nat.floor_le (by positivity)
  have hlt := Nat.lt_floor_add_one ((n : ℝ) * (τ * p) / (400 * q0))
  rw [← hxdef] at hlt
  have he : (n : ℝ) * (τ * p) / (400 * q0) = 5 / 2 * (ξ' * (p * n)) := by
   rw [hξ']; field_simp; ring
  have h1 : ξ * (p * N) ≤ ξ' * (p * n) := by
   have := mul_le_mul_of_nonneg_left hn1 (by positivity : 0 ≤ ξ' * p)
   rw [hξ]; linarith
  refine ⟨?_, hle, ?_⟩ <;> linarith
 have hx1 : ∀ n ∈ I, (1 : ℝ) ≤ x n := fun n hn => by linarith [(hxP n hn).1]
 have hx1N : ∀ n ∈ I, 1 ≤ x n := fun n hn => by exact_mod_cast hx1 n hn
 have hxN : ∀ n ∈ I, x n + 1 ≤ N := by
  intro n hn
  obtain ⟨-, hle, -⟩ := hxP n hn
  obtain ⟨-, hn2, -⟩ := hIm n hn
  have he : (n : ℝ) * (τ * p) / (400 * q0) = 5 / 2 * (ξ' * (p * n)) := by
   rw [hξ']; field_simp; ring
  have h2 : ξ' * (p * n) ≤ 1 / 1000 * (1 / 12 * N) :=
   mul_le_mul hξ'1 (mul_le_mul hp12 hn2 (by positivity) (by norm_num)) (by positivity) (by norm_num)
  have : (x n : ℝ) + 1 ≤ N := by linarith
  exact_mod_cast this
 have hpx : ∀ n ∈ I, ξ * Λ ≤ p * x n := by
  intro n hn
  have := mul_le_mul_of_nonneg_left (hxP n hn).1 hp0.le
  have e : p * (ξ * (p * N)) = ξ * Λ := by rw [hΛ]; ring
  linarith
 have hpx36 : ∀ n ∈ I, 36 * Real.log N ≤ p * x n := by
  intro n hn
  have h1 : 36 / ξ * Real.log N ≤ Λ :=
   (mul_le_mul_of_nonneg_right (by rw [hKb]; linarith) hl0.le).trans hΛlog
  have := mul_le_mul_of_nonneg_left h1 hξ0.le
  have e : ξ * (36 / ξ * Real.log N) = 36 * Real.log N := by field_simp
  linarith [hpx n hn]
 have hk1 : ∀ n ∈ I, κ₂ * n ≤ k n ∧ (k n : ℝ) ≤ τ * n / 88200 := by
  intro n hn
  obtain ⟨hn1, -, -⟩ := hIm n hn
  have hle : (k n : ℝ) ≤ τ * n / 88200 := by rw [hkdef]; exact Nat.floor_le (by positivity)
  have hlt := Nat.lt_floor_add_one (τ * (n : ℝ) / 88200)
  rw [← hkdef] at hlt
  have h1 : 100000 ≤ κ₂ * n := by
   have h2 : 100000 / (κ₂ * η) ≤ (N : ℝ) := le_trans (by rw [hKb]; linarith) hNK
   rw [div_le_iff₀ (by positivity)] at h2
   have := mul_le_mul_of_nonneg_left hn1 hκ₂0.le
   linarith
  have e : τ * (n : ℝ) = 100000 * (κ₂ * n) := by rw [hκ₂]; ring
  refine ⟨?_, hle⟩
  linarith
 set m₀ : ℕ := ⌊τ * η * N / 2200⌋₊ with hm₀
 have hm₀le : (m₀ : ℝ) ≤ τ * η * N / 2200 := Nat.floor_le (by positivity)
 have hκN : 100000 ≤ κ₃ * N := by
  have h1 : 100000 / κ₃ ≤ (N : ℝ) := le_trans (by rw [hKb]; linarith) hNK
  rw [div_le_iff₀ hκ₃0] at h1; linarith
 have hκe : τ * η * N = 100000 * (κ₃ * N) := by rw [hκ₃]; ring
 have hm₀ge : κ₃ * N ≤ m₀ := by
  have := Nat.lt_floor_add_one (τ * η * N / 2200)
  rw [← hm₀] at this
  linarith
 have hm₀1 : 1 ≤ m₀ := by
  have : (1 : ℝ) ≤ m₀ := by linarith
  exact_mod_cast this
 have hcycI := fun n (hn : n ∈ I) => hcyc N (x n) p (by omega) hp0 hp12 (hx1N n hn) (hxN n hn)
  (by linarith [hpx36 n hn]) (by
   have h1 : Cb / (τ * ξ) ≤ Λ := le_trans (by rw [hKb]; linarith) hΛK
   rw [div_le_iff₀ (by positivity)] at h1
   have := mul_le_mul_of_nonneg_left (hpx n hn) hτ.le
   linarith) (by
   have h1 : Cb / (τ * (τ * ξ) ^ (ℓ - 2)) ≤ (N : ℝ) ^ e3 := le_trans (by rw [hKb]; linarith) (hn3 N hNn3).1
   rw [div_le_iff₀ (by positivity)] at h1
   refine h1.trans ?_
   have h2 : τ * ξ * (N : ℝ) ^ (2 * δ₁) ≤ τ * p * x n := by
    have a1 := mul_le_mul_of_nonneg_left hΛge (by positivity : 0 ≤ τ * ξ)
    have a2 := mul_le_mul_of_nonneg_left (hpx n hn) hτ.le
    linarith
   have h3 : (τ * ξ * (N : ℝ) ^ (2 * δ₁)) ^ (ℓ - 2) ≤ (τ * p * x n) ^ (ℓ - 2) :=
    pow_le_pow_left₀ (by positivity) h2 _
   have h4 : τ * (N : ℝ) ^ (-(1 / 2 : ℝ) + δ₁) * (τ * ξ * (N : ℝ) ^ (2 * δ₁)) ^ (ℓ - 2) ≤
     τ * p * (τ * p * x n) ^ (ℓ - 2) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hp1 hτ.le) h3 (by positivity) (by positivity)
   refine le_trans (le_of_eq ?_) h4
   have h5 : ((N : ℝ) ^ (2 * δ₁)) ^ (ℓ - 2) = (N : ℝ) ^ (2 * δ₁ * ((ℓ - 2 : ℕ) : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
   have h6 : ((ℓ - 2 : ℕ) : ℝ) = ℓ - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
   have h7 : (N : ℝ) ^ e3 = (N : ℝ) ^ (-(1 / 2 : ℝ) + δ₁) * (N : ℝ) ^ (2 * δ₁ * ((ℓ - 2 : ℕ) : ℝ)) := by
    rw [← Real.rpow_add hN0]; congr 1; rw [h6, he3]; ring
   rw [show (τ * ξ * (N : ℝ) ^ (2 * δ₁)) ^ (ℓ - 2) = (τ * ξ) ^ (ℓ - 2) * ((N : ℝ) ^ (2 * δ₁)) ^ (ℓ - 2)
    from mul_pow _ _ _, h5, h7, mul_pow]; ring)
 choose! Bcf hBcf hBcfP using hcycI
 obtain ⟨Bi, hBi, hBiP⟩ := hi5 c hc hcc1 N p hNN1 hp0 hppm
  ((mul_le_mul_of_nonneg_right (by rw [hKb]; linarith) hl0.le).trans hΛlog)
  ((Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)).trans hΛge)
 have hw : ∀ S, 0 ≤ wt (Epairs N) p S := wt_nonneg hp0.le (by linarith)
 set ε₂' : ℝ := min (τ / 4000) (τ * εh) with hε₂'
 have hε₂'0 : 0 < ε₂' := by positivity
 set BH := I.biUnion fun n => (DPInherit.pairsI N n).biUnion fun P =>
  DPInherit.badEv (ε₂' / τ) ε0 (τ * p) (x n) (k n) P.1 P.2 with hBH
 set BC := I.biUnion Bcf with hBC
 set BU := (PrsGe N m₀).biUnion fun AB => unifBad m₀ 1 p AB with hBU
 set BP := (DPairs N).biUnion fun AB => uuBadP (16 * N) p AB with hBP
 set BS := ((univ : Finset (Fin N)).powerset).biUnion fun A => uuBadS (16 * N) p A with hBS
 have hexpN : Real.exp (-(N : ℝ)) ≤ 1 / N ^ 2 := by
  rw [Real.exp_neg, inv_eq_one_div]
  refine one_div_le_one_div_of_le (by positivity) ?_
  have h1 : Real.exp N = Real.exp (N / 2) * Real.exp (N / 2) := by rw [← Real.exp_add]; ring_nf
  have h3 : Real.exp (N / 2) = Real.exp (N / 4) * Real.exp (N / 4) := by rw [← Real.exp_add]; ring_nf
  have h2 := Real.add_one_le_exp ((N : ℝ) / 4)
  have h4 : (N : ℝ) ≤ Real.exp (N / 2) := by
   rw [h3]
   have : (N : ℝ) ≤ (N / 4 + 1) * (N / 4 + 1) := by nlinarith only [sq_nonneg ((N : ℝ) / 4 - 1)]
   exact this.trans (mul_le_mul h2 h2 (by positivity) (Real.exp_pos _).le)
  rw [h1, sq]; exact mul_le_mul h4 h4 hN0.le (Real.exp_pos _).le
 refine ⟨BH ∪ (BU ∪ (BP ∪ (BS ∪ (BC ∪ Bi)))), ?_, ?_⟩
 · have hun : ∀ A B : Finset (Finset (Sym2 (Fin N))), ∑ S ∈ A ∪ B, wt (Epairs N) p S ≤
     ∑ S ∈ A, wt (Epairs N) p S + ∑ S ∈ B, wt (Epairs N) p S := by
    intro A B
    rw [← sum_union_inter]
    have : 0 ≤ ∑ S ∈ A ∩ B, wt (Epairs N) p S := sum_nonneg fun S _ => hw S
    linarith
   have b1 : ∑ S ∈ BH, wt (Epairs N) p S ≤ (N + 1) * Real.exp (-(N : ℝ)) := by
    refine (sum_biUnion_le' _ _ _ hw).trans (le_trans (sum_le_sum fun n _ => sum_biUnion_le' _ _ _ hw) ?_)
    refine hinh N p (ε₂' / τ) x k I (by omega) (by positivity) ?_ hp0 (by linarith) ?_ (filter_subset _ _)
    · rw [div_le_iff₀ hτ]
      have := min_le_right (τ / 4000) (τ * εh)
      linarith
    · intro n hn
      obtain ⟨hn1, hn2, hn3⟩ := hIm n hn
      obtain ⟨hxa, -, hxc⟩ := hxP n hn
      refine ⟨hn3, hxc, (hk1 n hn).1, ?_, ?_, hx1N n hn, ?_⟩
      · have h1 : Cd / (τ * ξ) ≤ Λ := le_trans (by rw [hKb]; linarith) hΛK
        rw [div_le_iff₀ (by positivity)] at h1 ⊢
        have := mul_le_mul_of_nonneg_left (hpx n hn) hτ.le
        linarith
      · have h1 : Real.log (2 * (N : ℝ) ^ 2) ≤ 3 * Real.log N := by
         rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
         have : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) (by linarith)
         push_cast; linarith
        linarith
      · have h1 : 1 / η ^ 2 ≤ p * N := le_trans (by rw [hKb]; linarith) hsK
        rw [div_le_iff₀ (by positivity)] at h1
        have h2 : (η * N) ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hn1 2
        have h3 := mul_le_mul_of_nonneg_left h2 hp0.le
        have h4 : p * (η * N) ^ 2 = (p * N * η ^ 2) * N := by ring
        have h5 : (1 : ℝ) * N ≤ (p * N * η ^ 2) * N := mul_le_mul_of_nonneg_right (by linarith) hN0.le
        linarith
   have b2 : ∑ S ∈ BU, wt (Epairs N) p S ≤ 2 * Real.exp (-(N : ℝ)) := by
    refine (sum_biUnion_le' _ _ _ hw).trans (unif_host N m₀ hp0.le (by linarith) (by norm_num) le_rfl ?_)
    have h1 : κ₃ * N * (κ₃ * N) ≤ (m₀ : ℝ) * m₀ := mul_le_mul hm₀ge hm₀ge (by positivity) (by positivity)
    have h2 : 64 / κ₃ ^ 2 ≤ p * N := le_trans (by rw [hKb]; linarith) hsK
    rw [div_le_iff₀ (by positivity)] at h2
    have h3 := mul_le_mul_of_nonneg_left h1 hp0.le
    have h4 := mul_le_mul_of_nonneg_right h2 hN0.le
    nlinarith only [h3, h4, hN0]
   have b3 := uu_host N hp0.le (show p ≤ 1 by linarith)
   have b4 : ∑ S ∈ BP, wt (Epairs N) p S ≤ ∑ AB ∈ DPairs N, ∑ S ∈ uuBadP (16 * N) p AB, wt (Epairs N) p S :=
    sum_biUnion_le' _ _ _ hw
   have b5 : ∑ S ∈ BS, wt (Epairs N) p S ≤ ∑ A ∈ (univ : Finset (Fin N)).powerset,
     ∑ S ∈ uuBadS (16 * N) p A, wt (Epairs N) p S := sum_biUnion_le' _ _ _ hw
   have b6 : ∑ S ∈ BC, wt (Epairs N) p S ≤ 1 / 1000 := by
    have hN3 : Real.exp (3 * Real.log N) = (N : ℝ) ^ 3 := by
     rw [show (3 : ℝ) * Real.log N = Real.log ((N : ℝ) ^ 3) by rw [Real.log_pow]; norm_num,
      Real.exp_log (by positivity)]
    have hone : ∀ n ∈ I, ∑ S ∈ Bcf n, wt (Epairs N) p S ≤ Kc * (1 / (N : ℝ) ^ 3) := by
     intro n hn
     refine (hBcf n hn).trans (mul_le_mul_of_nonneg_left ?_ hKc0.le)
     have hxR := hx1 n hn
     have h1 : 3 * Real.log N ≤ p * ((x n : ℝ) * x n) / 12 := by
      have := mul_le_mul_of_nonneg_right (hpx36 n hn) (by linarith : (0 : ℝ) ≤ x n)
      have h2 : 36 * Real.log N * 1 ≤ 36 * Real.log N * x n :=
       mul_le_mul_of_nonneg_left hxR (by linarith)
      linarith
     refine (Real.exp_le_exp.mpr (neg_le_neg h1)).trans (le_of_eq ?_)
     rw [Real.exp_neg, hN3, one_div]
    have hcardI : (#I : ℝ) ≤ N + 1 := by
     have : #I ≤ N + 1 := (card_filter_le _ _).trans (card_range _).le
     exact_mod_cast this
    refine (sum_biUnion_le' _ _ _ hw).trans ((sum_le_sum hone).trans ?_)
    rw [sum_const, nsmul_eq_mul]
    have h3 : 2000 * Kc ≤ N := le_trans (by rw [hKb]; linarith) hNK
    have h4 : (#I : ℝ) * (Kc * (1 / (N : ℝ) ^ 3)) ≤ (N + 1) * (Kc * (1 / (N : ℝ) ^ 3)) :=
     mul_le_mul_of_nonneg_right hcardI (by positivity)
    refine h4.trans ?_
    rw [mul_one_div, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    have h5 : ((N : ℝ) + 1) * Kc * 1000 ≤ 2 * N * Kc * 1000 := by nlinarith only [hN1, hKc0]
    have h6 : 2 * (N : ℝ) * Kc * 1000 ≤ N * N := by nlinarith only [h3, hN0]
    have h7 : (N : ℝ) * N ≤ 1 * N ^ 3 := by nlinarith only [mul_le_mul_of_nonneg_left hN1 (by positivity : (0 : ℝ) ≤ (N : ℝ) * N)]
    linarith
   have b7 : ∑ S ∈ Bi, wt (Epairs N) p S ≤ 2 / 1000 := by
    refine hBi.trans ?_
    rw [div_le_div_iff₀ hN0 (by norm_num)]; linarith
   have u1 := hun BH (BU ∪ (BP ∪ (BS ∪ (BC ∪ Bi))))
   have u2 := hun BU (BP ∪ (BS ∪ (BC ∪ Bi)))
   have u3 := hun BP (BS ∪ (BC ∪ Bi))
   have u4 := hun BS (BC ∪ Bi)
   have u5 := hun BC Bi
   have h1 : ((N : ℝ) + 1) * Real.exp (-(N : ℝ)) + 4 * Real.exp (-(N : ℝ)) ≤ 2 / 1000 := by
    have h2 : ((N : ℝ) + 5) * Real.exp (-(N : ℝ)) ≤ (N + 5) * (1 / N ^ 2) :=
     mul_le_mul_of_nonneg_left hexpN (by positivity)
    have h3 : ((N : ℝ) + 5) * (1 / N ^ 2) ≤ 2 / 1000 := by
     rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
     nlinarith only [hNR]
    linarith
   linarith
 · intro S hS hbad Γ R C F hC hFS hFC P m hPd hPm hm ε₂ hε₂0 hε₂ hreg hT
   simp only [mem_union, not_or] at hbad
   obtain ⟨nH, nU, nP, nS, nC, nI⟩ := hbad
   have hSE := mem_powerset.mp hS
   have hmN : m ≤ N := by
    have h1 : #(P 0) ≤ Fintype.card (Fin N) := card_le_univ _
    rwa [hPm, Fintype.card_fin] at h1
   have hmI : m ∈ I := mem_filter.mpr ⟨mem_range.mpr (by omega), hm⟩
   obtain ⟨hcy, hI2⟩ := hBcfP m hmI S hS (fun h => nC (mem_biUnion.mpr ⟨m, hmI, h⟩))
   have hI5 := hBiP (x m) (hx1N m hmI) (hxP m hmI).1 S hS nI
   have hreg' : ∀ i j, i ≠ j → DPEnergy.Reg F ε₂' p (P i) (P j) ∧
     τ * p ≤ (F.edgeDensity (P i) (P j) : ℝ) := by
    intro i j hij
    obtain ⟨h1, h2⟩ := hreg i j hij
    refine ⟨?_, h2⟩
    rintro ⟨U, hU, W, hW, a1, a2, a3⟩
    refine h1 ⟨U, hU, W, hW, ?_, ?_, ?_⟩
    · exact (mul_le_mul_of_nonneg_right hε₂ (Nat.cast_nonneg _)).trans a1
    · exact (mul_le_mul_of_nonneg_right hε₂ (Nat.cast_nonneg _)).trans a2
    · exact (mul_le_mul_of_nonneg_right hε₂ hp0.le).trans a3
   refine DPCaseI.host_final2 ℓ (by omega) τ η c hτ hτ1 hη hη1 hc hcc2 S hSE Γ R C F hC hFS hFC P m hPd hPm hm
    (ε₂ := ε₂') (p := p) hp0 hε₂'0.le (min_le_left _ _) hreg' ?_ ?_ ?_ ?_ m₀ hm₀1 ?_ ?_ (ε' := ε0)
    (x m) (k m) ?_ ?_ hT ?_ ?_ ℓ (by omega) (β := β) (ν := ν) ?_ ?_ hcy hI2 hI5
   · have h1 : 10 ^ 12 / (η ^ 2 * τ ^ 2) ≤ (N : ℝ) := le_trans (by rw [hKb]; linarith) hNK
     rw [div_le_iff₀ (by positivity)] at h1
     norm_num at h1
     linarith
   · have h1 : 100 / (c ^ 2 * η ^ 2 * τ ^ 2) * 10 ^ 9 ≤ Λ := le_trans (by rw [hKb]; linarith) hΛK
     rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h1
     norm_num at h1
     linarith
   · have h1 : 4000 / (η * τ) * Real.log N ≤ p * N :=
      (mul_le_mul_of_nonneg_right (by rw [hKb]; linarith) hl0.le).trans hslog
     have h2 : 2 * Real.log N ≤ η * τ / 1000 * (p * N) := by
      have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ η * τ / 1000)
      have e : η * τ / 1000 * (4000 / (η * τ) * Real.log N) = 4 * Real.log N := by field_simp; norm_num
      linarith
     have h3 : Real.exp (-(η * τ / 1000 * (p * N))) ≤ 1 / (N * N) := by
      refine (Real.exp_le_exp.mpr (neg_le_neg h2)).trans (le_of_eq ?_)
      rw [Real.exp_neg, two_mul, Real.exp_add, Real.exp_log hN0, one_div]
     have h4 := mul_le_mul_of_nonneg_left h3 hN0.le
     have e : (N : ℝ) * (1 / (N * N)) = 1 / N := by field_simp
     rw [e] at h4
     refine h4.trans ?_
     exact one_div_le_one_div_of_le (by norm_num) (by linarith)
   · have h1 : 10 / c ≤ (N : ℝ) := le_trans (by rw [hKb]; linarith) hNK
     rw [div_le_iff₀ hc] at h1; linarith
   · linarith
   · have hU : Unif S m₀ 1 p := unif_of_avoid S m₀ 1 p hp0.le (by norm_num)
      (fun AB hAB h => nU (mem_biUnion.mpr ⟨AB, hAB, h⟩)) hSE
     have := bounded_of_unif S m₀ hU
     have e : (1 + 1) * p = 2 * p := by ring
     rw [e] at this
     exact this
   · linarith [(hk1 m hmI).2]
   · intro i j hij h
     refine nH (mem_biUnion.mpr ⟨m, hmI, mem_biUnion.mpr ⟨(P i, P j), ?_, h⟩⟩)
     unfold DPInherit.pairsI
     exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_powerset.mpr (subset_univ _), mem_powerset.mpr (subset_univ _)⟩,
      hPd i j hij, hPm i, hPm j⟩
   · intro A B hAB h
     refine nP (mem_biUnion.mpr ⟨(A, B), ?_, h⟩)
     unfold DPairs
     exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_powerset.mpr (subset_univ _), mem_powerset.mpr (subset_univ _)⟩, hAB⟩
   · intro A h
     exact nS (mem_biUnion.mpr ⟨A, mem_powerset.mpr (subset_univ _), h⟩)
   · have hx0 : (0 : ℝ) < x m := by linarith [hx1 m hmI]
     have : 2 * β * x m ≤ 1 / 2 * x m := mul_le_mul_of_nonneg_right (by linarith) hx0.le
     linarith
   · have h1 := (hxP m hmI).2.1
     rw [le_div_iff₀ (by positivity)] at h1
     rw [hq0] at h1
     linarith
end DPHost

open Classical in
theorem OMA.solution : OMA.R_Erdos559_erdos_559_variants_draganic_petrova_R2_H2_R2.H1 := by
  delta OMA.R_Erdos559_erdos_559_variants_draganic_petrova_R2_H2_R2.H1
  intro ℓ hℓ δ τ hδ hδℓ hτ hτ1
  obtain ⟨e, he, h⟩ := DPHost.host_good2 ℓ hℓ δ τ hδ hδℓ hτ hτ1
  refine ⟨e, he, fun η hη hη1 => ?_⟩
  obtain ⟨c₁, hc₁, h⟩ := h η hη hη1
  refine ⟨c₁, hc₁, fun c hc hcc => ?_⟩
  obtain ⟨N₀, h⟩ := h c hc hcc
  refine ⟨N₀, fun N p hN hp1 hp2 => ?_⟩
  obtain ⟨B, hB, h⟩ := h N p hN hp1 hp2
  intro E Tr
  have hE : DPUpper.Epairs N = E := by
    simp only [E, DPUpper.Epairs]
  refine ⟨B, ?_, ?_⟩
  · simpa only [DPChernoff.wt, hE] using hB
  · intro S hS hSB Γ R C F hC hF hFC P m hP hm hηm ε hε hεe hreg htr
    have := h S (by rw [hE, Finset.mem_powerset]; exact hS) hSB Γ R C F hC hF hFC P m hP hm hηm ε hε hεe
      (fun i j hij => by
        refine ⟨?_, (hreg i j hij).2⟩
        have := (hreg i j hij).1
        unfold DPEnergy.Reg; convert this using 0)
      (fun U hU hUc => by have := htr U hU hUc; unfold DPCaseI.TreeProp; convert this using 0)
    unfold DPCaseI.H2Body at this
    convert this using 0
