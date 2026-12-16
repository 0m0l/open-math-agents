import OMAReductions.R_Erdos559_erdos_559_variants_draganic_petrova_R2_H2_R2
import Mathlib

-- Step Erdos559.erdos_559.variants.draganic_petrova.R2.H2.R2.H3: Lemma 5.13 of Draganic-Petrova on Fin N.
-- Credit: @fufufuyangyang-stack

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
open Finset
variable {α ι : Type*} [DecidableEq α] [Fintype ι] [DecidableEq ι]
 (F : SimpleGraph α) [DecidableRel F.Adj] (P : ι → Finset α) (ε p : ℝ)
variable {F P ε p}
end DPClean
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
end DPInherit
namespace DPKLR
open Finset
def DisjFam {β : Type*} [DecidableEq β] (V : Finset β) : Finset (Finset (Finset β)) :=
 V.powerset.powerset.filter fun F => ∅ ∉ F ∧ ∀ W ∈ F, ∀ W' ∈ F, W ≠ W' → Disjoint W W'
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
end DPKLR
namespace DPKLR
open Finset DPChernoff
variable {N : ℕ}
theorem wt_avoid {β : Type*} [DecidableEq β] (U Q : Finset β) (hQ : Q ⊆ U) (p : ℝ) :
  ∑ S ∈ U.powerset.filter (fun S => Disjoint S Q), wt U p S = (1 - p) ^ #Q := by
 rw [sum_filter]
 have h := wt_split U Q hQ p (fun T => if T = ∅ then (1 : ℝ) else 0) (fun _ => 1)
 have e1 : ∀ S ∈ U.powerset, (if Disjoint S Q then wt U p S else 0) =
   wt U p S * ((if S ∩ Q = ∅ then (1 : ℝ) else 0) * 1) := by
  intro S _
  rw [mul_one]
  by_cases hd : Disjoint S Q
  · rw [if_pos hd, if_pos (disjoint_iff_inter_eq_empty.mp hd), mul_one]
  · rw [if_neg hd, if_neg (fun h => hd (disjoint_iff_inter_eq_empty.mpr h)), mul_zero]
 rw [sum_congr rfl e1, h]
 have e2 : ∑ T ∈ Q.powerset, wt Q p T * (if T = ∅ then (1 : ℝ) else 0) = (1 - p) ^ #Q := by
  simp only [mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq' Q.powerset ∅ (fun T => wt Q p T), if_pos (empty_mem_powerset Q)]
  simp [wt]
 rw [e2]
 simp only [mul_one]
 rw [total_wt, mul_one]
end DPKLR
namespace DPIterClean
open Finset DPEnergy
variable {α ι : Type*} [DecidableEq α] [Fintype ι] [DecidableEq ι]
 (G : SimpleGraph α) [DecidableRel G.Adj] (P : ι → Finset α) (Z₀ : Finset α) (D : ℝ)
variable {G P Z₀ D}
end DPIterClean
namespace DPIterClean
open Finset DPEnergy
variable {α ι : Type*} [DecidableEq α] [Fintype ι] [DecidableEq ι]
 {G : SimpleGraph α} [DecidableRel G.Adj] {P : ι → Finset α} {Z₀ : Finset α} {D : ℝ}
end DPIterClean
namespace DPNibble
open Finset DPChernoff
variable {β : Type*} [DecidableEq β]
theorem cheb (U : Finset β) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (f : Finset β → ℝ) (μ lam : ℝ)
  (hlam : 0 < lam) :
  ∑ S ∈ U.powerset.filter (fun S => lam ≤ |f S - μ|), wt U p S ≤
   (∑ S ∈ U.powerset, wt U p S * (f S - μ) ^ 2) / lam ^ 2 := by
 rw [le_div_iff₀ (by positivity), sum_mul]
 calc ∑ S ∈ U.powerset.filter (fun S => lam ≤ |f S - μ|), wt U p S * lam ^ 2
     ≤ ∑ S ∈ U.powerset.filter (fun S => lam ≤ |f S - μ|), wt U p S * (f S - μ) ^ 2 := by
       refine sum_le_sum fun S hS => ?_
       have h1 := (mem_filter.mp hS).2
       have h2 : lam ^ 2 ≤ (f S - μ) ^ 2 := by
         rw [← sq_abs (f S - μ)]; exact pow_le_pow_left₀ hlam.le h1 2
       exact mul_le_mul_of_nonneg_left h2 (wt_nonneg hp0 hp1 S)
   _ ≤ ∑ S ∈ U.powerset, wt U p S * (f S - μ) ^ 2 :=
       sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun S _ _ =>
         mul_nonneg (wt_nonneg hp0 hp1 S) (sq_nonneg _)
lemma var_eq (U : Finset β) (p : ℝ) (f : Finset β → ℝ) :
  ∑ S ∈ U.powerset, wt U p S * (f S - ∑ T ∈ U.powerset, wt U p T * f T) ^ 2 =
   ∑ S ∈ U.powerset, wt U p S * f S ^ 2 - (∑ T ∈ U.powerset, wt U p T * f T) ^ 2 := by
 set μ := ∑ T ∈ U.powerset, wt U p T * f T
 have h1 := total_wt U p
 have : ∀ S, wt U p S * (f S - μ) ^ 2 = wt U p S * f S ^ 2 - 2 * μ * (wt U p S * f S) + μ ^ 2 * wt U p S :=
  fun S => by ring
 simp_rw [this]
 rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, h1]
 ring
variable {α : Type*} [DecidableEq α]
def surv (Vx : Finset α) (S : Finset (Finset α)) : Finset α := Vx.filter fun x => ∀ e ∈ S, x ∉ e
def inc (H : Finset (Finset α)) (x : α) : Finset (Finset α) := H.filter fun e => x ∈ e
lemma mem_surv_iff (Vx : Finset α) (S : Finset (Finset α)) (H : Finset (Finset α)) (hS : S ⊆ H)
  (x : α) (hx : x ∈ Vx) : x ∈ surv Vx S ↔ Disjoint S (inc H x) := by
 unfold surv inc
 rw [mem_filter, Finset.disjoint_left]
 constructor
 · rintro ⟨-, h⟩ e heS heI
   exact h e heS (mem_filter.mp heI).2
 · intro h
   exact ⟨hx, fun e heS hxe => h heS (mem_filter.mpr ⟨hS heS, hxe⟩)⟩
lemma surv_pair (Vx : Finset α) (H : Finset (Finset α)) (π : ℝ) (x y : α) (hx : x ∈ Vx) (hy : y ∈ Vx) :
  ∑ S ∈ H.powerset, wt H π S * ((if x ∈ surv Vx S then (1 : ℝ) else 0) *
   (if y ∈ surv Vx S then (1 : ℝ) else 0)) = (1 - π) ^ #(inc H x ∪ inc H y) := by
 rw [← DPKLR.wt_avoid H (inc H x ∪ inc H y) (union_subset (filter_subset _ _) (filter_subset _ _)) π,
  sum_filter]
 refine sum_congr rfl fun S hS => ?_
 have hSH := mem_powerset.mp hS
 have hx' := mem_surv_iff Vx S H hSH x hx
 have hy' := mem_surv_iff Vx S H hSH y hy
 by_cases h1 : Disjoint S (inc H x) <;> by_cases h2 : Disjoint S (inc H y)
 · rw [if_pos (Finset.disjoint_union_right.mpr ⟨h1, h2⟩), if_pos (hx'.mpr h1), if_pos (hy'.mpr h2)]
   ring
 · rw [if_neg (fun hd => h2 (Finset.disjoint_union_right.mp hd).2),
    if_neg (fun h => h2 (hy'.mp h))]
   ring
 · rw [if_neg (fun hd => h1 (Finset.disjoint_union_right.mp hd).1),
    if_neg (fun h => h1 (hx'.mp h))]
   ring
 · rw [if_neg (fun hd => h1 (Finset.disjoint_union_right.mp hd).1),
    if_neg (fun h => h1 (hx'.mp h))]
   ring
lemma surv_one (Vx : Finset α) (H : Finset (Finset α)) (π : ℝ) (x : α) (hx : x ∈ Vx) :
  ∑ S ∈ H.powerset, wt H π S * (if x ∈ surv Vx S then (1 : ℝ) else 0) = (1 - π) ^ #(inc H x) := by
 have := surv_pair Vx H π x x hx hx
 simp only [union_self] at this
 rw [← this]
 refine sum_congr rfl fun S _ => ?_
 split_ifs <;> simp
lemma card_surv_eq (Vx : Finset α) (S : Finset (Finset α)) :
  (#(surv Vx S) : ℝ) = ∑ x ∈ Vx, (if x ∈ surv Vx S then (1 : ℝ) else 0) := by
 rw [sum_boole]
 congr 2
 ext x
 simp only [mem_filter]
 constructor
 · intro h; exact ⟨(mem_filter.mp h).1, h⟩
 · intro h; exact h.2
set_option maxHeartbeats 2000000 in
theorem surv_cheb (Vx : Finset α) (H : Finset (Finset α)) {π : ℝ} (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1)
  (cmax : ℕ) (hc : ∀ x ∈ Vx, ∀ y ∈ Vx, x ≠ y → #(H.filter fun e => x ∈ e ∧ y ∈ e) ≤ cmax)
  (lam : ℝ) (hlam : 0 < lam) :
  ∑ S ∈ H.powerset.filter (fun S => lam ≤
    |(#(surv Vx S) : ℝ) - ∑ x ∈ Vx, (1 - π) ^ #(inc H x)|), wt H π S ≤
   (#Vx + (#Vx : ℝ) ^ 2 * (cmax * π)) / lam ^ 2 := by
 set f : Finset (Finset α) → ℝ := fun S => (#(surv Vx S) : ℝ)
 have hmean : ∑ S ∈ H.powerset, wt H π S * f S = ∑ x ∈ Vx, (1 - π) ^ #(inc H x) := by
  simp only [f, card_surv_eq, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun x hx => surv_one Vx H π x hx
 have hsq : ∑ S ∈ H.powerset, wt H π S * f S ^ 2 =
   ∑ x ∈ Vx, ∑ y ∈ Vx, (1 - π) ^ #(inc H x ∪ inc H y) := by
  have hS2 : ∀ S, wt H π S * f S ^ 2 = ∑ x ∈ Vx, ∑ y ∈ Vx, wt H π S *
    ((if x ∈ surv Vx S then (1 : ℝ) else 0) * (if y ∈ surv Vx S then (1 : ℝ) else 0)) := by
   intro S
   simp only [f]
   rw [card_surv_eq, sq, sum_mul_sum, mul_sum]
   refine sum_congr rfl fun x _ => ?_
   rw [mul_sum]
  rw [sum_congr rfl (fun S _ => hS2 S), sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_comm]
  exact sum_congr rfl fun y hy => surv_pair Vx H π x y hx hy
 have hc1 := cheb H hπ0 hπ1 f (∑ x ∈ Vx, (1 - π) ^ #(inc H x)) lam hlam
 refine hc1.trans (div_le_div_of_nonneg_right ?_ (by positivity))
 rw [← hmean, var_eq, hmean, hsq, sq, sum_mul_sum]
 rw [← sum_sub_distrib]
 simp only [← sum_sub_distrib]
 have h0 : 0 ≤ 1 - π := by linarith
 have hrow : ∀ x ∈ Vx, ∑ y ∈ Vx, ((1 - π) ^ #(inc H x ∪ inc H y) -
   (1 - π) ^ #(inc H x) * (1 - π) ^ #(inc H y)) ≤ 1 + #Vx * (cmax * π) := by
  intro x hx
  rw [← add_sum_erase Vx _ hx]
  have hdiag : (1 - π) ^ #(inc H x ∪ inc H x) - (1 - π) ^ #(inc H x) * (1 - π) ^ #(inc H x) ≤ 1 := by
   rw [union_self]
   have a1 : (1 - π) ^ #(inc H x) ≤ 1 := pow_le_one₀ h0 (by linarith)
   have a2 : 0 ≤ (1 - π) ^ #(inc H x) * (1 - π) ^ #(inc H x) := by positivity
   linarith
  have hoff : ∀ y ∈ Vx.erase x, (1 - π) ^ #(inc H x ∪ inc H y) -
    (1 - π) ^ #(inc H x) * (1 - π) ^ #(inc H y) ≤ cmax * π := by
   intro y hy
   obtain ⟨hyx, hyV⟩ := mem_erase.mp hy
   have hcard := card_union_add_card_inter (inc H x) (inc H y)
   have hint : inc H x ∩ inc H y = H.filter fun e => x ∈ e ∧ y ∈ e := by
    ext e; simp only [inc, mem_inter, mem_filter]; tauto
   have hcxy := hc x hx y hyV (Ne.symm hyx)
   rw [hint] at hcard
   set k := #(H.filter fun e => x ∈ e ∧ y ∈ e)
   have hU : #(inc H x ∪ inc H y) + k = #(inc H x) + #(inc H y) := hcard
   have e1 : (1 - π) ^ #(inc H x) * (1 - π) ^ #(inc H y) =
     (1 - π) ^ #(inc H x ∪ inc H y) * (1 - π) ^ k := by
    rw [← pow_add, ← pow_add, hU]
   rw [e1]
   have a1 : (1 - π) ^ #(inc H x ∪ inc H y) ≤ 1 := pow_le_one₀ h0 (by linarith)
   have a2 : 0 ≤ (1 - π) ^ #(inc H x ∪ inc H y) := by positivity
   have a3 : 1 - k * π ≤ (1 - π) ^ k := by
    have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ -π by linarith) k
    rw [← sub_eq_add_neg] at h
    linarith
   have a4 : (k : ℝ) * π ≤ cmax * π := mul_le_mul_of_nonneg_right (by exact_mod_cast hcxy) hπ0
   have a5 : 0 ≤ 1 - (1 - π) ^ k := by
    have := pow_le_one₀ h0 (by linarith : 1 - π ≤ 1) (n := k); linarith
   nlinarith
  have hsum : ∑ y ∈ Vx.erase x, ((1 - π) ^ #(inc H x ∪ inc H y) -
    (1 - π) ^ #(inc H x) * (1 - π) ^ #(inc H y)) ≤ #Vx * (cmax * π) := by
   calc _ ≤ ∑ _y ∈ Vx.erase x, (cmax * π : ℝ) := sum_le_sum hoff
     _ = #(Vx.erase x) * (cmax * π) := by rw [sum_const, nsmul_eq_mul]
     _ ≤ #Vx * (cmax * π) := mul_le_mul_of_nonneg_right
         (by exact_mod_cast card_erase_le) (by positivity)
  linarith
 calc ∑ x ∈ Vx, ∑ y ∈ Vx, ((1 - π) ^ #(inc H x ∪ inc H y) -
       (1 - π) ^ #(inc H x) * (1 - π) ^ #(inc H y))
     ≤ ∑ _x ∈ Vx, (1 + #Vx * (cmax * π) : ℝ) := sum_le_sum hrow
   _ = #Vx + (#Vx : ℝ) ^ 2 * (cmax * π) := by rw [sum_const, nsmul_eq_mul]; ring
end DPNibble
namespace DPNibble
open Finset DPChernoff
variable {α : Type*} [DecidableEq α]
def touch (H : Finset (Finset α)) (A : Finset α) : Finset (Finset α) :=
 H.filter fun f => ¬ Disjoint f A
lemma subset_surv_iff (Vx : Finset α) (S H : Finset (Finset α)) (hS : S ⊆ H) (A : Finset α)
  (hA : A ⊆ Vx) : A ⊆ surv Vx S ↔ Disjoint S (touch H A) := by
 constructor
 · intro h
   rw [Finset.disjoint_left]
   intro f hfS hfT
   obtain ⟨-, hnd⟩ := mem_filter.mp hfT
   rw [Finset.not_disjoint_iff] at hnd
   obtain ⟨v, hvf, hvA⟩ := hnd
   exact (mem_filter.mp (h hvA)).2 f hfS hvf
 · intro h v hvA
   refine mem_filter.mpr ⟨hA hvA, fun f hfS hvf => ?_⟩
   have : f ∈ touch H A := mem_filter.mpr ⟨hS hfS, Finset.not_disjoint_iff.mpr ⟨v, hvf, hvA⟩⟩
   exact Finset.disjoint_left.mp h hfS this
theorem surv_set (Vx : Finset α) (H : Finset (Finset α)) (π : ℝ) (A : Finset α) (hA : A ⊆ Vx) :
  ∑ S ∈ H.powerset, wt H π S * (if A ⊆ surv Vx S then (1 : ℝ) else 0) = (1 - π) ^ #(touch H A) := by
 rw [← DPKLR.wt_avoid H (touch H A) (filter_subset _ _) π, sum_filter]
 refine sum_congr rfl fun S hS => ?_
 have h := subset_surv_iff Vx S H (mem_powerset.mp hS) A hA
 by_cases h1 : Disjoint S (touch H A)
 · rw [if_pos (h.mpr h1), if_pos h1, mul_one]
 · rw [if_neg (fun h' => h1 (h.mp h')), if_neg h1, mul_zero]
def Y (Vx : Finset α) (H : Finset (Finset α)) (x : α) (S : Finset (Finset α)) : ℕ :=
 #((H.filter fun e => x ∈ e).filter fun e => e ⊆ surv Vx S)
lemma Y_eq (Vx : Finset α) (H : Finset (Finset α)) (x : α) (S : Finset (Finset α)) :
  (Y Vx H x S : ℝ) = ∑ e ∈ H.filter (fun e => x ∈ e), (if e ⊆ surv Vx S then (1 : ℝ) else 0) := by
 unfold Y; rw [sum_boole]
theorem Y_mean (Vx : Finset α) (H : Finset (Finset α)) (hH : ∀ e ∈ H, e ⊆ Vx) (π : ℝ) (x : α) :
  ∑ S ∈ H.powerset, wt H π S * (Y Vx H x S : ℝ) =
   ∑ e ∈ H.filter (fun e => x ∈ e), (1 - π) ^ #(touch H e) := by
 simp only [Y_eq, mul_sum]
 rw [sum_comm]
 exact sum_congr rfl fun e he => surv_set Vx H π e (hH e (mem_filter.mp he).1)
theorem Y_sq (Vx : Finset α) (H : Finset (Finset α)) (hH : ∀ e ∈ H, e ⊆ Vx) (π : ℝ) (x : α) :
  ∑ S ∈ H.powerset, wt H π S * (Y Vx H x S : ℝ) ^ 2 =
   ∑ e ∈ H.filter (fun e => x ∈ e), ∑ f ∈ H.filter (fun e => x ∈ e),
    (1 - π) ^ #(touch H (e ∪ f)) := by
 have hS2 : ∀ S, wt H π S * (Y Vx H x S : ℝ) ^ 2 = ∑ e ∈ H.filter (fun e => x ∈ e),
   ∑ f ∈ H.filter (fun e => x ∈ e), wt H π S * (if e ∪ f ⊆ surv Vx S then (1 : ℝ) else 0) := by
  intro S
  rw [Y_eq, sq, sum_mul_sum, mul_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun f _ => ?_
  congr 1
  by_cases h1 : e ⊆ surv Vx S <;> by_cases h2 : f ⊆ surv Vx S
  · rw [if_pos h1, if_pos h2, if_pos (union_subset h1 h2)]; ring
  · rw [if_neg h2, if_neg (fun h => h2 (subset_union_right.trans h))]; ring
  · rw [if_neg h1, if_neg (fun h => h1 (subset_union_left.trans h))]; ring
  · rw [if_neg h1, if_neg (fun h => h1 (subset_union_left.trans h))]; ring
 rw [sum_congr rfl (fun S _ => hS2 S), sum_comm]
 refine sum_congr rfl fun e he => ?_
 rw [sum_comm]
 exact sum_congr rfl fun f hf => surv_set Vx H π (e ∪ f)
  (union_subset (hH e (mem_filter.mp he).1) (hH f (mem_filter.mp hf).1))
theorem Y_cross (Vx : Finset α) (H : Finset (Finset α)) (hH : ∀ e ∈ H, e ⊆ Vx) (π : ℝ) (x : α)
  (hx : x ∈ Vx) :
  ∑ S ∈ H.powerset, wt H π S * ((Y Vx H x S : ℝ) * (if x ∈ surv Vx S then (1 : ℝ) else 0)) =
   ∑ e ∈ H.filter (fun e => x ∈ e), (1 - π) ^ #(touch H e) := by
 rw [← Y_mean Vx H hH π x]
 refine sum_congr rfl fun S _ => ?_
 by_cases h : x ∈ surv Vx S
 · rw [if_pos h, mul_one]
 · rw [if_neg h, mul_zero]
   have : Y Vx H x S = 0 := by
    unfold Y
    rw [card_eq_zero, filter_eq_empty_iff]
    intro e he hsub
    exact h (hsub (mem_filter.mp he).2)
   rw [this]; simp
end DPNibble
namespace DPNibble
lemma pow_le_exp {π : ℝ} (h0 : 0 ≤ π) (h1 : π ≤ 1) (m : ℕ) : (1 - π) ^ m ≤ Real.exp (-(π * m)) := by
 have h : 1 - π ≤ Real.exp (-π) := by linarith [Real.add_one_le_exp (-π)]
 calc (1 - π) ^ m ≤ Real.exp (-π) ^ m := pow_le_pow_left₀ (by linarith) h m
   _ = Real.exp (-(π * m)) := by rw [← Real.exp_nat_mul]; ring_nf
lemma one_sub_ge {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : Real.exp (-x) * (1 - x ^ 2) ≤ 1 - x := by
 have he := Real.quadratic_le_exp_of_nonneg h0
 have hp := Real.exp_pos x
 have key : 1 - x ^ 2 ≤ (1 - x) * Real.exp x := by
  have : (1 - x) * (1 + x + x ^ 2 / 2) ≤ (1 - x) * Real.exp x :=
   mul_le_mul_of_nonneg_left he (by linarith)
  nlinarith
 have e1 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
 have he' := Real.exp_pos (-x)
 calc Real.exp (-x) * (1 - x ^ 2) ≤ Real.exp (-x) * ((1 - x) * Real.exp x) :=
       mul_le_mul_of_nonneg_left key he'.le
   _ = 1 - x := by rw [mul_comm (1 - x), ← mul_assoc, e1, one_mul]
lemma exp_le_pow {π : ℝ} (h0 : 0 ≤ π) (h1 : π ≤ 1) (m : ℕ) :
  Real.exp (-(π * m)) * (1 - m * π ^ 2) ≤ (1 - π) ^ m := by
 have hb := one_sub_ge h0 h1
 have hq : 0 ≤ 1 - π ^ 2 := by nlinarith
 have hbern : 1 - m * π ^ 2 ≤ (1 - π ^ 2) ^ m := by
  have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ -π ^ 2 by nlinarith) m
  rw [← sub_eq_add_neg] at h
  linarith
 have hexp : Real.exp (-(π * m)) = Real.exp (-π) ^ m := by rw [← Real.exp_nat_mul]; ring_nf
 calc Real.exp (-(π * m)) * (1 - m * π ^ 2) ≤ Real.exp (-(π * m)) * (1 - π ^ 2) ^ m :=
       mul_le_mul_of_nonneg_left hbern (Real.exp_pos _).le
   _ = (Real.exp (-π) * (1 - π ^ 2)) ^ m := by rw [hexp, mul_pow]
   _ ≤ (1 - π) ^ m := pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le hq) hb m
end DPNibble
namespace DPNibble
open Finset
variable {α : Type*} [DecidableEq α]
lemma sum_deg_eq (H : Finset (Finset α)) (A : Finset α) :
  ∑ v ∈ A, #(H.filter fun f => v ∈ f) = ∑ f ∈ H, #(f ∩ A) := by
 simp only [card_filter]
 rw [sum_comm]
 refine sum_congr rfl fun f _ => ?_
 rw [← card_filter]
 congr 1
 ext v; simp only [mem_filter, mem_inter]; tauto
lemma sum_codeg_eq (H : Finset (Finset α)) (A : Finset α) :
  ∑ u ∈ A, ∑ v ∈ A.erase u, #(H.filter fun f => u ∈ f ∧ v ∈ f) =
   ∑ f ∈ H, #(f ∩ A) * (#(f ∩ A) - 1) := by
 simp only [card_filter]
 have : ∀ u ∈ A, ∑ v ∈ A.erase u, ∑ f ∈ H, (if u ∈ f ∧ v ∈ f then 1 else 0) =
   ∑ f ∈ H, ∑ v ∈ A.erase u, (if u ∈ f ∧ v ∈ f then 1 else 0) := fun u _ => sum_comm
 rw [sum_congr rfl this, sum_comm]
 refine sum_congr rfl fun f _ => ?_
 have h2 : ∀ u ∈ A, ∑ v ∈ A.erase u, (if u ∈ f ∧ v ∈ f then 1 else 0) =
   if u ∈ f then #(f ∩ A) - 1 else 0 := by
  intro u hu
  by_cases huf : u ∈ f
  · rw [if_pos huf]
    have : ∑ v ∈ A.erase u, (if u ∈ f ∧ v ∈ f then 1 else 0) = #((A.erase u).filter (· ∈ f)) := by
     rw [card_filter]; refine sum_congr rfl fun v _ => by simp [huf]
    rw [this]
    have e : (A.erase u).filter (· ∈ f) = (f ∩ A).erase u := by
     ext v; simp only [mem_filter, mem_erase, mem_inter]; tauto
    rw [e, card_erase_of_mem (mem_inter.mpr ⟨huf, hu⟩)]
  · rw [if_neg huf]
    exact sum_eq_zero fun v _ => by simp [huf]
 rw [sum_congr rfl h2, ← sum_filter, sum_const, smul_eq_mul]
 congr 1
 congr 1
 ext u; simp only [mem_filter, mem_inter]; tauto
theorem touch_le (H : Finset (Finset α)) (A : Finset α) :
  #(H.filter fun f => ¬ Disjoint f A) ≤ ∑ v ∈ A, #(H.filter fun f => v ∈ f) := by
 rw [sum_deg_eq]
 calc #(H.filter fun f => ¬ Disjoint f A) = ∑ f ∈ H.filter (fun f => ¬ Disjoint f A), 1 := by
       rw [card_eq_sum_ones]
   _ ≤ ∑ f ∈ H.filter (fun f => ¬ Disjoint f A), #(f ∩ A) := by
       refine sum_le_sum fun f hf => ?_
       have := (mem_filter.mp hf).2
       rw [Finset.not_disjoint_iff] at this
       obtain ⟨v, hvf, hvA⟩ := this
       exact card_pos.mpr ⟨v, mem_inter.mpr ⟨hvf, hvA⟩⟩
   _ ≤ ∑ f ∈ H, #(f ∩ A) := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.zero_le _
theorem le_touch (H : Finset (Finset α)) (A : Finset α) :
  ∑ v ∈ A, #(H.filter fun f => v ∈ f) ≤
   #(H.filter fun f => ¬ Disjoint f A) +
    ∑ u ∈ A, ∑ v ∈ A.erase u, #(H.filter fun f => u ∈ f ∧ v ∈ f) := by
 rw [sum_deg_eq, sum_codeg_eq, card_eq_sum_ones, sum_filter, ← sum_add_distrib]
 refine sum_le_sum fun f _ => ?_
 by_cases h : Disjoint f A
 · rw [if_neg (not_not.mpr h)]
   have : f ∩ A = ∅ := disjoint_iff_inter_eq_empty.mp h
   simp [this]
 · rw [if_pos h]
   have : 1 ≤ #(f ∩ A) := by
    rw [Finset.not_disjoint_iff] at h
    obtain ⟨v, hvf, hvA⟩ := h
    exact card_pos.mpr ⟨v, mem_inter.mpr ⟨hvf, hvA⟩⟩
   set m := #(f ∩ A)
   have : m ≤ 1 + m * (m - 1) := by
    rcases Nat.lt_or_ge m 2 with h2 | h2
    · omega
    · have : m - 1 ≤ m * (m - 1) := Nat.le_mul_of_pos_left _ (by omega)
      omega
   exact this
end DPNibble
namespace DPNibble
open Finset
variable {α : Type*} [DecidableEq α]
theorem touch_real (H : Finset (Finset α)) (A : Finset α) {lo hi cm : ℝ}
  (hlo : ∀ v ∈ A, lo ≤ (#(H.filter fun f => v ∈ f) : ℝ))
  (hhi : ∀ v ∈ A, (#(H.filter fun f => v ∈ f) : ℝ) ≤ hi)
  (hcm : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → (#(H.filter fun f => u ∈ f ∧ v ∈ f) : ℝ) ≤ cm) :
  #A * lo - #A * (#A - 1) * cm ≤ (#(touch H A) : ℝ) ∧ (#(touch H A) : ℝ) ≤ #A * hi := by
 have h1 := touch_le H A
 have h2 := le_touch H A
 have hsum_lo : (#A : ℝ) * lo ≤ ∑ v ∈ A, (#(H.filter fun f => v ∈ f) : ℝ) := by
  calc (#A : ℝ) * lo = ∑ _v ∈ A, lo := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := sum_le_sum hlo
 have hsum_hi : ∑ v ∈ A, (#(H.filter fun f => v ∈ f) : ℝ) ≤ #A * hi := by
  calc _ ≤ ∑ _v ∈ A, hi := sum_le_sum hhi
    _ = #A * hi := by rw [sum_const, nsmul_eq_mul]
 have hcod : ∑ u ∈ A, ∑ v ∈ A.erase u, (#(H.filter fun f => u ∈ f ∧ v ∈ f) : ℝ) ≤
   #A * (#A - 1) * cm := by
  calc _ ≤ ∑ u ∈ A, ∑ _v ∈ A.erase u, cm :=
        sum_le_sum fun u hu => sum_le_sum fun v hv =>
          hcm u hu v (mem_erase.mp hv).2 (Ne.symm (mem_erase.mp hv).1)
    _ = ∑ _u ∈ A, ((#A : ℝ) - 1) * cm := by
        refine sum_congr rfl fun u hu => ?_
        rw [sum_const, nsmul_eq_mul, card_erase_of_mem hu]
        have : 1 ≤ #A := card_pos.mpr ⟨u, hu⟩
        push_cast [Nat.cast_sub this]; ring
    _ = #A * (#A - 1) * cm := by rw [sum_const, nsmul_eq_mul]; ring
 have h1R : (#(touch H A) : ℝ) ≤ ∑ v ∈ A, (#(H.filter fun f => v ∈ f) : ℝ) := by
  unfold touch; exact_mod_cast h1
 have h2R : ∑ v ∈ A, (#(H.filter fun f => v ∈ f) : ℝ) ≤ #(touch H A) +
   ∑ u ∈ A, ∑ v ∈ A.erase u, (#(H.filter fun f => u ∈ f ∧ v ∈ f) : ℝ) := by
  unfold touch; exact_mod_cast h2
 constructor <;> linarith
theorem surv_prob_upper {π : ℝ} (h0 : 0 ≤ π) (h1 : π ≤ 1) (m : ℕ) (L : ℝ) (hL : L ≤ m) :
  (1 - π) ^ m ≤ Real.exp (-(π * L)) := by
 refine (pow_le_exp h0 h1 m).trans (Real.exp_le_exp.mpr ?_)
 nlinarith
theorem surv_prob_lower {π : ℝ} (h0 : 0 ≤ π) (h1 : π ≤ 1) (m : ℕ) (U : ℝ) (hU : (m : ℝ) ≤ U) :
  Real.exp (-(π * U)) * (1 - U * π ^ 2) ≤ (1 - π) ^ m := by
 have hp := pow_nonneg (by linarith : (0 : ℝ) ≤ 1 - π) m
 rcases le_or_gt 0 (1 - U * π ^ 2) with hc | hc
 · refine le_trans ?_ (exp_le_pow h0 h1 m)
   have e1 : Real.exp (-(π * U)) ≤ Real.exp (-(π * m)) := Real.exp_le_exp.mpr (by nlinarith)
   have e2 : 1 - U * π ^ 2 ≤ 1 - m * π ^ 2 := by nlinarith [sq_nonneg π]
   exact mul_le_mul e1 e2 hc (Real.exp_pos _).le
 · have : Real.exp (-(π * U)) * (1 - U * π ^ 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hc.le
   linarith
end DPNibble
namespace DPNibble
open Finset DPChernoff
variable {α : Type*} [DecidableEq α]
noncomputable def Z (Vx : Finset α) (H : Finset (Finset α)) (x : α) (D' : ℝ) (S : Finset (Finset α)) : ℝ :=
 (Y Vx H x S : ℝ) - D' * (if x ∈ surv Vx S then (1 : ℝ) else 0)
theorem Z_sq (Vx : Finset α) (H : Finset (Finset α)) (hH : ∀ e ∈ H, e ⊆ Vx) (π D' : ℝ) (x : α)
  (hx : x ∈ Vx) :
  ∑ S ∈ H.powerset, wt H π S * Z Vx H x D' S ^ 2 =
   ∑ e ∈ H.filter (fun e => x ∈ e), ∑ f ∈ H.filter (fun e => x ∈ e), (1 - π) ^ #(touch H (e ∪ f)) -
    2 * D' * ∑ e ∈ H.filter (fun e => x ∈ e), (1 - π) ^ #(touch H e) +
    D' ^ 2 * (1 - π) ^ #(inc H x) := by
 have hexp : ∀ S, wt H π S * Z Vx H x D' S ^ 2 = wt H π S * (Y Vx H x S : ℝ) ^ 2 -
   2 * D' * (wt H π S * ((Y Vx H x S : ℝ) * (if x ∈ surv Vx S then (1 : ℝ) else 0))) +
   D' ^ 2 * (wt H π S * (if x ∈ surv Vx S then (1 : ℝ) else 0)) := by
  intro S; unfold Z
  by_cases h : x ∈ surv Vx S
  · rw [if_pos h]; ring
  · rw [if_neg h]; ring
 rw [sum_congr rfl (fun S _ => hexp S), sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
  Y_sq Vx H hH π x, Y_cross Vx H hH π x hx, surv_one Vx H π x hx]
set_option maxHeartbeats 4000000 in
theorem Z_sq_le (Vx : Finset α) (H : Finset (Finset α)) (hH : ∀ e ∈ H, e ⊆ Vx) (r : ℕ)
  (hr : ∀ e ∈ H, #e = r) (hr1 : 1 ≤ r) {π D δ cm u D' : ℝ} (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) (hD' : 0 ≤ D')
  (hcm : ∀ a b, a ≠ b → (#(H.filter fun f => a ∈ f ∧ b ∈ f) : ℝ) ≤ cm) (hcm0 : 0 ≤ cm)
  (x : α) (hx : x ∈ Vx)
  (hdx : (1 - δ) * D ≤ (#(inc H x) : ℝ))
  (hdx' : (#(inc H x) : ℝ) ≤ (1 + δ) * D)
  (hu : (#((inc H x).filter fun e => ¬ ∀ v ∈ e,
    (1 - δ) * D ≤ (#(H.filter fun f => v ∈ f) : ℝ) ∧ (#(H.filter fun f => v ∈ f) : ℝ) ≤ (1 + δ) * D) : ℝ) ≤ u)
  (hL1 : 0 ≤ 1 - r * ((1 + δ) * D) * π ^ 2) (hu0 : 0 ≤ u) :
  ∑ S ∈ H.powerset, wt H π S * Z Vx H x D' S ^ 2 ≤
   (#(inc H x) : ℝ) ^ 2 * Real.exp (-(π * ((2 * r - 1) * ((1 - δ) * D) - (2 * r - 1) * (2 * r - 2) * cm))) +
    #(inc H x) * (2 * u + (r - 1) * cm) -
    2 * D' * ((#(inc H x) - u) * (Real.exp (-(π * (r * ((1 + δ) * D)))) *
     (1 - r * ((1 + δ) * D) * π ^ 2))) +
    D' ^ 2 * Real.exp (-(π * ((1 - δ) * D))) := by
 classical
 rw [Z_sq Vx H hH π D' x hx]
 set Ex := H.filter (fun e => x ∈ e) with hEx
 have hExinc : Ex = inc H x := rfl
 set good : α → Prop := fun v => (1 - δ) * D ≤ (#(H.filter fun f => v ∈ f) : ℝ) ∧
  (#(H.filter fun f => v ∈ f) : ℝ) ≤ (1 + δ) * D with hgood
 set Cx := Ex.filter (fun e => ∀ v ∈ e, good v) with hCx
 have hCxc : (#Ex : ℝ) - u ≤ #Cx := by
  have h1 := card_filter_add_card_filter_not (s := Ex) (fun e => ∀ v ∈ e, good v)
  have h2 : (#(Ex.filter fun e => ¬ ∀ v ∈ e, good v) : ℝ) ≤ u := hu
  have h3 : (#Ex : ℝ) = #Cx + #(Ex.filter fun e => ¬ ∀ v ∈ e, good v) := by
   rw [hCx]; exact_mod_cast h1.symm
  linarith
 have hpow0 : ∀ m : ℕ, 0 ≤ (1 - π) ^ m := fun m => pow_nonneg (by linarith) m
 have hpow1 : ∀ m : ℕ, (1 - π) ^ m ≤ 1 := fun m => pow_le_one₀ (by linarith) (by linarith)
 set L1 : ℝ := Real.exp (-(π * (r * ((1 + δ) * D)))) * (1 - r * ((1 + δ) * D) * π ^ 2) with hL1def
 have hL1pos : 0 ≤ L1 := mul_nonneg (Real.exp_pos _).le hL1
 have hB1 : (#Ex - u) * L1 ≤ ∑ e ∈ Ex, (1 - π) ^ #(touch H e) := by
  have hclean : ∀ e ∈ Cx, L1 ≤ (1 - π) ^ #(touch H e) := by
   intro e he
   obtain ⟨heEx, hegood⟩ := mem_filter.mp he
   have heH := (mem_filter.mp heEx).1
   have ht := (touch_real H e (lo := (1 - δ) * D) (hi := (1 + δ) * D) (cm := cm)
    (fun v hv => (hegood v hv).1) (fun v hv => (hegood v hv).2)
    (fun a _ b _ hab => hcm a b hab)).2
   rw [hr e heH] at ht
   exact surv_prob_lower hπ0 hπ1 _ _ ht
  calc (#Ex - u) * L1 ≤ #Cx * L1 := mul_le_mul_of_nonneg_right hCxc hL1pos
    _ = ∑ _e ∈ Cx, L1 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ e ∈ Cx, (1 - π) ^ #(touch H e) := sum_le_sum hclean
    _ ≤ ∑ e ∈ Ex, (1 - π) ^ #(touch H e) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun e _ _ => hpow0 _
 set U2 : ℝ := Real.exp (-(π * ((2 * r - 1) * ((1 - δ) * D) - (2 * r - 1) * (2 * r - 2) * cm)))
  with hU2def
 have hrow : ∀ e ∈ Ex, ∑ f ∈ Ex, (1 - π) ^ #(touch H (e ∪ f)) ≤
   (if e ∈ Cx then #Ex * U2 + (u + (r - 1) * cm) else (#Ex : ℝ)) := by
  intro e he
  split_ifs with heC
  · obtain ⟨-, hegood⟩ := mem_filter.mp heC
    have heH := (mem_filter.mp he).1
    have hxe := (mem_filter.mp he).2
    set Fg := (Cx.filter fun f => e ∩ f = {x}) with hFg
    have hsplit := sum_filter_add_sum_filter_not Ex (fun f => f ∈ Fg)
     (fun f => (1 - π) ^ #(touch H (e ∪ f)))
    rw [← hsplit]
    have hgoodpart : ∑ f ∈ Ex.filter (fun f => f ∈ Fg), (1 - π) ^ #(touch H (e ∪ f)) ≤ #Ex * U2 := by
     calc _ ≤ ∑ _f ∈ Ex.filter (fun f => f ∈ Fg), U2 := by
           refine sum_le_sum fun f hf => ?_
           obtain ⟨hfEx, hfF⟩ := mem_filter.mp hf
           obtain ⟨hfC, hef⟩ := mem_filter.mp hfF
           have hfgood := (mem_filter.mp hfC).2
           have hfH := (mem_filter.mp hfEx).1
           have hcard : #(e ∪ f) = 2 * r - 1 := by
             have := card_union_add_card_inter e f
             rw [hef, card_singleton, hr e heH, hr f hfH] at this
             omega
           have hrr : 1 ≤ r := by
             have : x ∈ e := hxe
             rw [← hr e heH]; exact card_pos.mpr ⟨x, this⟩
           have ht := (touch_real H (e ∪ f) (lo := (1 - δ) * D) (hi := (1 + δ) * D) (cm := cm)
             (fun v hv => by
               rcases mem_union.mp hv with h | h
               · exact (hegood v h).1
               · exact (hfgood v h).1)
             (fun v hv => by
               rcases mem_union.mp hv with h | h
               · exact (hegood v h).2
               · exact (hfgood v h).2)
             (fun a _ b _ hab => hcm a b hab)).1
           rw [hcard] at ht
           have hcast : ((2 * r - 1 : ℕ) : ℝ) = 2 * r - 1 := by
             rw [Nat.cast_sub (by omega)]; push_cast; ring
           rw [hcast] at ht
           refine surv_prob_upper hπ0 hπ1 _ _ ?_
           have : (2 * (r : ℝ) - 1) * ((1 - δ) * D) - (2 * r - 1) * (2 * r - 1 - 1) * cm ≤
               #(touch H (e ∪ f)) := ht
           linarith
       _ = #(Ex.filter (fun f => f ∈ Fg)) * U2 := by rw [sum_const, nsmul_eq_mul]
       _ ≤ #Ex * U2 := mul_le_mul_of_nonneg_right (by exact_mod_cast card_filter_le _ _)
           (Real.exp_pos _).le
    have hrest : ∑ f ∈ Ex.filter (fun f => f ∉ Fg), (1 - π) ^ #(touch H (e ∪ f)) ≤ u + (r - 1) * cm := by
     have hsub : Ex.filter (fun f => f ∉ Fg) ⊆ Ex.filter (fun f => ¬ ∀ v ∈ f, good v) ∪
       (e.erase x).biUnion (fun v => H.filter fun f => x ∈ f ∧ v ∈ f) := by
      intro f hf
      obtain ⟨hfEx, hfF⟩ := mem_filter.mp hf
      by_cases hfg : ∀ v ∈ f, good v
      · refine mem_union_right _ ?_
        have hfC : f ∈ Cx := mem_filter.mpr ⟨hfEx, hfg⟩
        have hne : e ∩ f ≠ {x} := fun h => hfF (mem_filter.mpr ⟨hfC, h⟩)
        have hxf := (mem_filter.mp hfEx).2
        have : ∃ v ∈ e ∩ f, v ≠ x := by
         by_contra hc
         push_neg at hc
         apply hne
         ext v
         simp only [mem_singleton]
         constructor
         · exact hc v
         · rintro rfl; exact mem_inter.mpr ⟨hxe, hxf⟩
        obtain ⟨v, hv, hvx⟩ := this
        exact mem_biUnion.mpr ⟨v, mem_erase.mpr ⟨hvx, (mem_inter.mp hv).1⟩,
         mem_filter.mpr ⟨(mem_filter.mp hfEx).1, hxf, (mem_inter.mp hv).2⟩⟩
      · exact mem_union_left _ (mem_filter.mpr ⟨hfEx, hfg⟩)
     have hc1 : (#(Ex.filter fun f => f ∉ Fg) : ℝ) ≤ u + (r - 1) * cm := by
      have h1 := card_le_card hsub
      have h2 := card_union_le (Ex.filter (fun f => ¬ ∀ v ∈ f, good v))
       ((e.erase x).biUnion (fun v => H.filter fun f => x ∈ f ∧ v ∈ f))
      have h3 : (#((e.erase x).biUnion (fun v => H.filter fun f => x ∈ f ∧ v ∈ f)) : ℝ) ≤
        (r - 1) * cm := by
       have h4 := card_biUnion_le (s := e.erase x) (t := fun v => H.filter fun f => x ∈ f ∧ v ∈ f)
       have h5 : ∑ v ∈ e.erase x, (#(H.filter fun f => x ∈ f ∧ v ∈ f) : ℝ) ≤ (r - 1) * cm := by
        calc _ ≤ ∑ _v ∈ e.erase x, cm :=
              sum_le_sum fun v hv => hcm x v (Ne.symm (mem_erase.mp hv).1)
          _ = (r - 1) * cm := by
              rw [sum_const, nsmul_eq_mul, card_erase_of_mem hxe, hr e heH]
              have : 1 ≤ r := by rw [← hr e heH]; exact card_pos.mpr ⟨x, hxe⟩
              push_cast [Nat.cast_sub this]; ring
       have h4R : (#((e.erase x).biUnion (fun v => H.filter fun f => x ∈ f ∧ v ∈ f)) : ℝ) ≤
         ∑ v ∈ e.erase x, (#(H.filter fun f => x ∈ f ∧ v ∈ f) : ℝ) := by exact_mod_cast h4
       linarith
      have h1R : (#(Ex.filter fun f => f ∉ Fg) : ℝ) ≤
        #(Ex.filter (fun f => ¬ ∀ v ∈ f, good v)) +
         #((e.erase x).biUnion (fun v => H.filter fun f => x ∈ f ∧ v ∈ f)) := by
       exact_mod_cast h1.trans h2
      have hu' : (#(Ex.filter (fun f => ¬ ∀ v ∈ f, good v)) : ℝ) ≤ u := hu
      linarith
     calc _ ≤ ∑ _f ∈ Ex.filter (fun f => f ∉ Fg), (1 : ℝ) := sum_le_sum fun f _ => hpow1 _
       _ = #(Ex.filter fun f => f ∉ Fg) := by rw [sum_const, nsmul_eq_mul, mul_one]
       _ ≤ u + (r - 1) * cm := hc1
    linarith
  · calc _ ≤ ∑ _f ∈ Ex, (1 : ℝ) := sum_le_sum fun f _ => hpow1 _
      _ = #Ex := by rw [sum_const, nsmul_eq_mul, mul_one]
 have hB2 : ∑ e ∈ Ex, ∑ f ∈ Ex, (1 - π) ^ #(touch H (e ∪ f)) ≤
   (#Ex : ℝ) ^ 2 * U2 + #Ex * (2 * u + (r - 1) * cm) := by
  have h1 := sum_le_sum hrow
  rw [sum_ite] at h1
  have hnc : (#(Ex.filter fun e => e ∉ Cx) : ℝ) ≤ u := by
   have : Ex.filter (fun e => e ∉ Cx) = Ex.filter (fun e => ¬ ∀ v ∈ e, good v) := by
    refine filter_congr fun e he => ?_
    simp only [hCx, mem_filter, he, true_and]
   rw [this]; exact hu
  have hc1 : (#(Ex.filter fun e => e ∈ Cx) : ℝ) ≤ #Ex := by exact_mod_cast card_filter_le _ _
  simp only [sum_const, nsmul_eq_mul] at h1
  have hU2pos : 0 ≤ U2 := (Real.exp_pos _).le
  have hE0 : (0 : ℝ) ≤ #Ex := Nat.cast_nonneg _
  have e1 : (#(Ex.filter fun e => e ∈ Cx) : ℝ) * (#Ex * U2 + (u + (r - 1) * cm)) ≤
    #Ex * (#Ex * U2 + (u + (r - 1) * cm)) :=
   mul_le_mul_of_nonneg_right hc1 (by
    have : (1 : ℝ) ≤ r := by exact_mod_cast hr1
    have : (0 : ℝ) ≤ ((r : ℝ) - 1) * cm := mul_nonneg (by linarith) hcm0
    positivity)
  have e2 : (#(Ex.filter fun e => e ∉ Cx) : ℝ) * #Ex ≤ u * #Ex := mul_le_mul_of_nonneg_right hnc hE0
  nlinarith
 have hB3 : (1 - π) ^ #(inc H x) ≤ Real.exp (-(π * ((1 - δ) * D))) := surv_prob_upper hπ0 hπ1 _ _ hdx
 rw [← hExinc] at hdx hdx' ⊢
 have hD'2 : 0 ≤ D' ^ 2 := sq_nonneg _
 have e3 : D' ^ 2 * (1 - π) ^ #Ex ≤ D' ^ 2 * Real.exp (-(π * ((1 - δ) * D))) :=
  mul_le_mul_of_nonneg_left hB3 hD'2
 have e4 : 2 * D' * ((#Ex - u) * L1) ≤ 2 * D' * ∑ e ∈ Ex, (1 - π) ^ #(touch H e) :=
  mul_le_mul_of_nonneg_left hB1 (by positivity)
 linarith
end DPNibble
namespace DPNibble
noncomputable def Fz (r : ℕ) (ε : ℝ) (p : ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ :=
 p.1 ^ 2 * Real.exp (-(ε * ((2 * r - 1) * (1 - p.2.1) - (2 * r - 1) * (2 * r - 2) * p.2.2.2.1))) +
  p.1 * (2 * p.2.2.1 + (r - 1) * p.2.2.2.1) -
  2 * Real.exp (-(ε * (r - 1))) * ((p.1 - p.2.2.1) *
   (Real.exp (-(ε * (r * (1 + p.2.1)))) * (1 - r * (1 + p.2.1) * ε ^ 2 * p.2.2.2.2))) +
  Real.exp (-(ε * (r - 1))) ^ 2 * Real.exp (-(ε * (1 - p.2.1)))
lemma Fz_cont (r : ℕ) (ε : ℝ) : Continuous (Fz r ε) := by
 unfold Fz
 fun_prop
lemma Fz_zero (r : ℕ) (ε : ℝ) : Fz r ε (1, 0, 0, 0, 0) = 0 := by
 unfold Fz
 simp only [sub_zero, mul_zero, add_zero, one_pow, one_mul, mul_one]
 have h1 : Real.exp (-(ε * (r - 1))) * Real.exp (-(ε * r)) = Real.exp (-(ε * (2 * r - 1))) := by
  rw [← Real.exp_add]; ring_nf
 have h2 : Real.exp (-(ε * (r - 1))) ^ 2 * Real.exp (-ε) = Real.exp (-(ε * (2 * r - 1))) := by
  rw [sq, ← Real.exp_add, ← Real.exp_add]; ring_nf
 rw [mul_assoc, h1, h2]
 ring
theorem Fz_small (r : ℕ) (ε η : ℝ) (hη : 0 < η) :
  ∃ ρ > 0, ∀ a δ θ κ ι : ℝ, |a - 1| < ρ → |δ| < ρ → |θ| < ρ → |κ| < ρ → |ι| < ρ →
   Fz r ε (a, δ, θ, κ, ι) < η := by
 have hc := (Fz_cont r ε).continuousAt (x := (1, 0, 0, 0, 0))
 rw [Metric.continuousAt_iff] at hc
 obtain ⟨ρ, hρ, h⟩ := hc η hη
 refine ⟨ρ, hρ, fun a δ θ κ ι ha hδ hθ hκ hι => ?_⟩
 have hd : dist (a, δ, θ, κ, ι) ((1 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)) < ρ := by
  simp only [Prod.dist_eq, Real.dist_eq, sub_zero]
  exact max_lt ha (max_lt hδ (max_lt hθ (max_lt hκ hι)))
 have := h hd
 rw [Fz_zero, Real.dist_eq, sub_zero] at this
 exact lt_of_le_of_lt (le_abs_self _) this
theorem Zbound_eq (r : ℕ) {ε D δ θ κ a : ℝ} (hD : 0 < D) :
  (a * D) ^ 2 * Real.exp (-(ε / D * ((2 * r - 1) * ((1 - δ) * D) - (2 * r - 1) * (2 * r - 2) * (κ * D)))) +
    (a * D) * (2 * (θ * D) + (r - 1) * (κ * D)) -
    2 * (D * Real.exp (-(ε * (r - 1)))) * ((a * D - θ * D) * (Real.exp (-(ε / D * (r * ((1 + δ) * D)))) *
     (1 - r * ((1 + δ) * D) * (ε / D) ^ 2))) +
    (D * Real.exp (-(ε * (r - 1)))) ^ 2 * Real.exp (-(ε / D * ((1 - δ) * D))) =
   D ^ 2 * Fz r ε (a, δ, θ, κ, 1 / D) := by
 unfold Fz
 have hD' : D ≠ 0 := hD.ne'
 have e1 : ε / D * ((2 * r - 1) * ((1 - δ) * D) - (2 * r - 1) * (2 * r - 2) * (κ * D)) =
   ε * ((2 * r - 1) * (1 - δ) - (2 * r - 1) * (2 * r - 2) * κ) := by field_simp
 have e2 : ε / D * (r * ((1 + δ) * D)) = ε * (r * (1 + δ)) := by field_simp
 have e3 : ε / D * ((1 - δ) * D) = ε * (1 - δ) := by field_simp
 have e4 : r * ((1 + δ) * D) * (ε / D) ^ 2 = r * (1 + δ) * ε ^ 2 * (1 / D) := by field_simp
 rw [e1, e2, e3, e4]
 ring
end DPNibble
namespace DPNibble
open Finset DPChernoff
variable {α : Type*} [DecidableEq α]
set_option maxHeartbeats 4000000 in
theorem Y_conc (Vx : Finset α) (H : Finset (Finset α)) (hH : ∀ e ∈ H, e ⊆ Vx) (r : ℕ)
  (hr : ∀ e ∈ H, #e = r) (hr1 : 1 ≤ r) {ε D δ θ κ η lam : ℝ} (hε0 : 0 ≤ ε) (hD : 0 < D)
  (hεD : ε ≤ D) (hκ0 : 0 ≤ κ) (hθ0 : 0 ≤ θ) (hlam : 0 < lam)
  (hcm : ∀ a b, a ≠ b → (#(H.filter fun f => a ∈ f ∧ b ∈ f) : ℝ) ≤ κ * D)
  (x : α) (hx : x ∈ Vx)
  (hdx : (1 - δ) * D ≤ (#(inc H x) : ℝ)) (hdx' : (#(inc H x) : ℝ) ≤ (1 + δ) * D)
  (hu : (#((inc H x).filter fun e => ¬ ∀ v ∈ e,
    (1 - δ) * D ≤ (#(H.filter fun f => v ∈ f) : ℝ) ∧ (#(H.filter fun f => v ∈ f) : ℝ) ≤ (1 + δ) * D) : ℝ)
     ≤ θ * D)
  (hL1 : 0 ≤ 1 - r * ((1 + δ) * D) * (ε / D) ^ 2)
  (hF : Fz r ε (#(inc H x) / D, δ, θ, κ, 1 / D) < η) :
  ∑ S ∈ H.powerset.filter (fun S => lam * D ≤
    |(Y Vx H x S : ℝ) - D * Real.exp (-(ε * (r - 1))) * (if x ∈ surv Vx S then (1 : ℝ) else 0)|),
   wt H (ε / D) S ≤ η / lam ^ 2 := by
 have hπ0 : 0 ≤ ε / D := div_nonneg hε0 hD.le
 have hπ1 : ε / D ≤ 1 := (div_le_one hD).mpr hεD
 have hD'0 : 0 ≤ D * Real.exp (-(ε * (r - 1))) := mul_nonneg hD.le (Real.exp_pos _).le
 have hZ := Z_sq_le Vx H hH r hr hr1 hπ0 hπ1 hD'0 hcm (mul_nonneg hκ0 hD.le) x hx hdx hdx' hu hL1
  (mul_nonneg hθ0 hD.le)
 set a : ℝ := #(inc H x) / D with ha
 have hda : (#(inc H x) : ℝ) = a * D := by rw [ha]; field_simp
 rw [hda] at hZ
 rw [Zbound_eq r hD] at hZ
 have hc := cheb H hπ0 hπ1 (fun S => Z Vx H x (D * Real.exp (-(ε * (r - 1)))) S) 0 (lam * D)
  (mul_pos hlam hD)
 simp only [sub_zero] at hc
 have hfilt : H.powerset.filter (fun S => lam * D ≤
   |(Y Vx H x S : ℝ) - D * Real.exp (-(ε * (r - 1))) * (if x ∈ surv Vx S then (1 : ℝ) else 0)|) =
   H.powerset.filter (fun S => lam * D ≤ |Z Vx H x (D * Real.exp (-(ε * (r - 1)))) S|) := rfl
 rw [hfilt]
 refine hc.trans ?_
 rw [div_le_div_iff₀ (by positivity) (by positivity)]
 have h1 : ∑ S ∈ H.powerset, wt H (ε / D) S * Z Vx H x (D * Real.exp (-(ε * (r - 1)))) S ^ 2 ≤
   D ^ 2 * η := by
  refine hZ.trans ?_
  exact mul_le_mul_of_nonneg_left hF.le (sq_nonneg D)
 have h2 : (lam * D) ^ 2 = lam ^ 2 * D ^ 2 := by ring
 rw [h2]
 have h3 : 0 ≤ lam ^ 2 := sq_nonneg _
 nlinarith
end DPNibble
namespace DPNibble
open Finset DPChernoff
variable {β : Type*} [DecidableEq β]
theorem markov_wt (U : Finset β) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (f : Finset β → ℝ)
  (hf : ∀ S, 0 ≤ f S) (τ : ℝ) (hτ : 0 < τ) :
  ∑ S ∈ U.powerset.filter (fun S => τ ≤ f S), wt U p S ≤ (∑ S ∈ U.powerset, wt U p S * f S) / τ := by
 rw [le_div_iff₀ hτ, sum_mul]
 calc ∑ S ∈ U.powerset.filter (fun S => τ ≤ f S), wt U p S * τ
     ≤ ∑ S ∈ U.powerset.filter (fun S => τ ≤ f S), wt U p S * f S :=
       sum_le_sum fun S hS => mul_le_mul_of_nonneg_left (mem_filter.mp hS).2 (wt_nonneg hp0 hp1 S)
   _ ≤ ∑ S ∈ U.powerset, wt U p S * f S :=
       sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun S _ _ =>
         mul_nonneg (wt_nonneg hp0 hp1 S) (hf S)
variable {α : Type*} [DecidableEq α]
noncomputable def badSurv (Vx : Finset α) (H : Finset (Finset α)) (D' t : ℝ) (S : Finset (Finset α)) :
  Finset α :=
 (surv Vx S).filter fun x => t ≤ |(Y Vx H x S : ℝ) - D'|
set_option maxHeartbeats 2000000 in
theorem bad_surv_markov (Vx : Finset α) (H : Finset (Finset α)) {π : ℝ} (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1)
  (D' t q τ : ℝ) (hτ : 0 < τ) (Gd : Finset α) (hGd : Gd ⊆ Vx)
  (hq : ∀ x ∈ Gd, ∑ S ∈ H.powerset.filter (fun S => t ≤
    |(Y Vx H x S : ℝ) - D' * (if x ∈ surv Vx S then (1 : ℝ) else 0)|), wt H π S ≤ q) :
  ∑ S ∈ H.powerset.filter (fun S => τ ≤ (#(badSurv Vx H D' t S) : ℝ)), wt H π S ≤
   (#(Vx \ Gd) + #Gd * q) / τ := by
 have hm := markov_wt H hπ0 hπ1 (fun S => (#(badSurv Vx H D' t S) : ℝ)) (fun S => Nat.cast_nonneg _) τ hτ
 refine hm.trans (div_le_div_of_nonneg_right ?_ hτ.le)
 have hw : ∀ S, 0 ≤ wt H π S := wt_nonneg hπ0 hπ1
 have hpt : ∀ S, (#(badSurv Vx H D' t S) : ℝ) ≤ #(Vx \ Gd) + ∑ x ∈ Gd, (if t ≤
   |(Y Vx H x S : ℝ) - D' * (if x ∈ surv Vx S then (1 : ℝ) else 0)| then (1 : ℝ) else 0) := by
  intro S
  have hsub : badSurv Vx H D' t S ⊆ (Vx \ Gd) ∪ Gd.filter (fun x => t ≤
    |(Y Vx H x S : ℝ) - D' * (if x ∈ surv Vx S then (1 : ℝ) else 0)|) := by
   intro x hx
   obtain ⟨hxs, hxt⟩ := mem_filter.mp hx
   have hxV : x ∈ Vx := (mem_filter.mp hxs).1
   by_cases hxG : x ∈ Gd
   · refine mem_union_right _ (mem_filter.mpr ⟨hxG, ?_⟩)
     rw [if_pos hxs, mul_one]; exact hxt
   · exact mem_union_left _ (mem_sdiff.mpr ⟨hxV, hxG⟩)
  have h1 := (card_le_card hsub).trans (card_union_le _ _)
  rw [sum_boole]
  exact_mod_cast h1
 calc ∑ S ∈ H.powerset, wt H π S * (#(badSurv Vx H D' t S) : ℝ)
     ≤ ∑ S ∈ H.powerset, wt H π S * (#(Vx \ Gd) + ∑ x ∈ Gd, (if t ≤
         |(Y Vx H x S : ℝ) - D' * (if x ∈ surv Vx S then (1 : ℝ) else 0)| then (1 : ℝ) else 0)) :=
       sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (hpt S) (hw S)
   _ = #(Vx \ Gd) + ∑ x ∈ Gd, ∑ S ∈ H.powerset.filter (fun S => t ≤
         |(Y Vx H x S : ℝ) - D' * (if x ∈ surv Vx S then (1 : ℝ) else 0)|), wt H π S := by
       simp only [mul_add, sum_add_distrib, ← sum_mul, total_wt, one_mul, mul_sum]
       congr 1
       rw [sum_comm]
       refine sum_congr rfl fun x _ => ?_
       rw [sum_filter]
       refine sum_congr rfl fun S _ => ?_
       split_ifs <;> simp
   _ ≤ #(Vx \ Gd) + ∑ _x ∈ Gd, q := by linarith [sum_le_sum hq]
   _ = #(Vx \ Gd) + #Gd * q := by rw [sum_const, nsmul_eq_mul]
end DPNibble
namespace DPNibble
open Finset
variable {α : Type*} [DecidableEq α]
theorem unclean_count (Vx : Finset α) (H : Finset (Finset α)) (hH : ∀ e ∈ H, e ⊆ Vx) (r : ℕ)
  (hr : ∀ e ∈ H, #e = r) (good : α → Prop) [DecidablePred good] (t : ℝ) (ht : 0 < t) :
  (#(Vx.filter fun x => t < (#((inc H x).filter fun e => ¬ ∀ v ∈ e, good v) : ℝ)) : ℝ) * t ≤
   r * ∑ v ∈ Vx.filter (fun v => ¬ good v), (#(H.filter fun f => v ∈ f) : ℝ) := by
 set P : Finset α → Prop := fun e => ¬ ∀ v ∈ e, good v
 set unc : α → ℕ := fun x => #((inc H x).filter P)
 have hsum : ∑ x ∈ Vx, unc x = r * #(H.filter P) := by
  have : ∀ x, unc x = #((H.filter P).filter fun e => x ∈ e) := by
   intro x; simp only [unc, inc, filter_filter]; congr 1; ext e; simp only [mem_filter]; tauto
  simp_rw [this]
  rw [sum_deg_eq (H.filter P) Vx]
  calc ∑ f ∈ H.filter P, #(f ∩ Vx) = ∑ _f ∈ H.filter P, r := by
        refine sum_congr rfl fun f hf => ?_
        have hfH := (mem_filter.mp hf).1
        rw [inter_eq_left.mpr (hH f hfH), hr f hfH]
    _ = r * #(H.filter P) := by rw [sum_const, smul_eq_mul, mul_comm]
 have hP : #(H.filter P) ≤ ∑ v ∈ Vx.filter (fun v => ¬ good v), #(H.filter fun f => v ∈ f) := by
  refine (card_le_card ?_).trans card_biUnion_le
  intro e he
  obtain ⟨heH, hPe⟩ := mem_filter.mp he
  simp only [P, not_forall] at hPe
  obtain ⟨v, hve, hvg⟩ := hPe
  exact mem_biUnion.mpr ⟨v, mem_filter.mpr ⟨hH e heH hve, hvg⟩, mem_filter.mpr ⟨heH, hve⟩⟩
 have hm : (#(Vx.filter fun x => t < (unc x : ℝ)) : ℝ) * t ≤ ∑ x ∈ Vx, (unc x : ℝ) := by
  calc (#(Vx.filter fun x => t < (unc x : ℝ)) : ℝ) * t = ∑ _x ∈ Vx.filter (fun x => t < (unc x : ℝ)), t := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ x ∈ Vx.filter (fun x => t < (unc x : ℝ)), (unc x : ℝ) :=
        sum_le_sum fun x hx => (mem_filter.mp hx).2.le
    _ ≤ ∑ x ∈ Vx, (unc x : ℝ) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _
 have hsumR : ∑ x ∈ Vx, (unc x : ℝ) = r * #(H.filter P) := by exact_mod_cast hsum
 have hPR : (#(H.filter P) : ℝ) ≤ ∑ v ∈ Vx.filter (fun v => ¬ good v), (#(H.filter fun f => v ∈ f) : ℝ) := by
  exact_mod_cast hP
 have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
 calc _ = (#(Vx.filter fun x => t < (unc x : ℝ)) : ℝ) * t := rfl
   _ ≤ r * #(H.filter P) := hm.trans hsumR.le
   _ ≤ _ := mul_le_mul_of_nonneg_left hPR hr0
end DPNibble
namespace DPNibble
open Finset DPChernoff
variable {α : Type*} [DecidableEq α]
def iso (S : Finset (Finset α)) : Finset (Finset α) :=
 S.filter fun e => ∀ f ∈ S, f ≠ e → Disjoint e f
def ipairs (S : Finset (Finset α)) : Finset (Finset α × Finset α) :=
 (S ×ˢ S).filter fun ef => ef.1 ≠ ef.2 ∧ ¬ Disjoint ef.1 ef.2
lemma iso_subset (S : Finset (Finset α)) : iso S ⊆ S := filter_subset _ _
lemma iso_disj (S : Finset (Finset α)) {e f : Finset α} (he : e ∈ iso S) (hf : f ∈ iso S)
  (hef : e ≠ f) : Disjoint e f :=
 (mem_filter.mp he).2 f (mem_filter.mp hf).1 (Ne.symm hef)
theorem waste_le (Vx : Finset α) (S : Finset (Finset α)) (r : ℕ) (hr : ∀ e ∈ S, #e = r) :
  #(Vx \ surv Vx S) ≤ r * #(iso S) + r * #(ipairs S) := by
 have hsub : Vx \ surv Vx S ⊆ (iso S).biUnion id ∪ (S \ iso S).biUnion id := by
  intro x hx
  obtain ⟨hxV, hxs⟩ := mem_sdiff.mp hx
  have : ¬ ∀ e ∈ S, x ∉ e := fun h => hxs (mem_filter.mpr ⟨hxV, h⟩)
  push_neg at this
  obtain ⟨e, heS, hxe⟩ := this
  by_cases hei : e ∈ iso S
  · exact mem_union_left _ (mem_biUnion.mpr ⟨e, hei, hxe⟩)
  · exact mem_union_right _ (mem_biUnion.mpr ⟨e, mem_sdiff.mpr ⟨heS, hei⟩, hxe⟩)
 have h1 : #((iso S).biUnion id) ≤ r * #(iso S) := by
  refine card_biUnion_le.trans ?_
  rw [sum_congr rfl (fun e he => (show #(id e) = r from hr e (iso_subset S he))), sum_const, smul_eq_mul, mul_comm]
 have h2 : #((S \ iso S).biUnion id) ≤ r * #(S \ iso S) := by
  refine card_biUnion_le.trans ?_
  rw [sum_congr rfl (fun e he => (show #(id e) = r from hr e (mem_sdiff.mp he).1)), sum_const, smul_eq_mul, mul_comm]
 have h3 : #(S \ iso S) ≤ #(ipairs S) := by
  have : S \ iso S ⊆ (ipairs S).image Prod.fst := by
   intro e he
   obtain ⟨heS, hei⟩ := mem_sdiff.mp he
   have : ¬ ∀ f ∈ S, f ≠ e → Disjoint e f := fun h => hei (mem_filter.mpr ⟨heS, h⟩)
   push_neg at this
   obtain ⟨f, hfS, hfe, hd⟩ := this
   exact mem_image.mpr ⟨(e, f), by
    simp only [ipairs, mem_filter, mem_product]; exact ⟨⟨heS, hfS⟩, Ne.symm hfe, hd⟩, rfl⟩
  exact (card_le_card this).trans card_image_le
 calc #(Vx \ surv Vx S) ≤ #((iso S).biUnion id ∪ (S \ iso S).biUnion id) := card_le_card hsub
   _ ≤ #((iso S).biUnion id) + #((S \ iso S).biUnion id) := card_union_le _ _
   _ ≤ r * #(iso S) + r * #(S \ iso S) := add_le_add h1 h2
   _ ≤ r * #(iso S) + r * #(ipairs S) := by
       have := Nat.mul_le_mul_left r h3; omega
theorem ipairs_card (Vx : Finset α) (H : Finset (Finset α)) (hH : ∀ e ∈ H, e ⊆ Vx) :
  #(ipairs H) ≤ ∑ v ∈ Vx, #(inc H v) ^ 2 := by
 have hsub : ipairs H ⊆ Vx.biUnion fun v => inc H v ×ˢ inc H v := by
  intro ef hef
  simp only [ipairs, mem_filter, mem_product] at hef
  obtain ⟨⟨he, hf⟩, _, hd⟩ := hef
  rw [not_disjoint_iff] at hd
  obtain ⟨v, hv1, hv2⟩ := hd
  refine mem_biUnion.mpr ⟨v, hH _ he hv1, ?_⟩
  simp only [mem_product, inc, mem_filter]
  exact ⟨⟨he, hv1⟩, hf, hv2⟩
 refine (card_le_card hsub).trans (card_biUnion_le.trans (le_of_eq ?_))
 refine sum_congr rfl fun v _ => ?_
 rw [card_product, sq]
theorem ipairs_mean (H : Finset (Finset α)) (π : ℝ) :
  ∑ S ∈ H.powerset, wt H π S * (#(ipairs S) : ℝ) = π ^ 2 * #(ipairs H) := by
 have hpt : ∀ S ∈ H.powerset, (#(ipairs S) : ℝ) =
   ∑ ef ∈ ipairs H, (if ({ef.1, ef.2} : Finset (Finset α)) ⊆ S then (1 : ℝ) else 0) := by
  intro S hS
  rw [sum_boole]
  have hS' := mem_powerset.mp hS
  congr 2
  ext ef
  simp only [ipairs, mem_filter, mem_product, insert_subset_iff, singleton_subset_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨⟨hS' h1, hS' h2⟩, h3⟩, h1, h2⟩
  · rintro ⟨⟨_, h3⟩, h1, h2⟩; exact ⟨⟨h1, h2⟩, h3⟩
 rw [sum_congr rfl fun S hS => by rw [hpt S hS]]
 simp only [mul_sum]
 rw [sum_comm]
 rw [show π ^ 2 * (#(ipairs H) : ℝ) = ∑ _ef ∈ ipairs H, π ^ 2 by rw [sum_const, nsmul_eq_mul, mul_comm]]
 refine sum_congr rfl fun ef hef => ?_
 simp only [ipairs, mem_filter, mem_product] at hef
 obtain ⟨⟨he, hf⟩, hne, _⟩ := hef
 have hF : ({ef.1, ef.2} : Finset (Finset α)) ⊆ H := by
  rw [insert_subset_iff, singleton_subset_iff]; exact ⟨he, hf⟩
 have hc : #({ef.1, ef.2} : Finset (Finset α)) = 2 := card_pair hne
 rw [← hc, ← DPInherit.wt_superset H _ hF π, sum_filter]
 refine sum_congr rfl fun S _ => ?_
 split_ifs <;> simp
theorem waste_markov (Vx : Finset α) (H : Finset (Finset α)) (hH : ∀ e ∈ H, e ⊆ Vx)
  {π : ℝ} (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) (τ : ℝ) (hτ : 0 < τ) :
  ∑ S ∈ H.powerset.filter (fun S => τ ≤ (#(ipairs S) : ℝ)), wt H π S ≤
   π ^ 2 * (∑ v ∈ Vx, (#(inc H v) : ℝ) ^ 2) / τ := by
 refine (markov_wt H hπ0 hπ1 (fun S => (#(ipairs S) : ℝ)) (fun S => Nat.cast_nonneg _) τ hτ).trans ?_
 rw [ipairs_mean]
 refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (sq_nonneg π)) hτ.le
 exact_mod_cast ipairs_card Vx H hH
end DPNibble
namespace DPNibble
open Finset DPChernoff
variable {α : Type*} [DecidableEq α]
set_option maxHeartbeats 2000000 in
theorem round_exists (Vx : Finset α) (H : Finset (Finset α)) {π : ℝ} (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1)
  (hc : ∀ x ∈ Vx, ∀ y ∈ Vx, x ≠ y → #(H.filter fun e => x ∈ e ∧ y ∈ e) ≤ 1)
  (lam1 : ℝ) (hlam1 : 0 < lam1) (D' t q τ : ℝ) (hτ : 0 < τ) (Gd : Finset α) (hGd : Gd ⊆ Vx)
  (hq : ∀ x ∈ Gd, ∑ S ∈ H.powerset.filter (fun S => t ≤
    |(Y Vx H x S : ℝ) - D' * (if x ∈ surv Vx S then (1 : ℝ) else 0)|), wt H π S ≤ q)
  (τw : ℝ) (hτw : 0 < τw) (hH : ∀ e ∈ H, e ⊆ Vx)
  (hsum : (#Vx + (#Vx : ℝ) ^ 2 * ((1 : ℕ) * π)) / lam1 ^ 2 + (#(Vx \ Gd) + #Gd * q) / τ +
    π ^ 2 * (∑ v ∈ Vx, (#(inc H v) : ℝ) ^ 2) / τw < 1) :
  ∃ S ⊆ H, |(#(surv Vx S) : ℝ) - ∑ x ∈ Vx, (1 - π) ^ #(inc H x)| < lam1 ∧
   (#(badSurv Vx H D' t S) : ℝ) < τ ∧ (#(ipairs S) : ℝ) < τw := by
 set B : Fin 3 → Finset (Finset (Finset α)) := fun i =>
  if i = 0 then H.powerset.filter (fun S => lam1 ≤
    |(#(surv Vx S) : ℝ) - ∑ x ∈ Vx, (1 - π) ^ #(inc H x)|)
  else if i = 1 then H.powerset.filter (fun S => τ ≤ (#(badSurv Vx H D' t S) : ℝ))
  else H.powerset.filter (fun S => τ ≤ (#(ipairs S) : ℝ)) with hB
 set B' : Fin 3 → Finset (Finset (Finset α)) := fun i =>
  if i = 0 then H.powerset.filter (fun S => lam1 ≤
    |(#(surv Vx S) : ℝ) - ∑ x ∈ Vx, (1 - π) ^ #(inc H x)|)
  else if i = 1 then H.powerset.filter (fun S => τ ≤ (#(badSurv Vx H D' t S) : ℝ))
  else H.powerset.filter (fun S => τw ≤ (#(ipairs S) : ℝ)) with hB'
 have h0 := surv_cheb Vx H hπ0 hπ1 1 hc lam1 hlam1
 have h1 := bad_surv_markov Vx H hπ0 hπ1 D' t q τ hτ Gd hGd hq
 have h2 := waste_markov Vx H hH hπ0 hπ1 τw hτw
 have hs : ∑ i ∈ (univ : Finset (Fin 3)), ∑ S ∈ B' i, wt H π S < 1 := by
  rw [Fin.sum_univ_three]
  simp only [B', show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
   show (2 : Fin 3) ≠ 1 by decide, if_true, if_false]
  linarith
 obtain ⟨S, hS, hav⟩ := exists_avoid_wt H hπ0 hπ1 univ B' hs
 refine ⟨S, mem_powerset.mp hS, ?_, ?_, ?_⟩
 · have := hav 0 (mem_univ _)
   simp only [B', if_true, mem_filter, not_and, not_le] at this
   exact this hS
 · have := hav 1 (mem_univ _)
   simp only [B', show (1 : Fin 3) ≠ 0 by decide, if_true, if_false, mem_filter, not_and,
    not_le] at this
   exact this hS
 · have := hav 2 (mem_univ _)
   simp only [B', show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, if_false,
    mem_filter, not_and, not_le] at this
   exact this hS
end DPNibble
namespace DPNibble
open Finset DPChernoff
variable {α : Type*} [DecidableEq α]
structure St (r : ℕ) (Vx : Finset α) (H : Finset (Finset α)) (n D δ K : ℝ) : Prop where
 sub : ∀ e ∈ H, e ⊆ Vx
 card : ∀ e ∈ H, #e = r
 cod : ∀ x y, x ≠ y → #(H.filter fun e => x ∈ e ∧ y ∈ e) ≤ 1
 maxd : ∀ x ∈ Vx, (#(inc H x) : ℝ) ≤ K * D
 sz : (#Vx : ℝ) ≤ (1 + δ) * n
 atyp : (#(Vx.filter fun x => ¬ ((1 - δ) * D ≤ (#(H.filter fun f => x ∈ f) : ℝ) ∧
   (#(H.filter fun f => x ∈ f) : ℝ) ≤ (1 + δ) * D)) : ℝ) ≤ δ * n
 Dn : D ≤ 2 * n
lemma surv_subset (Vx : Finset α) (S : Finset (Finset α)) : surv Vx S ⊆ Vx := filter_subset _ _
lemma deg_restrict (Vx : Finset α) (H S : Finset (Finset α)) (x : α) :
  #((H.filter fun e => e ⊆ surv Vx S).filter fun f => x ∈ f) = Y Vx H x S := by
 unfold Y
 rw [filter_filter, filter_filter]
 congr 1; ext e; simp only [mem_filter]; tauto
lemma iso_edges_out (Vx : Finset α) (S : Finset (Finset α)) {e : Finset α} (he : e ∈ iso S) :
  Disjoint e (surv Vx S) := by
 rw [Finset.disjoint_left]
 intro v hv hvs
 exact (mem_filter.mp hvs).2 e (iso_subset S he) hv
lemma mean_upper (Vx : Finset α) (H : Finset (Finset α)) {ε D δ : ℝ} (hε : 0 ≤ ε) (hD : 0 < D)
  (hεD : ε ≤ D) :
  ∑ x ∈ Vx, (1 - ε / D) ^ #(inc H x) ≤ #Vx * Real.exp (-(ε * (1 - δ))) +
   #(Vx.filter fun x => ¬ ((1 - δ) * D ≤ (#(H.filter fun f => x ∈ f) : ℝ) ∧
    (#(H.filter fun f => x ∈ f) : ℝ) ≤ (1 + δ) * D)) := by
 have hπ0 : 0 ≤ ε / D := div_nonneg hε hD.le
 have hπ1 : ε / D ≤ 1 := (div_le_one hD).mpr hεD
 rw [card_eq_sum_ones (Vx.filter _), Nat.cast_sum, sum_filter]
 rw [show (#Vx : ℝ) * Real.exp (-(ε * (1 - δ))) = ∑ _x ∈ Vx, Real.exp (-(ε * (1 - δ))) by
  rw [sum_const, nsmul_eq_mul]]
 rw [← sum_add_distrib]
 refine sum_le_sum fun x _ => ?_
 have he0 : 0 ≤ Real.exp (-(ε * (1 - δ))) := (Real.exp_pos _).le
 have hp1 : (1 - ε / D) ^ #(inc H x) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
 split_ifs with h
 · have h1 : (1 - δ) * D ≤ (#(inc H x) : ℝ) := h.1
   simp only [add_zero]
   refine (pow_le_exp hπ0 hπ1 _).trans (Real.exp_le_exp.mpr ?_)
   have : ε * (1 - δ) = ε / D * ((1 - δ) * D) := by field_simp
   rw [this]
   exact neg_le_neg (mul_le_mul_of_nonneg_left h1 hπ0)
 · linarith
end DPNibble
namespace DPNibble
open Finset DPChernoff
variable {α : Type*} [DecidableEq α]
set_option maxHeartbeats 8000000 in
theorem round (r : ℕ) (hr2 : 2 ≤ r) (Vx : Finset α) (H : Finset (Finset α)) {n D δ K ε θ η δ' : ℝ}
  (hS : St r Vx H n D δ K) (hD : 0 < D) (hK : 0 < K) (hε : 0 < ε) (hεD : ε ≤ D) (hθ : 0 < θ)
  (hη : 0 ≤ η) (hδ' : 0 < δ') (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
  (hFz : ∀ a, |a - 1| ≤ δ → Fz r ε (a, δ, θ, 1 / D, 1 / D) < η)
  (hL1 : 0 ≤ 1 - r * ((1 + δ) * D) * (ε / D) ^ 2)
  (hm1 : 16 * (1 + ε) ≤ (δ' * Real.exp (-ε) / 2) ^ 2 * D)
  (hm2 : δ * (1 + r * K / θ) + 2 * (η / (δ' * Real.exp (-(ε * (r - 1)))) ^ 2) ≤
   δ' * Real.exp (-ε) / 4)
  (hmean : (1 + δ) * Real.exp (-(ε * (1 - δ))) + δ + δ' * Real.exp (-ε) / 2 ≤
   (1 + δ') * Real.exp (-ε)) :
  ∃ S ⊆ H, St r (surv Vx S) (H.filter fun e => e ⊆ surv Vx S) (n * Real.exp (-ε))
    (D * Real.exp (-(ε * (r - 1)))) δ' (K * Real.exp (ε * (r - 1))) ∧
   (#Vx : ℝ) - #(surv Vx S) - r * (8 * ε ^ 2 * K ^ 2 * n) ≤ r * #(iso S) := by
 obtain ⟨hsub, hcard, hcod, hmaxd, hsz, hatyp, hDn⟩ := hS
 have hn : 0 < n := by linarith
 have hr1 : 1 ≤ r := by omega
 have hrR : (2 : ℝ) ≤ r := by exact_mod_cast hr2
 have hπ0 : 0 ≤ ε / D := div_nonneg hε.le hD.le
 have hπ1 : ε / D ≤ 1 := (div_le_one hD).mpr hεD
 have hE1 : 0 < Real.exp (-ε) := Real.exp_pos _
 have hEr : 0 < Real.exp (-(ε * (r - 1))) := Real.exp_pos _
 have hlam : 0 < δ' * Real.exp (-(ε * (r - 1))) := mul_pos hδ' hEr
 have hV0 : (0 : ℝ) ≤ #Vx := Nat.cast_nonneg _
 have hV2 : (#Vx : ℝ) ≤ 2 * n := by nlinarith
 set Gd := Vx.filter fun x => ((1 - δ) * D ≤ (#(H.filter fun f => x ∈ f) : ℝ) ∧
   (#(H.filter fun f => x ∈ f) : ℝ) ≤ (1 + δ) * D) ∧
   (#((inc H x).filter fun e => ¬ ∀ v ∈ e, (1 - δ) * D ≤ (#(H.filter fun f => v ∈ f) : ℝ) ∧
    (#(H.filter fun f => v ∈ f) : ℝ) ≤ (1 + δ) * D) : ℝ) ≤ θ * D with hGd
 have hGdV : Gd ⊆ Vx := filter_subset _ _
 have hcm : ∀ a b, a ≠ b → (#(H.filter fun f => a ∈ f ∧ b ∈ f) : ℝ) ≤ (1 / D) * D := by
  intro a b hab; rw [one_div_mul_cancel hD.ne']; exact_mod_cast hcod a b hab
 have hq : ∀ x ∈ Gd, ∑ S ∈ H.powerset.filter (fun S => δ' * Real.exp (-(ε * (r - 1))) * D ≤
   |(Y Vx H x S : ℝ) - D * Real.exp (-(ε * (r - 1))) * (if x ∈ surv Vx S then (1 : ℝ) else 0)|),
    wt H (ε / D) S ≤ η / (δ' * Real.exp (-(ε * (r - 1)))) ^ 2 := by
  intro x hx
  obtain ⟨hxV, ⟨hd1, hd2⟩, hu⟩ := mem_filter.mp hx
  have hF : Fz r ε (#(inc H x) / D, δ, θ, 1 / D, 1 / D) < η := by
   apply hFz
   have h1 : (1 - δ) ≤ (#(inc H x) : ℝ) / D := by rw [le_div_iff₀ hD]; exact hd1
   have h2 : (#(inc H x) : ℝ) / D ≤ 1 + δ := by rw [div_le_iff₀ hD]; exact hd2
   rw [abs_le]; constructor <;> linarith
  exact Y_conc Vx H hsub r hcard hr1 hε.le hD hεD (by positivity) hθ.le hlam hcm x hxV hd1 hd2 hu
   hL1 hF
 have hUc := unclean_count Vx H hsub r hcard (fun v => (1 - δ) * D ≤ (#(H.filter fun f => v ∈ f) : ℝ) ∧
   (#(H.filter fun f => v ∈ f) : ℝ) ≤ (1 + δ) * D) (θ * D) (by positivity)
 have hsumd : ∑ v ∈ Vx.filter (fun v => ¬ ((1 - δ) * D ≤ (#(H.filter fun f => v ∈ f) : ℝ) ∧
   (#(H.filter fun f => v ∈ f) : ℝ) ≤ (1 + δ) * D)), (#(H.filter fun f => v ∈ f) : ℝ) ≤
   δ * n * (K * D) := by
  calc _ ≤ ∑ _v ∈ Vx.filter (fun v => ¬ ((1 - δ) * D ≤ (#(H.filter fun f => v ∈ f) : ℝ) ∧
        (#(H.filter fun f => v ∈ f) : ℝ) ≤ (1 + δ) * D)), K * D :=
        sum_le_sum fun v hv => hmaxd v (mem_filter.mp hv).1
    _ = _ * (K * D) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ δ * n * (K * D) := mul_le_mul_of_nonneg_right hatyp (by positivity)
 have hU : (#(Vx.filter fun x => θ * D < (#((inc H x).filter fun e => ¬ ∀ v ∈ e,
   (1 - δ) * D ≤ (#(H.filter fun f => v ∈ f) : ℝ) ∧
    (#(H.filter fun f => v ∈ f) : ℝ) ≤ (1 + δ) * D) : ℝ)) : ℝ) ≤ r * K * δ * n / θ := by
  rw [le_div_iff₀ hθ]
  have h1 := hUc.trans (mul_le_mul_of_nonneg_left hsumd (Nat.cast_nonneg r))
  have h2 : (#(Vx.filter fun x => θ * D < (#((inc H x).filter fun e => ¬ ∀ v ∈ e,
   (1 - δ) * D ≤ (#(H.filter fun f => v ∈ f) : ℝ) ∧
    (#(H.filter fun f => v ∈ f) : ℝ) ≤ (1 + δ) * D) : ℝ)) : ℝ) * θ * D ≤ r * K * δ * n * D := by
   nlinarith
  nlinarith
 have hVGd : (#(Vx \ Gd) : ℝ) ≤ δ * n * (1 + r * K / θ) := by
  have hsub2 : Vx \ Gd ⊆ (Vx.filter fun x => ¬ ((1 - δ) * D ≤ (#(H.filter fun f => x ∈ f) : ℝ) ∧
    (#(H.filter fun f => x ∈ f) : ℝ) ≤ (1 + δ) * D)) ∪ (Vx.filter fun x => θ * D <
     (#((inc H x).filter fun e => ¬ ∀ v ∈ e, (1 - δ) * D ≤ (#(H.filter fun f => v ∈ f) : ℝ) ∧
      (#(H.filter fun f => v ∈ f) : ℝ) ≤ (1 + δ) * D) : ℝ)) := by
   intro x hx
   obtain ⟨hxV, hxG⟩ := mem_sdiff.mp hx
   rw [hGd, mem_filter, not_and] at hxG
   by_cases h : (1 - δ) * D ≤ (#(H.filter fun f => x ∈ f) : ℝ) ∧
     (#(H.filter fun f => x ∈ f) : ℝ) ≤ (1 + δ) * D
   · exact mem_union_right _ (mem_filter.mpr ⟨hxV, lt_of_not_ge (fun h' => hxG hxV ⟨h, h'⟩)⟩)
   · exact mem_union_left _ (mem_filter.mpr ⟨hxV, h⟩)
  have := (card_le_card hsub2).trans (card_union_le _ _)
  have h3 := (Nat.cast_le (α := ℝ)).mpr this
  push_cast at h3
  have h4 : δ * n * (1 + r * K / θ) = δ * n + r * K * δ * n / θ := by field_simp
  rw [h4]; linarith
 have hGd2 : (#Gd : ℝ) ≤ 2 * n := (Nat.cast_le.mpr (card_le_card hGdV)).trans hV2
 set ζ := δ' * Real.exp (-ε) / 2 with hζ
 have hζ0 : 0 < ζ := by positivity
 have hm1' : ((#Vx : ℝ) + (#Vx : ℝ) ^ 2 * (((1 : ℕ) : ℝ) * (ε / D))) / (ζ * n) ^ 2 ≤ 1 / 4 := by
  rw [Nat.cast_one, one_mul, div_le_iff₀ (by positivity)]
  have hsq : (#Vx : ℝ) ^ 2 ≤ (2 * n) ^ 2 := pow_le_pow_left₀ hV0 hV2 2
  have key : (#Vx : ℝ) + (#Vx : ℝ) ^ 2 * (ε / D) ≤ 2 * n + 4 * n ^ 2 * (ε / D) := by
   nlinarith [mul_le_mul_of_nonneg_right hsq hπ0]
  have hid : 4 * (2 * n + 4 * n ^ 2 * (ε / D)) * D = 8 * n * D + 16 * n ^ 2 * ε := by
   field_simp; ring
  have hA : 4 * (2 * n + 4 * n ^ 2 * (ε / D)) * D ≤ ζ ^ 2 * n ^ 2 * D := by
   rw [hid]; nlinarith [mul_le_mul_of_nonneg_right hm1 (sq_nonneg n)]
  have hB := le_of_mul_le_mul_right hA hD
  nlinarith
 have hm2' : ((#(Vx \ Gd) : ℝ) + #Gd * (η / (δ' * Real.exp (-(ε * (r - 1)))) ^ 2)) /
   (δ' * n * Real.exp (-ε)) ≤ 1 / 4 := by
  rw [div_le_iff₀ (by positivity)]
  have hq0 : 0 ≤ η / (δ' * Real.exp (-(ε * (r - 1)))) ^ 2 := by positivity
  have := mul_le_mul_of_nonneg_right hGd2 hq0
  nlinarith [mul_le_mul_of_nonneg_left hm2 hn.le]
 have hm3' : (ε / D) ^ 2 * (∑ v ∈ Vx, (#(inc H v) : ℝ) ^ 2) / (8 * ε ^ 2 * K ^ 2 * n) ≤ 1 / 4 := by
  have hs : ∑ v ∈ Vx, (#(inc H v) : ℝ) ^ 2 ≤ #Vx * (K * D) ^ 2 := by
   calc _ ≤ ∑ _v ∈ Vx, (K * D) ^ 2 :=
         sum_le_sum fun v hv => pow_le_pow_left₀ (Nat.cast_nonneg _) (hmaxd v hv) 2
     _ = _ := by rw [sum_const, nsmul_eq_mul]
  rw [div_le_iff₀ (by positivity)]
  have hid : (ε / D) ^ 2 * ((#Vx : ℝ) * (K * D) ^ 2) = ε ^ 2 * K ^ 2 * #Vx := by
   field_simp
  have h5 := mul_le_mul_of_nonneg_left hs (sq_nonneg (ε / D))
  rw [hid] at h5
  have h6 : ε ^ 2 * K ^ 2 * (#Vx : ℝ) ≤ ε ^ 2 * K ^ 2 * (2 * n) :=
   mul_le_mul_of_nonneg_left hV2 (by positivity)
  nlinarith
 have hsum : ((#Vx : ℝ) + (#Vx : ℝ) ^ 2 * (((1 : ℕ) : ℝ) * (ε / D))) / (ζ * n) ^ 2 +
   ((#(Vx \ Gd) : ℝ) + #Gd * (η / (δ' * Real.exp (-(ε * (r - 1)))) ^ 2)) /
    (δ' * n * Real.exp (-ε)) +
   (ε / D) ^ 2 * (∑ v ∈ Vx, (#(inc H v) : ℝ) ^ 2) / (8 * ε ^ 2 * K ^ 2 * n) < 1 := by
  linarith
 obtain ⟨S, hSH, h1, h2, h3⟩ := round_exists Vx H hπ0 hπ1 (fun x _ y _ h => hcod x y h)
  (ζ * n) (by positivity) (D * Real.exp (-(ε * (r - 1)))) (δ' * Real.exp (-(ε * (r - 1))) * D)
  (η / (δ' * Real.exp (-(ε * (r - 1)))) ^ 2) (δ' * n * Real.exp (-ε)) (by positivity) Gd hGdV hq
  (8 * ε ^ 2 * K ^ 2 * n) (by positivity) hsub hsum
 refine ⟨S, hSH, ⟨fun e he => (mem_filter.mp he).2, fun e he => hcard e (mem_filter.mp he).1,
  fun x y hxy => (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (hcod x y hxy),
  ?_, ?_, ?_, ?_⟩, ?_⟩
 ·
  intro x hx
  have hxV := surv_subset Vx S hx
  have h1 : (#(inc (H.filter fun e => e ⊆ surv Vx S) x) : ℝ) ≤ #(inc H x) := by
   exact_mod_cast card_le_card (filter_subset_filter _ (filter_subset _ _))
  have hid : K * Real.exp (ε * (r - 1)) * (D * Real.exp (-(ε * (r - 1)))) = K * D := by
   rw [Real.exp_neg]; field_simp
  rw [hid]; exact h1.trans (hmaxd x hxV)
 ·
  have hmu := mean_upper Vx H (δ := δ) hε.le hD hεD
  have hab := (abs_lt.mp h1).2
  have hA : (#Vx : ℝ) * Real.exp (-(ε * (1 - δ))) ≤ (1 + δ) * n * Real.exp (-(ε * (1 - δ))) :=
   mul_le_mul_of_nonneg_right hsz (Real.exp_pos _).le
  have hB := mul_le_mul_of_nonneg_left hmean hn.le
  nlinarith
 ·
  have hsub3 : (surv Vx S).filter (fun x => ¬ ((1 - δ') * (D * Real.exp (-(ε * (r - 1)))) ≤
    (#((H.filter fun e => e ⊆ surv Vx S).filter fun f => x ∈ f) : ℝ) ∧
    (#((H.filter fun e => e ⊆ surv Vx S).filter fun f => x ∈ f) : ℝ) ≤
     (1 + δ') * (D * Real.exp (-(ε * (r - 1)))))) ⊆
    badSurv Vx H (D * Real.exp (-(ε * (r - 1)))) (δ' * Real.exp (-(ε * (r - 1))) * D) S := by
   intro x hx
   obtain ⟨hxs, hxt⟩ := mem_filter.mp hx
   rw [deg_restrict] at hxt
   refine mem_filter.mpr ⟨hxs, ?_⟩
   have hid : δ' * Real.exp (-(ε * (r - 1))) * D = δ' * (D * Real.exp (-(ε * (r - 1)))) := by ring
   rw [hid]
   by_cases hlo : (1 - δ') * (D * Real.exp (-(ε * (r - 1)))) ≤ (Y Vx H x S : ℝ)
   · have hhi : ¬ (Y Vx H x S : ℝ) ≤ (1 + δ') * (D * Real.exp (-(ε * (r - 1)))) :=
      fun h => hxt ⟨hlo, h⟩
     push_neg at hhi
     rw [le_abs]; left; linarith
   · push_neg at hlo
     rw [le_abs]; right; linarith
  have := (Nat.cast_le (α := ℝ)).mpr (card_le_card hsub3)
  have h4 : (δ' * n * Real.exp (-ε)) = δ' * (n * Real.exp (-ε)) := by ring
  rw [h4] at h2
  exact this.trans h2.le
 ·
  have he : Real.exp (-(ε * (r - 1))) ≤ Real.exp (-ε) := by
   apply Real.exp_le_exp.mpr
   have : ε ≤ ε * (r - 1) := by nlinarith
   linarith
  nlinarith [mul_le_mul_of_nonneg_left he hD.le]
 ·
  have hw := waste_le Vx S r (fun e he => hcard e (hSH he))
  have hc := card_sdiff_add_card_eq_card (surv_subset Vx S)
  have hcR : (#(Vx \ surv Vx S) : ℝ) + #(surv Vx S) = #Vx := by exact_mod_cast hc
  have hwR : (#(Vx \ surv Vx S) : ℝ) ≤ r * #(iso S) + r * #(ipairs S) := by exact_mod_cast hw
  have h5 : (r : ℝ) * #(ipairs S) ≤ r * (8 * ε ^ 2 * K ^ 2 * n) :=
   mul_le_mul_of_nonneg_left h3.le (Nat.cast_nonneg r)
  linarith
end DPNibble
namespace DPNibble
open Finset DPChernoff
lemma mean_cont (ε δ1 : ℝ) (hδ1 : 0 < δ1) : ∃ ρ > 0, ∀ δ : ℝ, 0 ≤ δ → δ < ρ →
  (1 + δ) * Real.exp (-(ε * (1 - δ))) + δ + δ1 * Real.exp (-ε) / 2 ≤ (1 + δ1) * Real.exp (-ε) := by
 set g : ℝ → ℝ := fun δ => (1 + δ) * Real.exp (-(ε * (1 - δ))) + δ with hg
 have hc : Continuous g := by
  simp only [hg]; fun_prop
 have hc0 := hc.continuousAt (x := 0)
 rw [Metric.continuousAt_iff] at hc0
 have hE : 0 < Real.exp (-ε) := Real.exp_pos _
 obtain ⟨ρ, hρ, h⟩ := hc0 (δ1 * Real.exp (-ε) / 2) (by positivity)
 refine ⟨ρ, hρ, fun δ hδ0 hδρ => ?_⟩
 have h1 := h (x := δ) (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hδ0]; exact hδρ)
 rw [Real.dist_eq] at h1
 have h2 : g 0 = Real.exp (-ε) := by simp [hg]
 rw [h2] at h1
 have h3 := (abs_lt.mp h1).2
 simp only [hg] at h3
 nlinarith
variable {α : Type*} [DecidableEq α]
set_option maxHeartbeats 8000000 in
theorem iterate (r : ℕ) (hr2 : 2 ≤ r) {ε : ℝ} (hε : 0 < ε) (Kmax : ℝ) (T : ℕ) :
  ∀ σ > 0, ∃ δ > 0, ∃ D0 : ℝ, ∀ (Vx : Finset α) (H : Finset (Finset α)) (n D K : ℝ), 0 < K →
   K * Real.exp (ε * (r - 1) * T) ≤ Kmax → D0 ≤ D → St r Vx H n D δ K →
   ∃ M ⊆ H, (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) ∧
    (#Vx : ℝ) - r * #M ≤ (Real.exp (-(ε * T)) + T * (8 * r * ε ^ 2 * Kmax ^ 2) + σ) * n := by
 induction T with
 | zero =>
  intro σ hσ
  refine ⟨σ, hσ, 0, fun Vx H n D K _ _ _ hS => ⟨∅, empty_subset _, by simp, ?_⟩⟩
  simp only [card_empty, Nat.cast_zero, mul_zero, neg_zero, Real.exp_zero, zero_mul, add_zero,
   sub_zero]
  exact hS.sz
 | succ T ih =>
  intro σ hσ
  obtain ⟨δ1, hδ1, D1, hIH⟩ := ih (σ / 2) (by positivity)
  obtain ⟨ρ2, hρ2, hmc⟩ := mean_cont ε δ1 hδ1
  have hE1 : 0 < Real.exp (-ε) := Real.exp_pos _
  have hEr : 0 < Real.exp (-(ε * (r - 1))) := Real.exp_pos _
  set lam := δ1 * Real.exp (-(ε * (r - 1))) with hlam
  have hlam0 : 0 < lam := mul_pos hδ1 hEr
  set η := δ1 * Real.exp (-ε) / 16 * lam ^ 2 with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨ρ, hρ, hFs⟩ := Fz_small r ε η hη0
  set θ := ρ / 2 with hθ
  have hθ0 : 0 < θ := by positivity
  have hrR : (2 : ℝ) ≤ r := by exact_mod_cast hr2
  set c := δ1 * Real.exp (-ε) / (8 * (1 + r * |Kmax| / θ)) with hc
  have hc0 : 0 < c := by positivity
  set δ := min (min (ρ / 2) (ρ2 / 2)) (min 1 c) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδρ : δ < ρ := by
   have : δ ≤ ρ / 2 := (min_le_left _ _).trans (min_le_left _ _)
   linarith
  have hδρ2 : δ < ρ2 := by
   have : δ ≤ ρ2 / 2 := (min_le_left _ _).trans (min_le_right _ _)
   linarith
  have hδ1' : δ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hδc : δ ≤ c := (min_le_right _ _).trans (min_le_right _ _)
  set ζ := δ1 * Real.exp (-ε) / 2 with hζ
  have hζ0 : 0 < ζ := by positivity
  refine ⟨δ, hδ0, max (max (max ε (2 * r * ε ^ 2)) (max (16 * (1 + ε) / ζ ^ 2) (2 / ρ)))
   (D1 * Real.exp (ε * (r - 1))), ?_⟩
  intro Vx H n D K hK hKm hD hS
  have hεD : ε ≤ D := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hD))
  have hD0 : 0 < D := lt_of_lt_of_le hε hεD
  have hDr : 2 * r * ε ^ 2 ≤ D :=
   le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hD))
  have hDm : 16 * (1 + ε) / ζ ^ 2 ≤ D :=
   le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hD))
  have hDρ : 2 / ρ ≤ D :=
   le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hD))
  have hDD1 : D1 * Real.exp (ε * (r - 1)) ≤ D := le_trans (le_max_right _ _) hD
  have hn : 0 ≤ n := by have := hS.Dn; linarith
  have hexp1 : 1 ≤ Real.exp (ε * (r - 1) * ((T + 1 : ℕ) : ℝ)) := by
   apply Real.one_le_exp; have : (0 : ℝ) ≤ r - 1 := by linarith
   positivity
  have hKK : K ≤ Kmax := by
   have := mul_le_mul_of_nonneg_left hexp1 hK.le
   linarith
  have hKa : K ≤ |Kmax| := hKK.trans (le_abs_self _)
  have hFz : ∀ a, |a - 1| ≤ δ → Fz r ε (a, δ, θ, 1 / D, 1 / D) < η := by
   intro a ha
   have hiD : 1 / D ≤ ρ / 2 := by
    rw [div_le_iff₀ hD0]; rw [div_le_iff₀ hρ] at hDρ; linarith
   have hiD0 : 0 < 1 / D := by positivity
   refine hFs a δ θ (1 / D) (1 / D) (lt_of_le_of_lt ha hδρ) ?_ ?_ ?_ ?_
   · rw [abs_of_pos hδ0]; exact hδρ
   · rw [abs_of_pos hθ0]; linarith
   · rw [abs_of_pos hiD0]; linarith
   · rw [abs_of_pos hiD0]; linarith
  have hL1 : 0 ≤ 1 - r * ((1 + δ) * D) * (ε / D) ^ 2 := by
   have hid : r * ((1 + δ) * D) * (ε / D) ^ 2 = r * (1 + δ) * ε ^ 2 / D := by
    field_simp
   rw [hid, sub_nonneg, div_le_one hD0]
   have : (r : ℝ) * (1 + δ) * ε ^ 2 ≤ 2 * r * ε ^ 2 := by
    have : (0 : ℝ) ≤ r * ε ^ 2 := by positivity
    nlinarith
   linarith
  have hm1 : 16 * (1 + ε) ≤ (δ1 * Real.exp (-ε) / 2) ^ 2 * D := by
   rw [div_le_iff₀ (by positivity)] at hDm; rw [← hζ]; linarith
  have hm2 : δ * (1 + r * K / θ) + 2 * (η / (δ1 * Real.exp (-(ε * (r - 1)))) ^ 2) ≤
    δ1 * Real.exp (-ε) / 4 := by
   have h1 : 2 * (η / (δ1 * Real.exp (-(ε * (r - 1)))) ^ 2) = δ1 * Real.exp (-ε) / 8 := by
    rw [← hlam, hη]; field_simp; ring
   have h2 : δ * (1 + r * K / θ) ≤ δ1 * Real.exp (-ε) / 8 := by
    have hpos : 0 < 8 * (1 + r * |Kmax| / θ) := by positivity
    have h3 : δ * (1 + r * K / θ) ≤ c * (1 + r * |Kmax| / θ) := by
     apply mul_le_mul hδc _ (by positivity) hc0.le
     have : r * K / θ ≤ r * |Kmax| / θ :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hKa (Nat.cast_nonneg r)) hθ0.le
     linarith
    have h4 : c * (1 + r * |Kmax| / θ) = δ1 * Real.exp (-ε) / 8 := by
     rw [hc]; field_simp
    linarith
   linarith
  have hmean := hmc δ hδ0.le hδρ2
  obtain ⟨S, hSH, hS', hw⟩ := round r hr2 Vx H hS hD0 hK hε hεD hθ0 hη0.le hδ1 hδ0.le hδ1' hFz
   hL1 hm1 hm2 hmean
  have hK' : 0 < K * Real.exp (ε * (r - 1)) := mul_pos hK (Real.exp_pos _)
  have hKm' : K * Real.exp (ε * (r - 1)) * Real.exp (ε * (r - 1) * T) ≤ Kmax := by
   have : K * Real.exp (ε * (r - 1)) * Real.exp (ε * (r - 1) * T) =
     K * Real.exp (ε * (r - 1) * ((T + 1 : ℕ) : ℝ)) := by
    rw [mul_assoc, ← Real.exp_add]; push_cast; ring_nf
   rw [this]; exact hKm
  have hD1' : D1 ≤ D * Real.exp (-(ε * (r - 1))) := by
   have : D1 = D1 * Real.exp (ε * (r - 1)) * Real.exp (-(ε * (r - 1))) := by
    rw [mul_assoc, ← Real.exp_add]; simp
   rw [this]; exact mul_le_mul_of_nonneg_right hDD1 hEr.le
  obtain ⟨M', hM'H, hM'd, hM'b⟩ := hIH (surv Vx S) (H.filter fun e => e ⊆ surv Vx S)
   (n * Real.exp (-ε)) (D * Real.exp (-(ε * (r - 1)))) (K * Real.exp (ε * (r - 1))) hK' hKm' hD1' hS'
  have hM'sub : ∀ f ∈ M', f ⊆ surv Vx S := fun f hf => (mem_filter.mp (hM'H hf)).2
  have hdisjIM : Disjoint (iso S) M' := by
   rw [Finset.disjoint_left]
   intro e he heM
   have h1 := iso_edges_out Vx S he
   have h2 := hM'sub e heM
   have h3 : e = ∅ := by
    rw [← Finset.disjoint_self_iff_empty]
    exact Disjoint.mono_right h2 h1
   have h4 := hS.card e (hSH (iso_subset S he))
   rw [h3, card_empty] at h4; omega
  refine ⟨iso S ∪ M', union_subset ((iso_subset S).trans hSH)
   (hM'H.trans (filter_subset _ _)), ?_, ?_⟩
  · intro e he f hf hef
    rcases mem_union.mp he with he | he <;> rcases mem_union.mp hf with hf | hf
    · exact iso_disj S he hf hef
    · exact Disjoint.mono_right (hM'sub f hf) (iso_edges_out Vx S he)
    · exact (Disjoint.mono_right (hM'sub e he) (iso_edges_out Vx S hf)).symm
    · exact hM'd e he f hf hef
  · rw [card_union_of_disjoint hdisjIM]
    push_cast
    have hKsq : K ^ 2 ≤ Kmax ^ 2 := pow_le_pow_left₀ hK.le hKK 2
    have hwK : (r : ℝ) * (8 * ε ^ 2 * K ^ 2 * n) ≤ 8 * r * ε ^ 2 * Kmax ^ 2 * n := by
     have : (r : ℝ) * (8 * ε ^ 2 * K ^ 2 * n) = 8 * r * ε ^ 2 * n * K ^ 2 := by ring
     rw [this]
     have : 8 * r * ε ^ 2 * Kmax ^ 2 * n = 8 * r * ε ^ 2 * n * Kmax ^ 2 := by ring
     rw [this]
     exact mul_le_mul_of_nonneg_left hKsq (by positivity)
    have hexpT : Real.exp (-(ε * ((T : ℝ) + 1))) = Real.exp (-(ε * T)) * Real.exp (-ε) := by
     rw [← Real.exp_add]; ring_nf
    rw [hexpT]
    have hE1le : Real.exp (-ε) ≤ 1 := by
     rw [Real.exp_le_one_iff]; linarith
    have hw0 : 0 ≤ (T : ℝ) * (8 * r * ε ^ 2 * Kmax ^ 2) + σ / 2 := by positivity
    have hX : ((T : ℝ) * (8 * r * ε ^ 2 * Kmax ^ 2) + σ / 2) * (n * Real.exp (-ε)) ≤
      ((T : ℝ) * (8 * r * ε ^ 2 * Kmax ^ 2) + σ / 2) * n := by
     apply mul_le_mul_of_nonneg_left _ hw0
     nlinarith
    have hM'b' : (#(surv Vx S) : ℝ) - r * #M' ≤
      Real.exp (-(ε * T)) * Real.exp (-ε) * n +
       ((T : ℝ) * (8 * r * ε ^ 2 * Kmax ^ 2) + σ / 2) * (n * Real.exp (-ε)) := by
     have : (Real.exp (-(ε * T)) + T * (8 * r * ε ^ 2 * Kmax ^ 2) + σ / 2) * (n * Real.exp (-ε)) =
       Real.exp (-(ε * T)) * Real.exp (-ε) * n +
        ((T : ℝ) * (8 * r * ε ^ 2 * Kmax ^ 2) + σ / 2) * (n * Real.exp (-ε)) := by ring
     rw [← this]; exact hM'b
    nlinarith
end DPNibble
namespace DPNibble
open Finset DPChernoff
variable {α : Type*} [DecidableEq α]
set_option maxHeartbeats 4000000 in
theorem pippenger (r : ℕ) (hr2 : 2 ≤ r) {μ : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1) :
  ∃ β > 0, ∃ D0 : ℝ, ∀ (Vx : Finset α) (H : Finset (Finset α)) (D : ℝ), D0 ≤ D →
   (∀ e ∈ H, e ⊆ Vx) → (∀ e ∈ H, #e = r) →
   (∀ x y, x ≠ y → #(H.filter fun e => x ∈ e ∧ y ∈ e) ≤ 1) →
   (∀ x ∈ Vx, (1 - β) * D ≤ (#(H.filter fun f => x ∈ f) : ℝ) ∧
    (#(H.filter fun f => x ∈ f) : ℝ) ≤ (1 + β) * D) →
   D ≤ 2 * #Vx →
   ∃ M ⊆ H, (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) ∧ (#Vx : ℝ) - r * #M ≤ μ * #Vx := by
 have h3μ : 1 < 3 / μ := by rw [lt_div_iff₀ hμ]; linarith
 set L := Real.log (3 / μ) with hL
 have hL0 : 0 < L := Real.log_pos h3μ
 have hrR : (2 : ℝ) ≤ r := by exact_mod_cast hr2
 set Kmax := 2 * Real.exp ((r - 1) * L) with hKmax
 set T : ℕ := ⌈24 * r * L ^ 2 * Kmax ^ 2 / μ⌉₊ + 1 with hT
 have hT0 : (0 : ℝ) < T := by rw [hT]; positivity
 have hTge : 24 * r * L ^ 2 * Kmax ^ 2 / μ ≤ T := by
  rw [hT]; push_cast
  have := Nat.le_ceil (24 * r * L ^ 2 * Kmax ^ 2 / μ)
  linarith
 set ε := L / T with hε
 have hε0 : 0 < ε := div_pos hL0 hT0
 have hεT : ε * T = L := by rw [hε]; field_simp
 obtain ⟨δ, hδ, D0, hit⟩ := iterate (α := α) r hr2 hε0 Kmax T (μ / 3) (by positivity)
 refine ⟨min δ 1, by positivity, max D0 1, ?_⟩
 intro Vx H D hD hsub hcard hcod hdeg hDn
 have hD0 : D0 ≤ D := le_trans (le_max_left _ _) hD
 have hDpos : 0 < D := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hD)
 have hβδ : min δ 1 ≤ δ := min_le_left _ _
 have hβ1 : min δ 1 ≤ 1 := min_le_right _ _
 have hβ0 : 0 < min δ 1 := by positivity
 have hSt : St r Vx H (#Vx) D δ (1 + min δ 1) := by
  refine ⟨hsub, hcard, hcod, fun x hx => (hdeg x hx).2, ?_, ?_, by linarith⟩
  · have : (0 : ℝ) ≤ #Vx := Nat.cast_nonneg _
    nlinarith
  · have hempty : (Vx.filter fun x => ¬ ((1 - δ) * D ≤ (#(H.filter fun f => x ∈ f) : ℝ) ∧
      (#(H.filter fun f => x ∈ f) : ℝ) ≤ (1 + δ) * D)) = ∅ := by
     rw [filter_eq_empty_iff]
     intro x hx hno
     apply hno
     obtain ⟨h1, h2⟩ := hdeg x hx
     constructor
     · nlinarith
     · nlinarith
    rw [hempty, card_empty, Nat.cast_zero]
    positivity
 have hKm : (1 + min δ 1) * Real.exp (ε * (r - 1) * T) ≤ Kmax := by
  have : ε * (r - 1) * T = (r - 1) * L := by rw [← hεT]; ring
  rw [this, hKmax]
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
 obtain ⟨M, hMH, hMd, hMb⟩ := hit Vx H (#Vx) D (1 + min δ 1) (by positivity) hKm hD0 hSt
 refine ⟨M, hMH, hMd, hMb.trans ?_⟩
 have he : Real.exp (-(ε * T)) = μ / 3 := by
  rw [hεT, hL, Real.exp_neg, Real.exp_log (by positivity)]; field_simp
 have hw : (T : ℝ) * (8 * r * ε ^ 2 * Kmax ^ 2) ≤ μ / 3 := by
  have hid : (T : ℝ) * (8 * r * ε ^ 2 * Kmax ^ 2) = 8 * r * L ^ 2 * Kmax ^ 2 / T := by
   rw [hε]; field_simp
  rw [hid, div_le_iff₀ hT0]
  rw [div_le_iff₀ hμ] at hTge
  nlinarith
 rw [he]
 have : (0 : ℝ) ≤ #Vx := Nat.cast_nonneg _
 nlinarith
end DPNibble
namespace DPStar
open Finset
variable {α : Type*} [DecidableEq α]
def edgeS (e : Finset α) (c : ℕ) : Finset (Finset α ⊕ (α × ℕ)) :=
 insert (Sum.inl e) (e.image fun v => Sum.inr (v, c))
lemma inl_mem_edgeS {e e' : Finset α} {c : ℕ} : Sum.inl e' ∈ edgeS e c ↔ e' = e := by
 simp [edgeS]
lemma inr_mem_edgeS {e : Finset α} {v : α} {c c' : ℕ} :
  Sum.inr (v, c') ∈ edgeS e c ↔ v ∈ e ∧ c' = c := by
 simp only [edgeS, mem_insert, reduceCtorEq, false_or, mem_image, Sum.inr.injEq, Prod.mk.injEq]
 constructor
 · rintro ⟨a, ha, rfl, rfl⟩; exact ⟨ha, rfl⟩
 · rintro ⟨h, rfl⟩; exact ⟨v, h, rfl, rfl⟩
lemma card_edgeS (e : Finset α) (c : ℕ) : #(edgeS e c) = #e + 1 := by
 unfold edgeS
 rw [card_insert_of_notMem (by simp), card_image_of_injective _ (fun a b h => by simpa using h)]
lemma edgeS_inj {e e' : Finset α} {c c' : ℕ} (he : e.Nonempty) (h : edgeS e c = edgeS e' c') :
  e = e' ∧ c = c' := by
 have h1 : Sum.inl e ∈ edgeS e' c' := by rw [← h]; exact mem_insert_self _ _
 have hee : e = e' := inl_mem_edgeS.mp h1
 refine ⟨hee, ?_⟩
 obtain ⟨v, hv⟩ := he
 have h2 : Sum.inr (v, c) ∈ edgeS e' c' := by rw [← h]; exact inr_mem_edgeS.mpr ⟨hv, rfl⟩
 exact (inr_mem_edgeS.mp h2).2
def Hs (H : Finset (Finset α)) (K : ℕ) : Finset (Finset (Finset α ⊕ (α × ℕ))) :=
 (H ×ˢ range K).image fun p => edgeS p.1 p.2
def Vs (V : Finset α) (H : Finset (Finset α)) (K : ℕ) : Finset (Finset α ⊕ (α × ℕ)) :=
 H.image Sum.inl ∪ (V ×ˢ range K).image Sum.inr
lemma card_Vs (V : Finset α) (H : Finset (Finset α)) (K : ℕ) : #(Vs V H K) = #H + #V * K := by
 unfold Vs
 rw [card_union_of_disjoint, card_image_of_injective _ Sum.inl_injective,
  card_image_of_injective _ Sum.inr_injective, card_product, card_range]
 rw [Finset.disjoint_left]
 intro x h1 h2
 simp only [mem_image] at h1 h2
 obtain ⟨_, _, rfl⟩ := h1
 obtain ⟨_, _, h⟩ := h2
 cases h
lemma injOn_edgeS (H : Finset (Finset α)) (K : ℕ) (hne : ∀ e ∈ H, e.Nonempty) :
  Set.InjOn (fun p : Finset α × ℕ => edgeS p.1 p.2) ↑(H ×ˢ range K) := by
 intro p hp q _ h
 have hp1 : p.1 ∈ H := (mem_product.mp (mem_coe.mp hp)).1
 obtain ⟨h1, h2⟩ := edgeS_inj (hne _ hp1) h
 exact Prod.ext h1 h2
lemma Hs_sub (V : Finset α) (H : Finset (Finset α)) (K : ℕ) (hH : ∀ e ∈ H, e ⊆ V) :
  ∀ f ∈ Hs H K, f ⊆ Vs V H K := by
 intro f hf
 simp only [Hs, mem_image, mem_product] at hf
 obtain ⟨⟨e, c⟩, ⟨he, hc⟩, rfl⟩ := hf
 intro x hx
 simp only [edgeS, mem_insert, mem_image] at hx
 rcases hx with rfl | ⟨v, hv, rfl⟩
 · exact mem_union_left _ (mem_image_of_mem _ he)
 · exact mem_union_right _ (mem_image_of_mem _ (mem_product.mpr ⟨hH e he hv, hc⟩))
lemma Hs_card (H : Finset (Finset α)) (K r : ℕ) (hr : ∀ e ∈ H, #e = r) :
  ∀ f ∈ Hs H K, #f = r + 1 := by
 intro f hf
 simp only [Hs, mem_image, mem_product] at hf
 obtain ⟨⟨e, c⟩, ⟨he, _⟩, rfl⟩ := hf
 rw [card_edgeS, hr e he]
lemma Hs_filter_card (H : Finset (Finset α)) (K : ℕ) (hne : ∀ e ∈ H, e.Nonempty)
  (P : Finset (Finset α ⊕ (α × ℕ)) → Prop) [DecidablePred P] :
  #((Hs H K).filter P) = #((H ×ˢ range K).filter fun p => P (edgeS p.1 p.2)) := by
 unfold Hs
 rw [filter_image, card_image_of_injOn]
 exact (injOn_edgeS H K hne).mono (by intro p hp; exact filter_subset _ _ (mem_coe.mp hp))
lemma deg_inl (H : Finset (Finset α)) (K : ℕ) (hne : ∀ e ∈ H, e.Nonempty) (e : Finset α)
  (he : e ∈ H) : #((Hs H K).filter fun f => Sum.inl e ∈ f) = K := by
 rw [Hs_filter_card H K hne]
 have : ((H ×ˢ range K).filter fun p => Sum.inl e ∈ edgeS p.1 p.2) = {e} ×ˢ range K := by
  ext ⟨e', c⟩
  simp only [mem_filter, mem_product, mem_singleton, inl_mem_edgeS]
  constructor
  · rintro ⟨⟨_, hc⟩, h⟩; exact ⟨h.symm, hc⟩
  · rintro ⟨rfl, hc⟩; exact ⟨⟨he, hc⟩, rfl⟩
 rw [this, card_product, card_singleton, card_range, one_mul]
lemma deg_inr (H : Finset (Finset α)) (K : ℕ) (hne : ∀ e ∈ H, e.Nonempty) (v : α) (c : ℕ)
  (hc : c < K) : #((Hs H K).filter fun f => Sum.inr (v, c) ∈ f) = #(H.filter fun f => v ∈ f) := by
 rw [Hs_filter_card H K hne]
 have : ((H ×ˢ range K).filter fun p => Sum.inr (v, c) ∈ edgeS p.1 p.2) =
   (H.filter fun f => v ∈ f) ×ˢ {c} := by
  ext ⟨e', c'⟩
  simp only [mem_filter, mem_product, mem_range, mem_singleton, inr_mem_edgeS]
  constructor
  · rintro ⟨⟨h1, _⟩, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3.symm⟩
  · rintro ⟨⟨h1, h2⟩, rfl⟩; exact ⟨⟨h1, hc⟩, h2, rfl⟩
 rw [this, card_product, card_singleton, mul_one]
lemma cod_Hs (H : Finset (Finset α)) (K : ℕ) (hne : ∀ e ∈ H, e.Nonempty)
  (hcod : ∀ x y, x ≠ y → #(H.filter fun e => x ∈ e ∧ y ∈ e) ≤ 1) :
  ∀ x y, x ≠ y → #((Hs H K).filter fun f => x ∈ f ∧ y ∈ f) ≤ 1 := by
 intro x y hxy
 rw [Hs_filter_card H K hne, card_le_one]
 rintro ⟨e1, c1⟩ h1 ⟨e2, c2⟩ h2
 simp only [mem_filter, mem_product] at h1 h2
 obtain ⟨⟨he1, _⟩, hx1, hy1⟩ := h1
 obtain ⟨⟨he2, _⟩, hx2, hy2⟩ := h2
 rcases x with e | ⟨v, c⟩ <;> rcases y with e' | ⟨w, c'⟩
 · rw [inl_mem_edgeS] at hx1 hy1
   exact absurd (by rw [hx1, hy1]) hxy
 · rw [inl_mem_edgeS] at hx1 hx2
   rw [inr_mem_edgeS] at hy1 hy2
   rw [← hx1, ← hx2, ← hy1.2, ← hy2.2]
 · rw [inl_mem_edgeS] at hy1 hy2
   rw [inr_mem_edgeS] at hx1 hx2
   rw [← hy1, ← hy2, ← hx1.2, ← hx2.2]
 · rw [inr_mem_edgeS] at hx1 hx2 hy1 hy2
   have hcc : c1 = c2 := by rw [← hx1.2, ← hx2.2]
   have hvw : v ≠ w := by
    intro hvw; apply hxy
    rw [hvw, hx1.2, ← hy1.2]
   have h := card_le_one.mp (hcod v w hvw) e1 (mem_filter.mpr ⟨he1, hx1.1, hy1.1⟩) e2
    (mem_filter.mpr ⟨he2, hx2.1, hy2.1⟩)
   rw [h, hcc]
end DPStar
namespace DPStar
open Finset
variable {α : Type*} [DecidableEq α]
lemma matching_card_le (V : Finset α) (M : Finset (Finset α)) (r : ℕ) (hsub : ∀ e ∈ M, e ⊆ V)
  (hr : ∀ e ∈ M, #e = r) (hd : ∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) : r * #M ≤ #V := by
 have hpd : (M : Set (Finset α)).PairwiseDisjoint id := fun e he f hf hef => hd e he f hf hef
 have h1 := card_biUnion hpd
 have h2 : M.biUnion id ⊆ V := biUnion_subset.mpr fun e he => hsub e he
 have h3 : ∑ e ∈ M, #(id e) = r * #M := by
  rw [sum_congr rfl (fun e he => (show #(id e) = r from hr e he)), sum_const, smul_eq_mul, mul_comm]
 rw [← h3, ← h1]
 exact card_le_card h2
set_option maxHeartbeats 8000000 in
theorem matchings (r : ℕ) (hr2 : 2 ≤ r) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
  ∃ β > 0, ∃ t0 : ℝ, ∀ (V : Finset α) (H : Finset (Finset α)) (t : ℝ), t0 ≤ t → V.Nonempty →
   (∀ e ∈ H, e ⊆ V) → (∀ e ∈ H, #e = r) →
   (∀ x y, x ≠ y → #(H.filter fun e => x ∈ e ∧ y ∈ e) ≤ 1) →
   (∀ v ∈ V, (1 - β) * t ≤ (#(H.filter fun f => v ∈ f) : ℝ) ∧
    (#(H.filter fun f => v ∈ f) : ℝ) ≤ (1 + β) * t) →
   ∃ (K : ℕ) (Mc : ℕ → Finset (Finset α)) (G : Finset ℕ), G ⊆ range K ∧ (∀ c, Mc c ⊆ H) ∧
    (∀ c, ∀ e ∈ Mc c, ∀ f ∈ Mc c, e ≠ f → Disjoint e f) ∧
    (∀ c c', c ≠ c' → Disjoint (Mc c) (Mc c')) ∧ (1 - η) * t ≤ #G ∧ (K : ℝ) ≤ t ∧
    ∀ c ∈ G, (#V : ℝ) - r * #(Mc c) ≤ η * #V := by
 set μ := η ^ 2 / 6 with hμ
 have hμ0 : 0 < μ := by positivity
 have hμ1 : μ ≤ 1 := by rw [hμ]; nlinarith
 obtain ⟨β, hβ, D0, hpip⟩ := DPNibble.pippenger (α := Finset α ⊕ (α × ℕ)) (r + 1) (by omega)
  hμ0 hμ1
 refine ⟨min β (1 / 2), by positivity, max (max D0 (2 / β)) (max 2 (2 / η)), ?_⟩
 intro V H t ht hV hsub hcard hcod hdeg
 have htD0 : D0 ≤ t := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) ht)
 have htβ : 2 / β ≤ t := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) ht)
 have ht2 : 2 ≤ t := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) ht)
 have htη : 2 / η ≤ t := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) ht)
 have ht0 : 0 < t := by linarith
 have hβt : 1 ≤ β * t := by
  rw [div_le_iff₀ hβ] at htβ; linarith
 have hb0 : min β (1 / 2) ≤ β := min_le_left _ _
 have hb1 : min β (1 / 2) ≤ 1 / 2 := min_le_right _ _
 set K := ⌊t⌋₊ with hK
 have hK1 : (K : ℝ) ≤ t := Nat.floor_le ht0.le
 have hK2 : t - 1 < K := by have := Nat.lt_floor_add_one t; linarith
 have hne : ∀ e ∈ H, e.Nonempty := by
  intro e he; rw [← card_pos, hcard e he]; omega
 have hVn : (1 : ℝ) ≤ #V := by exact_mod_cast card_pos.mpr hV
 have hdegS : ∀ x ∈ Vs V H K, (1 - β) * t ≤ (#((Hs H K).filter fun f => x ∈ f) : ℝ) ∧
   (#((Hs H K).filter fun f => x ∈ f) : ℝ) ≤ (1 + β) * t := by
  intro x hx
  simp only [Vs, mem_union, mem_image, mem_product, mem_range] at hx
  rcases hx with ⟨e, he, rfl⟩ | ⟨⟨v, c⟩, ⟨hv, hc⟩, rfl⟩
  · rw [deg_inl H K hne e he]
    constructor <;> nlinarith
  · rw [deg_inr H K hne v c hc]
    obtain ⟨h1, h2⟩ := hdeg v hv
    constructor <;> nlinarith
 have hcVs : (#(Vs V H K) : ℝ) = #H + #V * K := by rw [card_Vs]; push_cast; ring
 have hDn : t ≤ 2 * (#(Vs V H K) : ℝ) := by
  rw [hcVs]
  have : (0 : ℝ) ≤ #H := Nat.cast_nonneg _
  nlinarith
 obtain ⟨Ms, hMsH, hMsd, hMsb⟩ := hpip (Vs V H K) (Hs H K) t htD0 (Hs_sub V H K hsub)
  (Hs_card H K r hcard) (cod_Hs H K hne hcod) hdegS hDn
 set Mc : ℕ → Finset (Finset α) := fun c => H.filter fun e => edgeS e c ∈ Ms with hMc
 have hMcH : ∀ c, Mc c ⊆ H := fun c => filter_subset _ _
 have hMcd : ∀ c, ∀ e ∈ Mc c, ∀ f ∈ Mc c, e ≠ f → Disjoint e f := by
  intro c e he f hf hef
  obtain ⟨heH, heM⟩ := mem_filter.mp he
  obtain ⟨hfH, hfM⟩ := mem_filter.mp hf
  have hne' : edgeS e c ≠ edgeS f c := fun h => hef (edgeS_inj (hne e heH) h).1
  have hd := hMsd _ heM _ hfM hne'
  rw [Finset.disjoint_left]
  intro v hve hvf
  exact Finset.disjoint_left.mp hd (inr_mem_edgeS.mpr ⟨hve, rfl⟩) (inr_mem_edgeS.mpr ⟨hvf, rfl⟩)
 have hMcD : ∀ c c', c ≠ c' → Disjoint (Mc c) (Mc c') := by
  intro c c' hcc
  rw [Finset.disjoint_left]
  intro e he he'
  obtain ⟨heH, heM⟩ := mem_filter.mp he
  obtain ⟨_, heM'⟩ := mem_filter.mp he'
  have hne' : edgeS e c ≠ edgeS e c' := fun h => hcc (edgeS_inj (hne e heH) h).2
  have hd := hMsd _ heM _ heM' hne'
  exact Finset.disjoint_left.mp hd (mem_insert_self _ _) (mem_insert_self _ _)
 have hMsP : #Ms = ∑ c ∈ range K, #(Mc c) := by
  have h1 : #Ms = #((Hs H K).filter fun f => f ∈ Ms) := by
   rw [filter_mem_eq_inter, inter_eq_right.mpr hMsH]
  rw [h1, Hs_filter_card H K hne, card_filter, sum_product, sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [card_filter]
 have hMsH' : #Ms ≤ #H := by
  rw [hMsP]
  have hpd : ((range K : Finset ℕ) : Set ℕ).PairwiseDisjoint Mc := fun c _ c' _ h => hMcD c c' h
  rw [← card_biUnion hpd]
  exact card_le_card (biUnion_subset.mpr fun c _ => hMcH c)
 have hrH : r * #H ≤ ∑ v ∈ V, #(H.filter fun f => v ∈ f) := by
  rw [DPNibble.sum_deg_eq H V]
  rw [sum_congr rfl (fun f hf => by rw [inter_eq_left.mpr (hsub f hf), hcard f hf]), sum_const,
   smul_eq_mul, mul_comm]
 have hHt : (#H : ℝ) ≤ #V * t := by
  have h1 : ((r * #H : ℕ) : ℝ) ≤ ((∑ v ∈ V, #(H.filter fun f => v ∈ f) : ℕ) : ℝ) := by
   exact_mod_cast hrH
  push_cast at h1
  have h2 : ∑ v ∈ V, (#(H.filter fun f => v ∈ f) : ℝ) ≤ ∑ _v ∈ V, (1 + min β (1 / 2)) * t :=
   sum_le_sum fun v hv => (hdeg v hv).2
  rw [sum_const, nsmul_eq_mul] at h2
  have hrR : (2 : ℝ) ≤ r := by exact_mod_cast hr2
  have : (0 : ℝ) ≤ #H := Nat.cast_nonneg _
  have h3 : (1 + min β (1 / 2)) * t ≤ 3 / 2 * t := by nlinarith
  have h4 : (#V : ℝ) * ((1 + min β (1 / 2)) * t) ≤ #V * (3 / 2 * t) :=
   mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
  have h5 : 2 * (#H : ℝ) ≤ r * #H := mul_le_mul_of_nonneg_right hrR this
  have h6 : (0 : ℝ) ≤ #V * t := by positivity
  linarith
 have hcov : (#V : ℝ) * K - r * #Ms ≤ 3 * μ * K * #V := by
  have h1 := hMsb
  rw [hcVs] at h1
  have h2 : (#Ms : ℝ) ≤ #H := by exact_mod_cast hMsH'
  have h3 : (#H : ℝ) ≤ 2 * K * #V := by nlinarith
  push_cast at h1
  nlinarith
 have hnn : ∀ c, r * #(Mc c) ≤ #V := fun c =>
  matching_card_le V (Mc c) r (fun e he => hsub e (hMcH c he)) (fun e he => hcard e (hMcH c he))
   (hMcd c)
 set G := (range K).filter fun c => (#V : ℝ) - r * #(Mc c) ≤ η * #V with hG
 set B := (range K).filter fun c => ¬ ((#V : ℝ) - r * #(Mc c) ≤ η * #V) with hB
 have hGB : #G + #B = K := by
  rw [hG, hB, card_filter_add_card_filter_not, card_range]
 have hBsum : (#B : ℝ) * (η * #V) ≤ 3 * μ * K * #V := by
  have h1 : (#B : ℝ) * (η * #V) ≤ ∑ c ∈ B, ((#V : ℝ) - r * #(Mc c)) := by
   rw [← nsmul_eq_mul, ← sum_const]
   exact sum_le_sum fun c hc => (lt_of_not_ge (mem_filter.mp hc).2).le
  have h2 : ∑ c ∈ B, ((#V : ℝ) - r * #(Mc c)) ≤ ∑ c ∈ range K, ((#V : ℝ) - r * #(Mc c)) := by
   refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun c _ _ => ?_
   have := hnn c
   have h' : ((r * #(Mc c) : ℕ) : ℝ) ≤ (#V : ℝ) := by exact_mod_cast this
   push_cast at h'; linarith
  have h3 : ∑ c ∈ range K, ((#V : ℝ) - r * #(Mc c)) = (#V : ℝ) * K - r * #Ms := by
   rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum, hMsP]; push_cast; ring
  linarith
 have hB2 : (#B : ℝ) ≤ η * K / 2 := by
  have hVpos : (0 : ℝ) < #V := by linarith
  have h1 : (#B : ℝ) * η ≤ 3 * μ * K := by
   have := hBsum
   have h' : (#B : ℝ) * (η * #V) = (#B * η) * #V := by ring
   have h'' : 3 * μ * K * (#V : ℝ) = (3 * μ * K) * #V := by ring
   rw [h', h''] at this
   exact le_of_mul_le_mul_right this hVpos
  rw [hμ] at h1
  have h2 : (#B : ℝ) * η ≤ η * K / 2 * η := by nlinarith
  exact le_of_mul_le_mul_right h2 hη
 refine ⟨K, Mc, G, filter_subset _ _, hMcH, hMcd, hMcD, ?_, hK1, fun c hc => (mem_filter.mp hc).2⟩
 have hGR : (#G : ℝ) + #B = K := by exact_mod_cast hGB
 have hηt : 2 ≤ η * t := by rw [div_le_iff₀ hη] at htη; linarith
 nlinarith
end DPStar
namespace DPStar
open Finset DPChernoff
variable {α : Type*} [DecidableEq α]
set_option maxHeartbeats 4000000 in
theorem deg_conc (𝔅 : Finset (Finset α)) (V : Finset α) {p γ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
  (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (t₀ : ℕ) (ht : ∀ v ∈ V, #(𝔅.filter fun B => v ∈ B) = t₀) :
  ∑ 𝒮 ∈ 𝔅.powerset.filter (fun 𝒮 => ∃ v ∈ V, ¬ ((1 - γ) * (p * t₀) ≤ (#(𝒮.filter fun B => v ∈ B) : ℝ) ∧
    (#(𝒮.filter fun B => v ∈ B) : ℝ) ≤ (1 + γ) * (p * t₀))), wt 𝔅 p 𝒮 ≤
   #V * (Real.exp (-(γ ^ 2 * p * t₀ / 6)) + Real.exp (-(γ ^ 2 * p * t₀ / 4))) := by
 set ku := ⌈(1 + γ) * p * t₀⌉₊ with hku
 set kl := ⌊(1 - γ) * p * t₀⌋₊ with hkl
 set Q : α → Finset (Finset α) := fun v => 𝔅.filter fun B => v ∈ B with hQ
 set A : α → Finset (Finset (Finset α)) := fun v =>
  𝔅.powerset.filter (fun 𝒮 => ku ≤ #(𝒮 ∩ Q v)) ∪ 𝔅.powerset.filter (fun 𝒮 => #(𝒮 ∩ Q v) ≤ kl)
  with hA
 have hfq : ∀ 𝒮 ∈ 𝔅.powerset, ∀ v, 𝒮.filter (fun B => v ∈ B) = 𝒮 ∩ Q v := by
  intro 𝒮 h𝒮 v
  ext B
  simp only [mem_filter, mem_inter, hQ]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, mem_powerset.mp h𝒮 h1, h2⟩
  · rintro ⟨h1, _, h2⟩; exact ⟨h1, h2⟩
 have hsub : 𝔅.powerset.filter (fun 𝒮 => ∃ v ∈ V, ¬ ((1 - γ) * (p * t₀) ≤
   (#(𝒮.filter fun B => v ∈ B) : ℝ) ∧ (#(𝒮.filter fun B => v ∈ B) : ℝ) ≤ (1 + γ) * (p * t₀))) ⊆
   V.biUnion A := by
  intro 𝒮 h
  obtain ⟨h𝒮, v, hv, hbad⟩ := mem_filter.mp h
  refine mem_biUnion.mpr ⟨v, hv, ?_⟩
  rw [hfq 𝒮 h𝒮 v] at hbad
  by_cases hlo : (1 - γ) * (p * t₀) ≤ (#(𝒮 ∩ Q v) : ℝ)
  · have hhi : (1 + γ) * (p * t₀) < (#(𝒮 ∩ Q v) : ℝ) := lt_of_not_ge fun h' => hbad ⟨hlo, h'⟩
    refine mem_union_left _ (mem_filter.mpr ⟨h𝒮, ?_⟩)
    rw [hku, Nat.ceil_le]; rw [← mul_assoc] at hhi; exact hhi.le
  · push_neg at hlo
    refine mem_union_right _ (mem_filter.mpr ⟨h𝒮, ?_⟩)
    rw [hkl]; apply Nat.le_floor; rw [← mul_assoc] at hlo; exact hlo.le
 have hw : ∀ 𝒮, 0 ≤ wt 𝔅 p 𝒮 := wt_nonneg hp0 hp1
 refine (sum_le_sum_of_subset_of_nonneg hsub fun S _ _ => hw S).trans ?_
 refine (DPChernoff.sum_biUnion_le' V A (wt 𝔅 p) hw).trans ?_
 rw [← nsmul_eq_mul, ← sum_const]
 refine sum_le_sum fun v hv => ?_
 have hQv : Q v ⊆ 𝔅 := filter_subset _ _
 have hcQ : #(Q v) = t₀ := ht v hv
 have h1 := markov_upper 𝔅 (Q v) hQv hp0 hp1 (l := 1 + γ / 2) (by linarith) ku
 have h2 := tail_upper p γ #(Q v) ku hp0 hγ0 hγ1 (by rw [hcQ, hku]; exact Nat.le_ceil _)
 have h3 := markov_lower 𝔅 (Q v) hQv hp0 hp1 (l := 1 - γ / 2) (by linarith) (by linarith) kl
 have h4 := tail_lower p γ #(Q v) kl hp0 hp1 hγ0 hγ1 (by
  rw [hcQ, hkl]; apply Nat.floor_le; have : 0 ≤ 1 - γ := by linarith
  positivity)
 simp only [hcQ] at h1 h2 h3 h4
 have hU : ∑ S ∈ A v, wt 𝔅 p S ≤ ∑ S ∈ 𝔅.powerset.filter (fun 𝒮 => ku ≤ #(𝒮 ∩ Q v)), wt 𝔅 p S +
   ∑ S ∈ 𝔅.powerset.filter (fun 𝒮 => #(𝒮 ∩ Q v) ≤ kl), wt 𝔅 p S := by
  rw [hA, ← sum_union_inter]
  have : 0 ≤ ∑ S ∈ 𝔅.powerset.filter (fun 𝒮 => ku ≤ #(𝒮 ∩ Q v)) ∩
    𝔅.powerset.filter (fun 𝒮 => #(𝒮 ∩ Q v) ≤ kl), wt 𝔅 p S := sum_nonneg fun S _ => hw S
  linarith
 linarith
open Classical in
set_option maxHeartbeats 4000000 in
theorem lemma513 (C : ℕ) (hC : 2 ≤ C) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
  ∃ β > 0, β ≤ 1 ∧ ∃ t0 : ℝ, ∀ (V : Finset α) (𝔅 : Finset (Finset α)) (t₀ : ℕ) (p : ℝ),
   0 ≤ p → p ≤ 1 → t0 ≤ p * t₀ → V.Nonempty → (∀ B ∈ 𝔅, B ⊆ V) → (∀ B ∈ 𝔅, #B = C) →
   (∀ x y, x ≠ y → #(𝔅.filter fun B => x ∈ B ∧ y ∈ B) ≤ 1) →
   (∀ v ∈ V, #(𝔅.filter fun B => v ∈ B) = t₀) →
   ∑ 𝒮 ∈ 𝔅.powerset.filter (fun 𝒮 => ¬ ∃ (K : ℕ) (Mc : ℕ → Finset (Finset α)) (G : Finset ℕ),
     G ⊆ range K ∧ (∀ c, Mc c ⊆ 𝒮) ∧ (∀ c, ∀ e ∈ Mc c, ∀ f ∈ Mc c, e ≠ f → Disjoint e f) ∧
     (∀ c c', c ≠ c' → Disjoint (Mc c) (Mc c')) ∧ (1 - η) * (p * t₀) ≤ #G ∧
     (K : ℝ) ≤ p * t₀ ∧ ∀ c ∈ G, (#V : ℝ) - C * #(Mc c) ≤ η * #V), wt 𝔅 p 𝒮 ≤
    #V * (Real.exp (-(β ^ 2 * p * t₀ / 6)) + Real.exp (-(β ^ 2 * p * t₀ / 4))) := by
 obtain ⟨β, hβ, t0, hm⟩ := matchings (α := α) C hC hη hη1
 refine ⟨min β 1, by positivity, min_le_right _ _, t0, ?_⟩
 intro V 𝔅 t₀ p hp0 hp1 ht0 hV hsub hcard hcod hdeg
 have hγ0 : 0 ≤ min β 1 := by positivity
 have hγ1 : min β 1 ≤ 1 := min_le_right _ _
 refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ fun S _ _ => wt_nonneg hp0 hp1 S)
  (deg_conc 𝔅 V hp0 hp1 hγ0 hγ1 t₀ hdeg)
 intro 𝒮 h
 obtain ⟨h𝒮, hno⟩ := mem_filter.mp h
 refine mem_filter.mpr ⟨h𝒮, ?_⟩
 by_contra hall
 push_neg at hall
 apply hno
 have h𝒮' := mem_powerset.mp h𝒮
 obtain ⟨K, Mc, G, hG, hMc, hd, hD, hGc, hK, hcov⟩ := hm V 𝒮 (p * t₀) ht0 hV
  (fun B hB => hsub B (h𝒮' hB)) (fun B hB => hcard B (h𝒮' hB))
  (fun x y hxy => (card_le_card (filter_subset_filter _ h𝒮')).trans (hcod x y hxy))
  (fun v hv => by
   obtain ⟨h1, h2⟩ := hall v hv
   have hb : min β 1 ≤ β := min_le_left _ _
   have hpt : 0 ≤ p * t₀ := by positivity
   constructor <;> nlinarith)
 exact ⟨K, Mc, G, hG, hMc, hd, hD, hGc, hK, hcov⟩
end DPStar
namespace DPFinal
open Finset DPChernoff
def Q513 {α : Type*} [DecidableEq α] (C : ℕ) (η p : ℝ) (t₀ : ℕ) (V : Finset α)
  (𝒮 : Finset (Finset α)) : Prop :=
 ∃ (K : ℕ) (Mc : ℕ → Finset (Finset α)) (G : Finset ℕ),
  G ⊆ range K ∧ (∀ c, Mc c ⊆ 𝒮) ∧ (∀ c, ∀ e ∈ Mc c, ∀ f ∈ Mc c, e ≠ f → Disjoint e f) ∧
  (∀ c c', c ≠ c' → Disjoint (Mc c) (Mc c')) ∧ (1 - η) * (p * t₀) ≤ #G ∧
  (K : ℝ) ≤ p * t₀ ∧ ∀ c ∈ G, (#V : ℝ) - C * #(Mc c) ≤ η * #V
lemma wt_map {α β : Type*} [DecidableEq α] [DecidableEq β] (F : α ↪ β) (𝔅 𝒮 : Finset α) (p : ℝ) :
  wt (𝔅.map F) p (𝒮.map F) = wt 𝔅 p 𝒮 := by
 unfold wt
 rw [← Finset.map_sdiff, card_map, card_map]
lemma Q513_pull {N C : ℕ} {η p : ℝ} {t₀ : ℕ} (V : Finset (Fin N)) (𝒮 : Finset (Finset (Fin N)))
  (h : Q513 C η p t₀ (V.map Fin.valEmbedding)
   (𝒮.map (Finset.mapEmbedding Fin.valEmbedding).toEmbedding)) :
  Q513 C η p t₀ V 𝒮 := by
 set e : Fin N ↪ ℕ := Fin.valEmbedding with he
 set F : Finset (Fin N) ↪ Finset ℕ := (Finset.mapEmbedding e).toEmbedding with hF
 have hFB : ∀ B, F B = B.map e := fun B => rfl
 obtain ⟨K, Mc', G, hG, hMc', hd', hD', hGc, hK, hcov'⟩ := h
 refine ⟨K, fun c => 𝒮.filter (fun B => F B ∈ Mc' c), G, hG, fun c => filter_subset _ _,
  ?_, ?_, hGc, hK, ?_⟩
 · intro c B₁ h₁ B₂ h₂ hne
   have h1 := (mem_filter.mp h₁).2
   have h2 := (mem_filter.mp h₂).2
   have hne' : F B₁ ≠ F B₂ := fun h => hne (F.injective h)
   have := hd' c _ h1 _ h2 hne'
   rw [hFB, hFB, disjoint_map] at this
   exact this
 · intro c c' hcc
   refine Finset.disjoint_left.mpr fun B h₁ h₂ => ?_
   exact Finset.disjoint_left.mp (hD' c c' hcc) (mem_filter.mp h₁).2 (mem_filter.mp h₂).2
 · intro c hc
   have hcard : #(𝒮.filter (fun B => F B ∈ Mc' c)) = #(Mc' c) := by
    rw [← card_map F]
    congr 1
    ext B'
    simp only [mem_map, mem_filter]
    constructor
    · rintro ⟨B, ⟨-, hB⟩, rfl⟩
      exact hB
    · intro hB'
      obtain ⟨B, hB, rfl⟩ := mem_map.mp (hMc' c hB')
      exact ⟨B, ⟨hB, hB'⟩, rfl⟩
   have := hcov' c hc
   rw [card_map] at this
   rw [hcard]
   exact this
open Classical in
theorem lemma513_fin (C : ℕ) (hC : 2 ≤ C) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
  ∃ β > 0, β ≤ 1 ∧ ∃ t0 : ℝ, ∀ (N : ℕ) (V : Finset (Fin N)) (𝔅 : Finset (Finset (Fin N)))
   (t₀ : ℕ) (p : ℝ),
   0 ≤ p → p ≤ 1 → t0 ≤ p * t₀ → V.Nonempty → (∀ B ∈ 𝔅, B ⊆ V) → (∀ B ∈ 𝔅, #B = C) →
   (∀ x y, x ≠ y → #(𝔅.filter fun B => x ∈ B ∧ y ∈ B) ≤ 1) →
   (∀ v ∈ V, #(𝔅.filter fun B => v ∈ B) = t₀) →
   ∑ 𝒮 ∈ 𝔅.powerset.filter (fun 𝒮 => ¬ Q513 C η p t₀ V 𝒮), wt 𝔅 p 𝒮 ≤
    #V * (Real.exp (-(β ^ 2 * p * t₀ / 6)) + Real.exp (-(β ^ 2 * p * t₀ / 4))) := by
 obtain ⟨β, hβ, hβ1, t0, h⟩ := DPStar.lemma513 (α := ℕ) C hC hη hη1
 refine ⟨β, hβ, hβ1, t0, fun N V 𝔅 t₀ p hp0 hp1 ht hV hBV hBC hpair hdeg => ?_⟩
 set e : Fin N ↪ ℕ := Fin.valEmbedding with he
 set F : Finset (Fin N) ↪ Finset ℕ := (Finset.mapEmbedding e).toEmbedding with hF
 have hFB : ∀ B, F B = B.map e := fun B => rfl
 have key := h (V.map e) (𝔅.map F) t₀ p hp0 hp1 ht (hV.map) (by
   intro B' hB'
   obtain ⟨B, hB, rfl⟩ := mem_map.mp hB'
   rw [hFB]
   exact map_subset_map.mpr (hBV B hB))
  (by
   intro B' hB'
   obtain ⟨B, hB, rfl⟩ := mem_map.mp hB'
   rw [hFB, card_map]
   exact hBC B hB)
  (by
   intro x y hxy
   apply card_le_one.mpr
   intro B₁ h₁ B₂ h₂
   obtain ⟨h₁m, hx₁, hy₁⟩ := mem_filter.mp h₁
   obtain ⟨h₂m, hx₂, hy₂⟩ := mem_filter.mp h₂
   obtain ⟨D₁, hD₁, rfl⟩ := mem_map.mp h₁m
   obtain ⟨D₂, hD₂, rfl⟩ := mem_map.mp h₂m
   rw [hFB] at hx₁ hy₁ hx₂ hy₂
   obtain ⟨a, ha, rfl⟩ := mem_map.mp hx₁
   obtain ⟨b, hb, rfl⟩ := mem_map.mp hy₁
   have hab : a ≠ b := fun h => hxy (by rw [h])
   have ha2 : a ∈ D₂ := (mem_map' e).mp hx₂
   have hb2 : b ∈ D₂ := (mem_map' e).mp hy₂
   have := card_le_one.mp (hpair a b hab) D₁ (mem_filter.mpr ⟨hD₁, ha, hb⟩) D₂
    (mem_filter.mpr ⟨hD₂, ha2, hb2⟩)
   rw [this])
  (by
   intro v hv
   obtain ⟨a, ha, rfl⟩ := mem_map.mp hv
   rw [← hdeg a ha, ← card_map F]
   congr 1
   ext B'
   simp only [mem_filter, mem_map]
   constructor
   · rintro ⟨⟨B, hB, rfl⟩, hm⟩
     exact ⟨B, ⟨hB, (mem_map' e).mp (by rw [← hFB]; exact hm)⟩, rfl⟩
   · rintro ⟨B, ⟨hB, hm⟩, rfl⟩
     exact ⟨⟨B, hB, rfl⟩, by rw [hFB]; exact (mem_map' e).mpr hm⟩)
 refine le_trans ?_ (le_trans key (le_of_eq (by rw [card_map])))
 set G : Finset (Finset (Fin N)) ↪ Finset (Finset ℕ) := (Finset.mapEmbedding F).toEmbedding with hG
 have hGS : ∀ 𝒮, G 𝒮 = 𝒮.map F := fun 𝒮 => rfl
 calc ∑ 𝒮 ∈ 𝔅.powerset.filter (fun 𝒮 => ¬ Q513 C η p t₀ V 𝒮), wt 𝔅 p 𝒮
     = ∑ 𝒮 ∈ 𝔅.powerset.filter (fun 𝒮 => ¬ Q513 C η p t₀ V 𝒮), wt (𝔅.map F) p (G 𝒮) :=
       sum_congr rfl fun 𝒮 _ => by rw [hGS, wt_map]
   _ = ∑ 𝒮' ∈ (𝔅.powerset.filter (fun 𝒮 => ¬ Q513 C η p t₀ V 𝒮)).map G, wt (𝔅.map F) p 𝒮' :=
       (sum_map _ _ _).symm
   _ ≤ _ := by
       refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => wt_nonneg hp0 hp1 _
       intro 𝒮' h𝒮'
       obtain ⟨𝒮, h𝒮, rfl⟩ := mem_map.mp h𝒮'
       obtain ⟨h1, h2⟩ := mem_filter.mp h𝒮
       refine mem_filter.mpr ⟨?_, fun hQ => h2 (Q513_pull V 𝒮 hQ)⟩
       rw [hGS]
       exact mem_powerset.mpr (map_subset_map.mpr (mem_powerset.mp h1))
end DPFinal

open Classical in
theorem OMA.solution : OMA.R_Erdos559_erdos_559_variants_draganic_petrova_R2_H2_R2.H3 := by
  delta OMA.R_Erdos559_erdos_559_variants_draganic_petrova_R2_H2_R2.H3
  intro C hC η hη hη1
  obtain ⟨β, hβ, hβ1, t, h⟩ := DPFinal.lemma513_fin C hC hη hη1
  refine ⟨β, hβ, hβ1, t, fun N 𝔅 s p hp0 hp1 ht hN hBC hpair hdeg => ?_⟩
  have key := h N Finset.univ 𝔅 s p hp0 hp1 ht ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    (fun B _ => Finset.subset_univ B) hBC hpair (fun v _ => hdeg v)
  simp only [DPFinal.Q513, DPChernoff.wt, Finset.card_univ, Fintype.card_fin] at key
  convert key using 0
