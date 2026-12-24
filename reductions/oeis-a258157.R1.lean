import OMAStatements.S_oeis_a258157
import Mathlib

-- Credit: @Zihanbubu
-- For the conjecture of Charles R Greathouse IV (OEIS A258157).
namespace OMA.R_oeis_a258157_R1
open OMA.S_oeis_a258157 Filter Finset Asymptotics
open scoped Topology
noncomputable section

/-- Marginal frequencies of unordered five-element sets, with order ignored. -/
def H1 : Prop :=
  let half (i : ℕ) := (range 5).image (fun j => digit (i+j))
  let sets := (range 10).powersetCard 5
  let freq (s : Finset ℕ) (n : ℕ) : ℝ :=
    (∑ i ∈ range n, if 1 ≤ i ∧ half i = s then (1:ℝ) else 0) / n
  ∀ s ∈ sets, Tendsto (freq s) atTop (𝓝 (3/2500))

/-- Only complementary pairs at lag five need to decorrelate. -/
def H2 : Prop :=
  let half (i : ℕ) := (range 5).image (fun j => digit (i+j))
  let sets := (range 10).powersetCard 5
  let freq (s : Finset ℕ) (n : ℕ) : ℝ :=
    (∑ i ∈ range n, if 1 ≤ i ∧ half i = s then (1:ℝ) else 0) / n
  let joint (s : Finset ℕ) (n : ℕ) : ℝ :=
    (∑ i ∈ range n, if 1 ≤ i ∧ half i = s ∧ half (i+5) = range 10 \ s
      then (1:ℝ) else 0) / n
  ∀ s ∈ sets, Tendsto
    (fun n => joint s n - freq s n * freq (range 10 \ s) n) atTop (𝓝 0)

lemma half_sub (i : ℕ) : ((range 5).image (fun j => digit (i+j))) ⊆ range 10 := by
  intro x hx
  obtain ⟨j, _, rfl⟩ := mem_image.mp hx
  exact mem_range.mpr (Nat.mod_lt _ (by decide : 0 < 10))

lemma half_le (i : ℕ) : (((range 5).image (fun j => digit (i+j)))).card ≤ 5 := by
  simpa only [card_range] using
    (card_image_le (s := range 5) (f := fun j => digit (i+j)))

lemma full (i : ℕ) :
    (range 10).image (fun j => digit (i+j)) = ((range 5).image (fun j => digit (i+j))) ∪ ((range 5).image (fun j => digit (i+5+j))) := by
  ext d
  simp only [mem_image, mem_union, mem_range]
  constructor
  · rintro ⟨j,hj,rfl⟩
    by_cases h : j < 5
    · exact Or.inl ⟨j,h,rfl⟩
    · exact Or.inr ⟨j-5,by omega,by congr 1; omega⟩
  · rintro (⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩)
    · exact ⟨j,by omega,rfl⟩
    · exact ⟨5+j,by omega,by rw [Nat.add_assoc]⟩

lemma splitStart (i : ℕ) : IsStart i ↔
    ((range 5).image (fun j => digit (i+j))) ∈ ((range 10).powersetCard 5) ∧ 1 ≤ i ∧ ((range 5).image (fun j => digit (i+5+j))) = range 10 \ ((range 5).image (fun j => digit (i+j))) := by
  have hu := full i
  have hl := half_sub i
  have hr := half_sub (i+5)
  have hb := half_le i
  have hc := half_le (i+5)
  have hk := card_union_add_card_inter (((range 5).image (fun j => digit (i+j)))) (((range 5).image (fun j => digit (i+5+j))))
  have hd := card_sdiff_of_subset hl
  rw [card_range] at hd
  constructor
  · rintro ⟨hi,h⟩
    have hinj : Set.InjOn (fun j => digit (i+j)) ↑(range 10) := by
      intro j hj k he e
      have hj' := mem_range.mp hj
      have he' := mem_range.mp he
      rcases lt_trichotomy j k with l|l|l
      · exact (h j k l he' e).elim
      · exact l
      · exact (h k j l hj' e.symm).elim
    have hn := card_image_iff.mpr hinj
    rw [hu,card_range] at hn
    refine ⟨mem_powersetCard.mpr ⟨hl,by omega⟩,hi,eq_of_subset_of_card_le ?_ (by omega)⟩
    intro x hx
    refine mem_sdiff.mpr ⟨hr hx,fun h' => ?_⟩
    have hpos := card_pos.mpr (show (((range 5).image (fun j => digit (i+j))) ∩ ((range 5).image (fun j => digit (i+5+j)))).Nonempty from
      ⟨x, mem_inter.mpr ⟨h',hx⟩⟩)
    omega
  · rintro ⟨hm,hi,he⟩
    have hsize := (mem_powersetCard.mp hm).2
    have hdis : Disjoint (((range 5).image (fun j => digit (i+j)))) (((range 5).image (fun j => digit (i+5+j)))) := by
      rw [he]
      exact disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 hx
    have hn : ((range 10).image fun j => digit (i+j)).card = (range 10).card := by
      rw [hu,card_union_of_disjoint hdis,he,card_range]
      omega
    refine ⟨hi, ?_⟩
    intro j k hj hk' heq
    exact hj.ne ((card_image_iff.mp hn) (mem_range.mpr (by omega : j < 10))
      (mem_range.mpr hk') heq)

open scoped Classical in
lemma counting (n : ℕ) :
    (Nat.count IsStart n : ℝ) / n = ∑ s ∈ ((range 10).powersetCard 5), ((∑ i ∈ range n, if 1 ≤ i ∧ ((range 5).image (fun j => digit (i+j))) = s ∧ ((range 5).image (fun j => digit (i+5+j))) = range 10 \ s
      then (1:ℝ) else 0) / n) := by
  classical
  rw [Nat.count_eq_card_filter_range, ← sum_boole]
  rw [← Finset.sum_div,sum_comm]
  congr 1
  apply sum_congr rfl
  intro i _
  simp_rw [show ∀ s, (1 ≤ i ∧ ((range 5).image (fun j => digit (i+j))) = s ∧ ((range 5).image (fun j => digit (i+5+j))) = range 10 \ s) ↔
    (((range 5).image (fun j => digit (i+j))) = s ∧ (1 ≤ i ∧ ((range 5).image (fun j => digit (i+5+j))) = range 10 \ ((range 5).image (fun j => digit (i+j))))) from
    fun s => by by_cases e : ((range 5).image (fun j => digit (i+j))) = s <;> simp [e]]
  simp_rw [ite_and]
  rw [sum_ite_eq]
  simp only [splitStart,ite_and]

theorem inverseIndex (P : ℕ → Prop) [DecidablePred P] {c : ℝ} (hc : 0 < c)
    (hd : Tendsto (fun n : ℕ => (Nat.count P n : ℝ) / n) atTop (𝓝 c)) :
    IsEquivalent atTop (fun n : ℕ => (Nat.nth P (n - 1) : ℝ))
      (fun n : ℕ => c⁻¹ * (n : ℝ)) := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hi : (Set.ofPred P).Infinite := by
    intro h
    have hg := hd.pos_mul_atTop hc ht
    obtain ⟨n, hn, hlt⟩ := ((eventually_ge_atTop (1:ℕ)).and
      (hg.eventually (eventually_gt_atTop (h.toFinset.card : ℝ)))).exists
    change _ < (Nat.count P n : ℝ) / n * n at hlt
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    rw [div_mul_cancel₀ _ hn0] at hlt
    exact hlt.not_ge (by exact_mod_cast Nat.count_le_card h n)
  have hu : Tendsto (fun n : ℕ => Nat.nth P (n - 1)) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (b+1)] with n hn
    exact le_trans (by omega : b ≤ n-1) (Nat.le_nth fun hf => (hi hf).elim)
  have hratio : Tendsto (fun n : ℕ => (n:ℝ) / Nat.nth P (n-1)) atTop (𝓝 c) := by
    have he := (hd.comp hu).add (ht.comp hu).inv_tendsto_atTop
    rw [add_zero] at he
    apply he.congr'
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    simp only [Function.comp_apply, Pi.inv_apply, Nat.count_nth_of_infinite hi,
      Nat.cast_sub hn, Nat.cast_one]
    ring
  refine (isEquivalent_iff_tendsto_one ?_).mpr ?_
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    dsimp
    positivity
  · have he := (hratio.inv₀ hc.ne').mul_const c
    rw [inv_mul_cancel₀ hc.ne'] at he
    apply he.congr'
    filter_upwards with n
    simp only [Pi.div_apply, div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a258157.main := by
  classical
  intro h k
  let half (i : ℕ) := (range 5).image (fun j => digit (i+j))
  let sets := (range 10).powersetCard 5
  let freq (s : Finset ℕ) (n : ℕ) : ℝ :=
    (∑ i ∈ range n, if 1 ≤ i ∧ half i = s then (1:ℝ) else 0) / n
  let joint (s : Finset ℕ) (n : ℕ) : ℝ :=
    (∑ i ∈ range n, if 1 ≤ i ∧ half i = s ∧ half (i+5) = range 10 \ s
      then (1:ℝ) else 0) / n
  have hj (s) (hs : s ∈ sets) : Tendsto (joint s) atTop (𝓝 ((3/2500:ℝ)*(3/2500))) := by
    obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hs
    have hco : range 10 \ s ∈ sets := mem_powersetCard.mpr
      ⟨sdiff_subset,by rw [card_sdiff_of_subset hsub,card_range,hcard]⟩
    have e := (k s hs).add ((h s hs).mul (h _ hco))
    rw [zero_add] at e
    exact e.congr' (Eventually.of_forall fun n => sub_add_cancel _ _)
  have hs := tendsto_finsetSum sets hj
  have hc : sets.card = 252 := by rw [show sets = (range 10).powersetCard 5 from rfl, card_powersetCard,card_range]; decide
  have hlim : Tendsto (fun n : ℕ => (Nat.count IsStart n : ℝ) / n)
      atTop (𝓝 (567/1562500:ℝ)) := by
    have eq (n : ℕ) : (Nat.count IsStart n : ℝ) / n = ∑ s ∈ sets, joint s n := counting n
    simp only [eq]
    norm_num [sum_const,hc,nsmul_eq_mul] at hs
    exact hs
  have e := inverseIndex IsStart (by norm_num : (0:ℝ) < 567/1562500) hlim
  rw [show ((567/1562500:ℝ)⁻¹) = 1562500/567 by norm_num] at e
  exact e

end
end OMA.R_oeis_a258157_R1
