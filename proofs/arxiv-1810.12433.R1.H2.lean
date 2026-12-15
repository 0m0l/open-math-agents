import OMAReductions.R_arxiv_1810_12433_R1
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace CoinGraph
open SimpleGraph Finset
open scoped Classical
noncomputable section
abbrev Graph (n : ℕ) := SimpleGraph (Fin n)
abbrev Edge (n : ℕ) := (⊤ : Graph n).edgeSet
variable {n : ℕ}

def bit (G : Graph n) (e : Edge n) : Bool := decide (e.val ∈ G.edgeSet)
def weight (x : ℝ) (G : Graph n) : ℝ :=
  x ^ G.edgeSet.ncard * (1-x) ^ (n.choose 2 - G.edgeSet.ncard)

theorem complete (G : Graph n) : G.edgeSet ⊆ (⊤ : Graph n).edgeSet :=
  edgeSet_subset_edgeSet.mpr le_top

theorem bit_inj : Function.Injective (bit (n := n)) := by
  intro G K h
  apply edgeSet_injective
  ext e
  by_cases he : e ∈ (⊤ : Graph n).edgeSet
  · have a := congrFun h ⟨e,he⟩
    simpa [bit] using a
  · exact iff_of_false (fun a => he (complete G a)) (fun a => he (complete K a))

def encode : Graph n ≃ (Edge n → Bool) :=
  Equiv.ofBijective bit ⟨bit_inj, by
    intro x
    refine ⟨fromEdgeSet {e | ∃ h : e ∈ (⊤ : Graph n).edgeSet, x ⟨e,h⟩ = true}, ?_⟩
    funext e
    have nd := (⊤ : Graph n).edgeSet_subset_compl_diagSet e.property
    apply Bool.eq_iff_iff.mpr
    simp [bit,edgeSet_fromEdgeSet,show ¬ e.val.IsDiag from nd]⟩

theorem filter_card (S : Set (Sym2 (Fin n))) [DecidablePred (· ∈ S)] (h : S ⊆ (⊤ : Graph n).edgeSet) :
    (univ.filter fun e : Edge n => e.val ∈ S).card = S.ncard := by
  let f : S → Edge n := fun e => ⟨e.val,h e.property⟩
  let u : S ↪ Edge n := ⟨f,fun a b he => Subtype.ext (congrArg (fun z : Edge n => z.val) he)⟩
  have eq : (univ.filter fun e : Edge n => e.val ∈ S) = univ.map u := by
    ext e
    rw [mem_filter,mem_map]
    exact ⟨fun h => ⟨⟨e.val,h.2⟩,mem_univ _,Subtype.ext rfl⟩,
      by rintro ⟨y,_,rfl⟩; exact ⟨mem_univ _,y.property⟩⟩
  rw [eq,card_map,card_univ,Set.fintypeCard_eq_ncard]

theorem factor (x : ℝ) (G : Graph n) :
    weight x G = ∏ e : Edge n, if bit G e then x else 1-x := by
  simp only [bit,decide_eq_true_eq]
  rw [prod_ite,prod_const,prod_const]
  have h := card_filter_add_card_filter_not (s := univ) (fun e : Edge n => e.val ∈ G.edgeSet)
  have he : Fintype.card (Edge n) = n.choose 2 := by
    rw [← edgeFinset_card,card_edgeFinset_top_eq_card_choose_two,Fintype.card_fin]
  rw [card_univ,he] at h
  unfold weight
  rw [← h, ← filter_card G.edgeSet (complete G),Nat.add_sub_cancel_left]

theorem expectation (x : ℝ) (f : Edge n → Bool → ℝ) :
    (∑ G : Graph n, weight x G * ∏ e : Edge n, f e (bit G e)) =
      ∏ e : Edge n, (x * f e true + (1-x) * f e false) := by
  let g := fun (e : Edge n) (b : Bool) => (if b then x else 1-x) * f e b
  have a := Fintype.prod_sum (κ := fun _ : Edge n => Bool) g
  rw [← (encode (n := n)).sum_comp (fun y => ∏ e, g e (y e))] at a
  simp only [Fintype.sum_bool,g,↓reduceIte,Bool.false_eq_true] at a
  rw [a]
  apply sum_congr rfl
  intro G _
  rw [factor,← Finset.prod_mul_distrib]
  rfl

theorem normalized (n : ℕ) (x : ℝ) : ∑ G : Graph n, weight x G = 1 := by
  simpa using expectation x (fun (_ : Edge n) _ => 1)
open Filter Real

theorem deg_count (H : Graph n) (v : Fin n) :
    (univ.filter fun e : Edge n => e.val ∈ H.incidenceSet v).card =
      (H.neighborSet v).ncard := by
  rw [filter_card _ ((H.incidenceSet_subset v).trans (complete H))]
  exact Set.ncard_congr' (H.incidenceSetEquivNeighborSet v)

theorem deg_prod (H : Graph n) (v : Fin n) (x : ℝ) :
    (∏ e : Edge n, if e.val ∈ H.incidenceSet v then x else 1) = x ^ (H.neighborSet v).ncard := by
  rw [prod_ite,prod_const,prod_const,one_pow,mul_one,deg_count]

theorem mgf (H : Graph n) (v : Fin n) (t a : ℝ) :
    (∑ K : Graph n, weight t K * exp ((((H ⊓ K).neighborSet v).ncard:ℝ) * a)) =
      (1 + t * (exp a - 1)) ^ (H.neighborSet v).ncard := by
  let f := fun (e : Edge n) (b : Bool) =>
    if e.val ∈ H.incidenceSet v ∧ b = true then exp a else 1
  calc
    _ = ∑ K : Graph n, weight t K * ∏ e : Edge n, f e (bit K e) := by
      apply sum_congr rfl
      intro K _
      rw [exp_nat_mul,← deg_prod]
      congr 1
      apply prod_congr rfl
      intro e _
      simp only [f,bit,decide_eq_true_eq]
      split <;> split <;> try rfl
      all_goals
        simp only [incidenceSet,Set.mem_ofPred,edgeSet_inf,Set.mem_inter_iff] at *
        tauto
    _ = _ := by
      rw [expectation,← deg_prod]
      apply prod_congr rfl
      intro e _
      by_cases h : e.val ∈ H.incidenceSet v <;> simp [f,h]
      ring

theorem nonneg (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) (K : Graph n) :
    0 ≤ weight t K := mul_nonneg (pow_nonneg ht _) (pow_nonneg (sub_nonneg.mpr ht1) _)

theorem tail (H : Graph n) (v : Fin n) (t a δ L : ℝ)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (ha : 0 < a) (hd : 0 < δ)
    (expBound : exp a - 1 ≤ a*(1+δ/2))
    (cap : ((H.neighborSet v).ncard:ℝ) * t ≤ L)
    (large : 2*log n ≤ a*δ/2 * L) (hn : 0 < (n:ℝ)) :
    (∑ K ∈ (univ : Finset (Graph n)).filter (fun K =>
      ¬ ((((H ⊓ K).neighborSet v).ncard:ℝ) ≤ ((H.neighborSet v).ncard:ℝ)*t + δ*L)),
      weight t K) ≤ 1 / (n:ℝ)^2 := by
  let d := (H.neighborSet v).ncard
  let A := (d:ℝ) * (t * (exp a - 1))
  let T := ((d:ℝ) * t + δ*L)*a
  let B := (univ : Finset (Graph n)).filter (fun K =>
      ¬ ((((H ⊓ K).neighborSet v).ncard:ℝ) ≤ (d:ℝ)*t + δ*L))
  have gap : A + 2*log n ≤ T := by
    unfold A T
    have mul := mul_le_mul_of_nonneg_left expBound (show 0 ≤ (d:ℝ)*t by positivity)
    have slack := mul_le_mul_of_nonneg_left cap (show 0 ≤ a*δ/2 by positivity)
    linarith only [mul,slack,large]
  have major : (∑ K ∈ B, weight t K) * exp T ≤ exp A := by
    calc
      _ ≤ ∑ K ∈ B, weight t K * exp ((((H ⊓ K).neighborSet v).ncard:ℝ) * a) := by
        rw [sum_mul]
        apply sum_le_sum
        intro K hK
        have hK' := (mem_filter.mp hK).2
        exact mul_le_mul_of_nonneg_left
          (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_of_not_ge hK') ha.le)) (nonneg t ht ht1 K)
      _ ≤ ∑ K : Graph n, weight t K * exp ((((H ⊓ K).neighborSet v).ncard:ℝ) * a) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ B)
          (fun K _ _ => mul_nonneg (nonneg t ht ht1 K) (exp_pos _).le)
      _ ≤ _ := by
        rw [mgf]
        unfold A
        rw [exp_nat_mul]
        refine pow_le_pow_left₀ ?_ ?_ d
        · have u := sub_nonneg.mpr (show 1 ≤ exp a by simpa using exp_le_exp.mpr ha.le)
          exact add_nonneg zero_le_one (mul_nonneg ht u)
        · rw [add_comm]
          exact Real.add_one_le_exp _
  have gap' := exp_le_exp.mpr gap
  rw [exp_add,two_mul,exp_add,exp_log hn] at gap'
  apply (le_div_iff₀ (sq_pos_of_pos hn)).mpr
  apply le_of_mul_le_mul_right _ (exp_pos A)
  change (∑ K ∈ B, weight t K) * (n:ℝ)^2 * exp A ≤ 1 * exp A
  rw [one_mul,mul_assoc,pow_two,mul_comm ((n:ℝ)*n)]
  exact (mul_le_mul_of_nonneg_left gap' (sum_nonneg fun K _ => nonneg t ht ht1 K)).trans major

theorem simultaneous (P : Graph n → Fin n → Prop) [∀ K, DecidablePred (P K)]
    (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) (hn : 2 ≤ (n:ℝ))
    (small : ∀ v, (∑ K ∈ univ.filter (fun K => ¬ P K v), weight t K) ≤ 1 / (n:ℝ)^2) :
    1/2 ≤ ∑ K ∈ univ.filter (fun K => ∀ v, P K v), weight t K := by
  have split := sum_filter_add_sum_filter_not univ (fun K => ∀ v, P K v) (weight (n := n) t)
  rw [normalized] at split
  have h : (∑ K ∈ univ.filter (fun K => ¬ ∀ v, P K v), weight t K) ≤ 1/2 := by
    calc
      _ ≤ ∑ v : Fin n, ∑ K ∈ univ.filter (fun K => ¬ P K v), weight t K := by
        simp only [sum_filter]
        rw [sum_comm (s := (univ : Finset (Fin n)))]
        apply sum_le_sum
        intro K _
        have nn (v : Fin n) : 0 ≤ if ¬ P K v then weight t K else 0 := by
          split
          · exact nonneg t ht ht1 K
          · exact le_rfl
        split
        · rename_i h
          obtain ⟨v,hv⟩ := not_forall.mp h
          have a := single_le_sum (f := fun v => if ¬ P K v then weight t K else 0)
            (fun v _ => nn v) (mem_univ v)
          rwa [if_pos hv] at a
        · exact sum_nonneg fun v _ => nn v
      _ ≤ ∑ _v : Fin n, 1 / (n:ℝ)^2 := sum_le_sum (fun v _ => small v)
      _ ≤ _ := by
        rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
        have hn0 : 0 < (n:ℝ) := by linarith
        field_simp
        linarith
  linarith
end
end CoinGraph

open CoinGraph Filter Real
open scoped Classical

theorem OMA.solution : OMA.R_arxiv_1810_12433_R1.H2 := by
  intro δ hd
  let a := δ / (δ + 2)
  have ha : 0 < a := by unfold a; positivity
  have ha1 : a < 1 := (div_lt_one (by linarith : 0 < δ+2)).mpr (by linarith)
  have expBound : exp a - 1 ≤ a*(1+δ/2) := by
    have e := exp_bound_div_one_sub_of_interval ha.le ha1
    have eq : 1 / (1 - a) = a*(1+δ/2) + 1 := by
      rw [div_eq_iff (by linarith : 1-a ≠ 0)]
      unfold a
      field_simp
      ring
    linarith
  refine ⟨4/(a*δ),by positivity,?_⟩
  intro C hc
  have hc0 : 0 < C := lt_of_lt_of_le (by positivity) hc
  filter_upwards [eventually_ge_atTop 2] with n hn
  intro p hp hp1 q hqp H hH t
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have hl := log_nonneg (by linarith : (1:ℝ) ≤ n)
  have ht : 0 ≤ t := div_nonneg (div_nonneg (mul_nonneg hc0.le hl) hn0.le) hp.le
  have ht1 : t ≤ 1 := (div_le_one hp).mpr hqp
  have big : 2 * log n ≤ a*δ/2*((n:ℝ)*q) := by
    have u := mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity : 0 < a*δ)).mp hc) hl
    unfold q
    rw [mul_div_cancel₀ _ hn0.ne']
    linarith
  let P := fun (K : Graph n) (v : Fin n) =>
    (((H ⊓ K).neighborSet v).ncard:ℝ) ≤ ((H.neighborSet v).ncard:ℝ)*t + δ*n*q
  refine simultaneous P t ht ht1 hn2 ?_
  intro v
  have cap : ((H.neighborSet v).ncard:ℝ)*t ≤ (n:ℝ)*q := by
    refine (mul_le_mul_of_nonneg_right (hH v) ht).trans ?_
    rw [mul_assoc,show p*t=q from mul_div_cancel₀ _ hp.ne']
  have a' := tail H v t a δ ((n:ℝ)*q) ht ht1 ha hd expBound cap big hn0
  rw [← mul_assoc δ] at a'
  exact a'
