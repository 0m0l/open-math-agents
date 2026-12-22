import OMAReductions.R_arxiv_1810_12433_R1

/-!
Independent thinning of a finite random graph.
Write a graph as the Boolean vector of possible edges. The weight over
any one fiber of the intersection map then factors into two-bit sums.
The polynomial identities hold even at the boundary, with no division.
-/

noncomputable section
namespace GraphThin
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ}

abbrev G (n : ℕ) := SimpleGraph (Fin n)
abbrev Index (n : ℕ) := (⊤ : G n).edgeSet

def code (g : G n) (e : Index n) : Bool := decide (e.val ∈ g.edgeSet)

lemma mem_code (g : G n) (e : Index n) :
    code g e = true ↔ e.val ∈ g.edgeSet := by simp [code]

lemma code_inj : Function.Injective (code (n:=n)) := by
  intro g h eq
  apply edgeSet_injective
  ext x
  by_cases hx : x ∈ (⊤ : G n).edgeSet
  · exact (mem_code g ⟨x,hx⟩).symm.trans (eq ▸ mem_code h ⟨x,hx⟩)
  · exact ⟨fun hm => (hx (edgeSet_mono le_top hm)).elim,
      fun hm => (hx (edgeSet_mono le_top hm)).elim⟩

lemma code_surj : Function.Surjective (code (n:=n)) := by
  intro f
  let s := {x | ∃ e : Index n, e.val = x ∧ f e = true}
  refine ⟨fromEdgeSet s, ?_⟩
  funext e
  apply Bool.eq_iff_iff.mpr
  rw [mem_code,edgeSet_fromEdgeSet]
  have h := edgeSet_subset_compl_diagSet (⊤ : G n) e.property
  constructor
  · rintro ⟨⟨a,ha,hm⟩,_⟩
    exact (show a = e from Subtype.ext ha) ▸ hm
  · exact fun he => ⟨⟨e,rfl,he⟩,h⟩

def graphs (n : ℕ) : G n ≃ (Index n → Bool) := Equiv.ofBijective code ⟨code_inj,code_surj⟩
def pairs (n : ℕ) : (G n × G n) ≃ (Index n → Bool × Bool) :=
  ((graphs n).prodCongr (graphs n)).trans
    (Equiv.arrowProdEquivProdArrow _ (fun _ => Bool) (fun _ => Bool)).symm

def atom (p : ℝ) (i : Bool) : ℝ := if i then p else 1-p
def mass (p : ℝ) (g : G n) :=
  p ^ g.edgeSet.ncard * (1-p) ^ (n.choose 2 - g.edgeSet.ncard)

lemma factor (p : ℝ) (g : G n) : mass p g = ∏ e, atom p (code g e) := by
  let P (e : Index n) := code g e = true
  have t : (univ.filter P).card = g.edgeSet.ncard := by
    rw [← Set.fintypeCard_eq_ncard, ← Fintype.card_subtype]
    apply Fintype.card_congr
    exact ⟨fun e => ⟨e.val.val, (mem_code _ _).mp e.property⟩,
      fun e => ⟨⟨e.val,edgeSet_mono le_top e.property⟩,(mem_code g _).mpr e.property⟩,
      fun _ => rfl,fun _ => rfl⟩
  have all : (univ : Finset (Index n)).card = n.choose 2 := by
    rw [card_univ,card_edgeSet,card_edgeFinset_top_eq_card_choose_two,Fintype.card_fin]
  have h := card_filter_add_card_filter_not (s := univ) P
  rw [t,all] at h
  have f : (univ.filter (fun e => ¬ P e)).card = n.choose 2 - g.edgeSet.ncard := by omega
  change _ = ∏ e, if P e then p else 1-p
  rw [prod_ite,prod_const,prod_const,t,f]
  rfl

lemma norm (n : ℕ) (p : ℝ) : ∑ g : G n, mass p g = 1 := by
  calc
    _ = ∑ f : Index n → Bool, ∏ e, atom p (f e) := by
      rw [← Equiv.sum_comp (graphs n)]
      exact sum_congr rfl fun g _ => factor p g
    _ = ∏ _e : Index n, ∑ i : Bool, atom p i := (Fintype.prod_sum
      (κ := fun _ : Index n => Bool) (fun _ i => atom p i)).symm
    _ = 1 := by simp [atom]

def localMass (p t : ℝ) (v : Bool) (z : Bool × Bool) :=
  if (z.1 && z.2) = v then atom p z.1 * atom t z.2 else 0

lemma local_sum (p t : ℝ) (v : Bool) :
    ∑ z : Bool × Bool, localMass p t v z = atom (p*t) v := by
  cases v <;> simp [Fintype.sum_prod_type, localMass,atom]
  ring

lemma fiber (p t : ℝ) (h : G n) :
    (∑ z : G n × G n, if z.1 ⊓ z.2 = h then mass p z.1 * mass t z.2 else 0) =
      mass (p*t) h := by
  have inf (g k : G n) (e : Index n) : (code g e && code k e) = code (g ⊓ k) e := by
    apply Bool.eq_iff_iff.mpr
    simp [mem_code,edgeSet_inf]
  rw [factor]
  simp_rw [← local_sum]
  rw [Fintype.prod_sum, ← Equiv.sum_comp (pairs n)]
  refine sum_congr rfl ?_
  rintro ⟨g,k⟩ _
  change (if g ⊓ k = h then mass p g * mass t k else 0) =
    ∏ e, if (code g e && code k e) = code h e then atom p (code g e) * atom t (code k e) else 0
  simp_rw [inf]
  rw [Fintype.prod_ite_zero,prod_mul_distrib,← factor,← factor]
  simp only [← funext_iff,code_inj.eq_iff]

lemma thin (p t : ℝ) (b : G n → Prop) [DecidablePred b] :
    (∑ g, mass p g * ∑ k ∈ univ.filter (fun k => b (g ⊓ k)), mass t k) =
        ∑ h ∈ univ.filter b, mass (p*t) h := by
  simp_rw [← fiber p t]
  rw [sum_comm, Fintype.sum_prod_type]
  refine sum_congr rfl fun g _ => ?_
  rw [sum_filter,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  simp [sum_ite_eq, mul_ite]

end GraphThin
end

open GraphThin in
theorem OMA.solution : OMA.R_arxiv_1810_12433_R1.H3 := by
  intro n p t _ _ _ _
  exact ⟨norm n p,fun b _ => thin p t b⟩
