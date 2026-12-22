import OMAStatements.S_mo_438636
import Mathlib.Combinatorics.Colex

/-!
Credit: @PianothShaveck (astra63-campaign5-A, gpt-6.3-astra)

Crux. With weights 2^(2^i), binary expansion first recovers the set of
within-block pair codes from the off-diagonal collision sum, then both
endpoints from each code. The weights are theoretical, not a numerically
efficient estimator. Sublevel connectivity is the classical landscape
construction underlying disconnectivity graphs.
-/

open Finset OMA.S_mo_438636
noncomputable section
namespace Landscape

variable {n d : ℕ}

def weight (i : Fin n) : ℕ := 2 ^ (2 ^ i.val : ℕ)
def code (p : Fin n × Fin n) : ℕ := 2 ^ p.1.val + 2 ^ p.2.val

lemma pairCode (p : Fin n × Fin n) (hp : p.1 < p.2) :
    (∑ k ∈ ({p.1.val, p.2.val} : Finset ℕ), 2 ^ k : ℕ) = code p := by
  rw [sum_insert (by simp [show p.1.val ≠ p.2.val from ne_of_lt hp]), sum_singleton]
  rfl

lemma uniquePair {p q : Fin n × Fin n} (hp' : p.1 < p.2) (hq' : q.1 < q.2)
    (h : code p = code q) : p = q := by
  have he : ({p.1.val, p.2.val} : Finset ℕ) = {q.1.val, q.2.val} :=
    geomSum_injective (n := 2) le_rfl ((pairCode p hp').trans (h.trans (pairCode q hq').symm))
  have h1 := Finset.ext_iff.mp he p.1.val
  have h2 := Finset.ext_iff.mp he p.2.val
  simp at h1 h2
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

def mass (r : Fin n → Fin n → Prop) : ℕ :=
  ∑ p ∈ edges r, weight p.1 * weight p.2

lemma expansion (r : Fin n → Fin n → Prop) :
    mass r = ∑ k ∈ (edges r).image code, 2 ^ k := by
  classical
  have inj : Set.InjOn (code (n := n)) (edges r : Set (Fin n × Fin n)) :=
    fun _ hp _ hq => uniquePair (mem_filter.mp hp).2.1 (mem_filter.mp hq).2.1
  rw [sum_image inj]
  simp only [mass, code, pow_add, weight]

lemma recover {r s : Fin n → Fin n → Prop} (hr : Equivalence r) (hs : Equivalence s)
    (h : mass r = mass s) : r = s := by
  classical
  rw [expansion, expansion] at h
  have him : (edges r).image code = (edges s).image code :=
    geomSum_injective (n := 2) le_rfl h
  have sub (a b : Fin n → Fin n → Prop) (e : (edges a).image code = (edges b).image code)
      (i j : Fin n) (lt : i < j) (hij : a i j) : b i j := by
    have hmem : (i,j) ∈ edges a := mem_filter.mpr ⟨mem_univ _, lt, hij⟩
    have hm := mem_image_of_mem code hmem
    rw [e] at hm
    obtain ⟨p,hp,he⟩ := mem_image.mp hm
    have hp' := (mem_filter.mp hp).2.1
    have eq : p = (i,j) := uniquePair hp' lt he
    rw [eq] at hp
    exact (mem_filter.mp hp).2.2
  funext i j
  apply propext
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact ⟨sub r s him i j hij, sub s r him.symm i j hij⟩
  · exact iff_of_true (hr.refl i) (hs.refl i)
  · exact ⟨fun e => hs.symm (sub r s him j i hij (hr.symm e)),
           fun e => hr.symm (sub s r him.symm j i hij (hs.symm e))⟩

def H (n m : ℕ) : ℝ :=
  -Real.log (((∑ i : Fin n, weight i ^ 2) + 2 * m : ℕ) /
    ((∑ i : Fin n, weight i : ℕ) : ℝ) ^ 2)

lemma dec (hn : 0 < n) : StrictAnti (H n) := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have hw (i : Fin n) : 0 < weight i := by unfold weight; positivity
  have hd : 0 < ∑ i : Fin n, weight i ^ 2 :=
    sum_pos (fun i _ => pow_pos (hw i) _) univ_nonempty
  have hz : 0 < ∑ i : Fin n, weight i :=
    sum_pos (fun i _ => hw i) univ_nonempty
  intro a b hab
  unfold H
  apply neg_lt_neg
  apply Real.log_lt_log (by positivity)
  apply div_lt_div_of_pos_right _ (by positivity)
  exact Nat.cast_lt.mpr (by omega)

lemma readout (hn : 0 < n) (r : Fin n → Fin n → Prop) (hr : Equivalence r) :
    identifies weight r := by
  refine ⟨hr, fun s hs => ⟨fun h => ?_, fun h => by rw [h]⟩⟩
  exact recover hr hs ((dec hn).injective (show H n (mass r) = H n (mass s) from h))

lemma merge (hn : 0 < n) (r s : Fin n → Fin n → Prop)
    (hr : Equivalence r) (hs : Equivalence s) (h : ∀ i j, r i j → s i j) :
    entropy weight s < entropy weight r ↔ ∃ i j, ¬ r i j ∧ s i j := by
  classical
  have le : mass r ≤ mass s := by
    apply sum_le_sum_of_subset
    intro p hp
    obtain ⟨hu,hl,he⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hu,hl,h _ _ he⟩
  change H n (mass s) < H n (mass r) ↔ _
  rw [(dec hn).lt_iff_gt]
  constructor
  · intro hm
    by_contra! hf
    have he : r = s := by
      funext i j
      exact propext ⟨h i j, fun hij => by_contra fun hne => hf i j hne hij⟩
    exact hm.ne (congrArg mass he)
  · rintro ⟨i,j,h1,h2⟩
    refine lt_of_le_of_ne le fun eq => h1 ?_
    rwa [recover hr hs eq]

lemma orbit (f : Point d → ℝ) : Equivalence (bySymmetry f) := by
  constructor
  · exact fun x => ⟨Equiv.refl _, fun _ => rfl, rfl⟩
  · rintro x _ ⟨σ,h,rfl⟩
    refine ⟨σ.symm, fun z => ?_, ?_⟩
    · simpa [Function.comp_def] using (h (z ∘ σ.symm)).symm
    · funext i
      simp
  · rintro x _ _ ⟨σ,h,rfl⟩ ⟨τ,k,rfl⟩
    refine ⟨τ.trans σ, fun z => ?_, rfl⟩
    exact (k (z ∘ σ)).trans (h z)

lemma network (f : Point d → ℝ) (t : ℝ) : Equivalence (linked f t) := by
  constructor
  · exact fun _ => Or.inl rfl
  · rintro x y (rfl|p)
    · exact Or.inl rfl
    · exact Or.inr p.symm
  · intro x y z h k
    rcases h with rfl|p
    · exact k
    rcases k with rfl|q
    · exact Or.inr p
    exact Or.inr (p.trans q)

lemma pull (x : Fin n → Point d) {r : Point d → Point d → Prop} (e : Equivalence r) :
    Equivalence (restrictTo x r) :=
  ⟨fun i => e.refl (x i), fun h => e.symm h, fun h k => e.trans h k⟩

end Landscape

open Landscape

theorem OMA.solution : type_of% @OMA.S_mo_438636.main := by
  intro d f
  have E : Equivalence (byValue f) := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
  refine ⟨E, orbit f, ?_, network f, ?_⟩
  · rintro x _ ⟨σ,h,rfl⟩
    exact (h x).symm
  intro n hn
  refine ⟨weight, fun i => by unfold weight; positivity, ?_, ?_⟩
  · intro x
    exact ⟨readout hn _ (pull _ E), readout hn _ (pull _ (orbit f))⟩
  intro x
  refine ⟨fun t => readout hn _ (pull x (network f t)), ?_⟩
  intro t u htu
  have inc : ∀ i j, linked f t (x i) (x j) → linked f u (x i) (x j) := by
    intro i j h
    exact h.imp_right fun p => p.mono fun _ hz => le_trans hz htu
  exact ⟨inc, merge hn _ _ (pull x (network f t)) (pull x (network f u)) inc⟩
