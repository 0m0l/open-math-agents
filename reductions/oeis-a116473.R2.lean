import OMAStatements.S_oeis_a116473

/-!
# A single tail in each coherent system of residues suffices for A116473

Credit: @mariebks. The width profile method comes from @IbnouT and
the six-diagram cover on the project desk. The ingredients behind H1,
and the sharp cutoff 39 for the uniform lower bound eight, are verified in
https://github.com/mariebks/open-math-agents/blob/f146a91635309f829016aa98a01086044aa28a73/research/oeis-a116473/Eight116473.lean

H2 has no counts of Young diagrams, no asymptotic assertion, and no
requirement of simultaneity across residues. Given any fixed compatible
choice of residues, find just one finite tail of arbitrarily large mass
whose offset hits the chosen residue modulo its mass.

The residue space is compact. A finite subcover bounds the mass and
offset needed to get ONE witness above any previously used mass. The
width formula converts this to a diagram for every sufficiently large n.
Iterate, separating the witnesses by the mass of the recovered tail.
-/

namespace OMA.R_oeis_a116473_R2
open YoungDiagram OMA.S_oeis_a116473 Filter

/-- The entries of p count subdiagrams of each exact width. -/
def H1 : Prop :=
  ∀ p : List ℕ → List ℕ, p [] = [1] →
    (∀ w l, p (w :: l) = (List.range (w+1)).map fun j => ((p l).take (j+1)).sum) →
    ∀ μ : YoungDiagram, numSub μ = (p μ.rowLens).sum

/-- A pointwise arithmetic covering criterion. Index d denotes modulus d+1. -/
def H2 : Prop :=
  ∀ p : List ℕ → List ℕ, p [] = [1] →
    (∀ w l, p (w :: l) = (List.range (w+1)).map fun j => ((p l).take (j+1)).sum) →
    ∀ x : (d : ℕ) → Fin (d+1),
      (∀ i j : ℕ, i+1 ∣ j+1 → (x j).val % (i+1) = (x i).val) →
      ∀ B : ℕ, ∃ l : List ℕ,
        let s := (p l).sum
        let D := ((List.range (l.headD 0)).map fun i => ((p l).take (i+1)).sum).sum
        l.SortedGE ∧ (∀ i ∈ l, 0 < i) ∧ B < s ∧ D % s = (x (s-1)).val

/-- Uniformize a pointwise family of congruences without any regularity
assumptions on the choice of witnesses. -/
lemma uniform {ι : Type} (P : ι → Prop) (s D : ι → ℕ)
    (h : ∀ x : (d : ℕ) → Fin (d+1),
      (∀ i j : ℕ, i+1 ∣ j+1 → (x j).val % (i+1) = (x i).val) →
      ∃ u, P u ∧ 0 < s u ∧ D u % s u = (x (s u-1)).val) :
    ∃ C : ℕ, ∀ n ≥ C, ∃ u, P u ∧ 0 < s u ∧ s u ≤ C ∧
      D u + s u ≤ n ∧ D u ≡ n [MOD s u] := by
  let X := (d : ℕ) → Fin (d+1)
  let K : Set X := {x | ∀ i j : ℕ, i+1 ∣ j+1 → (x j).val % (i+1) = (x i).val}
  have hc : IsClosed K := by
    simp only [K, Set.ofPred_forall]
    refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => ?_
    apply isClosed_eq
    · exact (continuous_of_discreteTopology (f:=fun y : Fin (j+1) => y.val % (i+1))).comp
        (continuous_apply j)
    · exact (continuous_of_discreteTopology (f:=fun y : Fin (i+1) => y.val)).comp
        (continuous_apply i)
  let A := {u : ι // P u ∧ 0 < s u}
  let U := fun u : A => {x : X | D u.val % s u.val = (x (s u.val-1)).val}
  have ho : ∀ u, IsOpen (U u) := by
    intro u
    have he : Continuous (fun x : X => x (s u.val-1)) := continuous_apply _
    exact IsOpen.preimage he (isOpen_discrete
      {z : Fin (s u.val-1+1) | D u.val % s u.val = z.val})
  have hu : K ⊆ ⋃ u, U u := by
    intro x hx
    obtain ⟨u,hp,hs,he⟩ := h x hx
    exact Set.mem_iUnion.mpr ⟨⟨u,hp,hs⟩,he⟩
  obtain ⟨t,ht⟩ := hc.isCompact.elim_finite_subcover U ho hu
  let f := fun u : A => D u.val + s u.val
  refine ⟨t.sup f,?_⟩
  intro n hn
  let y : X := fun d => ⟨n%(d+1),Nat.mod_lt _ (by omega)⟩
  have hy : y ∈ K := fun i j hd => Nat.mod_mod_of_dvd n hd
  obtain ⟨u,hut,he⟩ := Set.mem_iUnion₂.mp (ht hy)
  have hb : D u.val + s u.val ≤ t.sup f := Finset.le_sup (f:=f) hut
  refine ⟨u.val,u.property.1,u.property.2,le_trans (Nat.le_add_left _ _) hb,hb.trans hn,?_⟩
  change D u.val % s u.val = n % (s u.val-1+1) at he
  rw [Nat.sub_add_cancel u.property.2] at he
  exact he

lemma sub_finite (μ : YoungDiagram) : {ν : YoungDiagram | ν ≤ μ}.Finite := by
  apply Set.Finite.of_injOn (f:=YoungDiagram.cells) (t:=↑(μ.cells.powerset))
  · intro ν h
    exact Finset.mem_powerset.mpr (cells_subset_iff.mpr h)
  · intro x _ y _ he
    exact le_antisymm (cells_subset_iff.mp (le_of_eq he)) (cells_subset_iff.mp (le_of_eq he.symm))
  · exact Finset.finite_toSet _

lemma wide_bound (μ : YoungDiagram) : μ.rowLen 0 < numSub μ := by
  let f : ℕ → YoungDiagram := fun i => ofRowLens [i] (by simp [List.sortedGE_iff_pairwise])
  have hf (i : ℕ) : (f i).rowLen 0 = i :=
    rowLen_ofRowLens (w:=[i]) (hw:=by simp [List.sortedGE_iff_pairwise]) ⟨0,by simp⟩
  have hh : Set.MapsTo f (↑(Finset.range (μ.rowLen 0 + 1))) {ν : YoungDiagram | ν ≤ μ} := by
    intro i hi
    have hb := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    change f i ≤ μ
    rintro ⟨a,b⟩ h
    obtain ⟨ha,hb'⟩ := mem_ofRowLens.mp h
    change a < [i].length at ha
    have : a = 0 := by simpa using ha
    subst a
    exact mem_iff_lt_rowLen.mpr (lt_of_lt_of_le hb' hb)
  have h := Set.ncard_le_ncard_of_injOn f hh
    (fun i _ j _ he => (hf i).symm.trans ((congrArg (fun d => d.rowLen 0) he).trans (hf j)))
    (sub_finite μ)
  rw [Set.ncard_coe_finset, Finset.card_range] at h
  exact h

lemma transpose_num (μ : YoungDiagram) : numSub μ.transpose = numSub μ := by
  symm
  refine Set.ncard_congr (fun x _ => x.transpose) (fun _ hx => transpose_le_iff.mpr hx)
    (fun _ _ _ _ he => transpose_eq_iff.mp he) ?_
  exact fun y hy => ⟨y.transpose,by
    change y ≤ μ.transpose at hy
    simpa using transpose_le_iff.mpr hy, transpose_transpose y⟩

lemma fiber_finite (n : ℕ) : {μ : YoungDiagram | numSub μ = n}.Finite := by
  let B := (Finset.range n ×ˢ Finset.range n).powerset
  apply Set.Finite.of_injOn (f:=YoungDiagram.cells) (t:=↑B)
  · intro μ he
    change numSub μ = n at he
    apply Finset.mem_powerset.mpr
    rintro ⟨i,j⟩ h
    have h₁ := wide_bound μ
    have h₂ := wide_bound μ.transpose
    rw [he] at h₁
    rw [transpose_num,he,rowLen_transpose] at h₂
    have hi := mem_iff_lt_colLen.mp (show (i,j) ∈ μ from h)
    have hj := mem_iff_lt_rowLen.mp (show (i,j) ∈ μ from h)
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr
      (hi.trans_le (μ.colLen_anti 0 j (Nat.zero_le _)) |>.trans h₂),
      Finset.mem_range.mpr (hj.trans_le (μ.rowLen_anti 0 i (Nat.zero_le _)) |>.trans h₁)⟩
  · intro x _ y _ he
    exact le_antisymm (cells_subset_iff.mp (le_of_eq he)) (cells_subset_iff.mp (le_of_eq he.symm))
  · exact Finset.finite_toSet _


lemma diverge (mark : YoungDiagram → ℕ)
    (h : ∀ B : ℕ, ∃ C : ℕ, ∀ n ≥ C,
      ∃ μ, numSub μ = n ∧ B < mark μ ∧ mark μ ≤ C) :
    Tendsto a atTop atTop := by
  let S := fun n b => {μ : YoungDiagram | numSub μ = n ∧ mark μ ≤ b}
  have hf (n b : ℕ) : (S n b).Finite := (fiber_finite n).subset (fun _ hx => hx.1)
  have strong (k : ℕ) : ∃ b : ℕ, ∀ᶠ n in atTop, k ≤ (S n b).ncard := by
    induction k with
    | zero => exact ⟨0,Eventually.of_forall (fun _ => Nat.zero_le _)⟩
    | succ k ih =>
      obtain ⟨b,hb⟩ := ih
      obtain ⟨c,hc⟩ := h b
      refine ⟨c,?_⟩
      filter_upwards [hb,eventually_ge_atTop c] with n hn hnc
      obtain ⟨μ,he,hm,hu⟩ := hc n hnc
      have ha : μ ∉ S n b := fun hx => hm.not_ge hx.2
      have hs : insert μ (S n b) ⊆ S n c := by
        rintro ν (rfl|hv)
        · exact ⟨he,hu⟩
        · exact ⟨hv.1,hv.2.trans (hm.le.trans hu)⟩
      have hle := Set.ncard_le_ncard hs (hf n c)
      rw [Set.ncard_insert_of_notMem ha (hf n b)] at hle
      exact (Nat.succ_le_succ hn).trans hle
  apply tendsto_atTop.mpr
  intro k
  obtain ⟨b,hb⟩ := strong k
  filter_upwards [hb] with n hn
  exact hn.trans (Set.ncard_le_ncard (fun _ hx => hx.1) (fiber_finite n))

lemma extend (p : List ℕ → List ℕ) (p0 : p [] = [1])
    (ps : ∀ w l, p (w :: l) = (List.range (w+1)).map fun j => ((p l).take (j+1)).sum)
    (l : List ℕ) (q : ℕ) :
    (p ((l.headD 0 + q) :: l)).sum =
      ((List.range (l.headD 0)).map fun i => ((p l).take (i+1)).sum).sum + (q+1)*(p l).sum := by
  have hlen : (p l).length = l.headD 0 + 1 := by cases l <;> simp [ps,p0]
  rw [ps,Nat.add_assoc,List.range_add,List.map_append,List.sum_append,List.map_map]
  have e : ((List.range (q+1)).map
      ((fun i => ((p l).take (i+1)).sum) ∘ (l.headD 0 + ·))) =
      List.replicate (List.range (q+1)).length (p l).sum := by
    apply List.map_eq_replicate_iff.mpr
    intro i _
    simp only [Function.comp_apply,List.take_of_length_le
      (show (p l).length ≤ l.headD 0+i+1 by rw [hlen]; omega)]
  rw [e,List.length_range,List.sum_replicate_nat]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a116473.main := by
  intro h₁ h₂
  let p : List ℕ → List ℕ := List.foldr
    (fun w z => (List.range (w+1)).map fun i => (z.take (i+1)).sum) [1]
  have p0 : p [] = [1] := rfl
  have ps : ∀ w l, p (w :: l) = (List.range (w+1)).map fun j => ((p l).take (j+1)).sum :=
    fun _ _ => rfl
  let s := fun l => (p l).sum
  let D := fun l : List ℕ =>
    ((List.range (l.headD 0)).map fun i => ((p l).take (i+1)).sum).sum
  apply diverge (fun μ => s μ.rowLens.tail)
  intro B
  let P := fun l : List ℕ => l.SortedGE ∧ (∀ x ∈ l, 0 < x) ∧ B < s l
  have hpoint : ∀ x : (d : ℕ) → Fin (d+1),
      (∀ i j : ℕ, i+1 ∣ j+1 → (x j).val % (i+1) = (x i).val) →
      ∃ l, P l ∧ 0 < s l ∧ D l % s l = (x (s l-1)).val := by
    intro x hx
    obtain ⟨l,ho,hp,hb,he⟩ := h₂ p p0 ps x hx B
    exact ⟨l,⟨ho,hp,hb⟩,(Nat.zero_le B).trans_lt hb,he⟩
  obtain ⟨C,hC⟩ := uniform P s D hpoint
  refine ⟨C+2,?_⟩
  intro n hn
  obtain ⟨l,⟨ho,hp,hb⟩,hs,hu,hle,he⟩ := hC n (by omega)
  obtain ⟨q,hq⟩ := (Nat.modEq_iff_dvd' (show D l ≤ n by omega)).mp he
  cases q with
  | zero => rw [Nat.mul_zero] at hq; omega
  | succ q =>
    rw [Nat.mul_comm] at hq
    have hpos : 0 < l.headD 0 + q ∨ l = [] := by
      cases l with
      | nil => exact Or.inr rfl
      | cons w t => exact Or.inl (Nat.add_pos_left (hp w (by simp)) _)
    have hwidth : ∀ i ∈ l, i ≤ l.headD 0 + q := by
      cases l with
      | nil => simp
      | cons w t =>
        intro i hi
        apply le_trans _ (Nat.le_add_right _ _)
        rcases List.mem_cons.mp hi with rfl | hi
        · exact le_rfl
        · exact (List.pairwise_cons.mp ho.pairwise).1 i hi
    have sorted := (List.pairwise_cons.mpr ⟨hwidth,ho.pairwise⟩).sortedGE
    have hL : 0 < l.headD 0 + q := by
      rcases hpos with hh|rfl
      · exact hh
      · have : 0 < q := by
          by_contra! h
          have hh : s [] = 1 := rfl
          have hD : D [] = 0 := rfl
          rw [hh,Nat.mul_one] at hq
          omega
        simpa using this
    have hfull : ∀ i ∈ (l.headD 0 + q) :: l, 0 < i := by
      intro i hi
      rcases List.mem_cons.mp hi with rfl|hi
      · exact hL
      · exact hp i hi
    let μ := ofRowLens _ sorted
    have hrec : μ.rowLens = (l.headD 0 + q) :: l := rowLens_ofRowLens_eq_self hfull
    refine ⟨μ,?_,?_⟩
    · rw [h₁ p p0 ps μ,hrec,extend p p0 ps]
      change D l + (q+1)*s l = n
      omega
    · rw [hrec,List.tail_cons]
      exact ⟨hb,by omega⟩

end OMA.R_oeis_a116473_R2

