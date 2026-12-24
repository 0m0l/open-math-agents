import OMAReductions.R_opg_friendly_partitions_R2_H2_R1_H1_R1

namespace Component1
open MeasureTheory ProbabilityTheory Real in
def componentGoal : Prop :=
∃ P : ℕ→Prop, P 0 ∧ (∀ a b c : ℕ, P a →
 let m := (a:ℚ)/10000
 let M := (b:ℚ)/10000
 let r := (c:ℚ)/1000
 let D := 5-2*m
 let k := 1-r*M
 let w := D-2*r
 m<M → M<2 → 1/100≤r → r≤4/5 → 0<k → k≤D-1-2*r → 1/40≤w-2*k → 7/10≤M*w-2*k →
 (∃ T : ℕ, ∀ (V:Type) [Fintype V] [DecidableEq V] (G:SimpleGraph V)
 [DecidableRel G.Adj], G.IsRegularOfDegree 7 →
 let d := fun x (S:Finset V) => (S.filter (G.Adj x)).card
 let a := fun (S:Finset V) R => ∑ v ∈ S, d v R
 ∀ A Y W:Finset V, Y⊆A → W⊆Aᶜ → ∀ t ≥ T, Y.card≤t →
 let C := fun (S:Finset V) => ((2*(a S A:ℤ)-7*(S.card:ℤ)-a S S:ℤ):ℚ)+2*(a S W:ℚ)
 let L := fun q => ∃ U:ℕ→Finset V, (U 0=∅ ∧ ∀ i<Y.card, ∃ v∈Y, v∉U i ∧ U (i+1)=insert v (U i)) ∧ ∀ i≤Y.card, C (U i)≤q
 ∀ K⊆Y, (∀ v∈K, 2≤d v K) → (∀ S⊆Y, (∀ v∈S, 2≤d v S) → S⊆K) →
 let H := K.filter fun v => 6≤d v K
 let I := K \ H
 let E := (((a K K:ℤ)-2*K.card:ℤ):ℚ)/2
 let u := (t:ℚ)/1000000
 (C Y<0 → L (1773/5000*E+u/10)) ∧
 ∀ x z:ℚ, k/(D*D+D-1-2*r)≤x → x≤k/w → 0≤z → z≤2 →
 let e := M-2*x
 let B := (2-m)*x*t+2*u
 C Y ≤ -(r*e+2*z)*t+u → E≤(e+z)*t+2*u →
 (132/125 ≤ m → (∀ v∈Y, 4≤d v A+d v W) ∧
 ((K.filter fun v => 0<d v (Y \ K)).card:ℚ)≤B ∧
 (a H H:ℚ)/2-7/2*H.card-69/100*∑ v∈I, ((d v I:ℚ)/2-d v I/(d v K:ℚ))≤B-(1-x)*t/2+u) →
 L ((1-(D-1)*x-r*e)/D*t-2*u)) → P b) ∧
 (P 15010 →
 ∃ T : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
 [DecidableRel G.Adj], G.IsRegularOfDegree 7 →
 (¬ ∃ A, OMA.S_opg_friendly_partitions.IsFriendlyPartition G A) →
 let a := fun (S R:Finset V) => ∑ v ∈ S, (R.filter (G.Adj v)).card
 let s := fun (A:Finset V) => ∀ U ⊆ A, ¬ (U.Nonempty ∧ ∀ v ∈ U, 4 ≤ (U.filter (G.Adj v)).card)
 ∀ A, s A → s Aᶜ → (∀ B, s B → s Bᶜ → a A Aᶜ ≤ a B Bᶜ) →
 ∃ P : ℕ→Finset V, (P 0 = ∅ ∧ ∀ i < A.card, ∃ v ∈ A, v ∉ P i ∧ P (i+1) = insert v (P i)) ∧
 (∀ i ≤ A.card, 2*(a (P i) A:ℤ)-7*((P i).card:ℤ)-a (P i) (P i) ≤ -(i:ℤ)) ∧
 ∀ i ≤ A.card, i*T ≤ Fintype.card V → 1501/1000*(i:ℚ)-T ≤ (((a (P i) A:ℤ)-4*((P i).card:ℤ):ℤ):ℚ))
namespace PrefixDensityGraph

section Prefix

/-- Count the edges directed from a prefix to its own unprocessed suffix.
Here e = size + W + D, where W is degree minus four and D is deficiency. -/
theorem prefix_boundary (x W D e b : ℚ)
    (inside : e = x + W + D) (degree : 2*e + b ≤ 4*x + W) :
    b ≤ 2*x - W - 2*D := by linarith

/-- A legal interleaving at a minimum legal cut forces a lower bound on
the number of contacts between the two moved prefixes. -/
theorem legal_contact (x y Dx Dy f width : ℚ)
    (minimum : 0 ≤ width)
    (change : width = -x - 2*Dx - y - 2*Dy + 2*f) :
    x + y + 2*Dx + 2*Dy ≤ 2*f := by linarith

theorem prefix_ratio (x y Dx Dy f W m ε : ℚ)
    (contact : x + y + 2*Dx + 2*Dy ≤ 2*f)
    (capacity : f ≤ 3*y - W) (old : m*y - ε ≤ W)
    (dx : 0 ≤ Dx) (dy : 0 ≤ Dy) :
    x ≤ (5-2*m)*y + 2*ε := by linarith

/-- Y is P_t minus P_x. The edge correction b is between P_x and Y.
The variable q counts edges between Y and the moved opposite prefix.
The tree count u converts total excess to positive component excess. -/
theorem interval_identities
    (t x Wt Wx Dt Dx et ex b q eY u N E : ℚ)
    (full : et = t + Wt + Dt)
    (part : ex = x + Wx + Dx)
    (split : et = ex + b + eY)
    (charge : N = (t-x) + 2*(Wt-Wx) - 2*eY + 2*q)
    (excess : E = eY - (t-x) + u) :
    N = -t+x-2*Dt+2*Dx+2*b+2*q ∧
    E = Wt+Dt-Wx-Dx-b+u := by constructor <;> linarith

/-- The N substitution uses both contact estimates on the opposite prefix.
No approximation is made in the definition of R. -/
theorem interval_charge
    (m t x y Dt Dx Dy b q f Wy N ε : ℚ)
    (charge : N = -t+x-2*Dt+2*Dx+2*b+2*q)
    (cross : q+f ≤ 3*y-Wy)
    (old : m*y-ε ≤ Wy)
    (legal : x+y+2*Dx+2*Dy ≤ 2*f)
    (dy : 0 ≤ Dy) :
    let d := 5-2*m
    let R := (2-m)*x-b+Dt
    N ≤ -t+(d-1)*x+d*y-2*R+2*ε := by
  dsimp
  linarith

/-- E is at most E₀+R plus one prefix error and the tree count. -/
theorem interval_excess
    (m M t x Wt Wx Dt Dx b u E ε : ℚ)
    (excess : E = Wt+Dt-Wx-Dx-b+u)
    (old : m*x-ε ≤ Wx)
    (test : Wt ≤ M*t)
    (dx : 0 ≤ Dx) :
    E ≤ M*t-2*x+((2-m)*x-b+Dt)+ε+u := by linarith

theorem interval_remainder
    (m t x Wt Wx Dt Dx b ε : ℚ)
    (old : m*x-ε ≤ Wx)
    (boundary : b ≤ 2*x-Wx-2*Dx)
    (nonneg : 0 ≤ b) (dx : 0 ≤ Dx) (dt : 0 ≤ Dt)
    (degree : 2*Dt+Wt ≤ 2*t)
    (weight : -ε ≤ Wt)
    (room : (2-m)*x ≤ t) :
    let R := (2-m)*x-b+Dt
    b ≤ (2-m)*x+ε ∧ -ε ≤ R ∧ R ≤ 2*t+ε/2 := by
  dsimp
  constructor
  · linarith
  constructor <;> linarith

/-- A state within η of N₀+hE₀=0, with both ratio bounds within ε,
lies between the two affine endpoints after clearing denominators. -/
theorem crossing_bounds (d mNew t x y h η ε : ℚ)
    (lo : -η ≤ -t+(d-1)*x+d*y+h*(mNew*t-2*x))
    (hi : -t+(d-1)*x+d*y+h*(mNew*t-2*x) ≤ η)
    (xy : x ≤ d*y+ε) (yx : y ≤ d*x+ε)
    (dpos : 0 ≤ d) :
    (1-h*mNew)*t ≤ (d*d+d-1-2*h)*x+d*ε+η ∧
    (d-2*h)*x ≤ (1-h*mNew)*t+ε+η := by
  have hmul := mul_le_mul_of_nonneg_left yx dpos
  constructor
  · linarith only [lo, hmul]
  · linarith only [hi, xy]

theorem remove_remainder (p a N N₀ E E₀ R ε η : ℚ)
    (charge : N ≤ N₀-2*R+η) (excess : E ≤ E₀+R+η)
    (low : -ε ≤ R) (p0 : 0 ≤ p) (a0 : 0 ≤ a) (dom : a ≤ 2*p) :
    p*N+a*E ≤ p*N₀+a*E₀+(p+a)*η+(2*p-a)*ε := by
  have hp := mul_le_mul_of_nonneg_left charge p0
  have ha := mul_le_mul_of_nonneg_left excess a0
  have hR := mul_le_mul_of_nonneg_left low (sub_nonneg.mpr dom)
  linarith only [hp,ha,hR]

/-- Sequential legality up to either list's exhaustion suffices. -/
theorem detour_exit (j q cost N cap change : ℚ)
    (minimum : 0 ≤ change)
    (width : change ≤ cost-j)
    (nonnegative : 0 ≤ j)
    (exhausted : cost = N ∨ j = q)
    (negative : N < 0)
    (peak : cost ≤ cap) :
    q ≤ cap := by
  rcases exhausted with h | h <;> linarith

end Prefix

section SimpleGraphs

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/- The degree count and peeling lemmas below are adapted from the
   earlier SmallCore.lean in this project. The present file is standalone. -/
def into (x : V) (B : Finset V) : ℕ := (B.filter (G.Adj x)).card
def arcs (A B : Finset V) : ℕ := ∑ x ∈ A, into G x B

theorem into_eq (x : V) (B : Finset V) :
    into G x B = ((G.neighborFinset x).filter (· ∈ B)).card := by
  unfold into
  congr 1
  ext v
  simp [and_comm]

omit [Fintype V] [DecidableEq V] in
theorem arcs_comm (A B : Finset V) : arcs G A B = arcs G B A := by
  classical
  have h (v : V) (T : Finset V) :
      into G v T = ∑ w ∈ T, (if G.Adj v w then 1 else 0 : ℕ) := by
    simp [into]
  simp only [arcs, h]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro w _
  by_cases adj : G.Adj w v
  · simp [adj, adj.symm]
  · have reverse : ¬ G.Adj v w := fun h => adj h.symm
    simp [adj,reverse]

omit [Fintype V] in
theorem into_insert (x y : V) (B : Finset V) (hy : y ∉ B) :
    into G x (insert y B) = into G x B + if G.Adj x y then 1 else 0 := by
  classical
  by_cases hadj : G.Adj x y <;> simp [into, filter_insert, hadj, hy]

omit [Fintype V] in
theorem erase_arcs (B : Finset V) {v : V} (hv : v ∈ B) :
    arcs G B B = arcs G (B.erase v) (B.erase v) + 2 * into G v B := by
  classical
  let T := B.erase v
  have hn : v ∉ T := notMem_erase _ _
  have ins : insert v T = B := insert_erase hv
  have left (P : Finset V) : arcs G B P = into G v P + arcs G T P := by
    rw [← ins]
    exact sum_insert hn
  have right : arcs G T B = into G v T + arcs G T T := by
    rw [arcs_comm G T B, left T]
  have deg : into G v B = into G v T := by
    rw [← ins, into_insert G _ _ _ hn]; simp
  change arcs G B B = arcs G T T + 2 * into G v B
  rw [left B, right, deg]
  omega

omit [Fintype V] [DecidableEq V] in
theorem into_lt (A : Finset V) {v : V} (hv : v ∈ A) : into G v A < A.card := by
  apply card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨filter_subset _ _, ?_⟩
  intro eq
  have contained : v ∈ A.filter (G.Adj v) := eq.symm ▸ hv
  exact G.loopless.irrefl v (mem_filter.mp contained).2

omit [Fintype V] in
/-- With no 4-core, at most 3b-6 undirected edges remain on b ≥ 3 vertices. -/
theorem degenerate_bound (B : Finset V) (large : 3 ≤ B.card)
    (noCore : ∀ U ⊆ B, U.Nonempty → ∃ v ∈ U, into G v U ≤ 3) :
    arcs G B B + 12 ≤ 6 * B.card := by
  classical
  induction B using Finset.strongInductionOn
  rename_i B ih
  by_cases small : B.card = 3
  · have bound : arcs G B B ≤ ∑ _v ∈ B, (2:ℕ) := by
      apply sum_le_sum
      intro v hv
      have := into_lt G B hv
      omega
    simp [small] at bound
    omega
  · have nonempty : B.Nonempty := card_pos.mp (by omega)
    obtain ⟨v,hv,low⟩ := noCore B (Subset.rfl) nonempty
    have size := card_erase_of_mem hv
    have prev := ih (B.erase v) (erase_ssubset hv) (by omega)
      (fun U hU ne => noCore U (hU.trans (erase_subset _ _)) ne)
    rw [erase_arcs G B hv]
    omega

theorem split_arcs (A B : Finset V) (reg : G.IsRegularOfDegree 7) :
    arcs G A B + arcs G A Bᶜ = 7 * A.card := by
  classical
  unfold arcs
  rw [← sum_add_distrib]
  have per (v : V) : into G v B + into G v Bᶜ = 7 := by
    simp only [into_eq,mem_compl]
    rw [card_filter_add_card_filter_not, SimpleGraph.card_neighborFinset_eq_degree, reg v]
  simp [per,Nat.mul_comm]

def IsCore (A : Finset V) : Prop :=
  A.Nonempty ∧ ∀ v ∈ A, 4 ≤ into G v A

/-- In a seven-regular graph this says precisely that every vertex has
at least as many neighbors on its own nonempty side as on the other. -/
def Friendly (A : Finset V) : Prop := IsCore G A ∧ IsCore G Aᶜ

omit [Fintype V] [DecidableEq V] in
theorem into_mono (x : V) {A B : Finset V} (h : A ⊆ B) :
    into G x A ≤ into G x B :=
  card_le_card (filter_subset_filter _ h)

theorem degree_split (reg : G.IsRegularOfDegree 7) (x : V) (A : Finset V) :
    into G x A + into G x Aᶜ = 7 := by
  classical
  simp only [into_eq, mem_compl]
  rw [card_filter_add_card_filter_not, SimpleGraph.card_neighborFinset_eq_degree, reg x]

/-- Extend disjoint cores by maximizing the first core subject to
avoiding the second. The remaining vertices form another core. -/
theorem extend_cores (reg : G.IsRegularOfDegree 7) (U W : Finset V)
    (cu : IsCore G U) (cw : IsCore G W) (hd : Disjoint U W) :
    ∃ A : Finset V, Friendly G A := by
  classical
  let choices := (univ : Finset (Finset V)).filter
    (fun A => U ⊆ A ∧ Disjoint A W ∧ IsCore G A)
  have hU : U ∈ choices := by simp [choices, hd, cu]
  obtain ⟨A,hA,hmax⟩ := choices.exists_max_image Finset.card ⟨U,hU⟩
  obtain ⟨hUA,hAW,cA⟩ := (mem_filter.mp hA).2
  have rest : W ⊆ Aᶜ := by
    intro x hx
    exact mem_compl.mpr (fun ha => disjoint_left.mp hAW ha hx)
  refine ⟨A,cA,cw.1.mono rest,?_⟩
  intro x hx
  by_cases hW : x ∈ W
  · exact (cw.2 x hW).trans (into_mono G x rest)
  by_contra fail
  have low := degree_split G reg x A
  have four : 4 ≤ into G x A := by omega
  have ext : insert x A ∈ choices := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,hUA.trans (subset_insert _ _),?_,?_,?_⟩
    · apply disjoint_left.mpr
      intro y hy hw
      rcases mem_insert.mp hy with rfl | ha
      · exact hW hw
      · exact disjoint_left.mp hAW ha hw
    · exact ⟨x,mem_insert_self _ _⟩
    · intro y hy
      apply le_trans _ (into_mono G y (subset_insert x A))
      rcases mem_insert.mp hy with rfl | ha
      · exact four
      · exact cA.2 y ha
  have larger := hmax (insert x A) ext
  rw [card_insert_of_notMem (mem_compl.mp hx)] at larger
  omega

/-- A single core U with 4|U| < n+12 already suffices. -/
theorem small_core (reg : G.IsRegularOfDegree 7) (U : Finset V)
    (cu : IsCore G U) (small : 4*U.card < Fintype.card V+12) :
    ∃ A : Finset V, Friendly G A := by
  classical
  obtain ⟨u,hu⟩ := cu.1
  have minSize := into_lt G U hu
  have udeg := cu.2 u hu
  have nU : U.card ≤ Fintype.card V := card_le_univ _
  have compSize := card_compl U
  have large : 3 ≤ Uᶜ.card := by omega
  have density : 4*U.card ≤ arcs G U U := by
    calc
      _ = ∑ _v ∈ U, (4:ℕ) := by simp [Nat.mul_comm]
      _ ≤ _ := sum_le_sum cu.2
  by_contra fail
  have noCore : ∀ W ⊆ Uᶜ, W.Nonempty → ∃ v ∈ W, into G v W ≤ 3 := by
    intro W hW neW
    by_contra! minW
    apply fail
    apply extend_cores G reg U W cu ⟨neW,?_⟩
    · exact disjoint_left.mpr (fun _ hx hxW => mem_compl.mp (hW hxW) hx)
    · intro x hx
      have := minW x hx
      omega
  have sparse := degenerate_bound G Uᶜ large noCore
  have left := split_arcs G U U reg
  have right := split_arcs G Uᶜ U reg
  rw [arcs_comm G Uᶜ U] at right
  omega

theorem dense_small_set (reg : G.IsRegularOfDegree 7) (S : Finset V)
    (small : 4*S.card < Fintype.card V+12)
    (large : 3 ≤ S.card) (dense : 6*S.card < arcs G S S+12) :
    ∃ A : Finset V, Friendly G A := by
  by_contra fail
  have peel : ∀ U ⊆ S, U.Nonempty → ∃ v ∈ U, into G v U ≤ 3 := by
    intro U hU neU
    by_contra! minU
    have size := card_le_card hU
    apply fail
    apply small_core G reg U ⟨neU,?_⟩ (by omega)
    intro x hx
    have := minU x hx
    omega
  have := degenerate_bound G S large peel
  omega

omit [Fintype V] in
theorem union_arcs (P Q : Finset V) (disjoint : Disjoint P Q) :
    arcs G (P ∪ Q) (P ∪ Q) = arcs G P P + arcs G Q Q + 2*arcs G P Q := by
  have split (B : Finset V) : arcs G (P ∪ Q) B = arcs G P B + arcs G Q B :=
    sum_union disjoint
  rw [split,arcs_comm G P (P ∪ Q),arcs_comm G Q (P ∪ Q),split,split,arcs_comm G Q P]
  omega

/-- For arbitrary disjoint moved prefixes P,Q in a seven-regular graph,
the displayed edge and weight bounds yield a friendly partition. The
weight sum may fall short of 1.5 times total size by strictly less than
six. In particular an eventually strict asymptotic bound suffices. -/
theorem friendly_from_prefixes (reg : G.IsRegularOfDegree 7)
    (P Q : Finset V) (disjoint : Disjoint P Q)
    (large : 3 ≤ P.card+Q.card)
    (small : 4*(P.card+Q.card) < Fintype.card V+12)
    (wp wq dp dq : ℤ)
    (weights : 3*((P.card:ℤ)+Q.card) < 2*(wp+wq)+12)
    (prefixP : 2*((P.card:ℤ)+wp+dp) ≤ (arcs G P P:ℤ))
    (prefixQ : 2*((Q.card:ℤ)+wq+dq) ≤ (arcs G Q Q:ℤ))
    (cross : (P.card:ℤ)+Q.card+2*dp+2*dq ≤ 2*(arcs G P Q:ℤ))
    (nonnegative : 0 ≤ dp+dq) :
    ∃ A : Finset V, Friendly G A := by
  have size := card_union_of_disjoint disjoint
  apply dense_small_set G reg (P ∪ Q) (by omega) (by omega)
  rw [union_arcs G P Q disjoint]
  omega

end SimpleGraphs

section LegalCuts

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def Coreless (A : Finset V) : Prop := ∀ U ⊆ A, ¬ IsCore G U

omit [Fintype V] [DecidableEq V] in
theorem coreless_mono {A B : Finset V} (ha : Coreless G A) (h : B ⊆ A) :
    Coreless G B :=
  fun U hU => ha U (hU.trans h)

/-- Cores sharing x must have a second common vertex adjacent to x. -/
theorem shared_neighbor (reg : G.IsRegularOfDegree 7)
    {U W : Finset V} (cu : IsCore G U) (cw : IsCore G W)
    {x : V} (xu : x ∈ U) (xw : x ∈ W) :
    ∃ y, y ∈ U ∧ y ∈ W ∧ G.Adj x y := by
  by_contra fail
  let I := U.filter (G.Adj x)
  let J := W.filter (G.Adj x)
  have dis : Disjoint I J := by
    apply disjoint_left.mpr
    intro y hy hz
    exact fail ⟨y,(mem_filter.mp hy).1,(mem_filter.mp hz).1,(mem_filter.mp hy).2⟩
  have inside : I ∪ J ⊆ G.neighborFinset x := by
    intro y hy
    rw [SimpleGraph.mem_neighborFinset]
    rcases mem_union.mp hy with a | a <;> exact (mem_filter.mp a).2
  have size := card_le_card inside
  rw [card_union_of_disjoint dis, SimpleGraph.card_neighborFinset_eq_degree, reg x] at size
  have iu : 4 ≤ I.card := cu.2 x xu
  have iw : 4 ≤ J.card := cw.2 x xw
  omega

/-- Two cores in an exception, with only u and v as possible common
vertices, must contain both, and uv is an edge. -/
theorem two_heads (reg : G.IsRegularOfDegree 7) (exc : ¬ ∃ A, Friendly G A)
    {U W : Finset V} (cu : IsCore G U) (cw : IsCore G W)
    {u v : V} (heads : ∀ x ∈ U, x ∈ W → x=u ∨ x=v) :
    u ∈ U ∧ u ∈ W ∧ v ∈ U ∧ v ∈ W ∧ G.Adj u v := by
  have intersect : ∃ x ∈ U, x ∈ W := by
    by_contra f
    apply exc
    apply extend_cores G reg U W cu cw
    exact disjoint_left.mpr (fun x hx hw => f ⟨x,hx,hw⟩)
  obtain ⟨x,hx,hx'⟩ := intersect
  obtain ⟨y,hy,hy',adj⟩ := shared_neighbor G reg cu cw hx hx'
  have neq := adj.ne
  rcases heads x hx hx' with rfl | rfl
  · rcases heads y hy hy' with h | h
    · exact (neq h.symm).elim
    · subst v
      exact ⟨hx,hx',hy,hy',adj⟩
  · rcases heads y hy hy' with h | h
    · subst u
      exact ⟨hy,hy',hx,hx',adj.symm⟩
    · exact (neq h.symm).elim

theorem enlarged_cores (reg : G.IsRegularOfDegree 7) (exc : ¬ ∃ A, Friendly G A)
    {A B U W : Finset V} (dis : Disjoint A B)
    {u v : V} (left : U ⊆ insert v A) (right : W ⊆ insert u B)
    (cu : IsCore G U) (cw : IsCore G W) :
    u ∈ U ∧ u ∈ W ∧ v ∈ U ∧ v ∈ W ∧ G.Adj u v := by
  apply two_heads G reg exc cu cw
  intro x hx hw
  rcases mem_insert.mp (left hx) with a | a
  · exact Or.inr a
  rcases mem_insert.mp (right hw) with b | b
  · exact Or.inl b
  exact (disjoint_left.mp dis a b).elim

omit [Fintype V] [DecidableEq V] in
theorem core_witness {A : Finset V} (fail : ¬ Coreless G A) :
    ∃ U ⊆ A, IsCore G U := by
  by_contra f
  exact fail (fun U h c => f ⟨U,h,c⟩)

/-- Either head can move alone, or exchanging both is legal. This is
the combinatorial step used at each point of a legal interleaving. -/
theorem legal_heads (reg : G.IsRegularOfDegree 7) (exc : ¬ ∃ A, Friendly G A)
    {A B : Finset V} (dis : Disjoint A B)
    (ca : Coreless G A) (cb : Coreless G B)
    {u v : V} (hu : u ∈ A) (hv : v ∈ B) :
    (Coreless G (A.erase u) ∧ Coreless G (insert u B)) ∨
    (Coreless G (insert v A) ∧ Coreless G (B.erase v)) ∨
    (Coreless G (insert v (A.erase u)) ∧
      Coreless G (insert u (B.erase v)) ∧ G.Adj u v) := by
  by_cases aub : Coreless G (insert u B)
  · exact Or.inl ⟨coreless_mono G ca (erase_subset _ _),aub⟩
  by_cases bva : Coreless G (insert v A)
  · exact Or.inr (Or.inl ⟨bva,coreless_mono G cb (erase_subset _ _)⟩)
  obtain ⟨U,hU,cU⟩ := core_witness G bva
  obtain ⟨W,hW,cW⟩ := core_witness G aub
  have neq : u ≠ v := by
    intro f
    exact disjoint_left.mp dis hu (f.symm ▸ hv)
  have edge := (enlarged_cores G reg exc dis hU hW cU cW).2.2.2.2
  refine Or.inr (Or.inr ⟨?_,?_,edge⟩)
  · intro T hT cT
    have sub : T ⊆ insert v A := hT.trans (insert_subset_insert _ (erase_subset _ _))
    have inside := (enlarged_cores G reg exc dis sub hW cT cW).1
    rcases mem_insert.mp (hT inside) with same | rem
    · exact neq same
    · exact notMem_erase _ _ rem
  · intro T hT cT
    have sub : T ⊆ insert u B := hT.trans (insert_subset_insert _ (erase_subset _ _))
    have inside := (enlarged_cores G reg exc dis hU sub cU cT).2.2.2.1
    rcases mem_insert.mp (hT inside) with same | rem
    · exact neq same.symm
    · exact notMem_erase _ _ rem

def width (A : Finset V) : ℕ := arcs G A Aᶜ

theorem width_compl (A : Finset V) : width G Aᶜ = width G A := by
  unfold width
  rw [compl_compl,arcs_comm]

theorem erase_width (reg : G.IsRegularOfDegree 7)
    (A : Finset V) {x : V} (hx : x ∈ A) :
    width G (A.erase x)+7 = width G A+2*into G x A := by
  unfold width
  have before := split_arcs G A A reg
  have after := split_arcs G (A.erase x) (A.erase x) reg
  have rem := erase_arcs G A hx
  have size := card_erase_of_mem hx
  have positive : 0 < A.card := card_pos.mpr ⟨x,hx⟩
  omega

def MinimumLegal (A : Finset V) : Prop :=
  Coreless G A ∧ Coreless G Aᶜ ∧
    ∀ T, Coreless G T → Coreless G Tᶜ → width G A ≤ width G T

theorem minimum_compl {A : Finset V} (minA : MinimumLegal G A) :
    MinimumLegal G Aᶜ := by
  refine ⟨minA.2.1, by simpa using minA.1, ?_⟩
  intro T hT hC
  rw [width_compl]
  exact minA.2.2 T hT hC

theorem maximum_coreless (reg : G.IsRegularOfDegree 7)
    {A : Finset V} (best : ∀ T, width G T ≤ width G A) :
    Coreless G A := by
  intro U sub cU
  obtain ⟨x,hx⟩ := cU.1
  have high := (cU.2 x hx).trans (into_mono G x sub)
  have inc := erase_width G reg A (sub hx)
  have dec := best (A.erase x)
  omega

theorem minimum_exists (reg : G.IsRegularOfDegree 7) :
    ∃ A : Finset V, MinimumLegal G A := by
  classical
  obtain ⟨B,_,best⟩ := (univ : Finset (Finset V)).exists_max_image
    (width G) ⟨∅,mem_univ _⟩
  have l : Coreless G B := maximum_coreless G reg (fun T => best T (mem_univ _))
  have r : Coreless G Bᶜ := by
    apply maximum_coreless G reg
    intro T
    rw [width_compl]
    exact best T (mem_univ _)
  let choices := (univ : Finset (Finset V)).filter
    (fun A => Coreless G A ∧ Coreless G Aᶜ)
  have first : B ∈ choices := mem_filter.mpr ⟨mem_univ _,l,r⟩
  obtain ⟨A,hA,small⟩ := choices.exists_min_image (width G) ⟨B,first⟩
  exact ⟨A,(mem_filter.mp hA).2.1,(mem_filter.mp hA).2.2,
    fun T hT hC => small T (mem_filter.mpr ⟨mem_univ _,hT,hC⟩)⟩

theorem legal_nonempty [Nonempty V] (reg : G.IsRegularOfDegree 7)
    {A : Finset V} (minA : MinimumLegal G A) :
    A.Nonempty := by
  by_contra fail
  have empty := not_nonempty_iff_eq_empty.mp fail
  subst A
  have forbidden := minA.2.1
  rw [compl_empty] at forbidden
  apply forbidden univ Subset.rfl
  refine ⟨univ_nonempty,?_⟩
  intro x hx
  rw [into_eq]
  simp [SimpleGraph.card_neighborFinset_eq_degree,reg x]

theorem defect_exists [Nonempty V] (reg : G.IsRegularOfDegree 7)
    {A : Finset V} (minA : MinimumLegal G A) :
    ∃ x ∈ A, into G x A ≤ 3 := by
  by_contra! high
  apply minA.1 A Subset.rfl
  exact ⟨legal_nonempty G reg minA, fun x hx => high x hx⟩

theorem blocked (reg : G.IsRegularOfDegree 7)
    {A : Finset V} (minA : MinimumLegal G A)
    {x : V} (hx : x ∈ A) (low : into G x A ≤ 3) :
    ¬ Coreless G (insert x Aᶜ) := by
  intro supposed
  have fresh : (A.erase x)ᶜ = insert x Aᶜ := by
    ext v
    simp
  have comparison := minA.2.2 (A.erase x)
    (coreless_mono G minA.1 (erase_subset _ _)) (by rw [fresh]; exact supposed)
  have moved := erase_width G reg A hx
  omega

theorem opposite_defects (reg : G.IsRegularOfDegree 7) (exc : ¬ ∃ A, Friendly G A)
    {A : Finset V} (minA : MinimumLegal G A)
    {u v : V} (hu : u ∈ A) (hv : v ∈ Aᶜ)
    (du : into G u A ≤ 3) (dv : into G v Aᶜ ≤ 3) :
    G.Adj u v ∧ into G u A = 3 ∧ into G v Aᶜ = 3 := by
  have left := blocked G reg (minimum_compl G minA) hv dv
  rw [compl_compl] at left
  obtain ⟨U,hU,cU⟩ := core_witness G left
  obtain ⟨W,hW,cW⟩ := core_witness G (blocked G reg minA hu du)
  have dis : Disjoint A Aᶜ := disjoint_left.mpr (fun _ ha hc => mem_compl.mp hc ha)
  obtain ⟨uin,_,_,vin,edge⟩ := enlarged_cores G reg exc dis hU hW cU cW
  have upperU := (cU.2 u uin).trans (into_mono G u hU)
  have upperV := (cW.2 v vin).trans (into_mono G v hW)
  rw [into_insert G _ _ _ (mem_compl.mp hv), if_pos edge] at upperU
  rw [into_insert G _ _ _ (fun hc => mem_compl.mp hc hu), if_pos edge.symm] at upperV
  exact ⟨edge, by omega, by omega⟩

theorem own_minimum [Nonempty V] (reg : G.IsRegularOfDegree 7)
    (exc : ¬ ∃ A, Friendly G A) {A : Finset V} (minA : MinimumLegal G A)
    (u : V) (hu : u ∈ A) : 3 ≤ into G u A := by
  obtain ⟨v,hv,dv⟩ := defect_exists G reg (minimum_compl G minA)
  by_cases du : into G u A ≤ 3
  · exact (opposite_defects G reg exc minA hu hv du dv).2.1.ge
  · omega

theorem at_most_four_defects [Nonempty V] (reg : G.IsRegularOfDegree 7)
    (exc : ¬ ∃ A, Friendly G A) {A : Finset V} (minA : MinimumLegal G A) :
    (A.filter (fun u => into G u A ≤ 3)).card ≤ 4 := by
  obtain ⟨v,hv,dv⟩ := defect_exists G reg (minimum_compl G minA)
  have minV := own_minimum G reg exc (minimum_compl G minA) v hv
  have seven := degree_split G reg v A
  have sub : A.filter (fun u => into G u A ≤ 3) ⊆ A.filter (G.Adj v) := by
    intro u h
    obtain ⟨hu,du⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨hu,(opposite_defects G reg exc minA hu hv du dv).1.symm⟩
  exact (card_le_card sub).trans (show into G v A ≤ 4 by omega)

omit [Fintype V] in
theorem coreless_bound {A : Finset V} (ca : Coreless G A)
    (large : 3 ≤ A.card) : arcs G A A + 12 ≤ 6*A.card := by
  apply degenerate_bound G A large
  intro U sub neU
  by_contra! high
  exact ca U sub ⟨neU,fun x hx => high x hx⟩

theorem shore_size [Nonempty V] (reg : G.IsRegularOfDegree 7)
    (exc : ¬ ∃ A, Friendly G A) {A : Finset V} (minA : MinimumLegal G A) :
    Fintype.card V+12 ≤ 5*A.card := by
  obtain ⟨v,hv,dv⟩ := defect_exists G reg (minimum_compl G minA)
  have minV := own_minimum G reg exc (minimum_compl G minA) v hv
  have less := into_lt G Aᶜ hv
  have large : 3 ≤ Aᶜ.card := by omega
  have sparse := coreless_bound G minA.2.1 large
  have dense : 3*A.card ≤ arcs G A A := by
    calc
      _ = ∑ _v ∈ A, (3:ℕ) := by simp [Nat.mul_comm]
      _ ≤ _ := sum_le_sum (own_minimum G reg exc minA)
  have left := split_arcs G A A reg
  have right := split_arcs G Aᶜ A reg
  rw [arcs_comm G Aᶜ A] at right
  have size := card_compl A
  omega

/-- A signed isolated cost for moving I off its original shore A. -/
def isolatedCost (A I : Finset V) : ℤ :=
  2*(arcs G I A:ℤ)-7*(I.card:ℤ)-(arcs G I I:ℤ)

omit [Fintype V] in
theorem left_union_arcs (B P Q : Finset V) (disjoint : Disjoint P Q) :
    arcs G (P ∪ Q) B = arcs G P B + arcs G Q B := sum_union disjoint

/-- Exact change in width for moving the two specified sets at once. -/
theorem joint_width (reg : G.IsRegularOfDegree 7)
    (A I J : Finset V) (hi : I ⊆ A) (hj : J ⊆ Aᶜ) :
    (width G ((A \ I) ∪ J):ℤ)-(width G A:ℤ) =
      isolatedCost G A I + isolatedCost G Aᶜ J + 2*(arcs G I J:ℤ) := by
  let P := A \ I
  have dis : Disjoint P I := disjoint_left.mpr (fun _ h => (mem_sdiff.mp h).2)
  have ds : Disjoint P J := by
    apply disjoint_left.mpr
    intro v hv hJ
    exact mem_compl.mp (hj hJ) (mem_sdiff.mp hv).1
  have parts : P ∪ I = A := by
    ext v
    constructor
    · intro h
      rcases mem_union.mp h with hp | i
      · exact (mem_sdiff.mp hp).1
      · exact hi i
    · intro h
      by_cases i : v ∈ I
      · exact mem_union.mpr (Or.inr i)
      · exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨h,i⟩))
  have size := card_union_of_disjoint dis
  have size' := card_union_of_disjoint ds
  have left := union_arcs G P I dis
  have right := union_arcs G P J ds
  have incoming := left_union_arcs G I P I dis
  have outgoing := left_union_arcs G J P I dis
  rw [parts] at size left incoming outgoing
  rw [arcs_comm G A I] at incoming
  rw [arcs_comm G A J] at outgoing
  have split := split_arcs G J A reg
  have before := split_arcs G A A reg
  have after := split_arcs G (P ∪ J) (P ∪ J) reg
  change (width G (P ∪ J):ℤ)-(width G A:ℤ) = _
  unfold width isolatedCost
  omega

/-- Any two moved prefixes that reach a legal state satisfy the
contact lower bound. The peeling data enter as the two exact changes. -/
theorem legal_contacts_graph (reg : G.IsRegularOfDegree 7)
    (A I J : Finset V) (hi : I ⊆ A) (hj : J ⊆ Aᶜ)
    (minA : MinimumLegal G A)
    (after : Coreless G ((A \ I) ∪ J))
    (opposite : Coreless G ((A \ I) ∪ J)ᶜ)
    (di dj : ℤ)
    (peelI : isolatedCost G A I = -(I.card:ℤ)-2*di)
    (peelJ : isolatedCost G Aᶜ J = -(J.card:ℤ)-2*dj) :
    (I.card:ℤ)+J.card+2*di+2*dj ≤ 2*(arcs G I J:ℤ) := by
  have legal := minA.2.2 _ after opposite
  have delta := joint_width G reg A I J hi hj
  omega

/-- Weight of a prefix calculated from its original own degrees. -/
def degreeWeight (A P : Finset V) : ℤ :=
  (arcs G P A:ℤ)-4*(P.card:ℤ)

/-- Thus for disjoint prefixes in a legal state, their own-degree
weights alone suffice once the indicated density threshold has been
reached. Peeling is used only through two nonnegative deficiencies,
which are expressed here as lower bounds on the prefix edge counts. -/
theorem friendly_from_legal_prefixes (reg : G.IsRegularOfDegree 7)
    (A P Q : Finset V) (hp : P ⊆ A) (hq : Q ⊆ Aᶜ)
    (minA : MinimumLegal G A)
    (after : Coreless G ((A \ P) ∪ Q))
    (opposite : Coreless G ((A \ P) ∪ Q)ᶜ)
    (large : 3 ≤ P.card+Q.card)
    (small : 4*(P.card+Q.card) < Fintype.card V+12)
    (weights : 3*((P.card:ℤ)+Q.card) <
      2*(degreeWeight G A P+degreeWeight G Aᶜ Q)+12)
    (peelP : 2*((P.card:ℤ)+degreeWeight G A P) ≤ (arcs G P P:ℤ))
    (peelQ : 2*((Q.card:ℤ)+degreeWeight G Aᶜ Q) ≤ (arcs G Q Q:ℤ)) :
    ∃ S : Finset V, Friendly G S := by
  have dis : Disjoint P Q :=
    disjoint_left.mpr (fun _ p q => mem_compl.mp (hq q) (hp p))
  have legal := minA.2.2 _ after opposite
  have delta := joint_width G reg A P Q hp hq
  apply friendly_from_prefixes G reg P Q dis large small
    (degreeWeight G A P) (degreeWeight G Aᶜ Q) 0 0 weights
  · simpa using peelP
  · simpa using peelQ
  · unfold isolatedCost at delta
    unfold degreeWeight at peelP peelQ
    omega
  · omega

end LegalCuts

end PrefixDensityGraph

namespace PrefixDensityRows

structure Row where
  m : ℕ
  v : ℕ
  h : ℕ

def Row.old (r : Row) : ℚ := (r.m:ℚ)/10000
def Row.target (r : Row) : ℚ := (r.v:ℚ)/10000
def Row.rho (r : Row) : ℚ := (r.h:ℚ)/1000
def Row.d (r : Row) : ℚ := 5-2*r.old
def Row.E (r : Row) (x : ℚ) := r.target-2*x
def Row.B (r : Row) (x : ℚ) := (2-r.old)*x
def Row.J (r : Row) (x : ℚ) := (1-(r.d-1)*x-r.rho*r.E x)/r.d
def Row.lo (r : Row) := (1-r.rho*r.target)/(r.d*r.d+r.d-1-2*r.rho)
def Row.hi (r : Row) := (1-r.rho*r.target)/(r.d-2*r.rho)

def Domain (r : Row) : Prop :=
  r.old < r.target ∧ r.target < 2 ∧ 0 < r.rho ∧ r.rho ≤ 4/5 ∧
  0 < r.d-1-2*r.rho ∧ 0 < 1-r.rho*r.target ∧
  0 < r.lo ∧ r.lo < r.hi ∧ r.hi < 1/2

end PrefixDensityRows

/-!
# Interleaving ordered legal moves in a degree-seven exception

The two input orders are independent. Neither is required to be a peeling
order. A step advances one list or exchanges both heads simultaneously.
-/

namespace PrefixDensityGraph

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A list represented by its prefix sets, specified only through length a. -/
def PrefixChain (A : Finset V) (P : ℕ → Finset V) (a : ℕ) : Prop :=
  P 0 = ∅ ∧ ∀ i, i < a → ∃ u ∈ A, u ∉ P i ∧ P (i+1) = insert u (P i)

section Chains
omit [Fintype V]
variable {A : Finset V} {P : ℕ → Finset V} {a : ℕ}

theorem PrefixChain.subset (hp : PrefixChain A P a) {i : ℕ} (hi : i ≤ a) :
    P i ⊆ A := by
  induction i with
  | zero => rw [hp.1]; exact empty_subset _
  | succ i ih =>
    obtain ⟨v, hv, _, he⟩ := hp.2 i hi
    rw [he]
    exact insert_subset hv (ih (by omega))

theorem PrefixChain.card (hp : PrefixChain A P a) {i : ℕ} (hi : i ≤ a) :
    (P i).card = i := by
  induction i with
  | zero => rw [hp.1]; exact card_empty
  | succ i ih =>
    obtain ⟨v, _, hv, he⟩ := hp.2 i hi
    rw [he, card_insert_of_notMem hv, ih (by omega)]

theorem PrefixChain.mono (hp : PrefixChain A P a) {i j : ℕ} (hi : i ≤ j) (hj : j ≤ a) :
    P i ⊆ P j := by
  induction j with
  | zero =>
    obtain rfl : i = 0 := by omega
    exact Subset.rfl
  | succ j ih =>
    by_cases h : i = j+1
    · subst i; exact Subset.rfl
    obtain ⟨v, _, _, he⟩ := hp.2 j hj
    rw [he]
    exact (ih (by omega) (by omega)).trans (subset_insert _ _)

theorem PrefixChain.truncate (hp : PrefixChain A P a) {i : ℕ} (hi : i ≤ a) :
    PrefixChain A P i :=
  ⟨hp.1, fun j hj => hp.2 j (lt_of_lt_of_le hj hi)⟩

end Chains

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- While both lists have a next head, a legal state can always advance by
one entry on one or both sides. -/
theorem interleave_step (reg : G.IsRegularOfDegree 7) (exc : ¬ ∃ S, Friendly G S)
    {A : Finset V} {P Q : ℕ → Finset V} {a b : ℕ}
    (hp : PrefixChain A P a) (hq : PrefixChain Aᶜ Q b)
    {i j : ℕ} (hi : i < a) (hj : j < b)
    (cl : Coreless G ((A \ P i) ∪ Q j)) (cr : Coreless G ((A \ P i) ∪ Q j)ᶜ) :
    ∃ x y, i ≤ x ∧ x ≤ i+1 ∧ j ≤ y ∧ y ≤ j+1 ∧ i+j < x+y ∧
      Coreless G ((A \ P x) ∪ Q y) ∧ Coreless G ((A \ P x) ∪ Q y)ᶜ := by
  obtain ⟨u, ua, un, pu⟩ := hp.2 i hi
  obtain ⟨v, vb, vn, qv⟩ := hq.2 j hj
  let L := (A \ P i) ∪ Q j
  have hv : v ∈ Lᶜ := by
    apply mem_compl.mpr
    intro h
    rcases mem_union.mp h with h | h
    · exact mem_compl.mp vb (mem_sdiff.mp h).1
    · exact vn h
  have hu : u ∈ L := mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨ua, un⟩))
  have du : u ∉ Q j := fun h => mem_compl.mp (hq.subset hj.le h) ua
  have up : (A \ P (i+1)) ∪ Q j = L.erase u := by
    rw [pu]
    ext z
    by_cases he : z = u
    · subst z; simp [du]
    · simp [L, he]
  have add (x : ℕ) : (A \ P x) ∪ Q (j+1) = insert v ((A \ P x) ∪ Q j) := by
    rw [qv]
    ext z
    by_cases he : z = v
    · subst z; simp
    · simp [he]
  have revU : (L.erase u)ᶜ = insert u Lᶜ := by
    ext z
    by_cases he : z = u
    · subst z; simp
    · simp [he]
  have revV : (insert v L)ᶜ = Lᶜ.erase v := by
    ext z
    by_cases he : z = v
    · subst z; simp
    · simp [he]
  have ne : u ≠ v := fun h => mem_compl.mp vb (h ▸ ua)
  have revUV : (insert v (L.erase u))ᶜ = insert u (Lᶜ.erase v) := by
    ext z
    by_cases he : z = u
    · subst z; simp [ne]
    · by_cases he' : z = v
      · subst z; simp [Ne.symm ne]
      · simp [he, he']
  have dis : Disjoint L Lᶜ := disjoint_left.mpr (fun _ h hc => mem_compl.mp hc h)
  rcases legal_heads G reg exc dis cl cr hu hv with r | r | r
  · refine ⟨i+1, j, by omega, by omega, by omega, by omega, by omega, ?_⟩
    rw [up, revU]
    exact r
  · refine ⟨i, j+1, by omega, by omega, by omega, by omega, by omega, ?_⟩
    rw [add]
    change Coreless G (insert v L) ∧ Coreless G (insert v L)ᶜ
    rw [revV]
    exact r
  · refine ⟨i+1, j+1, by omega, by omega, by omega, by omega, by omega, ?_⟩
    rw [add, up, revUV]
    exact ⟨r.1, r.2.1⟩

/-- Given a stopping predicate true on both terminal edges, find two consecutive
legal states straddling it. Monotonicity of the predicate is not required. -/
theorem interleave_until (reg : G.IsRegularOfDegree 7) (exc : ¬ ∃ S, Friendly G S)
    {A : Finset V} {P Q : ℕ → Finset V} {a b : ℕ}
    (ca : Coreless G A) (cb : Coreless G Aᶜ)
    (hp : PrefixChain A P a) (hq : PrefixChain Aᶜ Q b)
    (stop : ℕ → ℕ → Prop) (start : ¬ stop 0 0)
    (doneA : ∀ j, j ≤ b → stop a j) (doneB : ∀ i, i ≤ a → stop i b) :
    ∃ i j x y, x ≤ a ∧ y ≤ b ∧ i ≤ x ∧ x ≤ i+1 ∧ j ≤ y ∧ y ≤ j+1 ∧
       i+j < x+y ∧ ¬ stop i j ∧ stop x y ∧
       Coreless G ((A \ P i) ∪ Q j) ∧ Coreless G ((A \ P i) ∪ Q j)ᶜ ∧
       Coreless G ((A \ P x) ∪ Q y) ∧ Coreless G ((A \ P x) ∪ Q y)ᶜ := by
  by_contra bad
  have reach (k : ℕ) : ∃ i j, i ≤ a ∧ j ≤ b ∧ k ≤ i+j ∧ ¬ stop i j ∧
      Coreless G ((A \ P i) ∪ Q j) ∧ Coreless G ((A \ P i) ∪ Q j)ᶜ := by
    induction k with
    | zero =>
      refine ⟨0, 0, by omega, by omega, by omega, start, ?_⟩
      simpa [hp.1, hq.1] using And.intro ca cb
    | succ k ih =>
      obtain ⟨i,j,hi,hj,hk,hstop,cl,cr⟩ := ih
      have hia : i < a := lt_of_le_of_ne hi (by
        intro e
        subst i
        exact hstop (doneA j hj))
      have hjb : j < b := lt_of_le_of_ne hj (by
        intro e
        subst j
        exact hstop (doneB i hi))
      obtain ⟨x,y,hix,hxi,hjy,hyj,hs,cl',cr'⟩ :=
        interleave_step G reg exc hp hq hia hjb cl cr
      refine ⟨x,y,by omega,by omega,by omega,?_,cl',cr'⟩
      intro halt
      exact bad ⟨i,j,x,y,by omega,by omega,hix,hxi,hjy,hyj,hs,hstop,halt,cl,cr,cl',cr'⟩
  obtain ⟨i,j,hi,hj,hk,_⟩ := reach (a+b+1)
  omega

/-- Interleave two arbitrary lists through the end of either list. -/
theorem interleave_end (reg : G.IsRegularOfDegree 7) (exc : ¬ ∃ S, Friendly G S)
    {A : Finset V} {P Q : ℕ → Finset V} {a b : ℕ}
    (ca : Coreless G A) (cb : Coreless G Aᶜ)
    (hp : PrefixChain A P a) (hq : PrefixChain Aᶜ Q b) :
    ∃ i j, i ≤ a ∧ j ≤ b ∧ (i=a ∨ j=b) ∧
      Coreless G ((A \ P i) ∪ Q j) ∧ Coreless G ((A \ P i) ∪ Q j)ᶜ := by
  by_cases hz : 0 = a ∨ 0 = b
  · refine ⟨0, 0, by omega, by omega, hz, ?_⟩
    simpa [hp.1, hq.1] using And.intro ca cb
  obtain ⟨_,_,i,j,hi,hj,_,_,_,_,_,_,stop,_,_,cl,cr⟩ :=
    interleave_until G reg exc ca cb hp hq (fun x y => x=a ∨ y=b) hz
      (fun _ _ => Or.inl rfl) (fun _ _ => Or.inr rfl)
  exact ⟨i,j,hi,hj,stop,cl,cr⟩

/-- A total of u moved vertices can be reached with at most one extra vertex
because only a simultaneous exchange can skip a size. -/
theorem interleave_size (reg : G.IsRegularOfDegree 7) (exc : ¬ ∃ S, Friendly G S)
    {A : Finset V} {P Q : ℕ → Finset V} {a b : ℕ}
    (ca : Coreless G A) (cb : Coreless G Aᶜ)
    (hp : PrefixChain A P a) (hq : PrefixChain Aᶜ Q b)
    (u : ℕ) (ha : u ≤ a) (hb : u ≤ b) :
    ∃ i j, i ≤ a ∧ j ≤ b ∧ u ≤ i+j ∧ i+j ≤ u+1 ∧
      Coreless G ((A \ P i) ∪ Q j) ∧ Coreless G ((A \ P i) ∪ Q j)ᶜ := by
  by_cases hz : u = 0
  · refine ⟨0, 0, by omega, by omega, by omega, by omega, ?_⟩
    simpa [hp.1, hq.1] using And.intro ca cb
  obtain ⟨x,y,i,j,hi,hj,hxi,hix,hyj,hjy,_,first,stop,_,_,cl,cr⟩ :=
    interleave_until G reg exc ca cb hp hq (fun x y => u ≤ x+y) (by omega)
      (fun _ _ => by omega) (fun _ _ => by omega)
  exact ⟨i,j,hi,hj,stop,by omega,cl,cr⟩

/-- Restarting from a minimum legal cut, an order with negative final cost
after reserving all opposite contacts must rise to the full opposite length
somewhere along the way. The P list need not itself be a peeling order. -/
theorem required_peak (reg : G.IsRegularOfDegree 7) (exc : ¬ ∃ S, Friendly G S)
    {A : Finset V} {P Q : ℕ → Finset V} {a b : ℕ}
    (minA : MinimumLegal G A)
    (hp : PrefixChain A P a) (hq : PrefixChain Aᶜ Q b)
    (peel : ∀ j, j ≤ b → isolatedCost G Aᶜ (Q j) ≤ -(j:ℤ))
    (negative : isolatedCost G A (P a) + 2*(arcs G (P a) (Q b):ℤ) < 0) :
    ∃ i ≤ a, (b:ℤ) ≤ isolatedCost G A (P i) + 2*(arcs G (P i) (Q b):ℤ) := by
  obtain ⟨i,j,hi,hj,hend,cl,cr⟩ :=
    interleave_end G reg exc minA.1 minA.2.1 hp hq
  have legal := minA.2.2 _ cl cr
  have eq := joint_width G reg A (P i) (Q j) (hp.subset hi) (hq.subset hj)
  have dec := peel j hj
  have mono : arcs G (P i) (Q j) ≤ arcs G (P i) (Q b) := by
    unfold arcs
    exact sum_le_sum (fun x _ => into_mono G x (hq.mono hj le_rfl))
  have temp : (j:ℤ) ≤ isolatedCost G A (P i) + 2*(arcs G (P i) (Q b):ℤ) := by omega
  rcases hend with h | h
  · subst i
    omega
  · subst j
    exact ⟨i,hi,temp⟩

/-- All contacts with a subset of the opposite shore must fit into the
crossing degree left over from the original own degrees. -/
theorem contact_capacity (reg : G.IsRegularOfDegree 7)
    {A P Q : Finset V} (hp : P ⊆ A) :
    (arcs G P Q:ℤ) ≤ 3*(Q.card:ℤ) - degreeWeight G Aᶜ Q := by
  have mono : arcs G Q P ≤ arcs G Q A := by
    unfold arcs
    exact sum_le_sum (fun x _ => into_mono G x hp)
  have sum := split_arcs G Q A reg
  rw [arcs_comm G P Q]
  unfold degreeWeight
  omega

/-- A detour of cost strictly below the other prefix length at every
step must have nonnegative final cost, even if it does not peel. -/
theorem low_peak_obstruction (reg : G.IsRegularOfDegree 7) (exc : ¬ ∃ S, Friendly G S)
    {A : Finset V} {P Q : ℕ → Finset V} {a b : ℕ}
    (minA : MinimumLegal G A)
    (hp : PrefixChain A P a) (hq : PrefixChain Aᶜ Q b)
    (peel : ∀ j, j ≤ b → isolatedCost G Aᶜ (Q j) ≤ -(j:ℤ))
    (low : ∀ i, i ≤ a → isolatedCost G A (P i) + 2*(arcs G (P i) (Q b):ℤ) < (b:ℤ)) :
    0 ≤ isolatedCost G A (P a) + 2*(arcs G (P a) (Q b):ℤ) := by
  by_contra! hneg
  obtain ⟨i,hi,cost⟩ := required_peak G reg exc minA hp hq peel hneg
  exact (low i hi).not_ge cost

/-- The original cost deficit of a low-peak subset is bounded by twice the
residual contact budget on the opposite prefix. -/
theorem low_peak_capacity (reg : G.IsRegularOfDegree 7) (exc : ¬ ∃ S, Friendly G S)
    {A : Finset V} {P Q : ℕ → Finset V} {a b : ℕ}
    (minA : MinimumLegal G A)
    (hp : PrefixChain A P a) (hq : PrefixChain Aᶜ Q b)
    (peel : ∀ j, j ≤ b → isolatedCost G Aᶜ (Q j) ≤ -(j:ℤ))
    (low : ∀ i, i ≤ a → isolatedCost G A (P i) + 2*(arcs G (P i) (Q b):ℤ) < (b:ℤ)) :
    -(isolatedCost G A (P a)) ≤ 2*(3*(b:ℤ)-degreeWeight G Aᶜ (Q b)) := by
  have ob := low_peak_obstruction G reg exc minA hp hq peel low
  have cap := contact_capacity G reg (Q := Q b) (hp.subset (le_refl a))
  rw [hq.card (le_refl b)] at cap
  omega

/-- Both prefix-length ratios, with their actual degree weights. -/
theorem legal_prefix_balance (reg : G.IsRegularOfDegree 7)
    {A P Q : Finset V} (hp : P ⊆ A) (hq : Q ⊆ Aᶜ)
    (minA : MinimumLegal G A)
    (cl : Coreless G ((A \ P) ∪ Q)) (cr : Coreless G ((A \ P) ∪ Q)ᶜ)
    (peelP : isolatedCost G A P ≤ -(P.card:ℤ))
    (peelQ : isolatedCost G Aᶜ Q ≤ -(Q.card:ℤ)) :
    (P.card:ℤ) + Q.card ≤ 2*(arcs G P Q:ℤ) ∧
    (P.card:ℤ) ≤ 5*(Q.card:ℤ) - 2*degreeWeight G Aᶜ Q ∧
    (Q.card:ℤ) ≤ 5*(P.card:ℤ) - 2*degreeWeight G A P := by
  have left := contact_capacity G reg (Q := Q) hp
  have right := contact_capacity G reg (Q := P) hq
  rw [compl_compl, arcs_comm G Q P] at right
  have legal := minA.2.2 _ cl cr
  have eq := joint_width G reg A P Q hp hq
  omega

/-- Every legal peeling state with total size u has at least u/14 vertices
on either side, so both lists grow whenever their combined length grows. -/
theorem legal_prefix_lengths (reg : G.IsRegularOfDegree 7)
    {A P Q : Finset V} (hp : P ⊆ A) (hq : Q ⊆ Aᶜ)
    (minA : MinimumLegal G A)
    (cl : Coreless G ((A \ P) ∪ Q)) (cr : Coreless G ((A \ P) ∪ Q)ᶜ)
    (peelP : isolatedCost G A P ≤ -(P.card:ℤ))
    (peelQ : isolatedCost G Aᶜ Q ≤ -(Q.card:ℤ)) :
    P.card + Q.card ≤ 14*P.card ∧ P.card + Q.card ≤ 14*Q.card := by
  have both := (legal_prefix_balance G reg hp hq minA cl cr peelP peelQ).1
  have left := split_arcs G P Q reg
  have right := split_arcs G Q P reg
  rw [arcs_comm G Q P] at right
  omega

end PrefixDensityGraph

namespace PrefixDensityGraph
open Finset

variable {V : Type} [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A peeling step changes isolated cost by twice the current remaining
degree, minus seven. The looplessness of G lets us count before removal. -/
theorem peeling_step_cost {A S : Finset V} (hS : S ⊆ A)
    {v : V} (hv : v ∉ S) :
    isolatedCost G A (insert v S) =
      isolatedCost G A S + 2 * (into G v (A \ S) : ℤ) - 7 := by
  have split : into G v A = into G v (A \ S) + into G v S := by
    have hdis : Disjoint ((A \ S).filter (G.Adj v)) (S.filter (G.Adj v)) := by
      apply disjoint_left.mpr
      intro z hz hz'
      exact (mem_sdiff.mp (mem_filter.mp hz).1).2 (mem_filter.mp hz').1
    unfold into
    rw [← card_union_of_disjoint hdis, ← filter_union, sdiff_union_of_subset hS]
  have outer : arcs G (insert v S) A = into G v A + arcs G S A :=
    sum_insert hv
  have inner := erase_arcs G (insert v S) (mem_insert_self v S)
  rw [erase_insert hv, into_insert G v v S hv] at inner
  simp only [SimpleGraph.irrefl, if_false, Nat.add_zero] at inner
  unfold isolatedCost
  rw [outer, inner, card_insert_of_notMem hv]
  omega

/-- Every coreless finite shore has a complete peeling order. The cost
bound holds at every prefix, even the empty one. -/
theorem peeling_prefixes_strong (A : Finset V) (ca : Coreless G A) :
    ∃ P : ℕ → Finset V, P 0 = ∅ ∧
      (∀ i : ℕ, i < A.card → ∃ v ∈ A, v ∉ P i ∧ P (i+1) = insert v (P i) ∧
        into G v (A \ P i) ≤ 3) ∧
      ∀ i : ℕ, i ≤ A.card → P i ⊆ A ∧ (P i).card = i ∧
        isolatedCost G A (P i) ≤ -(i : ℤ) := by
  classical
  have advance (S : Finset V) :
      ∃ T : Finset V, S.card < A.card →
        ∃ v ∈ A, v ∉ S ∧ T = insert v S ∧ into G v (A \ S) ≤ 3 := by
    by_cases lt : S.card < A.card
    · have ne : (A \ S).Nonempty := by
        apply sdiff_nonempty.mpr
        exact fun sub => (Nat.not_le_of_lt lt) (card_le_card sub)
      have low : ∃ v ∈ A \ S, into G v (A \ S) ≤ 3 := by
        by_contra! high
        exact ca (A \ S) sdiff_subset ⟨ne, fun x hx => high x hx⟩
      obtain ⟨v, hv, hd⟩ := low
      exact ⟨insert v S, fun _ => ⟨v, (mem_sdiff.mp hv).1, (mem_sdiff.mp hv).2, rfl, hd⟩⟩
    · exact ⟨S, fun h => (lt h).elim⟩
  choose next hnext using advance
  let P : ℕ → Finset V := Nat.rec ∅ (fun _ S => next S)
  have step (i : ℕ) (lt : (P i).card < A.card) :
      ∃ v ∈ A, v ∉ P i ∧ P (i+1) = insert v (P i) ∧ into G v (A \ P i) ≤ 3 :=
    hnext (P i) lt
  have bounds (i : ℕ) (small : i ≤ A.card) :
      P i ⊆ A ∧ (P i).card = i ∧ isolatedCost G A (P i) ≤ -(i : ℤ) := by
    induction i with
    | zero =>
      change (∅ : Finset V) ⊆ A ∧ (∅ : Finset V).card = 0 ∧
        isolatedCost G A ∅ ≤ -((0 : ℕ) : ℤ)
      simp [isolatedCost, arcs]
    | succ i ih =>
      obtain ⟨sub, size, cost⟩ := ih (by omega)
      obtain ⟨v, hv, fresh, eq, low⟩ := step i (by omega)
      rw [eq, card_insert_of_notMem fresh, peeling_step_cost G sub fresh]
      exact ⟨insert_subset hv sub, by omega, by omega⟩
  refine ⟨P, rfl, ?_, bounds⟩
  intro i lt
  have eq := (bounds i lt.le).2.1
  exact step i (by omega)

theorem peeling_prefixes (A : Finset V) (ca : Coreless G A) :
    ∃ P : ℕ → Finset V, P 0 = ∅ ∧
      (∀ i : ℕ, i < A.card → ∃ v ∈ A, v ∉ P i ∧ P (i+1) = insert v (P i)) ∧
      ∀ i : ℕ, i ≤ A.card → isolatedCost G A (P i) ≤ -(i : ℤ) := by
  obtain ⟨P, start, step, bounds⟩ := peeling_prefixes_strong G A ca
  refine ⟨P, start, ?_, fun i hi => (bounds i hi).2.2⟩
  intro i hi
  obtain ⟨v, hv, fresh, eq, _⟩ := step i hi
  exact ⟨v, hv, fresh, eq⟩

section Defects
variable [Fintype V] [Nonempty V]

/-- There are at most four original defects. Each costs at most one
unit of weight on any subset of the shore. -/
theorem uniform_weight_floor (reg : G.IsRegularOfDegree 7)
    (exc : ¬ ∃ S, Friendly G S) {A P : Finset V}
    (minA : MinimumLegal G A) (hp : P ⊆ A) :
    -4 ≤ degreeWeight G A P := by
  have bad : (P.filter (fun v => into G v A ≤ 3)).card ≤ 4 := by
    apply le_trans _ (at_most_four_defects G reg exc minA)
    exact card_le_card (filter_subset_filter _ hp)
  have total : 4 * P.card ≤ arcs G P A + (P.filter (fun v => into G v A ≤ 3)).card := by
    calc
      _ = ∑ _v ∈ P, (4 : ℕ) := by simp [Nat.mul_comm]
      _ ≤ ∑ v ∈ P, (into G v A + if into G v A ≤ 3 then 1 else 0) := by
        apply sum_le_sum
        intro v hv
        have := own_minimum G reg exc minA v (hp hv)
        split <;> omega
      _ = _ := by simp [arcs, sum_add_distrib]
  unfold degreeWeight
  omega

/-- A subset of one shore can send at most three edges per vertex,
plus four in total, to any subset of the opposite shore. -/
theorem cross_cap (reg : G.IsRegularOfDegree 7)
    (exc : ¬ ∃ S, Friendly G S) {A P Q : Finset V}
    (minA : MinimumLegal G A) (hp : P ⊆ A) (hq : Q ⊆ Aᶜ) :
    arcs G P Q ≤ 3 * P.card + 4 := by
  have floor := uniform_weight_floor G reg exc minA hp
  have split := split_arcs G P A reg
  have subset : arcs G P Q ≤ arcs G P Aᶜ :=
    sum_le_sum (fun v _ => into_mono G v hq)
  unfold degreeWeight at floor
  omega

end Defects

section Deficiency

/-- Signed deficiency. On a peeling prefix this is the sum of 3 minus
remaining degree at removal. It is defined also on arbitrary sets,
where this value can be negative. -/
def prefixDeficit (A P : Finset V) : ℤ :=
  (arcs G P P : ℤ) / 2 - (P.card : ℤ) - degreeWeight G A P

omit [DecidableEq V] in
theorem twice_internal_half (S : Finset V) :
    2 * ((arcs G S S : ℤ) / 2) = (arcs G S S : ℤ) := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : S.Nonempty
    · obtain ⟨v, hv⟩ := h
      have even := ih (S.erase v) (erase_ssubset hv)
      rw [erase_arcs G S hv]
      omega
    · rw [not_nonempty_iff_eq_empty.mp h]
      simp [arcs]

omit [DecidableEq V] in
theorem prefix_arcs_exact (A P : Finset V) :
    (arcs G P P : ℤ) =
      2 * ((P.card : ℤ) + degreeWeight G A P + prefixDeficit G A P) := by
  have even := twice_internal_half G P
  unfold prefixDeficit
  omega

omit [DecidableEq V] in
theorem prefix_cost_exact (A P : Finset V) :
    isolatedCost G A P = -(P.card : ℤ) - 2 * prefixDeficit G A P := by
  have eq := prefix_arcs_exact G A P
  unfold isolatedCost
  unfold degreeWeight at eq
  omega

omit [DecidableEq V] in
theorem prefix_deficit_nonneg {A P : Finset V}
    (peel : isolatedCost G A P ≤ -(P.card : ℤ)) :
    0 ≤ prefixDeficit G A P := by
  have eq := prefix_cost_exact G A P
  omega

theorem prefix_deficit_step {A P : Finset V} (hp : P ⊆ A)
    {v : V} (fresh : v ∉ P) :
    prefixDeficit G A (insert v P) =
      prefixDeficit G A P + 3 - (into G v (A \ P) : ℤ) := by
  have before := prefix_cost_exact G A P
  have after := prefix_cost_exact G A (insert v P)
  rw [card_insert_of_notMem fresh, peeling_step_cost G hp fresh] at after
  omega

/-- A partial interval after P cannot receive more arcs from P than the
whole remaining suffix. -/
theorem prefix_boundary_graph {A P Y : Finset V} (hp : P ⊆ A)
    (hy : Y ⊆ A \ P) :
    (arcs G P Y : ℤ) ≤ 2 * (P.card : ℤ) - degreeWeight G A P -
      2 * prefixDeficit G A P := by
  have bound : arcs G P Y ≤ arcs G P (A \ P) :=
    sum_le_sum (fun v _ => into_mono G v hy)
  have dis : Disjoint (A \ P) P := by
    exact disjoint_left.mpr (fun _ hx => (mem_sdiff.mp hx).2)
  have split := left_union_arcs G P (A \ P) P dis
  rw [sdiff_union_of_subset hp, arcs_comm G A P, arcs_comm G (A \ P) P] at split
  have internal := prefix_arcs_exact G A P
  unfold degreeWeight at internal ⊢
  omega

theorem prefix_degree_graph {A P : Finset V} (hp : P ⊆ A) :
    2 * prefixDeficit G A P + degreeWeight G A P ≤ 2 * (P.card : ℤ) := by
  have bound := prefix_boundary_graph G hp (Subset.rfl : A \ P ⊆ A \ P)
  omega

/-- Exact charge and edge excess of a shifted interval. Here T is a
larger prefix, P a smaller prefix, and Q is the opposite moved set. -/
theorem interval_identities_graph (A : Finset V)
    {P T : Finset V} (hp : P ⊆ T) (Q : Finset V) :
    let Y := T \ P
    isolatedCost G A Y + 2 * (arcs G Y Q : ℤ) =
      -(T.card : ℤ) + (P.card : ℤ) - 2 * prefixDeficit G A T +
        2 * prefixDeficit G A P + 2 * (arcs G P Y : ℤ) + 2 * (arcs G Y Q : ℤ) ∧
    (arcs G Y Y : ℤ) / 2 - (Y.card : ℤ) =
      degreeWeight G A T + prefixDeficit G A T - degreeWeight G A P -
        prefixDeficit G A P - (arcs G P Y : ℤ) := by
  dsimp only
  have dis : Disjoint (T \ P) P := disjoint_left.mpr (fun _ hx => (mem_sdiff.mp hx).2)
  have split := union_arcs G (T \ P) P dis
  have outward := left_union_arcs G A (T \ P) P dis
  have card := card_union_of_disjoint dis
  rw [sdiff_union_of_subset hp, arcs_comm G (T \ P) P] at split
  rw [sdiff_union_of_subset hp] at outward card
  have left := prefix_arcs_exact G A P
  have right := prefix_arcs_exact G A T
  have even := twice_internal_half G (T \ P)
  unfold degreeWeight at left right ⊢
  unfold isolatedCost
  constructor <;> omega

variable [Fintype V]

theorem weight_cross_bound (reg : G.IsRegularOfDegree 7)
    {A P Q : Finset V} (hq : Q ⊆ Aᶜ) :
    (arcs G P Q : ℤ) ≤ 3 * (P.card : ℤ) - degreeWeight G A P := by
  have subset : arcs G P Q ≤ arcs G P Aᶜ :=
    sum_le_sum (fun v _ => into_mono G v hq)
  have split := split_arcs G P A reg
  unfold degreeWeight
  omega

/-- Contacts into the shifted interval must fit in the crossing budget
left after accounting for the prefix P. -/
theorem interval_cross_graph (reg : G.IsRegularOfDegree 7)
    {A P T : Finset V} (hp : P ⊆ T) (ht : T ⊆ A) (Q : Finset V) :
    (arcs G (T \ P) Q : ℤ) + (arcs G P Q : ℤ) ≤
      3 * (Q.card : ℤ) - degreeWeight G Aᶜ Q := by
  have dis : Disjoint (T \ P) P := disjoint_left.mpr (fun _ hx => (mem_sdiff.mp hx).2)
  have split := left_union_arcs G Q (T \ P) P dis
  rw [sdiff_union_of_subset hp, arcs_comm G T Q] at split
  have bound := weight_cross_bound G reg (P := Q) (A := Aᶜ)
    (show T ⊆ Aᶜᶜ by simpa using ht)
  omega

end Deficiency

end PrefixDensityGraph

namespace PrefixDensityGraph
open Finset OMA.S_opg_friendly_partitions

section Graph
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem official_iff (reg : G.IsRegularOfDegree 7) (A : Finset V) :
    IsFriendlyPartition G A ↔ Friendly G A := by
  have h (v : V) := degree_split G reg v A
  simp only [into_eq, mem_compl] at h
  constructor
  · rintro ⟨ha, hb, ok⟩
    refine ⟨⟨ha, ?_⟩, ⟨hb, ?_⟩⟩
    · intro v hv
      have p := ok v
      simp only [hv, iff_true] at p
      rw [into_eq]
      specialize h v
      omega
    · intro v hv
      have p := ok v
      simp only [mem_compl] at hv
      simp only [hv, iff_false, not_not] at p
      simp only [into_eq, mem_compl]
      specialize h v
      omega
  · rintro ⟨⟨ha, da⟩, ⟨hb, db⟩⟩
    refine ⟨ha, hb, ?_⟩
    intro v
    specialize h v
    by_cases hv : v ∈ A
    · specialize da v hv
      rw [into_eq] at da
      simp only [hv, iff_true]
      omega
    · specialize db v (mem_compl.mpr hv)
      simp only [into_eq, mem_compl] at db
      simp only [hv, iff_false, not_not]
      omega

/-- Low-cost moves for the full length of one shore. -/
def Peels (A : Finset V) (P : ℕ → Finset V) : Prop :=
  PrefixChain A P A.card ∧ ∀ i, i ≤ A.card → isolatedCost G A (P i) ≤ -(i:ℤ)

end Graph
end PrefixDensityGraph

/-!
# Crossing the density threshold with legal prefixes
-/

namespace PrefixDensityGraph

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- An actual pair of legal prefixes crossing a positive threshold, with
overshoot bounded by the sum of the two one-step coefficients. -/
theorem interleave_linear (reg : G.IsRegularOfDegree 7) (exc : ¬ ∃ S, Friendly G S)
    {A : Finset V} {P Q : ℕ → Finset V} {a b : ℕ}
    (ca : Coreless G A) (cb : Coreless G Aᶜ)
    (hp : PrefixChain A P a) (hq : PrefixChain Aᶜ Q b)
    (p q c : ℚ) (pp : 0 ≤ p) (pq : 0 ≤ q) (pos : 0 < c)
    (ha : c ≤ p*a) (hb : c ≤ q*b) :
    ∃ x y, x ≤ a ∧ y ≤ b ∧
      Coreless G ((A \ P x) ∪ Q y) ∧ Coreless G ((A \ P x) ∪ Q y)ᶜ ∧
      c ≤ p*x+q*y ∧ p*x+q*y < c+(p+q) := by
  let stop : ℕ → ℕ → Prop := fun x y => c ≤ p*x + q*y
  have start : ¬ stop 0 0 := by simpa [stop] using pos
  have doneA : ∀ j, j ≤ b → stop a j := by
    intro j _
    exact le_trans ha (le_add_of_nonneg_right (mul_nonneg pq (Nat.cast_nonneg j)))
  have doneB : ∀ i, i ≤ a → stop i b := by
    intro i _
    exact le_trans hb (le_add_of_nonneg_left (mul_nonneg pp (Nat.cast_nonneg i)))
  obtain ⟨i,j,x,y,hx,hy,_,hxi,_,hyj,_,first,last,_,_,cl,cr⟩ :=
    interleave_until G reg exc ca cb hp hq stop start doneA doneB
  refine ⟨x,y,hx,hy,cl,cr,last,?_⟩
  have fi : p*(i:ℚ)+q*j < c := lt_of_not_ge first
  have rxi : (x:ℚ) ≤ (i:ℚ)+1 := by exact_mod_cast hxi
  have ryj : (y:ℚ) ≤ (j:ℚ)+1 := by exact_mod_cast hyj
  have pi := mul_le_mul_of_nonneg_left rxi pp
  have qj := mul_le_mul_of_nonneg_left ryj pq
  linarith only [fi,pi,qj]

/-- At any legal state of peeling lists, both relative length estimates
follow from the old weight bounds and nothing probabilistic. -/
theorem crossing_ratios (reg : G.IsRegularOfDegree 7)
    {A : Finset V} {P Q : ℕ → Finset V} {a b x y : ℕ}
    (minA : MinimumLegal G A)
    (hp : PrefixChain A P a) (hq : PrefixChain Aᶜ Q b)
    (hx : x ≤ a) (hy : y ≤ b)
    (cl : Coreless G ((A \ P x) ∪ Q y)) (cr : Coreless G ((A \ P x) ∪ Q y)ᶜ)
    (peelP : isolatedCost G A (P x) ≤ -(x:ℤ))
    (peelQ : isolatedCost G Aᶜ (Q y) ≤ -(y:ℤ))
    (m ε : ℚ)
    (oldP : m*x-ε ≤ (degreeWeight G A (P x):ℚ))
    (oldQ : m*y-ε ≤ (degreeWeight G Aᶜ (Q y):ℚ)) :
    (x:ℚ) ≤ (5-2*m)*y+2*ε ∧ (y:ℚ) ≤ (5-2*m)*x+2*ε := by
  have px : isolatedCost G A (P x) ≤ -((P x).card:ℤ) := by rw [hp.card hx]; exact peelP
  have qy : isolatedCost G Aᶜ (Q y) ≤ -((Q y).card:ℤ) := by rw [hq.card hy]; exact peelQ
  obtain ⟨_,xy,yx⟩ := legal_prefix_balance G reg (hp.subset hx) (hq.subset hy) minA cl cr px qy
  rw [hp.card hx, hq.card hy] at xy yx
  have xy' : (x:ℚ) ≤ 5*(y:ℚ)-2*(degreeWeight G Aᶜ (Q y):ℚ) := by exact_mod_cast xy
  have yx' : (y:ℚ) ≤ 5*(x:ℚ)-2*(degreeWeight G A (P x):ℚ) := by exact_mod_cast yx
  constructor
  · linarith only [xy',oldQ]
  · linarith only [yx',oldP]

/-- The density induction's genuine crossing, with a bounded overshoot.
Taking both lists through rank t suffices as soon as the coefficient on x
dominates the normalized initial deficit. -/
theorem density_crossing (reg : G.IsRegularOfDegree 7) (exc : ¬ ∃ S, Friendly G S)
    {A : Finset V} {P Q : ℕ → Finset V} {t : ℕ}
    (minA : MinimumLegal G A)
    (hp : PrefixChain A P t) (hq : PrefixChain Aᶜ Q t)
    (peelP : ∀ i, i ≤ t → isolatedCost G A (P i) ≤ -(i:ℤ))
    (peelQ : ∀ j, j ≤ t → isolatedCost G Aᶜ (Q j) ≤ -(j:ℤ))
    (m M rho ε : ℚ)
    (oldP : ∀ i, i ≤ t → m*i-ε ≤ (degreeWeight G A (P i):ℚ))
    (oldQ : ∀ j, j ≤ t → m*j-ε ≤ (degreeWeight G Aᶜ (Q j):ℚ))
    (ht : 0 < t) (hr : 0 ≤ rho) (start : 0 < 1-rho*M)
    (room : 1-rho*M ≤ 5-2*m-1-2*rho) :
    let d := 5-2*m
    let η := d-1-2*rho+d
    ∃ x y, x ≤ t ∧ y ≤ t ∧
      Coreless G ((A \ P x) ∪ Q y) ∧ Coreless G ((A \ P x) ∪ Q y)ᶜ ∧
      0 ≤ -(t:ℚ)+(d-1)*x+d*y+rho*(M*t-2*(x:ℚ)) ∧
      -(t:ℚ)+(d-1)*x+d*y+rho*(M*t-2*(x:ℚ)) ≤ η ∧
      (1-rho*M)*t ≤ (d*d+d-1-2*rho)*x+d*(2*ε)+η ∧
      (d-2*rho)*x ≤ (1-rho*M)*t+2*ε+η := by
  let d := 5-2*m
  let p := d-1-2*rho
  let η := p+d
  have nonnegP : 0 ≤ p := le_trans start.le room
  have pd : p ≤ d := by unfold p; linarith only [hr]
  have nonnegD := le_trans nonnegP pd
  have posT : 0 < (t:ℚ) := by exact_mod_cast ht
  have a := mul_le_mul_of_nonneg_right room posT.le
  have b := mul_le_mul_of_nonneg_right (le_trans room pd) posT.le
  obtain ⟨x,y,hx,hy,cl,cr,lo,hi⟩ := interleave_linear G reg exc minA.1 minA.2.1 hp hq
    p d ((1-rho*M)*t) nonnegP nonnegD (mul_pos start posT) a b
  have lo' : 0 ≤ -(t:ℚ)+(d-1)*x+d*y+rho*(M*t-2*(x:ℚ)) := by
    unfold p at lo
    linarith only [lo]
  have hi' : -(t:ℚ)+(d-1)*x+d*y+rho*(M*t-2*(x:ℚ)) ≤ η := by
    unfold η p
    unfold p at hi
    linarith only [hi]
  obtain ⟨xy,yx⟩ := crossing_ratios G reg minA hp hq hx hy cl cr
    (peelP x hx) (peelQ y hy) m ε (oldP x hx) (oldQ y hy)
  refine ⟨x,y,hx,hy,cl,cr,lo',hi',?_⟩
  have posη : 0 ≤ η := add_nonneg nonnegP nonnegD
  exact crossing_bounds d M t x y rho η (2*ε) ((neg_nonpos.mpr posη).trans lo') hi' xy yx nonnegD

end PrefixDensityGraph

namespace PrefixDensityGraph
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Finite graph form of the shifted interval estimates. The only
geometric input besides the cut and peeling properties is P ⊆ T. The
second bound concerns raw excess; add the number of tree components to
both sides to obtain the positive component excess bound. -/
theorem interval_bounds_graph (reg : G.IsRegularOfDegree 7)
    {A P Q T : Finset V} (minA : MinimumLegal G A)
    (hp : P ⊆ T) (ht : T ⊆ A) (hq : Q ⊆ Aᶜ)
    (after : Coreless G ((A \ P) ∪ Q))
    (opposite : Coreless G ((A \ P) ∪ Q)ᶜ)
    (peelP : isolatedCost G A P ≤ -(P.card : ℤ))
    (peelQ : isolatedCost G Aᶜ Q ≤ -(Q.card : ℤ))
    (peelT : isolatedCost G A T ≤ -(T.card : ℤ))
    (m M ε : ℚ)
    (oldP : m * P.card - ε ≤ (degreeWeight G A P : ℚ))
    (oldQ : m * Q.card - ε ≤ (degreeWeight G Aᶜ Q : ℚ))
    (baseT : -ε ≤ (degreeWeight G A T : ℚ))
    (test : (degreeWeight G A T : ℚ) ≤ M * T.card)
    (room : (2-m) * P.card ≤ (T.card : ℚ)) :
    let Y := T \ P
    let d := 5 - 2*m
    let R := (2-m) * P.card - (arcs G P Y : ℚ) + (prefixDeficit G A T : ℚ)
    (isolatedCost G A Y : ℚ) + 2 * (arcs G Y Q : ℚ) ≤
      -(T.card : ℚ) + (d-1)*P.card + d*Q.card - 2*R + 2*ε ∧
    (arcs G Y Y : ℚ) / 2 - (Y.card : ℚ) ≤
      M*T.card - 2*(P.card : ℚ) + R + ε ∧
    (arcs G P Y : ℚ) ≤ (2-m)*P.card + ε ∧
    -ε ≤ R ∧ R ≤ 2*(T.card : ℚ) + ε/2 := by
  let Y := T \ P
  have hpA := hp.trans ht
  have hy : Y ⊆ A \ P := by
    intro x hx
    exact mem_sdiff.mpr ⟨ht (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩
  have contact := legal_contacts_graph G reg A P Q hpA hq minA after opposite
    (prefixDeficit G A P) (prefixDeficit G Aᶜ Q)
    (prefix_cost_exact G A P) (prefix_cost_exact G Aᶜ Q)
  have dx : 0 ≤ (prefixDeficit G A P : ℚ) := by
    exact_mod_cast prefix_deficit_nonneg G peelP
  have dy : 0 ≤ (prefixDeficit G Aᶜ Q : ℚ) := by
    exact_mod_cast prefix_deficit_nonneg G peelQ
  have dt : 0 ≤ (prefixDeficit G A T : ℚ) := by
    exact_mod_cast prefix_deficit_nonneg G peelT
  have nZ := (interval_identities_graph G A hp Q).1
  have eZ := (interval_identities_graph G A hp Q).2
  have even := twice_internal_half G Y
  have eInt : (arcs G Y Y : ℤ) - 2*(Y.card : ℤ) =
      2 * (degreeWeight G A T + prefixDeficit G A T - degreeWeight G A P -
        prefixDeficit G A P - (arcs G P Y : ℤ)) := by
    unfold Y at even ⊢
    omega
  have eRat : (arcs G Y Y : ℚ) - 2*(Y.card : ℚ) =
      2 * ((degreeWeight G A T : ℚ) + (prefixDeficit G A T : ℚ) -
        (degreeWeight G A P : ℚ) - (prefixDeficit G A P : ℚ) -
        (arcs G P Y : ℚ)) := by exact_mod_cast eInt
  refine ⟨?_, ?_, ?_⟩
  · apply interval_charge m T.card P.card Q.card (prefixDeficit G A T)
      (prefixDeficit G A P) (prefixDeficit G Aᶜ Q) (arcs G P Y)
      (arcs G Y Q) (arcs G P Q) (degreeWeight G Aᶜ Q)
      ((isolatedCost G A Y : ℚ) + 2 * (arcs G Y Q : ℚ)) ε
    · exact_mod_cast nZ
    · exact_mod_cast interval_cross_graph G reg hp ht Q
    · exact oldQ
    · exact_mod_cast contact
    · exact dy
  · linarith only [eRat, dx, oldP, test]
  · apply interval_remainder m T.card P.card (degreeWeight G A T)
      (degreeWeight G A P) (prefixDeficit G A T) (prefixDeficit G A P)
      (arcs G P Y) ε oldP
    · exact_mod_cast prefix_boundary_graph G hpA hy
    · exact_mod_cast Nat.zero_le (arcs G P Y)
    · exact dx
    · exact dt
    · exact_mod_cast prefix_degree_graph G ht
    · exact baseT
    · exact room

/-- At a first crossing with overshoot at most η, recover both adjusted
graph bounds and the strict negativity used in the detour argument. -/
theorem interval_crossing_estimates (reg : G.IsRegularOfDegree 7)
    {A P Q T : Finset V} (minA : MinimumLegal G A)
    (hp : P ⊆ T) (ht : T ⊆ A) (hq : Q ⊆ Aᶜ)
    (after : Coreless G ((A \ P) ∪ Q))
    (opposite : Coreless G ((A \ P) ∪ Q)ᶜ)
    (peelP : isolatedCost G A P ≤ -(P.card : ℤ))
    (peelQ : isolatedCost G Aᶜ Q ≤ -(Q.card : ℤ))
    (peelT : isolatedCost G A T ≤ -(T.card : ℤ))
    (m M ε : ℚ)
    (oldP : m * P.card - ε ≤ (degreeWeight G A P : ℚ))
    (oldQ : m * Q.card - ε ≤ (degreeWeight G Aᶜ Q : ℚ))
    (baseT : -ε ≤ (degreeWeight G A T : ℚ))
    (test : (degreeWeight G A T : ℚ) ≤ M * T.card)
    (room : (2-m) * P.card ≤ (T.card : ℚ))
    (ρ η : ℚ)
    (cross : -(T.card : ℚ) + (5-2*m-1)*P.card + (5-2*m)*Q.card +
      ρ * (M*T.card-2*(P.card : ℚ)) ≤ η) :
    let Y := T \ P
    let E₀ := M*T.card - 2*(P.card : ℚ)
    let R := (2-m) * P.card - (arcs G P Y : ℚ) + (prefixDeficit G A T : ℚ)
    (isolatedCost G A Y : ℚ) + 2 * (arcs G Y Q : ℚ) ≤
      -ρ * E₀ - 2*R + η + 2*ε ∧
    (arcs G Y Y : ℚ) / 2 - (Y.card : ℚ) ≤ E₀ + R + ε ∧
    (arcs G P Y : ℚ) ≤ (2-m)*P.card + ε ∧
    -ε ≤ R ∧ R ≤ 2*(T.card : ℚ) + ε/2 ∧
    (η + 4*ε < ρ*E₀ → isolatedCost G A Y + 2*(arcs G Y Q : ℤ) < 0) := by
  have combined := interval_bounds_graph G reg minA hp ht hq after opposite
    peelP peelQ peelT m M ε oldP oldQ baseT test room
  dsimp only at combined ⊢
  obtain ⟨c, e, b, rlo, rhi⟩ := combined
  refine ⟨?_, e, b, rlo, rhi, ?_⟩
  · linarith only [c, cross]
  · intro margin
    have bound : (isolatedCost G A (T \ P) : ℚ) +
        2 * (arcs G (T \ P) Q : ℚ) < 0 := by
      linarith only [c, cross, rlo, margin]
    exact_mod_cast bound

omit [Fintype V] in
/-- Quantitative form of the remainder cancellation on one shifted
interval. The extra u may cover the number of tree components. -/
theorem interval_weighted_graph (A P Q T : Finset V)
    (p α ρ E₀ R η ε u : ℚ)
    (charge : (isolatedCost G A (T \ P) : ℚ) + 2 * (arcs G (T \ P) Q : ℚ) ≤
      -ρ * E₀ - 2*R + η + 2*ε)
    (edges : (arcs G (T \ P) (T \ P) : ℚ) / 2 - ((T \ P).card : ℚ) ≤ E₀ + R + ε)
    (rlo : -ε ≤ R) (p0 : 0 ≤ p) (α0 : 0 ≤ α) (cap : α ≤ 2*p) :
    let Y := T \ P
    p * ((isolatedCost G A Y : ℚ) + 2 * (arcs G Y Q : ℚ)) +
      α * ((arcs G Y Y : ℚ) / 2 - (Y.card : ℚ) + u) ≤
    (α-p*ρ) * E₀ + p*(η+4*ε) + α*u := by
  have c := mul_le_mul_of_nonneg_left charge p0
  have e := mul_le_mul_of_nonneg_left edges α0
  have rr := mul_le_mul_of_nonneg_left rlo (sub_nonneg.mpr cap)
  dsimp only
  linarith only [c,e,rr]

end PrefixDensityGraph

/-!
# A finite obstruction to the failure of a single density step

This module derives the negative final charge and the necessary peak on
every ordering of the same shifted interval, starting with two peeling lists.
-/

namespace PrefixDensityGraph

open Finset

/-- Sufficient inequalities for a base-to-target row. -/
def GainRow (m M ρ : ℚ) : Prop :=
  let d := 5-2*m
  0 ≤ m ∧ 1/100 ≤ ρ ∧ 0 < 1-ρ*M ∧
  1-ρ*M ≤ d-1-2*ρ ∧
  1/40 ≤ (d-2*ρ)-2*(1-ρ*M) ∧ 7/10 ≤ M*(d-2*ρ)-2*(1-ρ*M)

/-- The upper bound on the prefix rank leaves room for a linearly negative
cost even with both the finite overshoot and an additive weight error. -/
theorem crossing_margin (m M ρ ε t x : ℚ) (row : GainRow m M ρ)
    (he : 0 ≤ ε) (large : 10000*(ε+3) ≤ t) (hx : 0 ≤ x)
    (bound : (5-2*m-2*ρ)*x ≤ (1-ρ*M)*t+2*ε+(5-2*m-1-2*ρ+(5-2*m))) :
    2*x < t ∧ (2-m)*x ≤ t ∧ t/10 ≤ M*t-2*x ∧
    (5-2*m-1-2*ρ+(5-2*m))+4*ε < ρ*(M*t-2*x) := by
  obtain ⟨hm,hρ,start,room,wide,deep⟩ := row
  have ht : 0 < t := by linarith only [he,large]
  have pos : 0 < 5-2*m-2*ρ := by linarith only [start,room]
  have wide' := mul_le_mul_of_nonneg_right wide ht.le
  have deep' := mul_le_mul_of_nonneg_right deep ht.le
  have less : 2*x < t := by
    by_contra! h
    have := mul_le_mul_of_nonneg_left h pos.le
    linarith only [this,bound,wide',hm,hρ,large,he]
  have enough : t/10 ≤ M*t - 2*x := by
    have upper : 5-2*m-2*ρ ≤ 5 := by linarith only [hm,hρ]
    have scale := mul_le_mul_of_nonneg_right upper ht.le
    by_contra! h
    have := mul_lt_mul_of_pos_left h pos
    linarith only [this,bound,deep',scale,hm,hρ,large,he]
  have cost := mul_le_mul_of_nonneg_left enough (show 0 ≤ ρ by linarith only [hρ])
  have margin := mul_le_mul_of_nonneg_right hρ ht.le
  refine ⟨less,?_,enough,?_⟩
  · have := mul_nonneg hm hx
    linarith only [this,less]
  · linarith only [cost,margin,large,he,hm,hρ]

variable {V : Type} [DecidableEq V]

theorem PrefixChain.ambient {Y A : Finset V} {S : ℕ → Finset V} {n : ℕ}
    (hs : PrefixChain Y S n) (su : Y ⊆ A) :
    PrefixChain A S n := by
  refine ⟨hs.1,?_⟩
  intro i hi
  obtain ⟨v,hv,un,eq⟩ := hs.2 i hi
  exact ⟨v,su hv,un,eq⟩

theorem PrefixChain.final_set {Y : Finset V} {S : ℕ → Finset V}
    (hs : PrefixChain Y S Y.card) : S Y.card = Y :=
  eq_of_subset_of_card_le (hs.subset le_rfl) (hs.card le_rfl).ge

variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A failed density step forces a single interval with the required edge,
charge and contact estimates. The last conclusion quantifies over every
ordering of this interval, including any proposed Gaussian reordering. -/
theorem density_obstruction (reg : G.IsRegularOfDegree 7) (exc : ¬ ∃ S, Friendly G S)
    {A : Finset V} {P Q : ℕ → Finset V} {t : ℕ}
    (minA : MinimumLegal G A)
    (hp : PrefixChain A P t) (hq : PrefixChain Aᶜ Q t)
    (peelP : ∀ i, i ≤ t → isolatedCost G A (P i) ≤ -(i:ℤ))
    (peelQ : ∀ j, j ≤ t → isolatedCost G Aᶜ (Q j) ≤ -(j:ℤ))
    (m M ρ ε : ℚ) (row : GainRow m M ρ)
    (he : 0 ≤ ε) (large : 10000*(ε+3) ≤ (t:ℚ))
    (oldP : ∀ i, i ≤ t → m*i-ε ≤ (degreeWeight G A (P i):ℚ))
    (oldQ : ∀ j, j ≤ t → m*j-ε ≤ (degreeWeight G Aᶜ (Q j):ℚ))
    (test : (degreeWeight G A (P t):ℚ) ≤ M*t) :
    let d := 5-2*m
    let η := d-1-2*ρ+d
    ∃ x y, x ≤ t ∧ y ≤ t ∧ 2*x < t ∧
      Coreless G ((A \ P x) ∪ Q y) ∧ Coreless G ((A \ P x) ∪ Q y)ᶜ ∧
      0 ≤ -(t:ℚ)+(d-1)*x+d*y+ρ*(M*t-2*(x:ℚ)) ∧
      -(t:ℚ)+(d-1)*x+d*y+ρ*(M*t-2*(x:ℚ)) ≤ η ∧
      (1-ρ*M)*t ≤ (d*d+d-1-2*ρ)*x+d*(2*ε)+η ∧
      (d-2*ρ)*x ≤ (1-ρ*M)*t+2*ε+η ∧
      let Y := P t \ P x
      let E₀ := M*t-2*(x:ℚ)
      let R := (2-m)*x-(arcs G (P x) Y:ℚ)+(prefixDeficit G A (P t):ℚ)
      (isolatedCost G A Y:ℚ)+2*(arcs G Y (Q y):ℚ) ≤ -ρ*E₀-2*R+η+2*ε ∧
      (arcs G Y Y:ℚ)/2-(Y.card:ℚ) ≤ E₀+R+ε ∧
      (arcs G (P x) Y:ℚ) ≤ (2-m)*x+ε ∧
      -ε ≤ R ∧ R ≤ 2*(t:ℚ)+ε/2 ∧
      isolatedCost G A Y + 2*(arcs G Y (Q y):ℤ) < 0 ∧
      ∀ S : ℕ → Finset V, PrefixChain Y S Y.card →
        ∃ i ≤ Y.card, (y:ℤ) ≤ isolatedCost G A (S i) + 2*(arcs G (S i) (Q y):ℤ) := by
  have ht : 0 < t := by
    have : 0 < (t:ℚ) := by linarith only [large,he]
    exact_mod_cast this
  have hm := row.1
  have hr := row.2.1
  obtain ⟨x,y,hx,hy,cl,cr,lo,hi,xlo,xhi⟩ :=
    density_crossing G reg exc minA hp hq peelP peelQ m M ρ ε oldP oldQ ht
      (by linarith only [hr]) row.2.2.1 row.2.2.2.1
  obtain ⟨half,room,_,margin⟩ :=
    crossing_margin m M ρ ε t x row he large (Nat.cast_nonneg _) xhi
  have cx := hp.card hx
  have cy := hq.card hy
  have ct := hp.card (le_refl t)
  have base : -ε ≤ (degreeWeight G A (P t):ℚ) := by
    have n := mul_nonneg hm (Nat.cast_nonneg t)
    linarith only [n,oldP t le_rfl]
  let η := 5-2*m-1-2*ρ+(5-2*m)
  have estimates := interval_crossing_estimates G reg minA
    (hp.mono hx le_rfl) (hp.subset le_rfl) (hq.subset hy) cl cr
    (by rw [cx]; exact peelP x hx) (by rw [cy]; exact peelQ y hy)
    (by rw [ct]; exact peelP t le_rfl) m M ε
    (by rw [cx]; exact oldP x hx) (by rw [cy]; exact oldQ y hy) base
    (by rw [ct]; exact test) (by rw [cx,ct]; exact room)
    ρ η (by rw [cx,cy,ct]; exact hi)
  dsimp only at estimates
  rw [cx,ct] at estimates
  obtain ⟨charge,edges,contact,rlo,rhi,neg⟩ := estimates
  have negative := neg margin
  refine ⟨x,y,hx,hy,by exact_mod_cast half,cl,cr,lo,hi,xlo,xhi,
    charge,edges,contact,rlo,rhi,negative,?_⟩
  intro S hs
  apply required_peak G reg exc minA
    (hs.ambient (sdiff_subset.trans (hp.subset (le_refl t)))) (hq.truncate hy)
    (fun j hj => peelQ j (hj.trans hy))
  rw [hs.final_set]
  exact negative

end PrefixDensityGraph

namespace PrefixDensityGraph
open Finset PrefixDensityRows

abbrev OrderTest := ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
  [DecidableRel G.Adj], Finset V → (ℕ → Finset V) → Prop

def HasOrders (Good : OrderTest) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsRegularOfDegree 7 → (¬ ∃ S, Friendly G S) →
    ∀ A, MinimumLegal G A → ∃ P, Peels G A P ∧ Good G A P

/-- Every selected order obeys the same bound at every eligible rank.
One integer serves both as the absolute loss and the scale divisor. -/
def GoodDensity (Good : OrderTest) (m : ℚ) : Prop :=
  ∃ B : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], G.IsRegularOfDegree 7 → (¬ ∃ S, Friendly G S) →
    ∀ A, MinimumLegal G A → ∀ P, Peels G A P → Good G A P →
      ∀ i, i ≤ A.card → i*B ≤ Fintype.card V →
        m*i-B ≤ (degreeWeight G A (P i):ℚ)

theorem prefix_floor {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (reg : G.IsRegularOfDegree 7) (exc : ¬ ∃ S, Friendly G S)
    {A : Finset V} (minA : MinimumLegal G A)
    {P : ℕ → Finset V} (hp : Peels G A P) (i : ℕ) (hi : i ≤ A.card) :
    -4 ≤ (degreeWeight G A (P i):ℚ) := by
  by_cases hz : i = 0
  · subst i
    simp [hp.1.1,degreeWeight,arcs]
  have _ : Nonempty V := Fintype.card_pos_iff.mp (by
    have := card_le_univ A
    omega)
  exact_mod_cast uniform_weight_floor G reg exc minA (hp.1.subset hi)

theorem good_initial (Good : OrderTest) : GoodDensity Good 0 := by
  refine ⟨4,?_⟩
  intro V _ _ G _ reg exc A minA P hp _ i hi _
  simpa using prefix_floor G reg exc minA hp i hi

/-- The local hypotheses available to a detour construction. In particular
this specifies the permitted additive errors and the interval charge. -/
def CrossingData {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V)
    (P Q : ℕ → Finset V) (r : Row) (B t x y : ℕ) : Prop :=
  let d := r.d
  let η := d-1-2*r.rho+d
  let Y := P t \ P x
  let E₀ := r.target*t-2*(x:ℚ)
  let R := (2-r.old)*x-(arcs G (P x) Y:ℚ)+(prefixDeficit G A (P t):ℚ)
  x ≤ t ∧ y ≤ t ∧ 2*x < t ∧
  Coreless G ((A \ P x) ∪ Q y) ∧ Coreless G ((A \ P x) ∪ Q y)ᶜ ∧
  0 ≤ -(t:ℚ)+(d-1)*x+d*y+r.rho*E₀ ∧
  -(t:ℚ)+(d-1)*x+d*y+r.rho*E₀ ≤ η ∧
  (1-r.rho*r.target)*t ≤ (d*d+d-1-2*r.rho)*x+d*(2*B)+η ∧
  (d-2*r.rho)*x ≤ (1-r.rho*r.target)*t+2*B+η ∧
  (isolatedCost G A Y:ℚ)+2*(arcs G Y (Q y):ℚ) ≤ -r.rho*E₀-2*R+η+2*B ∧
  (arcs G Y Y:ℚ)/2-(Y.card:ℚ) ≤ E₀+R+B ∧
  (arcs G (P x) Y:ℚ) ≤ (2-r.old)*x+B ∧
  -(B:ℚ) ≤ R ∧ R ≤ 2*(t:ℚ)+(B:ℚ)/2 ∧
  isolatedCost G A Y + 2*(arcs G Y (Q y):ℤ) < 0

/-- At each fixed old error budget B, for large enough t and n/t the
numerical data of a crossing permit an order with peak strictly below y.
This assertion still requires the analytic argument. -/
def LowPeakAt (Good : OrderTest) (r : Row) : Prop :=
  ∀ B : ℕ, ∃ L : ℕ,
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsRegularOfDegree 7 → (¬ ∃ S, Friendly G S) →
    ∀ A, MinimumLegal G A →
    ∀ P Q, Peels G A P → Peels G Aᶜ Q → Good G A P → Good G Aᶜ Q →
    ∀ t, L ≤ t → t*L ≤ Fintype.card V → t ≤ A.card → t ≤ Aᶜ.card →
    (∀ i, i ≤ t → r.old*i-B ≤ (degreeWeight G A (P i):ℚ)) →
    (∀ j, j ≤ t → r.old*j-B ≤ (degreeWeight G Aᶜ (Q j):ℚ)) →
    ∀ x y, CrossingData G A P Q r B t x y →
      let Y := P t \ P x
      ∃ S : ℕ → Finset V, PrefixChain Y S Y.card ∧
        ∀ i, i ≤ Y.card →
          isolatedCost G A (S i) + 2*(arcs G (S i) (Q y):ℤ) < (y:ℤ)

/-- Compare the two orders of the same interval. The width obstruction
supplies a prefix with cost at least y in the proposed cheaper order. -/
theorem step_at_rank {r : Row} (hrow : GainRow r.old r.target r.rho)
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (reg : G.IsRegularOfDegree 7) (exc : ¬ ∃ S, Friendly G S)
    {A : Finset V} (minA : MinimumLegal G A) {P Q : ℕ → Finset V}
    (hp : Peels G A P) (hq : Peels G Aᶜ Q)
    (B t : ℕ) (large : 10000*(B+3) ≤ t) (ta : t ≤ A.card) (tb : t ≤ Aᶜ.card)
    (oldP : ∀ i, i ≤ t → r.old*i-B ≤ (degreeWeight G A (P i):ℚ))
    (oldQ : ∀ j, j ≤ t → r.old*j-B ≤ (degreeWeight G Aᶜ (Q j):ℚ))
    (cheap : ∀ x y, CrossingData G A P Q r B t x y →
      let Y := P t \ P x
      ∃ S : ℕ → Finset V, PrefixChain Y S Y.card ∧
        ∀ i, i ≤ Y.card →
          isolatedCost G A (S i) + 2*(arcs G (S i) (Q y):ℤ) < (y:ℤ)) :
    r.target*t < (degreeWeight G A (P t):ℚ) := by
  by_contra! test
  obtain ⟨x,y,hx,hy,half,cl,cr,lo,hi,xlo,xhi,cost,edges,contacts,rlo,rhi,neg,peak⟩ :=
    density_obstruction G reg exc minA (hp.1.truncate ta) (hq.1.truncate tb)
      (fun i hi => hp.2 i (hi.trans ta)) (fun j hj => hq.2 j (hj.trans tb))
      r.old r.target r.rho B hrow (Nat.cast_nonneg _) (by exact_mod_cast large)
      oldP oldQ test
  obtain ⟨S,hs,low⟩ := cheap x y
    ⟨hx,hy,half,cl,cr,lo,hi,xlo,xhi,cost,edges,contacts,rlo,rhi,neg⟩
  obtain ⟨i,hi,high⟩ := peak S hs
  exact (low i hi).not_ge high

/-- Pass between consecutive weights at finite scales. Small ranks are
paid for by increasing the next absolute loss. -/
theorem advance_density {Good : OrderTest} (orders : HasOrders Good) (r : Row)
    (hrow : GainRow r.old r.target r.rho) (domain : Domain r)
    (detours : LowPeakAt Good r) (prev : GoodDensity Good r.old) :
    GoodDensity Good r.target := by
  obtain ⟨B,wt⟩ := prev
  obtain ⟨L,cheap⟩ := detours B
  let T := 10000*(B+3)+L
  let B' := 2*T+5
  refine ⟨B',?_⟩
  intro V _ _ G _ reg exc A minA P hp goodP t ta space
  by_cases small : t < T
  · have floor := prefix_floor G reg exc minA hp t ta
    have cap := mul_le_mul_of_nonneg_right domain.2.1.le (Nat.cast_nonneg t)
    have loss : 2*(t:ℚ)+4 ≤ (B':ℚ) := by
      exact_mod_cast (show 2*t+4 ≤ B' by unfold B'; omega)
    linarith only [cap,loss,floor]
  have large : 10000*(B+3) ≤ t := by unfold T at small; omega
  have _ : Nonempty V := Fintype.card_pos_iff.mp (by have := card_le_univ A; omega)
  have cb := minimum_compl G minA
  have bs : 5 ≤ B' := by unfold B'; omega
  have tb : t ≤ Aᶜ.card := by
    have := shore_size G reg exc cb
    have h := (Nat.mul_le_mul_left t bs).trans space
    omega
  obtain ⟨Q,hq,goodQ⟩ := orders V G reg exc Aᶜ cb
  have bB : B ≤ B' := by unfold B' T; omega
  have bL : L ≤ B' := by unfold B' T; omega
  have scale : L ≤ t := by unfold T at small; omega
  have prevSpace (i : ℕ) (hi : i ≤ t) : i*B ≤ Fintype.card V :=
    (Nat.mul_le_mul hi bB).trans space
  have oldP (i : ℕ) (hi : i ≤ t) :=
    wt V G reg exc A minA P hp goodP i (hi.trans ta) (prevSpace i hi)
  have oldQ (j : ℕ) (hj : j ≤ t) :=
    wt V G reg exc Aᶜ cb Q hq goodQ j (hj.trans tb) (prevSpace j hj)
  have step := step_at_rank hrow G reg exc minA hp hq B t large ta tb oldP oldQ
    (cheap V G reg exc A minA P Q hp hq goodP goodQ t scale
      ((Nat.mul_le_mul_left t bL).trans space) ta tb oldP oldQ)
  linarith only [step,Nat.cast_nonneg (α := ℚ) B']

end PrefixDensityGraph

/-!
# Chunked peeling orders with few terminals

At a block boundary of size s, choose the largest k with k² ≤ s+1 and
8^(k+3)(s+1) < n, falling back to a singleton if there is no positive k.
A complete block adds at most one terminal. An incomplete block has length
at most 7 sqrt(s+1). These two estimates hold for the same order at all
prefix lengths.
-/

namespace PrefixDensityGraph
open Finset

variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The indices whose new vertex has no later neighbor before the cutoff. -/
noncomputable def terminalIndices (P : ℕ → Finset V) (t : ℕ) : Finset ℕ := by
  classical
  exact (range t).filter fun i => ∃ v ∈ P (i+1), v ∉ P i ∧
    ∀ w ∈ P t, w ∉ P (i+1) → ¬ G.Adj v w

theorem mem_terminals {P : ℕ → Finset V} {i t : ℕ} :
    i ∈ terminalIndices G P t ↔ i < t ∧ ∃ v ∈ P (i+1), v ∉ P i ∧
      ∀ w ∈ P t, w ∉ P (i+1) → ¬ G.Adj v w := by
  classical
  simp only [terminalIndices,mem_filter,mem_range]

theorem terminals_le (P : ℕ → Finset V) (t : ℕ) :
    (terminalIndices G P t).card ≤ t := by
  unfold terminalIndices
  exact (card_filter_le _ _).trans (card_range _).le

theorem terminals_unchanged {P Q : ℕ → Finset V} {s t : ℕ}
    (same : ∀ i ≤ s, Q i = P i) (ht : t ≤ s) :
    terminalIndices G Q t = terminalIndices G P t := by
  ext i
  rw [mem_terminals,mem_terminals]
  by_cases hi : i < t
  · rw [same i (by omega),same (i+1) (by omega),same t ht]
  · simp [hi]

theorem terminals_earlier {A : Finset V} {P : ℕ → Finset V} {n s t i : ℕ}
    (hp : PrefixChain A P n) (hs : s ≤ t) (ht : t ≤ n) (hi : i < s)
    (later : i ∈ terminalIndices G P t) : i ∈ terminalIndices G P s := by
  obtain ⟨_,v,hv,hv',clear⟩ := (mem_terminals G).mp later
  exact (mem_terminals G).mpr ⟨hi,v,hv,hv',fun w hw => clear w (hp.mono hs ht hw)⟩

theorem terminals_increment {A : Finset V} {P : ℕ → Finset V} {n s t : ℕ}
    (hp : PrefixChain A P n) (hs : s ≤ t) (ht : t ≤ n) :
    (terminalIndices G P t).card ≤ (terminalIndices G P s).card + (t-s) := by
  have incl : terminalIndices G P t ⊆ terminalIndices G P s ∪ (range t \ range s) := by
    intro i hi
    by_cases h : i < s
    · exact mem_union.mpr (Or.inl (terminals_earlier G hp hs ht h hi))
    · exact mem_union.mpr (Or.inr (mem_sdiff.mpr
        ⟨mem_range.mpr ((mem_terminals G).mp hi).1,mt mem_range.mp h⟩))
  have h := (card_le_card incl).trans (card_union_le _ _)
  rwa [card_sdiff_of_subset (range_mono hs),card_range,card_range] at h

/-- The chain has a low remaining degree at each removal. -/
def Removes (A : Finset V) (P : ℕ → Finset V) (n : ℕ) : Prop :=
  ∀ i, i < n → ∃ v ∈ A, v ∉ P i ∧ P (i+1) = insert v (P i) ∧ into G v (A \ P i) ≤ 3

/-- A completed block has a later neighbor for every vertex except the last. -/
def LinkedBlock (P : ℕ → Finset V) (n : ℕ) : Prop :=
  ∀ i, i+1 < n → ∀ v ∈ P (i+1), v ∉ P i → ∃ w ∈ P n, w ∉ P (i+1) ∧ G.Adj v w

def appendBlock (P C : ℕ → Finset V) (s i : ℕ) : Finset V :=
  if i ≤ s then P i else P s ∪ C (i-s)

theorem append_before {P C : ℕ → Finset V} {s i : ℕ} (hi : i ≤ s) :
    appendBlock P C s i = P i := if_pos hi

theorem append_after {A : Finset V} {P C : ℕ → Finset V} {s m i : ℕ}
    (hc : PrefixChain (A \ P s) C m) (hi : s ≤ i) :
    appendBlock P C s i = P s ∪ C (i-s) := by
  rcases eq_or_lt_of_le hi with h | h
  · subst i
    simp [appendBlock,hc.1]
  · exact if_neg (by omega)

theorem append_removes {A : Finset V} {P C : ℕ → Finset V} {s m : ℕ}
    (ps : Removes G A P s) (hc : PrefixChain (A \ P s) C m)
    (cs : Removes G (A \ P s) C m) :
    Removes G A (appendBlock P C s) (s+m) := by
  intro i hi
  by_cases h : i < s
  · rw [append_before h.le,append_before (show i+1 ≤ s by omega)]
    exact ps i h
  have si : s ≤ i := by omega
  rw [append_after hc si,append_after hc (show s ≤ i+1 by omega)]
  obtain ⟨v,vin,fresh,next,low⟩ := cs (i-s) (by omega)
  obtain ⟨va,vp⟩ := mem_sdiff.mp vin
  refine ⟨v,va,by simp [vp,fresh],?_,?_⟩
  · rw [show i+1-s = i-s+1 by omega,next]
    ext u
    by_cases he : u = v
    · subst u; simp
    · simp [he]
  · have diff : A \ (P s ∪ C (i-s)) = (A \ P s) \ C (i-s) := by
      ext u
      simp only [mem_sdiff,mem_union,not_or, and_assoc]
    rw [diff]
    exact low

theorem append_chain {A : Finset V} {P C : ℕ → Finset V} {s m : ℕ}
    (hp : PrefixChain A P s)
    (rm : Removes G A (appendBlock P C s) (s+m)) :
    PrefixChain A (appendBlock P C s) (s+m) := by
  refine ⟨by rw [append_before (Nat.zero_le _),hp.1],?_⟩
  intro i hi
  obtain ⟨v,hv,hn,eq,_⟩ := rm i hi
  exact ⟨v,hv,hn,eq⟩

theorem append_terminal_bound {A : Finset V} {P C : ℕ → Finset V} {s m : ℕ}
    (hc : PrefixChain (A \ P s) C m) (linked : LinkedBlock G C m)
    (next : PrefixChain A (appendBlock P C s) (s+m)) :
    (terminalIndices G (appendBlock P C s) (s+m)).card ≤
      (terminalIndices G P s).card + 1 := by
  let Q := appendBlock P C s
  have old : terminalIndices G Q s = terminalIndices G P s :=
    terminals_unchanged G (fun _ hi => append_before hi) le_rfl
  have incl : terminalIndices G Q (s+m) ⊆ insert (s+m-1) (terminalIndices G P s) := by
    intro i hi
    by_cases h : i < s
    · have he := terminals_earlier G next (Nat.le_add_right s m) le_rfl h hi
      exact mem_insert.mpr (Or.inr (old ▸ he))
    obtain ⟨hit,v,hv,hn,no⟩ := (mem_terminals G).mp hi
    by_cases last : i = s+m-1
    · exact mem_insert.mpr (Or.inl last)
    have eq (j : ℕ) (hj : s ≤ j) : Q j = P s ∪ C (j-s) := append_after hc hj
    rw [eq (i+1) (by omega),show i+1-s = i-s+1 by omega] at hv
    rw [eq i (by omega)] at hn
    have np : v ∉ P s := fun p => hn (mem_union.mpr (Or.inl p))
    have vc : v ∈ C (i-s+1) := (mem_union.mp hv).resolve_left np
    have vn : v ∉ C (i-s) := fun p => hn (mem_union.mpr (Or.inr p))
    obtain ⟨w,wm,wn,adj⟩ := linked (i-s) (by omega) v vc vn
    have wp := (mem_sdiff.mp (hc.subset le_rfl wm)).2
    have win : w ∈ Q (s+m) := by
      rw [eq _ (by omega),Nat.add_sub_cancel_left]
      exact mem_union.mpr (Or.inr wm)
    have fresh : w ∉ Q (i+1) := by
      rw [eq _ (by omega),show i+1-s = i-s+1 by omega]
      simp [wp,wn]
    exact (no w win fresh adj).elim
  exact (card_le_card incl).trans (card_insert_le _ _)

/-- Choose the largest block scale satisfying both constraints. Scale one
is always allowed, in which case a single available vertex suffices. -/
theorem choose_block_scale (n s : ℕ) :
    ∃ k : ℕ, 0 < k ∧ k*k ≤ s+1 ∧ (k=1 ∨ 8^(k+3)*(s+1) < n) ∧
    ∀ h : ℕ, 0 < h → (2*h)*(2*h) ≤ s+1 → 8^(2*h+3)*(s+1) < n → 2*h ≤ k := by
  let ok : ℕ → Prop := fun k => k*k ≤ s+1 ∧ (k=1 ∨ 8^(k+3)*(s+1) < n)
  have _ : DecidablePred ok := fun k => by unfold ok; infer_instance
  have fit : 1 ≤ s+1 := by omega
  have one : ok 1 := ⟨by omega,Or.inl rfl⟩
  have best := Nat.findGreatest_spec fit one
  refine ⟨Nat.findGreatest ok (s+1),Nat.le_findGreatest fit one,best.1,best.2,?_⟩
  intro h hh sq room
  have hl : 2*h ≤ s+1 := by
    have le := Nat.mul_le_mul_left (2*h) (show 1 ≤ 2*h by omega)
    rw [Nat.mul_one] at le
    exact le.trans sq
  exact Nat.le_findGreatest hl (show ok (2*h) from ⟨sq,Or.inr room⟩)

/-- Contribution of a completed block to the running terminal count. -/
theorem finish_arithmetic (s m h a b : ℕ)
    (count : a ≤ s) (old : 2*h*a ≤ s+8*h^3)
    (new : b ≤ a+1) (wide : (2*h)*(2*h) ≤ s+1 → 2*h ≤ m) :
    2*h*b ≤ s+m+8*h^3 := by
  by_cases large : (2*h)*(2*h) ≤ s+1
  · have step := wide large
    have inv := Nat.mul_le_mul_left (2*h) new
    rw [Nat.mul_add,Nat.mul_one] at inv
    omega
  have inv := Nat.mul_le_mul_left (2*h) (show b ≤ (2*h)*(2*h) by omega)
  rw [show 2*h*(2*h*(2*h)) = 8*h^3 by ring] at inv
  omega

/-- A final incomplete block can contribute at most 7 sqrt(t) terminals. -/
theorem partial_arithmetic (s t h k m a b : ℕ)
    (before : s < t) (big : 1000*(h+1)^3 ≤ t)
    (sq : k*k ≤ s+1) (len : m ≤ 7*k)
    (old : 2*h*a ≤ s+8*h^3) (new : b ≤ a+m) :
    h*b ≤ t := by
  have small : 2*(2*h*m) ≤ t := by
    have sqt : k*k ≤ t := by omega
    have room : 784*h*h ≤ t := by
      nlinarith only [big,Nat.zero_le (h^3),Nat.zero_le (h^2),Nat.zero_le h]
    have mul := Nat.mul_le_mul_left (2*(2*h)) len
    have gap : 28*h*k ≤ t := by
      rcases le_total k (28*h) with le | le
      · have := Nat.mul_le_mul_left (28*h) le
        nlinarith only [this,room]
      · exact (Nat.mul_le_mul_right k le).trans sqt
    nlinarith only [mul,gap]
  have loss : 2*(8*h^3) ≤ t := by
    nlinarith only [big,Nat.zero_le (h^3),Nat.zero_le (h^2),Nat.zero_le h]
  have mul := Nat.mul_le_mul_left h new
  rw [Nat.mul_add] at mul
  rw [Nat.mul_assoc] at old
  rw [Nat.mul_assoc (2:ℕ) h m] at small
  omega

variable [Fintype V]

/-- The deterministic terminal bound on every sufficiently long prefix. -/
def FewThrough (P : ℕ → Finset V) (s : ℕ) : Prop :=
  ∀ h : ℕ, 0 < h → ∀ t ≤ s, 1000*(h+1)^3 ≤ t →
    8^(2*h+3)*t < Fintype.card V → h*(terminalIndices G P t).card ≤ t

def FewTerminals {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    [DecidableRel H.Adj] (A : Finset W) (P : ℕ → Finset W) : Prop :=
  Removes H A P A.card ∧ FewThrough H P A.card

def BlockBound (P : ℕ → Finset V) (s : ℕ) : Prop :=
  ∀ h : ℕ, 0 < h → 8^(2*h+3)*s < Fintype.card V →
    2*h*(terminalIndices G P s).card ≤ s+8*h^3

theorem extend_bound {A : Finset V} {P C : ℕ → Finset V} {k s m : ℕ}
    (hc : PrefixChain (A \ P s) C m)
    (linked : LinkedBlock G C m) (next : PrefixChain A (appendBlock P C s) (s+m))
    (old : BlockBound G P s) (few : FewThrough G P s)
    (hk : 0 < k) (sq : k*k ≤ s+1)
    (wide : ∀ h : ℕ, 0 < h → (2*h)*(2*h) ≤ s+1 →
      8^(2*h+3)*(s+1) < Fintype.card V → 2*h ≤ k)
    (lenlo : k ≤ m) (lenhi : m ≤ 7*k) :
    BlockBound G (appendBlock P C s) (s+m) ∧
    FewThrough G (appendBlock P C s) (s+m) := by
  let Q := appendBlock P C s
  have eq : ∀ i ≤ s, Q i = P i := fun i hi => append_before hi
  constructor
  · intro h hh space
    have space0 := lt_of_le_of_lt (Nat.mul_le_mul_left _
      (show s ≤ s+m by omega)) space
    have space1 := lt_of_le_of_lt (Nat.mul_le_mul_left _
      (show s+1 ≤ s+m by omega)) space
    exact finish_arithmetic _ _ _ _ _ (terminals_le G P s) (old h hh space0)
      (append_terminal_bound G hc linked next) (fun big => (wide h hh big space1).trans lenlo)
  · intro h hh t ht big space
    by_cases hts : t ≤ s
    · rw [terminals_unchanged G eq hts]
      exact few h hh t hts big space
    have space0 := lt_of_le_of_lt (Nat.mul_le_mul_left _
      (show s ≤ t by omega)) space
    have inc := terminals_increment G next (show s ≤ t by omega) ht
    have oldEq : terminalIndices G (appendBlock P C s) s = terminalIndices G P s :=
      terminals_unchanged G eq le_rfl
    rw [oldEq] at inc
    exact partial_arithmetic s t h k m _ _ (by omega) big sq lenhi (old h hh space0)
      (inc.trans (Nat.add_le_add_left (by omega) _))

/-- Input required from the single-block construction. -/
def BlockSupply (A : Finset V) : Prop :=
  ∀ S : Finset V, S ⊆ A → ∀ k : ℕ, 0 < k →
    8^(k+3)*(S.card+1) < Fintype.card V →
    ∃ (m : ℕ) (C : ℕ → Finset V), k ≤ m ∧ m ≤ 7*k ∧
      PrefixChain (A \ S) C m ∧ Removes G (A \ S) C m ∧ LinkedBlock G C m

omit [Fintype V] in
theorem singleton_block {R : Finset V} (hr : Coreless G R) (ne : R.Nonempty) :
    ∃ (m : ℕ) (C : ℕ → Finset V), 1 ≤ m ∧ m ≤ 7*1 ∧
      PrefixChain R C m ∧ Removes G R C m ∧ LinkedBlock G C m := by
  have low : ∃ v ∈ R, into G v R ≤ 3 := by
    by_contra! all
    exact hr R Subset.rfl ⟨ne,fun v hv => all v hv⟩
  obtain ⟨v,hv,bound⟩ := low
  let C : ℕ → Finset V := fun i => if i=0 then ∅ else {v}
  refine ⟨1,C,le_rfl,by decide,⟨rfl,?_⟩,?_,?_⟩
  · intro i hi
    obtain rfl : i = 0 := by omega
    exact ⟨v,hv,notMem_empty _,rfl⟩
  · intro i hi
    obtain rfl : i = 0 := by omega
    exact ⟨v,hv,notMem_empty _,rfl,by simpa [C] using bound⟩
  · intro i hi
    omega

omit [Fintype V] in
theorem removes_cost {A : Finset V} {P : ℕ → Finset V} {s : ℕ}
    (hp : PrefixChain A P s) (rm : Removes G A P s) :
    ∀ i, i ≤ s → isolatedCost G A (P i) ≤ -(i:ℤ) := by
  intro i hi
  induction i with
  | zero => simp [hp.1,isolatedCost,arcs]
  | succ i ih =>
    obtain ⟨v,_,fresh,eq,low⟩ := rm i hi
    have prev := ih (by omega)
    rw [eq,peeling_step_cost G (hp.subset (by omega)) fresh]
    omega

/-- Extend the prefix by one scheduled block and update the simultaneous
bounds for every natural h. -/
theorem extend_block {A : Finset V} (ca : Coreless G A) (supply : BlockSupply G A)
    {P : ℕ → Finset V} {s : ℕ} (hs : s < A.card)
    (hp : PrefixChain A P s) (pr : Removes G A P s)
    (old : BlockBound G P s) (few : FewThrough G P s) :
    ∃ (u : ℕ) (Q : ℕ → Finset V), s < u ∧ u ≤ A.card ∧ PrefixChain A Q u ∧
      Removes G A Q u ∧ BlockBound G Q u ∧ FewThrough G Q u := by
  have sub := hp.subset (le_refl s)
  have size := hp.card (le_refl s)
  obtain ⟨k,hk,sq,req,wide⟩ := choose_block_scale (Fintype.card V) s
  have available : ∃ (m : ℕ) (C : ℕ → Finset V), k ≤ m ∧ m ≤ 7*k ∧
      PrefixChain (A \ P s) C m ∧ Removes G (A \ P s) C m ∧ LinkedBlock G C m := by
    rcases req with small | enough
    · subst k
      have ne : (A \ P s).Nonempty := by
        apply sdiff_nonempty.mpr
        intro incl
        have := card_le_card incl
        omega
      exact singleton_block G (coreless_mono G ca sdiff_subset) ne
    · exact supply _ sub k hk (by rw [size]; exact enough)
  obtain ⟨m,C,lenlo,lenhi,hc,cr,linked⟩ := available
  have rm := append_removes G pr hc cr
  have next := append_chain G hp rm
  have bound := card_le_card (next.subset le_rfl)
  rw [next.card le_rfl] at bound
  exact ⟨s+m,appendBlock P C s,by omega,bound,next,rm,
    extend_bound G hc linked next old few hk sq wide lenlo lenhi⟩

/-- The same peeling order satisfies the terminal estimates at every
eligible scale. The induction is over target output size and can overshoot
while finishing a block. -/
theorem chunk_order {A : Finset V} (ca : Coreless G A) (supply : BlockSupply G A) :
    ∃ P, Peels G A P ∧ FewTerminals G A P := by
  have reach (u : ℕ) (hu : u ≤ A.card) :
      ∃ (s : ℕ) (P : ℕ → Finset V), u ≤ s ∧ s ≤ A.card ∧ PrefixChain A P s ∧
        Removes G A P s ∧ BlockBound G P s ∧ FewThrough G P s := by
    induction u with
    | zero =>
      refine ⟨0,fun _ => ∅,le_rfl,Nat.zero_le _,⟨rfl,by intro i hi; omega⟩,
        by intro i hi; omega,?_,?_⟩
      · intro h _ _
        have z := terminals_le G (fun _ => ∅) 0
        rw [Nat.eq_zero_of_le_zero z,Nat.mul_zero]
        exact Nat.zero_le _
      · intro h _ t ht _ _
        have z := (terminals_le G (fun _ => ∅) t).trans ht
        rw [Nat.eq_zero_of_le_zero z,Nat.mul_zero]
        exact Nat.zero_le _
    | succ u ih =>
      obtain ⟨s,P,lo,hi,hp,pr,old,few⟩ := ih (by omega)
      by_cases enough : u+1 ≤ s
      · exact ⟨s,P,enough,hi,hp,pr,old,few⟩
      obtain ⟨t,Q,h,rest⟩ := extend_block G ca supply (by omega : s < A.card) hp pr old few
      exact ⟨t,Q,by omega,rest⟩
  obtain ⟨s,P,lo,hi,hp,pr,_,few⟩ := reach A.card le_rfl
  obtain rfl : s = A.card := by omega
  exact ⟨P,⟨hp,removes_cost G hp pr⟩,pr,few⟩

end PrefixDensityGraph

/-!
# A small peeling block with one terminal vertex

The closure under union below avoids picking an orientation in advance.
A vertex is hard if every peelable set containing it has at least k
vertices. A minimal set exposing a hard vertex has no other terminal,
since deleting such a terminal would leave a shorter valid peeling.
-/

namespace PrefixDensityGraph
open Finset

variable {V : Type} [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Peel exactly the vertices of the indicated set off the fixed
residual shore R, allowing at most three remaining neighbors per step. -/
inductive Removable (R : Finset V) : Finset V → Prop where
  | nil : Removable R ∅
  | snoc {B : Finset V} {v : V} (prev : Removable R B)
      (hv : v ∈ R) (fresh : v ∉ B) (low : into G v (R \ B) ≤ 3) :
      Removable R (insert v B)

section Removing

variable {R B C : Finset V}

theorem removable_subset (h : Removable G R B) : B ⊆ R := by
  induction h with
  | nil => exact empty_subset _
  | snoc _ hv _ _ ih => exact insert_subset hv ih

theorem removable_union (hb : Removable G R B) (hc : Removable G R C) :
    Removable G R (B ∪ C) := by
  induction hc with
  | nil => simpa
  | @snoc U v prev hv fresh low ih =>
    rw [union_insert]
    by_cases mem : v ∈ B ∪ U
    · rw [insert_eq_of_mem mem]
      exact ih
    · apply Removable.snoc ih hv mem
      have sub : R \ (B ∪ U) ⊆ R \ U :=
        sdiff_subset_sdiff Subset.rfl subset_union_right
      exact (into_mono G v sub).trans low

theorem removable_biUnion (D : Finset V) (f : V → Finset V)
    (hf : ∀ v ∈ D, Removable G R (f v)) :
    Removable G R (D.biUnion f) := by
  induction D using Finset.induction_on with
  | empty =>
    rw [biUnion_empty]
    exact Removable.nil
  | @insert v D hv ih =>
    rw [biUnion_insert]
    exact removable_union G (hf _ (mem_insert_self _ _))
      (ih fun u hu => hf _ (mem_insert_of_mem hu))

/-- Convert a finite certificate of removability into an order of
exactly the certified set. -/
theorem removable_chain (hb : Removable G R B) :
    ∃ P : ℕ → Finset V, PrefixChain R P B.card ∧ P B.card = B ∧
      ∀ i, i < B.card → ∃ v ∈ R, v ∉ P i ∧ P (i+1) = insert v (P i) ∧
        into G v (R \ P i) ≤ 3 := by
  induction hb with
  | nil =>
    refine ⟨fun _ => ∅, ⟨rfl, ?_⟩, rfl, ?_⟩ <;> simp
  | @snoc U v prev hv fresh low ih =>
    obtain ⟨P, hp, fin, step⟩ := ih
    let Q : ℕ → Finset V := fun i => if i ≤ U.card then P i else insert v U
    have q0 : Q 0 = ∅ := by simp [Q, hp.1]
    have qlast : Q (U.card+1) = insert v U := by simp [Q]
    have qs (i : ℕ) (hi : i < U.card+1) :
        ∃ u ∈ R, u ∉ Q i ∧ Q (i+1) = insert u (Q i) ∧ into G u (R \ Q i) ≤ 3 := by
      by_cases lt : i < U.card
      · have e : Q i = P i := if_pos (by omega)
        have f : Q (i+1) = P (i+1) := if_pos lt
        rw [e,f]
        exact step i lt
      · have eq : i = U.card := by omega
        subst i
        have f : Q U.card = U := by simp [Q,fin]
        rw [qlast,f]
        exact ⟨v,hv,fresh,rfl,low⟩
    rw [card_insert_of_notMem fresh]
    refine ⟨Q, ⟨q0, ?_⟩, qlast, qs⟩
    intro i hi
    obtain ⟨u, hr, fresh, eq, _⟩ := qs i hi
    exact ⟨u,hr,fresh,eq⟩

variable {P : ℕ → Finset V} {m : ℕ}

theorem removable_prefix (hp : PrefixChain R P m)
    (step : ∀ i, i < m → ∃ v ∈ R, v ∉ P i ∧ P (i+1) = insert v (P i) ∧
      into G v (R \ P i) ≤ 3)
    {i : ℕ} (hi : i ≤ m) : Removable G R (P i) := by
  induction i with
  | zero =>
    rw [hp.1]
    exact Removable.nil
  | succ i ih =>
    obtain ⟨v,hv,fresh,eq,low⟩ := step i hi
    rw [eq]
    exact Removable.snoc (ih (by omega)) hv fresh low

/-- An inserted vertex with no later neighbors can be left out of the
entire order. The extra remaining vertex changes no later removal degree. -/
theorem erase_terminal (hp : PrefixChain R P m)
    (step : ∀ i, i < m → ∃ v ∈ R, v ∉ P i ∧ P (i+1) = insert v (P i) ∧
      into G v (R \ P i) ≤ 3)
    {i : ℕ} (hi : i < m) {v : V} (hv : v ∈ P (i+1)) (fresh : v ∉ P i)
    (noLater : ∀ w ∈ P m, w ∉ P (i+1) → ¬ G.Adj v w) :
    Removable G R ((P m).erase v) := by
  have all (j : ℕ) (hl : i+1 ≤ j) (hr : j ≤ m) :
      Removable G R ((P j).erase v) := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases eq : j = i
      · subst j
        obtain ⟨x,_,_,e,_⟩ := step i hi
        rw [e] at hv ⊢
        have vx : v = x := (mem_insert.mp hv).resolve_right fresh
        subst x
        rw [erase_insert fresh]
        exact removable_prefix G hp step hi.le
      · obtain ⟨x,hx,hx',e,low⟩ := step j hr
        have vi : v ∈ P j := hp.mono (by omega : i+1 ≤ j) (by omega) hv
        have neq : x ≠ v := by
          intro h
          exact hx' (h.symm ▸ vi)
        have xm : x ∈ P m := hp.mono hr le_rfl (by rw [e]; exact mem_insert_self _ _)
        have tail : x ∉ P (i+1) :=
          fun h => hx' (hp.mono (by omega : i+1 ≤ j) (by omega) h)
        have edge := noLater x xm tail
        rw [e, erase_insert_of_ne neq]
        apply Removable.snoc (ih (by omega) (by omega)) hx
          (fun hm => hx' (mem_erase.mp hm).2)
        apply le_trans _ low
        unfold into
        apply card_le_card
        intro z hz
        obtain ⟨hz,adj⟩ := mem_filter.mp hz
        have zv : z ≠ v := fun h => edge (h ▸ adj.symm)
        obtain ⟨zR,out⟩ := mem_sdiff.mp hz
        exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨zR, fun zP => out (mem_erase.mpr ⟨zv,zP⟩)⟩,adj⟩
  exact all m hi le_rfl

theorem minimal_block_order (hb : Removable G R B) {t : V} (target : t ∈ B)
    (shortest : ∀ C : Finset V, Removable G R C → t ∈ C → B.card ≤ C.card) :
    ∃ P : ℕ → Finset V, PrefixChain R P B.card ∧
      (∀ i, i < B.card → ∃ v ∈ R, v ∉ P i ∧ P (i+1) = insert v (P i) ∧
        into G v (R \ P i) ≤ 3) ∧
      ∀ i, i+1 < B.card → ∀ v ∈ P (i+1), v ∉ P i →
        ∃ w ∈ P B.card, w ∉ P (i+1) ∧ G.Adj v w := by
  obtain ⟨P,hp,fin,step⟩ := removable_chain G hb
  refine ⟨P,hp,step,?_⟩
  intro i hi v hv fresh
  by_contra! noLater
  have tn : t ≠ v := by
    intro eq
    subst t
    have small := shortest _ (removable_prefix G hp step hi.le) hv
    rw [hp.card hi.le] at small
    omega
  have rm := erase_terminal G hp step (by omega : i < B.card) hv fresh noLater
  rw [fin] at rm
  have mem : v ∈ B := by
    have := hp.mono hi.le le_rfl hv
    rwa [fin] at this
  have shorter := shortest _ rm (mem_erase.mpr ⟨tn,target⟩)
  have strict := card_lt_card (erase_ssubset mem)
  omega

end Removing

section Neighborhoods
variable [Fintype V]

/-- Radius-n closed neighborhood, calculated by iteration. -/
def blockBall (D : Finset V) : ℕ → Finset V
  | 0 => D
  | n+1 => blockBall D n ∪ (blockBall D n).biUnion (fun v => G.neighborFinset v)

theorem blockBall_mono (D : Finset V) {i j : ℕ} (h : i ≤ j) :
    blockBall G D i ⊆ blockBall G D j := by
  induction j with
  | zero =>
    have eq : i = 0 := by omega
    subst i
    exact Subset.rfl
  | succ j ih =>
    by_cases eq : i = j+1
    · subst i
      exact Subset.rfl
    · rw [blockBall.eq_2]
      exact (ih (by omega)).trans subset_union_left

theorem blockBall_size (reg : G.IsRegularOfDegree 7) (D : Finset V) (n : ℕ) :
    (blockBall G D n).card ≤ 8^n * D.card := by
  induction n with
  | zero => simp [blockBall]
  | succ n ih =>
    let F := blockBall G D n
    have sum : (F.biUnion (fun v => G.neighborFinset v)).card ≤ F.card * 7 := by
      apply le_trans card_biUnion_le
      have deg (u : V) : (G.neighborFinset u).card = 7 :=
        (SimpleGraph.card_neighborFinset_eq_degree G u).trans (reg u)
      simp [deg]
    have size := card_union_le F (F.biUnion (fun v => G.neighborFinset v))
    rw [blockBall, Nat.pow_succ, Nat.mul_right_comm]
    change (F ∪ F.biUnion (fun v => G.neighborFinset v)).card ≤ 8^n * D.card * 8
    change F.card ≤ 8^n * D.card at ih
    omega

/-- A removable set of size i is within distance i of an original
defect or a previously removed vertex. -/
theorem removable_near {A S B : Finset V} (hb : Removable G (A \ S) B) :
    B ⊆ blockBall G (S ∪ A.filter (fun x => into G x A ≤ 3)) B.card := by
  let D := S ∪ A.filter (fun x => into G x A ≤ 3)
  change B ⊆ blockBall G D B.card
  induction hb with
  | nil => exact empty_subset _
  | @snoc U v prev hv fresh low ih =>
    rw [card_insert_of_notMem fresh]
    have keep : blockBall G D U.card ⊆ blockBall G D (U.card + 1) :=
      blockBall_mono G D (by omega)
    have start : D ⊆ blockBall G D U.card := blockBall_mono G D (Nat.zero_le _)
    refine insert_subset ?_ (ih.trans keep)
    by_cases defect : into G v A ≤ 3
    · exact keep (start (mem_union_right _ (mem_filter.mpr ⟨(mem_sdiff.mp hv).1, defect⟩)))
    have hit : ∃ u ∈ S ∪ U, G.Adj v u := by
      by_contra! missed
      apply defect
      apply le_trans _ low
      unfold into
      apply card_le_card
      intro z hz
      obtain ⟨az,edge⟩ := mem_filter.mp hz
      have zs : z ∉ S := fun h => missed z (mem_union_left _ h) edge
      have zu : z ∉ U := fun h => missed z (mem_union_right _ h) edge
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨az,zs⟩,zu⟩,edge⟩
    obtain ⟨u,hu,edge⟩ := hit
    have near : u ∈ blockBall G D U.card := by
      rcases mem_union.mp hu with hs | hU
      · exact start (mem_union_left _ hs)
      · exact ih hU
    rw [blockBall]
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨u,near, by rw [SimpleGraph.mem_neighborFinset]; exact edge.symm⟩)

/-- Hard vertices cannot be reached by removing fewer than k vertices,
counting the target itself. -/
def HardVertex (R : Finset V) (k : ℕ) (t : V) : Prop :=
  ∀ B : Finset V, Removable G R B → t ∈ B → k ≤ B.card

theorem hard_vertex_exists [Nonempty V] (reg : G.IsRegularOfDegree 7)
    (exc : ¬ ∃ T, Friendly G T) {A S : Finset V} (minA : MinimumLegal G A)
    (k : ℕ) (large : 8^(k+3)*(S.card+1) < Fintype.card V) :
    ∃ t ∈ A \ S, HardVertex G (A \ S) k t := by
  classical
  by_contra! easy
  let D := S ∪ A.filter (fun x => into G x A ≤ 3)
  have near : A ⊆ blockBall G D k := by
    intro t ht
    by_cases hs : t ∈ S
    · have base : D ⊆ blockBall G D k := blockBall_mono G D (Nat.zero_le _)
      exact base (mem_union_left _ hs)
    have h := easy t (mem_sdiff.mpr ⟨ht,hs⟩)
    unfold HardVertex at h
    push Not at h
    obtain ⟨B,hb,mem,small⟩ := h
    exact blockBall_mono G D small.le (removable_near G hb mem)
  have defBound := at_most_four_defects G reg exc minA
  have sb := card_union_le S (A.filter (fun x => into G x A ≤ 3))
  have dcard : D.card ≤ 4*(S.card+1) := by unfold D; omega
  have localBound := (card_le_card near).trans (blockBall_size G reg D k)
  have scaled := localBound.trans (Nat.mul_le_mul_left (8^k) dcard)
  have whole := shore_size G reg exc minA
  have scale : 8^k * (4*(S.card+1)) = 4 * (8^k * (S.card+1)) := by ring
  have scale' : 8^(k+3) * (S.card+1) = 512 * (8^k * (S.card+1)) := by
    rw [pow_add]; ring
  rw [scale] at scaled
  rw [scale'] at large
  omega

end Neighborhoods

section HardTarget
variable [Fintype V]

/-- One hard vertex has at most three neighbors among hard vertices.
Before removing it, we need only remove its easy neighbors. -/
theorem hard_target_cover (reg : G.IsRegularOfDegree 7)
    {R : Finset V} (noCore : Coreless G R) (k : ℕ) (hk : 0 < k)
    (hard : ∃ t ∈ R, HardVertex G R k t) :
    ∃ t ∈ R, HardVertex G R k t ∧
      ∃ B : Finset V, Removable G R B ∧ t ∈ B ∧ B.card ≤ 7*k := by
  classical
  let H := R.filter (HardVertex G R k)
  have hsub : H ⊆ R := filter_subset _ _
  have ne : H.Nonempty := by
    obtain ⟨t,ht,ht'⟩ := hard
    exact ⟨t,mem_filter.mpr ⟨ht,ht'⟩⟩
  have low : ∃ t ∈ H, into G t H ≤ 3 := by
    by_contra! high
    exact noCore H hsub ⟨ne,fun x hx => high x hx⟩
  obtain ⟨t,ht,lt⟩ := low
  obtain ⟨tR,tHard⟩ := mem_filter.mp ht
  let D := (R \ H).filter (G.Adj t)
  have easy (u : V) : ∃ B : Finset V, u ∈ D →
      Removable G R B ∧ u ∈ B ∧ B.card < k := by
    by_cases hu : u ∈ D
    · have parts := mem_sdiff.mp (mem_filter.mp hu).1
      have nothard : ¬ HardVertex G R k u :=
        fun h => parts.2 (mem_filter.mpr ⟨parts.1,h⟩)
      unfold HardVertex at nothard
      push Not at nothard
      obtain ⟨B,hb,mem,small⟩ := nothard
      exact ⟨B,fun _ => ⟨hb,mem,small⟩⟩
    · exact ⟨∅,fun h => (hu h).elim⟩
  choose f hf using easy
  let U := D.biUnion f
  have rU : Removable G R U := removable_biUnion G D f fun v hv => (hf v hv).1
  have fresh : t ∉ U := by
    intro h
    obtain ⟨u,hu,tmem⟩ := mem_biUnion.mp h
    exact (hf u hu).2.2.not_ge (tHard _ (hf u hu).1 tmem)
  have peel : into G t (R \ U) ≤ 3 := by
    apply le_trans _ lt
    unfold into
    apply card_le_card
    intro u hu
    obtain ⟨rem,edge⟩ := mem_filter.mp hu
    obtain ⟨ur,un⟩ := mem_sdiff.mp rem
    refine mem_filter.mpr ⟨?_,edge⟩
    by_contra outside
    have hd : u ∈ D := mem_filter.mpr ⟨mem_sdiff.mpr ⟨ur,outside⟩,edge⟩
    exact un (mem_biUnion.mpr ⟨u,hd,(hf u hd).2.1⟩)
  have num : D.card ≤ 7 := by
    have sub : D ⊆ G.neighborFinset t := by
      intro u hu
      rw [SimpleGraph.mem_neighborFinset]
      exact (mem_filter.mp hu).2
    have bound := card_le_card sub
    rwa [SimpleGraph.card_neighborFinset_eq_degree, reg t] at bound
  have usize : U.card ≤ 7*(k-1) := by
    calc
      U.card ≤ ∑ u ∈ D, (f u).card := card_biUnion_le
      _ ≤ ∑ _u ∈ D, (k-1) := by
        apply sum_le_sum
        intro u hu
        have h := (hf u hu).2.2
        omega
      _ = D.card*(k-1) := by simp
      _ ≤ 7*(k-1) := Nat.mul_le_mul_right _ num
  refine ⟨t,tR,tHard,insert t U, Removable.snoc rU tR fresh peel, mem_insert_self _ _, ?_⟩
  rw [card_insert_of_notMem fresh]
  omega

/-- For any previous removals S, expose between k and 7k further
vertices in a genuine peeling sequence. Every new vertex except the
last has a later neighbor in this very block. -/
theorem peel_block (reg : G.IsRegularOfDegree 7) (exc : ¬ ∃ T, Friendly G T)
    {A S : Finset V} (minA : MinimumLegal G A) (_sub : S ⊆ A)
    (k : ℕ) (hk : 0 < k) (large : 8^(k+3)*(S.card+1) < Fintype.card V) :
    ∃ (m : ℕ) (P : ℕ → Finset V), k ≤ m ∧ m ≤ 7*k ∧
      PrefixChain (A \ S) P m ∧
      (∀ i, i < m → ∃ v ∈ A \ S, v ∉ P i ∧ P (i+1) = insert v (P i) ∧
        into G v ((A \ S) \ P i) ≤ 3) ∧
      ∀ i, i+1 < m → ∀ v ∈ P (i+1), v ∉ P i →
        ∃ w ∈ P m, w ∉ P (i+1) ∧ G.Adj v w := by
  classical
  let inst : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hard := hard_vertex_exists G reg exc minA k large
  have noCore := coreless_mono G minA.1 (sdiff_subset : A \ S ⊆ A)
  obtain ⟨t,_,ht,C,rC,mem,bound⟩ := hard_target_cover G reg noCore k hk hard
  let choices := (univ : Finset (Finset V)).filter
    (fun B => Removable G (A \ S) B ∧ t ∈ B)
  have has : C ∈ choices := mem_filter.mpr ⟨mem_univ _,rC,mem⟩
  obtain ⟨B,hb,best⟩ := choices.exists_min_image Finset.card ⟨C,has⟩
  obtain ⟨rB,tB⟩ := (mem_filter.mp hb).2
  have minimal (U : Finset V) (rU : Removable G (A \ S) U) (tu : t ∈ U) :
      B.card ≤ U.card := best U (mem_filter.mpr ⟨mem_univ _,rU,tu⟩)
  obtain ⟨P,chain,steps,linked⟩ := minimal_block_order G rB tB minimal
  exact ⟨B.card,P,ht _ rB tB,(best C has).trans bound,chain,steps,linked⟩
end HardTarget

end PrefixDensityGraph

namespace PrefixDensityGraph

/-- One order works for all sizes and error tolerances simultaneously. -/
theorem has_few_terminals : HasOrders FewTerminals := by
  intro V _ _ G _ reg exc A minA
  apply chunk_order G minA.1
  intro S sub k hk large
  exact peel_block G reg exc minA sub k hk large

end PrefixDensityGraph

/-!
# Counting components and flags in an interval of an admissible order

A closed piece is charged to its last vertex, which is terminal. A piece
with a single possible outside neighbor can instead charge a contact with
the earlier prefix or an original defect.
-/
namespace PrefixDensityGraph
open Finset

variable {V ι : Type} [DecidableEq V] {A : Finset V} {P : ℕ → Finset V} {n t x : ℕ}

/-- Locate the last vertex of a nonempty subset of a prefix. -/
theorem last_in_prefix (hp : PrefixChain A P n) {B : Finset V} (ne : B.Nonempty)
    (inc : B ⊆ P t) :
    ∃ i < t, B ⊆ P (i+1) ∧ ∃ v ∈ B, v ∉ P i := by
  let times := (range (t+1)).filter (fun j => B ⊆ P j)
  have mem : t ∈ times := mem_filter.mpr ⟨mem_range.mpr (by omega),inc⟩
  obtain ⟨j,hj,early⟩ := times.exists_min_image id ⟨t,mem⟩
  obtain ⟨r,h⟩ := mem_filter.mp hj
  have le := mem_range.mp r
  cases j with
  | zero =>
    rw [hp.1] at h
    obtain ⟨v,hv⟩ := ne
    exact (notMem_empty v (h hv)).elim
  | succ j =>
    refine ⟨j,by omega,h,not_subset.mp ?_⟩
    intro earlier
    have bad : j+1 ≤ j := early j (mem_filter.mpr ⟨mem_range.mpr (by omega),earlier⟩)
    omega

/-- Locate the first vertex of a nonempty subset of a prefix. -/
theorem first_in_prefix (hp : PrefixChain A P n) {B : Finset V} (ne : B.Nonempty)
    (inc : B ⊆ P t) :
    ∃ i < t, Disjoint B (P i) ∧ ∃ v ∈ B, v ∈ P (i+1) := by
  let times := (range (t+1)).filter (fun j => ¬Disjoint B (P j))
  obtain ⟨v,hv⟩ := ne
  have mem : t ∈ times := mem_filter.mpr
    ⟨mem_range.mpr (by omega),not_disjoint_iff.mpr ⟨v,hv,inc hv⟩⟩
  obtain ⟨j,hj,early⟩ := times.exists_min_image id ⟨t,mem⟩
  obtain ⟨r,h⟩ := mem_filter.mp hj
  have le := mem_range.mp r
  cases j with
  | zero => simp [hp.1] at h
  | succ j =>
    refine ⟨j,by omega,?_,not_disjoint_iff.mp h⟩
    by_contra earlier
    have bad : j+1 ≤ j := early j (mem_filter.mpr ⟨mem_range.mpr (by omega),earlier⟩)
    omega

omit [DecidableEq V] in
/-- A hitting set bounds the size of a family of disjoint pieces. -/
theorem disjoint_hitting (I : Finset ι) (B : ι → Finset V) (D : Finset V)
    (pair : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (B i) (B j))
    (hit : ∀ i ∈ I, ∃ v ∈ B i, v ∈ D) : I.card ≤ D.card := by
  classical
  by_cases ne : I.Nonempty
  · obtain ⟨i,hi⟩ := ne
    obtain ⟨v,_⟩ := hit i hi
    let _ : Nonempty V := ⟨v⟩
    choose! f hf hd using hit
    apply card_le_card_of_injOn f
    · exact fun j hj => hd j hj
    · intro j hj k hk same
      by_contra diff
      have fj : f j ∈ B k := same.symm ▸ hf k hk
      exact disjoint_left.mp (pair j hj k hk diff) (hf j hj) fj
  · simp [not_nonempty_iff_eq_empty.mp ne]

variable (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable def terminalVertices (P : ℕ → Finset V) (t : ℕ) : Finset V :=
  (terminalIndices G P t).biUnion (fun i => P (i+1) \ P i)

theorem terminal_card (hp : PrefixChain A P n) (ht : t ≤ n) :
    (terminalVertices G P t).card ≤ (terminalIndices G P t).card := by
  unfold terminalVertices
  calc
    _ ≤ ∑ i ∈ terminalIndices G P t, (P (i+1) \ P i).card := card_biUnion_le
    _ ≤ ∑ _i ∈ terminalIndices G P t, 1 := by
      apply sum_le_sum
      intro i hi
      have lt : i < n := ((mem_terminals G).mp hi).1.trans_le ht
      rw [card_sdiff_of_subset (hp.mono (Nat.le_succ i) lt),
        hp.card (show i+1 ≤ n from lt),hp.card lt.le]
      omega
    _ = _ := by simp

theorem interval_terminal (hp : PrefixChain A P n) (ht : t ≤ n) (hx : x ≤ t)
    {B : Finset V} (ne : B.Nonempty) (inc : B ⊆ P t \ P x)
    (closed : ∀ v ∈ B, ∀ w ∈ P t \ P x, G.Adj v w → w ∈ B) :
    ∃ v ∈ B, v ∈ terminalVertices G P t := by
  obtain ⟨i,hi,cover,v,hv,out⟩ := last_in_prefix hp ne (inc.trans sdiff_subset)
  have xle : x ≤ i := by
    by_contra! bad
    have xt : x ≤ n := hx.trans ht
    exact (mem_sdiff.mp (inc hv)).2 (hp.mono bad xt (cover hv))
  have key : i ∈ terminalIndices G P t := by
    refine (mem_terminals G).mpr ⟨hi,v,cover hv,out,?_⟩
    intro w wt late adj
    have wx : w ∉ P x := fun a => late (hp.mono (by omega) (by omega) a)
    exact late (cover (closed v hv w (mem_sdiff.mpr ⟨wt,wx⟩) adj))
  exact ⟨v,hv,mem_biUnion.mpr ⟨i,key,mem_sdiff.mpr ⟨cover hv,out⟩⟩⟩

/-- Applies to disjoint connected components, or even to closed pieces
that are unions of components. -/
theorem interval_components (hp : PrefixChain A P n) (ht : t ≤ n) (hx : x ≤ t)
    (I : Finset ι) (B : ι → Finset V)
    (pair : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (B i) (B j))
    (ne : ∀ i ∈ I, (B i).Nonempty)
    (inc : ∀ i ∈ I, B i ⊆ P t \ P x)
    (closed : ∀ i ∈ I, ∀ v ∈ B i, ∀ w ∈ P t \ P x, G.Adj v w → w ∈ B i) :
    I.card ≤ (terminalIndices G P t).card := by
  refine le_trans (disjoint_hitting I B (terminalVertices G P t) pair ?_)
    (terminal_card G hp ht)
  exact fun i hi => interval_terminal G hp ht hx (ne i hi) (inc i hi) (closed i hi)

omit [DecidableEq V] in
/-- The number of vertices receiving an earlier contact is at most
the number of such contacts. -/
theorem touched_card (Y X : Finset V) :
    (Y.filter (fun v => 0 < into G v X)).card ≤ arcs G X Y := by
  rw [arcs_comm G X Y]
  have upper : (∑ v ∈ Y, if 0 < into G v X then (1:ℕ) else 0) ≤ arcs G Y X := by
    apply sum_le_sum
    intro v _
    split <;> omega
  simpa using upper

/-- Each nondefect had a neighbor among the preceding removals. -/
theorem has_earlier (rm : Removes G A P n)
    {i : ℕ} (hi : i < n) {v : V} (hv : v ∈ P (i+1)) (fresh : v ∉ P i)
    (nd : 4 ≤ into G v A) : ∃ w ∈ P i, G.Adj v w := by
  obtain ⟨z,_,_,step,low⟩ := rm i hi
  rw [step] at hv
  have eq := (mem_insert.mp hv).resolve_right fresh
  subst z
  by_contra no
  have inc : A.filter (G.Adj v) ⊆ (A \ P i).filter (G.Adj v) := by
    intro w hw
    obtain ⟨wa,adj⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨wa,fun h => no ⟨w,h,adj⟩⟩,adj⟩
  have bound : into G v A ≤ into G v (A \ P i) := card_le_card inc
  omega

/-- Every outside neighbor of the piece is the same vertex. An earlier
contact with that vertex precludes a later one at the other end of the order. -/
theorem interval_attachment (hp : PrefixChain A P n) (rm : Removes G A P n)
    (ht : t ≤ n) (hx : x ≤ t) {B : Finset V} (ne : B.Nonempty)
    (inc : B ⊆ P t \ P x)
    (one : ∀ a ∈ B, ∀ u ∈ P t \ P x, u ∉ B → G.Adj a u →
      ∀ b ∈ B, ∀ v ∈ P t \ P x, v ∉ B → G.Adj b v → u = v) :
    ∃ v ∈ B, v ∈ terminalVertices G P t ∪
      ((P t \ P x).filter (fun z => 0 < into G z (P x)) ∪
       A.filter (fun z => into G z A ≤ 3)) := by
  obtain ⟨i,hi,dis,a,ha,ain⟩ := first_in_prefix hp ne (inc.trans sdiff_subset)
  have ax := (mem_sdiff.mp (inc ha)).2
  have av : a ∈ A := hp.subset ht (mem_sdiff.mp (inc ha)).1
  by_cases bad : into G a A ≤ 3
  · exact ⟨a,ha,mem_union.mpr (Or.inr
      (mem_union.mpr (Or.inr (mem_filter.mpr ⟨av,bad⟩))))⟩
  obtain ⟨u,hu,adj⟩ :=
    has_earlier G rm (hi.trans_le ht) ain (disjoint_left.mp dis ha) (by omega)
  by_cases ux : u ∈ P x
  · have pos : 0 < into G a (P x) := card_pos.mpr ⟨u,mem_filter.mpr ⟨ux,adj⟩⟩
    exact ⟨a,ha,mem_union.mpr (Or.inr
      (mem_union.mpr (Or.inl (mem_filter.mpr ⟨inc ha,pos⟩))))⟩
  have uY : u ∈ P t \ P x := mem_sdiff.mpr ⟨hp.mono hi.le ht hu,ux⟩
  have out : u ∉ B := fun ub => disjoint_left.mp dis ub hu
  obtain ⟨j,hj,cover,b,hb,fresh⟩ := last_in_prefix hp ne (inc.trans sdiff_subset)
  have ij : i ≤ j := by
    by_contra! earlier
    exact disjoint_left.mp dis hb (hp.mono earlier (hi.trans_le ht).le (cover hb))
  have xj : x ≤ j := by
    by_contra! earlier
    exact ax (hp.mono earlier (hx.trans ht) (cover ha))
  have key : j ∈ terminalIndices G P t := by
    refine (mem_terminals G).mpr ⟨hj,b,cover hb,fresh,?_⟩
    intro v vt late edge
    have vx : v ∉ P x := fun h => late (hp.mono (by omega) (by omega) h)
    have eq := one a ha u uY out adj b hb v (mem_sdiff.mpr ⟨vt,vx⟩)
      (fun vb => late (cover vb)) edge
    subst v
    exact late (hp.mono (by omega) (by omega) hu)
  have hit : b ∈ terminalVertices G P t :=
    mem_biUnion.mpr ⟨j,key,mem_sdiff.mpr ⟨cover hb,fresh⟩⟩
  exact ⟨b,hb,mem_union.mpr (Or.inl hit)⟩

variable [Fintype V]

/-- Choose one disjoint attached piece per flagged vertex. No tree property
beyond a unique possible outside neighbor is needed here. -/
theorem interval_flags [Nonempty V] (reg : G.IsRegularOfDegree 7)
    (exc : ¬ ∃ S, Friendly G S) (minA : MinimumLegal G A)
    (peel : Peels G A P) (good : FewTerminals G A P)
    (ht : t ≤ A.card) (hx : x ≤ t)
    (F : Finset V) (B : V → Finset V)
    (pair : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → Disjoint (B i) (B j))
    (ne : ∀ i ∈ F, (B i).Nonempty)
    (inc : ∀ i ∈ F, B i ⊆ P t \ P x)
    (outside : ∀ i ∈ F, ∀ v ∈ B i, ∀ w ∈ P t \ P x, w ∉ B i → G.Adj v w → w = i) :
    F.card ≤ arcs G (P x) (P t \ P x) + (terminalIndices G P t).card + 4 := by
  let T := terminalVertices G P t
  let D := A.filter fun v => into G v A ≤ 3
  let C := (P t \ P x).filter fun v => 0 < into G v (P x)
  have hit : F.card ≤ (T ∪ (C ∪ D)).card := by
    apply disjoint_hitting F B _ pair
    intro i hi
    apply interval_attachment G peel.1 good.1 ht hx (ne i hi) (inc i hi)
    intro a ha u hu ou au b hb v hv ov bv
    exact (outside i hi a ha u hu ou au).trans (outside i hi b hb v hv ov bv).symm
  have sb : T.card ≤ (terminalIndices G P t).card := terminal_card G peel.1 ht
  have db : D.card ≤ 4 := at_most_four_defects G reg exc minA
  have cb : C.card ≤ arcs G (P x) (P t \ P x) := touched_card G _ _
  have top := card_union_le T (C ∪ D)
  have mid := card_union_le C D
  omega

/-- A single numerical terminal budget covers both component counts and
the additive error in the flag bound, including the four defects. -/
theorem terminal_budget (hp : FewTerminals G A P)
    (h : ℕ) (hh : 0 < h) (ht : t ≤ A.card)
    (large : 1000*(2*h+1)^3 ≤ t)
    (space : 8^(2*(2*h)+3)*t < Fintype.card V) :
    h*((terminalIndices G P t).card + 4) ≤ t := by
  have term := hp.2 (2*h) (by omega) t ht large space
  rw [Nat.mul_assoc] at term
  have le : 8*h ≤ t := by
    nlinarith only [large,Nat.zero_le (h^3),Nat.zero_le (h^2),Nat.zero_le h]
  rw [Nat.mul_add]
  omega

end PrefixDensityGraph

/-!
# Exact 2-core and resources on intervals of a peeling order

Deleting vertices of degree at most one can only increase twice the excess
on every subset. Conversely, every removed vertex except the terminals
pays for a distinct incident edge to a later vertex of the interval.
The number of attachments follows by counting earlier and later neighbors
together, without choosing components or a rooted spanning forest.
-/

namespace PrefixDensityGraph
open Finset

variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] in
def doubleExcess (S : Finset V) : ℤ :=
  (arcs G S S:ℤ) - 2*(S.card:ℤ)

def IsTwoCore (Y K : Finset V) : Prop :=
  K ⊆ Y ∧ (∀ v ∈ K, 2 ≤ into G v K) ∧
  (∀ S ⊆ Y, (∀ v ∈ S, 2 ≤ into G v S) → S ⊆ K) ∧
  ∀ S ⊆ Y, doubleExcess G S ≤ doubleExcess G (S ∩ K)

theorem leaf_strip (Y : Finset V) : ∃ K, IsTwoCore G Y K := by
  classical
  induction Y using Finset.strongInductionOn with
  | _ Y ih =>
    by_cases closed : ∀ v ∈ Y, 2 ≤ into G v Y
    · refine ⟨Y,Subset.rfl,closed,fun _ h _ => h,?_⟩
      intro S sub
      rw [inter_eq_left.mpr sub]
    push Not at closed
    obtain ⟨v,hv,low⟩ := closed
    obtain ⟨K,sub,core,maximal,keep⟩ := ih (Y.erase v) (erase_ssubset hv)
    have vk : v ∉ K := fun h => notMem_erase _ _ (sub h)
    refine ⟨K,sub.trans (erase_subset _ _),core,?_,?_⟩
    · intro S inc deg
      apply maximal S _ deg
      intro w hw
      have ne : w ≠ v := by
        intro same
        subst w
        exact (not_le_of_gt low) ((deg _ hw).trans (into_mono G v inc))
      exact mem_erase.mpr ⟨ne,inc hw⟩
    · intro S inc
      have small : S.erase v ⊆ Y.erase v := erase_subset_erase _ inc
      have e : S.erase v ∩ K = S ∩ K := by
        rw [erase_inter]
        exact erase_eq_of_notMem (fun h => vk (mem_inter.mp h).2)
      have bound := keep _ small
      rw [e] at bound
      refine le_trans ?_ bound
      by_cases inside : v ∈ S
      · have le := (into_mono G v inc).trans_lt low
        have size := card_erase_of_mem inside
        have pos := card_pos.mpr (show S.Nonempty from ⟨v,inside⟩)
        have ar := erase_arcs G S inside
        unfold doubleExcess
        omega
      · rw [erase_eq_of_notMem inside]

theorem core_difference {Y K : Finset V} (core : IsTwoCore G Y K) :
    arcs G (Y \ K) (Y \ K) + 2*arcs G (Y \ K) K ≤ 2*(Y \ K).card := by
  have gain := core.2.2.2 Y Subset.rfl
  rw [inter_eq_right.mpr core.1] at gain
  let H := Y \ K
  have d : Disjoint H K := disjoint_left.mpr (fun _ h => (mem_sdiff.mp h).2)
  have e := union_arcs G H K d
  have c := card_union_of_disjoint d
  have hu : H ∪ K = Y := sdiff_union_of_subset core.1
  rw [hu] at e c
  unfold doubleExcess at gain
  change arcs G H H + 2*arcs G H K ≤ 2*H.card
  omega

variable {A : Finset V} {P : ℕ → Finset V} {n x t : ℕ}

/-- Remove the earliest vertex of H. Its outgoing edge, if any, disappears
permanently, since the other endpoint is later. -/
theorem later_budget (hp : PrefixChain A P n) (ht : t ≤ n)
    (K H : Finset V) (inc : H ⊆ P t)
    (cover : ∀ i < t, ∀ v ∈ H, v ∈ P (i+1) → v ∉ P i →
      ∀ w ∈ P t, w ∉ P (i+1) → w ∈ H ∪ K) :
    2*H.card ≤ arcs G H H + 2*arcs G H K + 2*(H ∩ terminalVertices G P t).card := by
  classical
  let D := terminalVertices G P t
  induction H using Finset.strongInductionOn with
  | _ H ih =>
    by_cases ne : H.Nonempty
    · obtain ⟨i,hi,dis,v,hv,atI⟩ := first_in_prefix hp ne inc
      have before := disjoint_left.mp dis hv
      have nextCover : ∀ j < t, ∀ u ∈ H.erase v, u ∈ P (j+1) → u ∉ P j →
          ∀ w ∈ P t, w ∉ P (j+1) → w ∈ H.erase v ∪ K := by
        intro j hj u ur uj uf w wt wf
        have uh := (mem_erase.mp ur).2
        have le : i ≤ j := by
          by_contra! bad
          exact disjoint_left.mp dis uh (hp.mono bad (hi.le.trans ht) uj)
        have diff : w ≠ v := by
          intro same
          subst w
          exact wf (hp.mono (by omega) (by omega) atI)
        rcases mem_union.mp (cover j hj u uh uj uf w wt wf) with wh | wk
        · exact mem_union.mpr (Or.inl (mem_erase.mpr ⟨diff,wh⟩))
        · exact mem_union.mpr (Or.inr wk)
      have rest := ih (H.erase v) (erase_ssubset hv) ((erase_subset _ _).trans inc) nextCover
      have size := card_erase_of_mem hv
      have pos := card_pos.mpr ne
      have internal := erase_arcs G H hv
      have cross : arcs G H K = into G v K + arcs G (H.erase v) K := by
        calc
          arcs G H K = arcs G (insert v (H.erase v)) K := by rw [insert_erase hv]
          _ = _ := sum_insert (notMem_erase _ _)
      change 2*H.card ≤ arcs G H H + 2*arcs G H K + 2*(H ∩ D).card
      change 2*(H.erase v).card ≤ arcs G (H.erase v) (H.erase v) +
        2*arcs G (H.erase v) K + 2*(H.erase v ∩ D).card at rest
      rw [erase_inter] at rest
      by_cases td : v ∈ D
      · have z : v ∈ H ∩ D := mem_inter.mpr ⟨hv,td⟩
        have eq := card_erase_of_mem z
        have someElem := card_pos.mpr (show (H ∩ D).Nonempty from ⟨v,z⟩)
        omega
      · have eq : (H ∩ D).erase v = H ∩ D :=
          erase_eq_of_notMem (fun h => td (mem_inter.mp h).2)
        rw [eq] at rest
        have out : 0 < into G v H + into G v K := by
          by_contra! zero
          apply td
          have key : i ∈ terminalIndices G P t := by
            refine (mem_terminals G).mpr ⟨hi,v,atI,before,?_⟩
            intro w wt wf adj
            rcases mem_union.mp (cover i hi v hv atI before w wt wf) with wh | wk
            · have h : 0 < into G v H := card_pos.mpr ⟨w,mem_filter.mpr ⟨wh,adj⟩⟩
              omega
            · have h : 0 < into G v K := card_pos.mpr ⟨w,mem_filter.mpr ⟨wk,adj⟩⟩
              omega
          exact mem_biUnion.mpr ⟨i,key,mem_sdiff.mpr ⟨atI,before⟩⟩
        omega
    · simp [not_nonempty_iff_eq_empty.mp ne]

theorem interval_excess_upper (hp : PrefixChain A P n) (ht : t ≤ n) (hx : x ≤ t)
    {K : Finset V} (inc : K ⊆ P t \ P x) :
    doubleExcess G K ≤ doubleExcess G (P t \ P x) + 2*((terminalIndices G P t).card:ℤ) := by
  let Y := P t \ P x
  let H := Y \ K
  have cover : ∀ i < t, ∀ v ∈ H, v ∈ P (i+1) → v ∉ P i →
      ∀ w ∈ P t, w ∉ P (i+1) → w ∈ H ∪ K := by
    intro i _ v vh vi _ w wt wf
    have vx := (mem_sdiff.mp (mem_sdiff.mp vh).1).2
    have xi : x ≤ i := by
      by_contra! bad
      exact vx (hp.mono bad (hx.trans ht) vi)
    have wx : w ∉ P x := fun z => wf (hp.mono (by omega) (by omega) z)
    have hu : H ∪ K = Y := sdiff_union_of_subset inc
    rw [hu]
    exact mem_sdiff.mpr ⟨wt,wx⟩
  have later := later_budget G hp ht K H (sdiff_subset.trans sdiff_subset) cover
  have d : Disjoint H K := disjoint_left.mpr (fun _ h => (mem_sdiff.mp h).2)
  have e := union_arcs G H K d
  have c := card_union_of_disjoint d
  have hu : H ∪ K = Y := sdiff_union_of_subset inc
  rw [hu] at e c
  have lim : (H ∩ terminalVertices G P t).card ≤ (terminalIndices G P t).card :=
    (card_le_card inter_subset_right).trans (terminal_card G hp ht)
  change doubleExcess G K ≤ doubleExcess G Y + _
  unfold doubleExcess
  omega

/-- At least two incidences per vertex in a prefix, except for missing
earlier neighbors at defects or missing later neighbors at terminals. -/
theorem two_in_prefix (hp : PrefixChain A P n) (rm : Removes G A P n) (ht : t ≤ n)
    {v : V} (hv : v ∈ P t) :
    2 ≤ into G v (P t) + (if v ∈ terminalVertices G P t then 1 else 0) +
      (if into G v A ≤ 3 then 1 else 0) := by
  obtain ⟨i,hi,dis,u,hu,atI⟩ :=
    first_in_prefix hp (singleton_nonempty v) (singleton_subset_iff.mpr hv)
  obtain rfl := mem_singleton.mp hu
  have fresh := disjoint_left.mp dis (mem_singleton_self _)
  have late (notT : u ∉ terminalVertices G P t) :
      ∃ w ∈ P t, w ∉ P (i+1) ∧ G.Adj u w := by
    by_contra no
    have key : i ∈ terminalIndices G P t := by
      exact (mem_terminals G).mpr ⟨hi,u,atI,fresh,fun w wt wf adj => no ⟨w,wt,wf,adj⟩⟩
    exact notT (mem_biUnion.mpr ⟨i,key,mem_sdiff.mpr ⟨atI,fresh⟩⟩)
  by_cases deficit : into G u A ≤ 3
  · by_cases terminal : u ∈ terminalVertices G P t
    · simp [deficit,terminal]
    · obtain ⟨w,wt,_,adj⟩ := late terminal
      have h : 0 < into G u (P t) := card_pos.mpr ⟨w,mem_filter.mpr ⟨wt,adj⟩⟩
      simp only [if_neg terminal,if_pos deficit]
      omega
  · obtain ⟨w,wi,adj⟩ := has_earlier G rm (hi.trans_le ht) atI fresh (by omega)
    have wt := hp.mono hi.le ht wi
    by_cases terminal : u ∈ terminalVertices G P t
    · have h : 0 < into G u (P t) := card_pos.mpr ⟨w,mem_filter.mpr ⟨wt,adj⟩⟩
      simp only [if_pos terminal,if_neg deficit]
      omega
    · obtain ⟨z,zt,zf,uz⟩ := late terminal
      have ne : w ≠ z := by
        intro e
        subst z
        exact zf (hp.mono (by omega) (by omega) wi)
      have sub : ({w,z} : Finset V) ⊆ (P t).filter (G.Adj u) :=
        insert_subset (mem_filter.mpr ⟨wt,adj⟩)
          (singleton_subset_iff.mpr (mem_filter.mpr ⟨zt,uz⟩))
      have h : 2 ≤ into G u (P t) := by simpa [into,ne] using card_le_card sub
      omega

variable [Fintype V] [Nonempty V]

theorem prefix_incidence (reg : G.IsRegularOfDegree 7) (exc : ¬ ∃ S, Friendly G S)
    (minA : MinimumLegal G A) (peel : Peels G A P) (good : FewTerminals G A P)
    (ht : t ≤ A.card) {H : Finset V} (inc : H ⊆ P t) :
    2*H.card ≤ arcs G H (P t) + (terminalIndices G P t).card + 4 := by
  have total : 2*H.card ≤ arcs G H (P t) +
      (H.filter (fun v => v ∈ terminalVertices G P t)).card +
      (H.filter (fun v => into G v A ≤ 3)).card := by
    calc
      _ = ∑ _v ∈ H, (2:ℕ) := by simp [Nat.mul_comm]
      _ ≤ ∑ v ∈ H, (into G v (P t) + (if v ∈ terminalVertices G P t then 1 else 0)
            + if into G v A ≤ 3 then 1 else 0) :=
        sum_le_sum (fun v hv => two_in_prefix G peel.1 good.1 ht (inc hv))
      _ = _ := by simp only [arcs,sum_add_distrib,sum_boole,Nat.cast_id]
  have a : (H.filter (fun v => v ∈ terminalVertices G P t)).card ≤
      (terminalIndices G P t).card :=
    (card_le_card (show H.filter (fun v => v ∈ terminalVertices G P t) ⊆
      terminalVertices G P t from fun _ h => (mem_filter.mp h).2)).trans
      (terminal_card G peel.1 ht)
  have b : (H.filter (fun v => into G v A ≤ 3)).card ≤ 4 :=
    (card_le_card (filter_subset_filter _ (inc.trans (peel.1.subset ht)))).trans
      (at_most_four_defects G reg exc minA)
  omega

/-- Every actual 2-core attachment, counted with multiplicity, fits within
the initial contact budget plus the two explicit correction terms. -/
theorem core_contact_bound (reg : G.IsRegularOfDegree 7) (exc : ¬ ∃ S, Friendly G S)
    (minA : MinimumLegal G A) (peel : Peels G A P) (good : FewTerminals G A P)
    (ht : t ≤ A.card) (hx : x ≤ t) {K : Finset V}
    (core : IsTwoCore G (P t \ P x) K) :
    arcs G K ((P t \ P x) \ K) ≤
      arcs G (P x) (P t \ P x) + (terminalIndices G P t).card + 4 := by
  let Y := P t \ P x
  let H := Y \ K
  have inc : H ⊆ Y := sdiff_subset
  have iy : Y ⊆ P t := sdiff_subset
  have total := prefix_incidence G reg exc minA peel good ht (inc.trans iy)
  have d : Disjoint H K := disjoint_left.mpr (fun _ h => (mem_sdiff.mp h).2)
  have dx : Disjoint Y (P x) := disjoint_left.mpr (fun _ h => (mem_sdiff.mp h).2)
  have first := left_union_arcs G H H K d
  have second := left_union_arcs G H Y (P x) dx
  have hu : H ∪ K = Y := sdiff_union_of_subset core.1
  have yu : Y ∪ P x = P t := sdiff_union_of_subset (peel.1.mono hx ht)
  rw [hu, arcs_comm G Y H, arcs_comm G K H] at first
  rw [yu, arcs_comm G (P t) H, arcs_comm G Y H] at second
  have bound := core_difference G core
  have early : arcs G (P x) H ≤ arcs G (P x) Y :=
    sum_le_sum (fun v _ => into_mono G v inc)
  change arcs G H H + 2*arcs G H K ≤ 2*H.card at bound
  change arcs G K H ≤ arcs G (P x) Y + (terminalIndices G P t).card + 4
  rw [arcs_comm G K H]
  omega

/-- The exact core exists, with both the excess allowance and the flag
allowance bounded by the same explicit terminal error. -/
theorem two_core_resources (reg : G.IsRegularOfDegree 7) (exc : ¬ ∃ S, Friendly G S)
    (minA : MinimumLegal G A) (peel : Peels G A P) (good : FewTerminals G A P)
    (ht : t ≤ A.card) (hx : x ≤ t) :
    let Y := P t \ P x
    let z := (terminalIndices G P t).card
    ∃ K, IsTwoCore G Y K ∧
      doubleExcess G K ≤ doubleExcess G Y + 2*(z:ℤ) ∧
      (K.filter (fun v => 0 < into G v (Y \ K))).card ≤ arcs G (P x) Y + z + 4 ∧
      arcs G K (Y \ K) ≤ arcs G (P x) Y + z + 4 := by
  obtain ⟨K,core⟩ := leaf_strip G (P t \ P x)
  have contacts := core_contact_bound G reg exc minA peel good ht hx core
  have flags := touched_card G K ((P t \ P x) \ K)
  rw [arcs_comm G _ K] at flags
  exact ⟨K,core,interval_excess_upper G peel.1 ht hx core.1,flags.trans contacts,contacts⟩

end PrefixDensityGraph

/-!
# The high-degree count from a basic subset order

The low-degree weight is summed by half-edges. The analytic input needed
here only concerns the subset obtained by removing the high vertices.
-/
namespace PrefixDensityGraph
open Finset

variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] in
/-- Sum over internal edges of I of 1−1/d(u)−1/d(v), where the degrees
refer to the ambient 2-core K. -/
def lowOmega (K I : Finset V) : ℚ :=
  ∑ v ∈ I, ((into G v I:ℚ)/2 - (into G v I:ℚ)/(into G v K:ℚ))

omit [DecidableEq V] in
theorem low_omega_bound {K I B : Finset V}
    (high : ∀ v ∈ K, 2 ≤ into G v K) (ik : I ⊆ K) (bi : B ⊆ I) :
    (doubleExcess G B:ℚ)/2 ≤ lowOmega G K I := by
  have identity : (doubleExcess G B:ℚ)/2 =
      ∑ v ∈ B, ((into G v B:ℚ)/2 - 1) := by
    unfold doubleExcess arcs
    simp only [sum_sub_distrib,div_eq_mul_inv,← sum_mul]
    simp
    ring
  rw [identity]
  unfold lowOmega
  calc
    _ ≤ ∑ v ∈ B, ((into G v I:ℚ)/2 - (into G v I:ℚ)/(into G v K:ℚ)) := by
      apply sum_le_sum
      intro v hv
      have d : 2 ≤ (into G v K:ℚ) := by exact_mod_cast high v (ik (bi hv))
      have h : (into G v I:ℚ) ≤ (into G v K:ℚ) := by exact_mod_cast into_mono G v ik
      have h' : (into G v B:ℚ) ≤ (into G v I:ℚ) := by exact_mod_cast into_mono G v bi
      have one := (div_le_one (by linarith only [d] : 0 < (into G v K:ℚ))).mpr h
      linarith only [one,h']
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg bi
      intro v hv _
      have d : 2 ≤ (into G v K:ℚ) := by exact_mod_cast high v (ik hv)
      exact sub_nonneg.mpr (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) d)

theorem subset_excess_weight {Y H K S : Finset V} (core : IsTwoCore G Y K)
    (sub : S ⊆ Y \ H) :
    (doubleExcess G S:ℚ)/2 ≤ lowOmega G K (K \ H) := by
  have keep := core.2.2.2 S (sub.trans sdiff_subset)
  have inc : S ∩ K ⊆ K \ H := by
    intro v hv
    obtain ⟨vs,vk⟩ := mem_inter.mp hv
    exact mem_sdiff.mpr ⟨vk,(mem_sdiff.mp (sub vs)).2⟩
  have le : (doubleExcess G S:ℚ) ≤ (doubleExcess G (S ∩ K):ℚ) := by exact_mod_cast keep
  exact le_trans (div_le_div_of_nonneg_right le (by norm_num : (0:ℚ) ≤ 2))
    (low_omega_bound G core.2.1 sdiff_subset inc)

variable {A : Finset V} {P Q : ℕ → Finset V} {n x t : ℕ}

theorem removal_cost_interval (hp : PrefixChain A P n) (rm : Removes G A P n)
    (hx : x ≤ t) (ht : t ≤ n) :
    isolatedCost G A (P t) + (t:ℤ) ≤ isolatedCost G A (P x) + (x:ℤ) := by
  induction t with
  | zero =>
    obtain rfl : x = 0 := by omega
    exact le_rfl
  | succ i ih =>
    by_cases e : x = i+1
    · subst x; exact le_rfl
    have prev := ih (by omega) (by omega)
    obtain ⟨v,_,fresh,step,low⟩ := rm i ht
    rw [step,peeling_step_cost G (hp.subset (by omega)) fresh]
    omega

theorem isolated_split (A I J : Finset V) (dis : Disjoint I J) :
    isolatedCost G A (I ∪ J) = isolatedCost G A I + isolatedCost G A J -
      2*(arcs G I J:ℤ) := by
  unfold isolatedCost
  rw [left_union_arcs G A I J dis,card_union_of_disjoint dis,union_arcs G I J dis]
  omega

/-- The incoming-boundary budget follows directly from isolated costs. -/
theorem shifted_subset_cost (hp : PrefixChain A P n) (rm : Removes G A P n)
    (hx : x ≤ t) (ht : t ≤ n) {H : Finset V} (inc : H ⊆ P t \ P x) :
    let Y := P t \ P x
    isolatedCost G A (Y \ H) ≤ -(Y.card:ℤ)+7*(H.card:ℤ)-(arcs G H H:ℤ)+
      2*(arcs G (P x) Y:ℤ) := by
  let Y := P t \ P x
  let L := Y \ H
  have dy : Disjoint (P x) Y := disjoint_left.mpr (fun _ h hy => (mem_sdiff.mp hy).2 h)
  have dl : Disjoint H L := disjoint_left.mpr (fun _ h hl => (mem_sdiff.mp hl).2 h)
  have xy : P x ∪ Y = P t := by rw [union_comm]; exact sdiff_union_of_subset (hp.mono hx ht)
  have hl : H ∪ L = Y := by rw [union_comm]; exact sdiff_union_of_subset inc
  have c := card_union_of_disjoint dy
  have ys := isolated_split G A _ _ dy
  have ls := isolated_split G A _ _ dl
  have degree := left_union_arcs G H H L dl
  rw [xy] at c ys
  rw [hl] at ls degree
  rw [arcs_comm G Y H,arcs_comm G L H] at degree
  have decl := removal_cost_interval G hp rm hx ht
  have cx := hp.card (hx.trans ht)
  have ct := hp.card ht
  have ya : Y ⊆ A := sdiff_subset.trans (hp.subset ht)
  have degreeA : arcs G H Y ≤ arcs G H A :=
    sum_le_sum (fun v _ => into_mono G v ya)
  have iso : isolatedCost G A H = 2*(arcs G H A:ℤ)-7*(H.card:ℤ)-(arcs G H H:ℤ) := rfl
  change isolatedCost G A L ≤ -(Y.card:ℤ)+7*(H.card:ℤ)-(arcs G H H:ℤ)+
    2*(arcs G (P x) Y:ℤ)
  omega

theorem first_integer_above (z : ℚ) (hz : 0 ≤ z) (cap : z < t) :
    ∃ j ≤ t, z < j ∧ (j:ℚ) ≤ z+1 := by
  let J := (range (t+1)).filter fun i : ℕ => z < (i:ℚ)
  have has : t ∈ J := mem_filter.mpr ⟨mem_range.mpr (by omega),cap⟩
  obtain ⟨j,hj,first⟩ := J.exists_min_image id ⟨t,has⟩
  obtain ⟨lim,lo⟩ := mem_filter.mp hj
  have jt := mem_range.mp lim
  refine ⟨j,by omega,lo,?_⟩
  cases j with
  | zero => simp at lo; linarith only [lo,hz]
  | succ i =>
    have last : (i:ℚ) ≤ z := by
      by_contra! bad
      have : i+1 ≤ i := first i (mem_filter.mpr ⟨mem_range.mpr (by omega),bad⟩)
      omega
    rw [Nat.cast_succ]
    exact add_le_add_left last _

variable [Fintype V]

theorem subset_excess_range (reg : G.IsRegularOfDegree 7) {L S : Finset V}
    (core : IsTwoCore G L S) (bound : L.card ≤ t) :
    0 ≤ (doubleExcess G S:ℚ)/2 ∧ (doubleExcess G S:ℚ)/2 ≤ 5*(t:ℚ)/2 := by
  have num := (card_le_card core.1).trans bound
  have lower : 2*S.card ≤ arcs G S S := by
    calc
      _ = ∑ _v ∈ S, (2:ℕ) := by simp [Nat.mul_comm]
      _ ≤ _ := sum_le_sum (fun v hv => core.2.1 v hv)
  have upper := split_arcs G S S reg
  have range : 0 ≤ doubleExcess G S ∧ doubleExcess G S ≤ 5*(t:ℤ) := by
    unfold doubleExcess
    omega
  have r : (0:ℚ) ≤ (doubleExcess G S:ℚ) ∧ (doubleExcess G S:ℚ) ≤ 5*(t:ℚ) := by
    exact_mod_cast range
  constructor <;> linarith only [r.1,r.2]

/-- Basic ordering input specialized to one subset and negative total
charge. The opposite prefix length has not been chosen yet. -/
def SubsetOrders (A L S : Finset V) (Q : ℕ → Finset V) (t : ℕ) (δ : ℚ) : Prop :=
  ∀ j ≤ t, isolatedCost G A L + 2*(arcs G L (Q j):ℤ) < 0 →
    ∃ U : ℕ → Finset V, PrefixChain L U L.card ∧
      ∀ i ≤ L.card, (isolatedCost G A (U i):ℚ) + 2*(arcs G (U i) (Q j):ℚ) ≤
        (1773/5000)*((doubleExcess G S:ℚ)/2) + δ

theorem charge_from_subset_order (reg : G.IsRegularOfDegree 7)
    (exc : ¬ ∃ D, Friendly G D) (minA : MinimumLegal G A)
    (hq : Peels G Aᶜ Q) (tq : t ≤ Aᶜ.card)
    {L S : Finset V} (la : L ⊆ A) (bound : L.card ≤ t) (core : IsTwoCore G L S)
    (δ ε m : ℚ) (slack : 0 ≤ δ) (scale : 10*δ < (t:ℚ)) (hm : 132/125 ≤ m)
    (old : ∀ j, j ≤ t → m*j-ε ≤ (degreeWeight G Aᶜ (Q j):ℚ))
    (orders : SubsetOrders G A L S Q t δ) :
    -(isolatedCost G A L:ℚ)/2 ≤
      (69/100)*((doubleExcess G S:ℚ)/2) + (243/125)*(δ+1)+ε := by
  obtain ⟨elo,ehi⟩ := subset_excess_range G reg core bound
  let z := (1773/5000)*((doubleExcess G S:ℚ)/2) + δ
  have hz : 0 ≤ z := by unfold z; linarith only [elo,slack]
  have cap : z < t := by unfold z; linarith only [ehi,slack,scale]
  obtain ⟨j,hj,lo,hi⟩ := first_integer_above z hz cap
  have jq := hj.trans tq
  have nonneg : 0 ≤ isolatedCost G A L + 2*(arcs G L (Q j):ℤ) := by
    by_contra! neg
    obtain ⟨U,hu,small⟩ := orders j hj neg
    have final : isolatedCost G A (U L.card) + 2*(arcs G (U L.card) (Q j):ℤ) < 0 := by
      rw [hu.final_set]
      exact neg
    obtain ⟨i,hi',bad⟩ := required_peak G reg exc minA (hu.ambient la)
      (hq.1.truncate jq) (fun l hl => hq.2 l (hl.trans jq)) final
    have bad' : (j:ℚ) ≤ (isolatedCost G A (U i):ℚ) + 2*(arcs G (U i) (Q j):ℚ) := by
      exact_mod_cast bad
    exact lo.not_ge (bad'.trans (small i hi'))
  have capacity := contact_capacity G reg (Q := Q j) la
  rw [hq.1.card jq] at capacity
  have det : -(isolatedCost G A L) ≤ 2*(3*(j:ℤ)-degreeWeight G Aᶜ (Q j)) := by omega
  have det' : -(isolatedCost G A L:ℚ) ≤ 2*(3*(j:ℚ)-(degreeWeight G Aᶜ (Q j):ℚ)) := by
    exact_mod_cast det
  have mj := mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg j)
  unfold z at hi
  linarith only [elo,det',old j hj,mj,hi]

/-- For any H contained in the interval's 2-core K, in particular the
vertices of K with degree at least six, the third weighted count follows
from the basic subset reordering principle, with explicit finite error. -/
theorem interval_high_bound (reg : G.IsRegularOfDegree 7)
    (exc : ¬ ∃ D, Friendly G D) (minA : MinimumLegal G A)
    (hp : Peels G A P) (hq : Peels G Aᶜ Q) (good : FewTerminals G A P)
    (hx : x ≤ t) (ta : t ≤ A.card) (tb : t ≤ Aᶜ.card)
    {K H : Finset V} (core : IsTwoCore G (P t \ P x) K) (hk : H ⊆ K)
    (δ ε m : ℚ) (slack : 0 ≤ δ) (scale : 10*δ < (t:ℚ)) (hm : 132/125 ≤ m)
    (old : ∀ j, j ≤ t → m*j-ε ≤ (degreeWeight G Aᶜ (Q j):ℚ))
    (orders : ∀ S, IsTwoCore G ((P t \ P x) \ H) S →
      SubsetOrders G A ((P t \ P x) \ H) S Q t δ) :
    let Y := P t \ P x
    (arcs G H H:ℚ)/2 - (7/2)*(H.card:ℚ) - (69/100)*lowOmega G K (K \ H) ≤
      (arcs G (P x) Y:ℚ) - (Y.card:ℚ)/2 + (243/125)*(δ+1)+ε := by
  let Y := P t \ P x
  let L := Y \ H
  obtain ⟨S,coreS⟩ := leaf_strip G L
  have sub : L ⊆ P t := sdiff_subset.trans sdiff_subset
  have bound := (card_le_card sub).trans (hp.1.card ta).le
  have charge := charge_from_subset_order G reg exc minA hq tb
    (sub.trans (hp.1.subset ta)) bound coreS δ ε m slack scale hm old (orders S coreS)
  have excess := subset_excess_weight G core (H := H) coreS.1
  have raw := shifted_subset_cost G hp.1 good.1 hx ta (hk.trans core.1)
  have raw' : (isolatedCost G A L:ℚ) ≤ -(Y.card:ℚ)+7*(H.card:ℚ)-
      (arcs G H H:ℚ)+2*(arcs G (P x) Y:ℚ) := by exact_mod_cast raw
  change (arcs G H H:ℚ)/2 - (7/2)*(H.card:ℚ) - (69/100)*lowOmega G K (K \ H) ≤
      (arcs G (P x) Y:ℚ) - (Y.card:ℚ)/2 + (243/125)*(δ+1)+ε
  linarith only [raw',charge,excess]

end PrefixDensityGraph

/-!
# Finite movement into the certificate domains
An integer crossing may land slightly beyond either endpoint. The
clamped point and normalized remainder below involve only a bounded
loss, uniform in graph order and crossing rank.
-/

namespace PrefixDensityGraph

open Finset PrefixDensityRows

def clampLoss (B : ℕ) : ℚ := 1000*((B:ℚ)+1)

theorem clamp_interval (a b x t L : ℚ) (hab : a ≤ b) (ht : 0 < t)
    (hL : 0 ≤ L) (ha : a*t ≤ x+L) (hb : x ≤ b*t+L) :
    ∃ X : ℚ, a ≤ X ∧ X ≤ b ∧ |X*t-x| ≤ L := by
  by_cases h : x ≤ a*t
  · exact ⟨a,le_rfl,hab,abs_le.mpr ⟨by linarith,by linarith⟩⟩
  by_cases k : b*t ≤ x
  · exact ⟨b,hab,le_rfl,abs_le.mpr ⟨by linarith,by linarith⟩⟩
  refine ⟨x/t,(le_div_iff₀ ht).2 (le_of_not_ge h),
    (div_le_iff₀ ht).2 (le_of_not_ge k),?_⟩
  rw [div_mul_cancel₀ _ ht.ne',sub_self,abs_zero]
  exact hL

theorem crossing_rank (r : Row) (hd : Domain r) (x t B : ℚ) (ht : 0 < t)
    (hB : 0 ≤ B)
    (low : (1-r.rho*r.target)*t ≤ (r.d*r.d+r.d-1-2*r.rho)*x+
        r.d*(2*B)+(r.d-1-2*r.rho+r.d))
    (high : (r.d-2*r.rho)*x ≤ (1-r.rho*r.target)*t+2*B+
        (r.d-1-2*r.rho+r.d)) :
    ∃ X : ℚ, r.lo ≤ X ∧ X ≤ r.hi ∧ |X*t-x| ≤ 10*(B+1) := by
  obtain ⟨_,_,hr,_,hD,_,_,hl,_⟩ := hd
  have hm : 0 ≤ r.old := by unfold Row.old; positivity
  have hd1 : 1 ≤ r.d := by linarith only [hD,hr]
  have hd5 : r.d ≤ 5 := by unfold Row.d; linarith only [hm]
  have dd := one_le_mul_of_one_le_of_one_le hd1 hd1
  have hp : 1 ≤ r.d*r.d+r.d-1-2*r.rho := by linarith only [dd,hD]
  have hq : 1 ≤ r.d-2*r.rho := by linarith only [hD]
  have hL : 0 ≤ 10*(B+1) := by positivity
  apply clamp_interval r.lo r.hi x t (10*(B+1)) hl.le ht hL
  · unfold Row.lo
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by linarith only [hp] : 0 < r.d*r.d+r.d-1-2*r.rho)).2
    have he := mul_le_mul_of_nonneg_right hp hL
    have hu := mul_le_mul_of_nonneg_right hd5 hB
    linarith only [low,he,hu,hd5,hr]
  · unfold Row.hi
    rw [div_mul_eq_mul_div,← sub_le_iff_le_add]
    apply (le_div_iff₀ (by linarith only [hq] : 0 < r.d-2*r.rho)).2
    have he := mul_le_mul_of_nonneg_right hq hL
    linarith only [high,he,hB,hr,hd5]

theorem crossing_J (r : Row) (hd : Domain r) (X x y t L : ℚ)
    (hL : 0 ≤ L) (hx : x-X*t ≤ L)
    (cross : 0 ≤ -t+(r.d-1)*x+r.d*y+r.rho*(r.target*t-2*x)) :
    r.J X*t ≤ y+L := by
  obtain ⟨_,_,hr,_,hD,_⟩ := hd
  have hd0 : 0 < r.d := by linarith only [hr,hD]
  have h := mul_le_mul_of_nonneg_left hx hD.le
  have g := mul_le_mul_of_nonneg_right
    (show r.d-1-2*r.rho ≤ r.d by linarith only [hr]) hL
  unfold Row.J Row.E
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hd0).2
  linarith only [cross,h,g]

/-- Project the crossing data into the closed domain of the arithmetic
certificate, allowing errors of at most 1000 times the old budget plus
1000. The third estimate concerns raw edge excess in the shifted interval. -/
theorem crossing_clamp {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A : Finset V}
    {P Q : ℕ → Finset V} {r : Row} {B t x y : ℕ} (hd : Domain r) (ht : 0 < t)
    (cross : CrossingData G A P Q r B t x y) :
    let Y := P t \ P x
    let R := (2-r.old)*x-(arcs G (P x) Y:ℚ)+(prefixDeficit G A (P t):ℚ)
    ∃ X z : ℚ, r.lo ≤ X ∧ X ≤ r.hi ∧ 0 ≤ z ∧ z ≤ 2 ∧
      r.J X*t ≤ y+clampLoss B ∧
      (isolatedCost G A Y:ℚ)+2*(arcs G Y (Q y):ℚ) ≤
        -(r.rho*r.E X+2*z)*t+clampLoss B ∧
      (arcs G Y Y:ℚ)/2-(Y.card:ℚ) ≤ (r.E X+z)*t+clampLoss B ∧
      (arcs G (P x) Y:ℚ) ≤ r.B X*t+clampLoss B ∧
      |X*t-x| ≤ clampLoss B ∧ |R-z*t| ≤ clampLoss B := by
  let Y := P t \ P x
  let R := (2-r.old)*x-(arcs G (P x) Y:ℚ)+(prefixDeficit G A (P t):ℚ)
  obtain ⟨_,_,_,_,_,lo,_,xl,xh,cost,ex,contacts,rl,rh,_⟩ := cross
  have B0 : 0 ≤ (B:ℚ) := Nat.cast_nonneg _
  have t0 : 0 < (t:ℚ) := by exact_mod_cast ht
  obtain ⟨X,hX,kX,hXx⟩ := crossing_rank r hd x t B t0 B0 xl xh
  have hRlo : -(B:ℚ) ≤ R := rl
  have hRhi : R ≤ 2*(t:ℚ)+(B:ℚ)/2 := rh
  obtain ⟨z,hz,kz,hzR⟩ := clamp_interval 0 2 R t B (by norm_num) t0 B0
    (by linarith only [hRlo]) (by linarith only [hRhi,B0])
  have hcost : (isolatedCost G A Y:ℚ)+2*(arcs G Y (Q y):ℚ) ≤
      -r.rho*(r.target*t-2*(x:ℚ))-2*R+(r.d-1-2*r.rho+r.d)+2*B := cost
  have hex : (arcs G Y Y:ℚ)/2-(Y.card:ℚ) ≤
      r.target*t-2*(x:ℚ)+R+B := ex
  have hc : (arcs G (P x) Y:ℚ) ≤ (2-r.old)*x+B := contacts
  have hm : 0 ≤ r.old := by unfold Row.old; positivity
  have m2 : r.old < 2 := lt_trans hd.1 hd.2.1
  have hr : 0 < r.rho := hd.2.2.1
  have hu : r.rho ≤ 4/5 := hd.2.2.2.1
  have hD : r.d ≤ 5 := by unfold Row.d; linarith only [hm]
  have hL : 0 ≤ 10*((B:ℚ)+1) := by positivity
  have hLL : 10*((B:ℚ)+1) ≤ clampLoss B := by
    unfold clampLoss
    linarith only [B0]
  have hx : (x:ℚ)-X*t ≤ 10*((B:ℚ)+1) := by
    linarith only [(abs_le.mp hXx).1]
  have hy := crossing_J r hd X x y t _ hL hx lo
  have hg := mul_le_mul_of_nonneg_left hx hr.le
  have hs := mul_le_mul_of_nonneg_right hu hL
  have hb := mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr m2.le)
  have hv := mul_nonneg hm hL
  change ∃ X z : ℚ, r.lo ≤ X ∧ X ≤ r.hi ∧ 0 ≤ z ∧ z ≤ 2 ∧
      r.J X*t ≤ y+clampLoss B ∧
      (isolatedCost G A Y:ℚ)+2*(arcs G Y (Q y):ℚ) ≤
        -(r.rho*r.E X+2*z)*t+clampLoss B ∧
      (arcs G Y Y:ℚ)/2-(Y.card:ℚ) ≤ (r.E X+z)*t+clampLoss B ∧
      (arcs G (P x) Y:ℚ) ≤ r.B X*t+clampLoss B ∧
      |X*t-x| ≤ clampLoss B ∧ |R-z*t| ≤ clampLoss B
  refine ⟨X,z,hX,kX,hz,kz,hy.trans (add_le_add_right hLL _),
    ?_,?_,?_,hXx.trans hLL,?_⟩
  · unfold Row.E clampLoss
    linarith only [hcost,hg,hs,(abs_le.mp hzR).2,B0,hr,hD]
  · unfold Row.E clampLoss
    linarith only [hex,(abs_le.mp hXx).2,(abs_le.mp hzR).1,B0]
  · unfold Row.B clampLoss
    linarith only [hc,hb,hv,B0]
  · rw [abs_sub_comm]
    exact hzR.trans (by unfold clampLoss; linarith only [B0])

end PrefixDensityGraph

namespace PrefixDensityGraph
open Finset PrefixDensityRows
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
def cost (A W S : Finset V) : ℚ :=
  (isolatedCost G A S : ℚ) + 2*(arcs G S W : ℚ)

def rawExcess (Y : Finset V) : ℚ := (arcs G Y Y : ℚ)/2 - Y.card

omit [Fintype V] [DecidableEq V] in
theorem int_cost_lt {A W S : Finset V} {y : ℕ}
    (h : cost G A W S < y) :
    isolatedCost G A S + 2*(arcs G S W:ℤ) < (y:ℤ) := by
  unfold cost at h
  exact_mod_cast h

theorem loss_scale (B t : ℕ) (large : 1000000000*(B+1) ≤ t) :
    0 < t ∧ 0 ≤ clampLoss B ∧ 1000000*clampLoss B ≤ (t:ℚ) := by
  have lifted : 1000000000*((B:ℚ)+1) ≤ t := by exact_mod_cast large
  unfold clampLoss
  exact ⟨by omega, by positivity, by linarith⟩

variable {A : Finset V} {P Q : ℕ → Finset V} {t x y : ℕ}

/-- Every defect touches the opposite first vertex, and a crossing
with positive t has moved at least one vertex from each side. -/
theorem positive_charges (reg : G.IsRegularOfDegree 7)
    (exc : ¬ ∃ S, Friendly G S) (mn : MinimumLegal G A)
    (p : Peels G A P) (q : Peels G Aᶜ Q) (gq : FewTerminals G Aᶜ Q)
    {r : Row} {B : ℕ} (hd : Domain r) (cross : CrossingData G A P Q r B t x y)
    (ta : t ≤ A.card) (tb : t ≤ Aᶜ.card) :
    ∀ v ∈ P t \ P x, 4 ≤ into G v A + into G v (Q y) := by
  obtain ⟨xt,yt,half,cl,cr,rest⟩ := cross
  have xa := xt.trans ta
  have yb := yt.trans tb
  have lens := legal_prefix_lengths G reg (p.1.subset xa) (q.1.subset yb)
    mn cl cr (by rw [p.1.card xa]; exact p.2 x xa)
    (by rw [q.1.card yb]; exact q.2 y yb)
  rw [p.1.card xa,q.1.card yb] at lens
  have yp : 1 ≤ y := by
    by_contra nz
    have x0 : x = 0 := by omega
    have y0 : y = 0 := by omega
    subst x; subst y
    have pos := mul_pos hd.2.2.2.2.2.1 (show 0 < (t:ℚ) by exact_mod_cast (show 0 < t by omega))
    have lo := rest.1
    simp only [Nat.cast_zero] at lo
    linarith only [lo,pos]
  obtain ⟨w,wa,_,ins,low⟩ := gq.1 0 (by omega)
  rw [q.1.1,sdiff_empty] at low
  have wy : w ∈ Q y := q.1.mono yp yb (by rw [ins]; exact mem_insert_self _ _)
  intro v hv
  by_cases hi : 4 ≤ into G v A
  · omega
  have opp := opposite_defects G reg exc mn (p.1.subset ta (mem_sdiff.mp hv).1)
    wa (by omega) low
  have h : 0 < into G v (Q y) := card_pos.mpr ⟨w,mem_filter.mpr ⟨wy,opp.1⟩⟩
  omega

omit [DecidableEq V] [Fintype V] in
theorem core_to_raw {K Y : Finset V} {u : ℕ}
    (h : doubleExcess G K ≤ doubleExcess G Y + 2*(u:ℤ))
    (small : 10000000*(u+4) ≤ t) :
    (doubleExcess G K:ℚ)/2 ≤ rawExcess G Y + (t:ℚ)/10000000 := by
  have cast : (doubleExcess G K:ℚ) ≤ (doubleExcess G Y:ℚ)+2*u := by exact_mod_cast h
  have hs : 10000000*((u:ℚ)+4) ≤ t := by exact_mod_cast small
  have val : (doubleExcess G Y:ℚ) = 2*rawExcess G Y := by
    unfold doubleExcess rawExcess
    push_cast
    ring
  linarith only [val,cast,hs]

/-- We keep the terminal precision as a parameter so the proof never
normalizes a huge power of eight. -/
theorem enough_space (T B h : ℕ) :
    ∃ L : ℕ, ∀ a n : ℕ, L ≤ a → a*L ≤ n →
      T ≤ a ∧ 10000000*(B+4) ≤ a ∧ 1000*(2*h+1)^3 ≤ a ∧
      8^(2*(2*h)+3)*a < n := by
  let q := 8^(2*(2*h)+3)
  let L := T+10000000*(B+4)+1000*(2*h+1)^3+q+1
  refine ⟨L,?_⟩
  intro a n hL hn
  have aux (a q c : ℕ) (ha : T+10000000*(B+4)+c+q+1 ≤ a) :
      0 < a ∧ T ≤ a ∧ 10000000*(B+4) ≤ a ∧ c ≤ a := by omega
  obtain ⟨pos,h1,h2,h3⟩ := aux a q (1000*(2*h+1)^3) hL
  have sm : q < L := Nat.lt_succ_of_le (Nat.le_add_left _ _)
  have less := Nat.mul_lt_mul_of_pos_left sm pos
  rw [Nat.mul_comm a q] at less
  exact ⟨h1,h2,h3,lt_of_lt_of_le less hn⟩

end PrefixDensityGraph

open Finset PrefixDensityGraph PrefixDensityRows

theorem stepDomain {r : Row} (g : GainRow r.old r.target r.rho)
    (old : r.old < r.target) (cap : r.target < 2) (rho : r.rho ≤ 4/5) : Domain r := by
  change 0 ≤ r.old ∧ 1/100 ≤ r.rho ∧ 0 < 1-r.rho*r.target ∧
    1-r.rho*r.target ≤ r.d-1-2*r.rho ∧
    1/40 ≤ (r.d-2*r.rho)-2*(1-r.rho*r.target) ∧ _ at g
  obtain ⟨_,rr,hk,kd,kw,_⟩ := g
  have rd : 0 < r.d := by linarith
  have den : 0 < r.d-2*r.rho := by linarith
  have dd := mul_pos rd rd
  have rd1 : 1 < r.d := by linarith
  have diff : r.d-2*r.rho < r.d*r.d+r.d-1-2*r.rho := by nlinarith only [rd1]
  refine ⟨old,cap,by linarith,rho,by linarith,hk,?_,?_,?_⟩
  · exact div_pos hk (den.trans diff)
  · exact div_lt_div_of_pos_left hk den diff
  · exact (div_lt_iff₀ den).2 (by linarith)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
theorem component : componentGoal := by
  refine ⟨fun n => GoodDensity FewTerminals ((n:ℚ)/10000), ?_, ?_, ?_⟩
  · simpa using good_initial FewTerminals
  · intro a b c prev _ _ _ _ _ _ hm hM hr hR hk kd kw ke law
    let r : Row := ⟨a,b,c⟩
    have gr : GainRow r.old r.target r.rho :=
      ⟨by unfold Row.old; positivity,hr,hk,kd,kw,ke⟩
    have hd := stepDomain gr hm hM hR
    refine advance_density has_few_terminals r gr hd ?_ prev
    obtain ⟨T, localOrder⟩ := law
    intro B
    obtain ⟨h,he⟩ : ∃ h : ℕ, 10000000 ≤ h := ⟨_,le_rfl⟩
    obtain ⟨L,lim⟩ := enough_space T B h
    refine ⟨L+1000000000*(B+1),?_⟩
    intro V _ _ G _ reg exc A mn P Q hp hq gp gq t big space ta tb oldp oldq x y cross
    obtain ⟨tg,tbnd,large,far⟩ := lim t _ (by omega)
      ((Nat.mul_le_mul_left _ (show L ≤ L+1000000000*(B+1) by omega)).trans space)
    have scale : 1000000000*(B+1) ≤ t := (Nat.le_add_left _ L).trans big
    obtain ⟨pos,_,loss⟩ := loss_scale B t scale
    obtain ⟨X,z,xl,xh,zl,zh,hJ,hN,hE,cap,dx,_⟩ := crossing_clamp G hd pos cross
    have small := (Nat.mul_le_mul_right _ he).trans
      (terminal_budget G gp h (by omega) ta large far)
    have _ : Nonempty V := Fintype.card_pos_iff.mp (by have := card_le_univ A; omega)
    let Y := P t \ P x
    have xt : x ≤ t := cross.1
    have sub : Y ⊆ A := sdiff_subset.trans (hp.1.subset ta)
    have sz : Y.card ≤ t := (card_le_card (sdiff_subset : Y ⊆ P t)).trans (hp.1.card ta).le
    have opp := hq.1.subset (cross.2.1.trans tb)
    obtain ⟨K,core,edge,flag,_⟩ := two_core_resources G reg exc mn hp gp ta xt
    have inst := (localOrder V G reg A Y (Q y) sub opp t tg sz K core.1 core.2.1 core.2.2.1).2
      X z xl xh zl zh
    let u := (t:ℚ)/1000000
    have ht : 0 < (t:ℚ) := by exact_mod_cast pos
    have charge : cost G A (Q y) Y ≤ -(r.rho*r.E X+2*z)*t+u := by
      unfold cost u Y
      linarith only [loss,hN]
    have excess : (doubleExcess G K:ℚ)/2 ≤ (r.E X+z)*t+2*u := by
      have h := core_to_raw G edge small
      unfold rawExcess at h
      unfold u
      linarith only [loss,h,hE,ht]
    have charges := inst charge excess
    suffices detour : ∃ U : ℕ → Finset V, PrefixChain Y U Y.card ∧
        ∀ i ≤ Y.card, cost G A (Q y) (U i) ≤ r.J X*t-2*u by
      obtain ⟨U, chain, ok⟩ := detour
      refine ⟨U,chain,?_⟩
      intro i hi
      apply int_cost_lt G
      have w := ok i hi
      unfold u at w
      linarith only [loss,hJ,ht,w]
    apply charges
    intro late
    refine ⟨positive_charges G reg exc mn hp hq gq hd cross ta tb,?_,?_⟩
    · have hflags : ((K.filter (fun v => 0 < into G v (Y \ K))).card:ℚ) ≤
          (arcs G (P x) Y:ℚ) + (terminalIndices G P t).card + 4 := by exact_mod_cast flag
      have hsm : 10000000*(((terminalIndices G P t).card:ℚ)+4) ≤ t := by exact_mod_cast small
      change ((K.filter (fun v => 0 < into G v (Y \ K))).card:ℚ) ≤ r.B X*t+2*u
      unfold u Y at *
      linarith only [loss,hflags,hsm,cap,ht]
    · let H := K.filter fun v => 6 ≤ into G v K
      have hk : H ⊆ K := filter_subset _ _
      have ord : ∀ S, IsTwoCore G (Y \ H) S →
          SubsetOrders G A (Y \ H) S Q t ((t:ℚ)/10000000) := by
        intro S cs j hj neg
        have co : cost G A (Q j) (Y \ H) < 0 := by unfold cost; exact_mod_cast neg
        obtain ⟨U,chain,hU⟩ := (localOrder V G reg A (Y \ H) (Q j)
          (sdiff_subset.trans sub) (hq.1.subset (hj.trans tb)) t tg
          ((card_le_card sdiff_subset).trans sz) S cs.1 cs.2.1 cs.2.2.1).1 co
        refine ⟨U,chain,?_⟩
        intro i hi
        rw [show (t:ℚ)/10000000 = (t:ℚ)/1000000/10 by ring]
        exact hU i hi
      have high := interval_high_bound G reg exc mn hp hq gp xt ta tb core hk
        ((t:ℚ)/10000000) B r.old (by positivity) (by linarith only [ht]) late oldq ord
      have smallB : 1000000000*((B:ℚ)+1) ≤ t := by
        exact_mod_cast scale
      have card : (Y.card:ℚ)+x=t := by
        have hy : Y.card+x=t := by
          unfold Y
          rw [card_sdiff_of_subset (hp.1.mono xt ta),hp.1.card ta,hp.1.card (xt.trans ta)]
          omega
        exact_mod_cast hy
      change (arcs G H H:ℚ)/2 - (7/2)*(H.card:ℚ) - (69/100)*lowOmega G K (K \ H) ≤
        r.B X*t+2*u-(1-X)*t/2+u
      unfold Y at card
      unfold u
      linarith only [high,smallB,card,(abs_le.mp dx).1,loss,cap,ht,Nat.cast_nonneg (α:=ℚ) B]
  · intro top
    have dense : GoodDensity FewTerminals (1501/1000) := by
      convert top using 1
      norm_num
    obtain ⟨B,wt⟩ := dense
    refine ⟨B,?_⟩
    intro V _ _ G _ reg bad _ _ A ca cb mn
    have exc : ¬ ∃ S, Friendly G S := by
      rintro ⟨S, good⟩
      exact bad ⟨S, (official_iff G reg S).mpr good⟩
    obtain ⟨P,hp,good⟩ := has_few_terminals V G reg exc A ⟨ca,cb,mn⟩
    exact ⟨P,hp.1,hp.2,wt V G reg exc A ⟨ca,cb,mn⟩ P hp good⟩

end Component1

namespace Component2
open MeasureTheory ProbabilityTheory Real in
def componentGoal : Prop :=
∀ P : ℕ→Prop, P 0 → (∀ a b c : ℕ, P a →
 let m := (a:ℚ)/10000
 let M := (b:ℚ)/10000
 let r := (c:ℚ)/1000
 let D := 5-2*m
 let k := 1-r*M
 let w := D-2*r
 m<M → M<2 → 1/100≤r → r≤4/5 → 0<k → k≤D-1-2*r → 1/40≤w-2*k → 7/10≤M*w-2*k →
 (∃ T : ℕ, ∀ (V:Type) [Fintype V] [DecidableEq V] (G:SimpleGraph V)
 [DecidableRel G.Adj], G.IsRegularOfDegree 7 →
 let d := fun x (S:Finset V) => (S.filter (G.Adj x)).card
 let a := fun (S:Finset V) R => ∑ v ∈ S, d v R
 ∀ A Y W:Finset V, Y⊆A → W⊆Aᶜ → ∀ t ≥ T, Y.card≤t →
 let C := fun (S:Finset V) => ((2*(a S A:ℤ)-7*(S.card:ℤ)-a S S:ℤ):ℚ)+2*(a S W:ℚ)
 let L := fun q => ∃ U:ℕ→Finset V, (U 0=∅ ∧ ∀ i<Y.card, ∃ v∈Y, v∉U i ∧ U (i+1)=insert v (U i)) ∧ ∀ i≤Y.card, C (U i)≤q
 ∀ K⊆Y, (∀ v∈K, 2≤d v K) → (∀ S⊆Y, (∀ v∈S, 2≤d v S) → S⊆K) →
 let H := K.filter fun v => 6≤d v K
 let I := K \ H
 let E := (((a K K:ℤ)-2*K.card:ℤ):ℚ)/2
 let u := (t:ℚ)/1000000
 (C Y<0 → L (1773/5000*E+u/10)) ∧
 ∀ x z:ℚ, k/(D*D+D-1-2*r)≤x → x≤k/w → 0≤z → z≤2 →
 let e := M-2*x
 let B := (2-m)*x*t+2*u
 C Y ≤ -(r*e+2*z)*t+u → E≤(e+z)*t+2*u →
 (132/125 ≤ m → (∀ v∈Y, 4≤d v A+d v W) ∧
 ((K.filter fun v => 0<d v (Y \ K)).card:ℚ)≤B ∧
 (a H H:ℚ)/2-7/2*H.card-69/100*∑ v∈I, ((d v I:ℚ)/2-d v I/(d v K:ℚ))≤B-(1-x)*t/2+u) →
 L ((1-(D-1)*x-r*e)/D*t-2*u)) → P b) → P 10560

-- SevenPolar
section
open Real MeasureTheory Set ProbabilityTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace DegreeSevenPolar
def turn (a : ℝ) (p : ℝ × ℝ) : ℝ := cos a * p.1 + sin a * p.2
def event (a z : ℝ) := {p : ℝ × ℝ | z < p.1 ∧ turn a p ≤ z}
lemma event_measurable (a z : ℝ) : MeasurableSet (event a z) :=
  (measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_le (show Measurable (turn a) by unfold turn; fun_prop) measurable_const)
lemma aperture {r t a z : ℝ} (hr : 0 < r) (ht : t ∈ Ioo (-π) π)
    (ha : 0 ≤ a) (h : polarCoord.symm (r,t) ∈ event a z) :
    |z| ≤ r ∧ t ∈ Icc (-arccos (z/r)) (a-arccos (z/r)) := by
  rw [polarCoord_symm_apply] at h
  change z < r*cos t ∧ cos a * (r*cos t) + sin a * (r*sin t) ≤ z at h
  have h1 : z/r < cos t := (div_lt_iff₀ hr).mpr (by linarith only [h.1])
  have h2 : cos (t-a) ≤ z/r := by
    apply (le_div_iff₀ hr).mpr
    rw [cos_sub]
    linarith only [h.2]
  have lo := (neg_one_le_cos _).trans h2
  have hi := h1.trans_le (cos_le_one _)
  have atp : |t| ≤ π := (abs_lt.mpr ht).le
  have near := arccos_lt_arccos lo h1 (cos_le_one _)
  rw [← cos_abs t, arccos_cos (abs_nonneg _) atp] at near
  have backwards : t-a ≤ -arccos (z/r) := by
    by_contra! bad
    have lt : |t-a| < arccos (z/r) :=
      abs_lt.mpr ⟨bad,by linarith only [ha,(abs_lt.mp near).2]⟩
    have hh := cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (arccos_le_pi _) lt
    rw [cos_abs,cos_arccos lo hi.le] at hh
    exact h2.not_gt hh
  exact ⟨abs_le.mpr ⟨by linarith only [(le_div_iff₀ hr).mp lo],
    by linarith only [(div_lt_iff₀ hr).mp hi]⟩,(abs_lt.mp near).1.le, by linarith only [backwards]⟩
def radial (r : ℝ) : ℝ := r * rexp (-r^2 / 2)
theorem radial_mass (z : ℝ) :
    ∫⁻ r in Ici |z|, ENNReal.ofReal (radial r) = ENNReal.ofReal (rexp (-z^2/2)) := by
  let f : ℝ → ℝ := fun r => -rexp (-r^2/2)
  have der : ∀ x ∈ Ici |z|, HasDerivAt f (radial x) x := by
    intro x _
    have h := ((((hasDerivAt_id' x).pow 2).neg.div_const 2).exp).neg
    unfold f radial
    convert h using 1 <;> first | rfl | (norm_num; ring)
  have pos : ∀ x ∈ Ioi |z|, 0 ≤ radial x := by
    intro x hx
    exact mul_nonneg ((abs_nonneg z).trans (le_of_lt hx)) (exp_pos _).le
  have ve : Tendsto f atTop (𝓝 0) := by
    have h : Tendsto (fun x : ℝ => x^2/2) atTop atTop :=
      (tendsto_pow_atTop (by decide : 2 ≠ 0)).atTop_div_const (by norm_num)
    have t := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h)).neg
    simpa only [Function.comp_def,neg_div,neg_zero,f] using t
  have int := integral_Ioi_of_hasDerivAt_of_nonneg' der pos ve
  have good := integrableOn_Ioi_deriv_of_nonneg' der pos ve
  rw [← setLIntegral_congr Ioi_ae_eq_Ici, ← ofReal_integral_eq_lintegral_ofReal good
    (ae_restrict_of_forall_mem measurableSet_Ioi pos), int]
  simp only [f,sq_abs,zero_sub,neg_neg]
theorem polar_pdf (r t : ℝ) :
    gaussianPDF 0 1 (r * cos t) * gaussianPDF 0 1 (r * sin t) =
    ENNReal.ofReal ((2 * π)⁻¹ * rexp (-r^2/2)) := by
  unfold gaussianPDF
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg ..)]
  congr 1
  simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero]
  rw [mul_mul_mul_comm, ← Real.exp_add, ← mul_inv, Real.mul_self_sqrt (by positivity)]
  have e : -(r * cos t)^2 / 2 + -(r * sin t)^2 / 2 = -r^2 / 2 := by
    linarith only [congrArg (fun x : ℝ => r^2 * x) (sin_sq_add_cos_sq t)]
  rw [e]
def pdf (p : ℝ × ℝ) := gaussianPDF 0 1 p.1 * gaussianPDF 0 1 p.2
def integrand (a z : ℝ) (p : ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal p.1 * (event a z).indicator pdf (polarCoord.symm p)
lemma integrand_measurable (a z : ℝ) : Measurable (integrand a z) := by
  have m : Measurable pdf :=
    ((measurable_gaussianPDF 0 1).comp measurable_fst).mul
      ((measurable_gaussianPDF 0 1).comp measurable_snd)
  exact measurable_fst.ennreal_ofReal.mul
    ((m.indicator (event_measurable a z)).comp continuous_polarCoord_symm.measurable)
lemma angular_integral {r a : ℝ} (z : ℝ) (hr : 0 < r) (ha : 0 ≤ a) :
    (∫⁻ t in Ioo (-π) π, integrand a z (r,t)) ≤
      (Ici |z|).indicator (fun x => ENNReal.ofReal (radial x)) r *
        ENNReal.ofReal ((2*π)⁻¹ * a) := by
  let J := Icc (-arccos (z/r)) (a - arccos (z/r))
  let c := (Ici |z|).indicator (fun x => ENNReal.ofReal (radial x)) r *
        ENNReal.ofReal (2*π)⁻¹
  have upper : ∀ t ∈ Ioo (-π) π, integrand a z (r,t) ≤ J.indicator (fun _ => c) t := by
    intro t ht
    unfold integrand
    by_cases h : polarCoord.symm (r,t) ∈ event a z
    · obtain ⟨hz,hj⟩ := aperture hr ht ha h
      rw [indicator_of_mem h, indicator_of_mem hj]
      unfold c
      rw [indicator_of_mem (show r ∈ Ici |z| from hz),polarCoord_symm_apply]
      simp only [pdf,polar_pdf,radial,ENNReal.ofReal_mul hr.le,
        ENNReal.ofReal_mul (show 0 ≤ (2*π)⁻¹ by positivity)]
      exact le_of_eq (by ac_rfl)
    · rw [indicator_of_notMem h,mul_zero]
      exact bot_le
  calc
    _ ≤ ∫⁻ t in Ioo (-π) π, J.indicator (fun _ => c) t :=
      lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioo upper)
    _ ≤ ∫⁻ t, J.indicator (fun _ => c) t :=
      setLIntegral_le_lintegral _ _
    _ = _ := by
      rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc,
        show a - arccos (z/r) - -arccos (z/r) = a by ring,
        ENNReal.ofReal_mul (show 0 ≤ (2*π)⁻¹ by positivity)]
      exact mul_assoc _ _ _
abbrev normal := gaussianReal 0 1
theorem wedge {a : ℝ} (ha : 0 ≤ a) (z : ℝ) :
    (normal.prod normal) (event a z) ≤
    ENNReal.ofReal (rexp (-z^2/2) * ((2*π)⁻¹ * a)) := by
  have prob : normal.prod normal = volume.withDensity pdf := by
    unfold normal pdf
    rw [gaussianReal_of_var_ne_zero 0 (by norm_num : (1:NNReal) ≠ 0),
      prod_withDensity (measurable_gaussianPDF 0 1) (measurable_gaussianPDF 0 1),
      Measure.volume_eq_prod]
  rw [prob, withDensity_apply _ (event_measurable a z),
    ← lintegral_indicator (event_measurable a z),
    ← lintegral_comp_polarCoord_symm, polarCoord_target, Measure.volume_eq_prod,
    ← Measure.prod_restrict]
  change (∫⁻ p, integrand a z p ∂(volume.restrict (Ioi 0)).prod
    (volume.restrict (Ioo (-π) π))) ≤ _
  rw [lintegral_prod _ (integrand_measurable a z).aemeasurable]
  refine (lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioi
    (fun r hr => angular_integral z hr ha))).trans ?_
  apply (setLIntegral_le_lintegral (Ioi 0) _).trans
  have m : Measurable (fun r => ENNReal.ofReal (radial r)) := by unfold radial; fun_prop
  rw [lintegral_mul_const _ (m.indicator measurableSet_Ici),
    lintegral_indicator measurableSet_Ici, radial_mass,
    ENNReal.ofReal_mul (exp_pos _).le]
end DegreeSevenPolar
end
end

-- SevenGaussianPair
section
open MeasureTheory Set ProbabilityTheory
open scoped ENNReal
noncomputable section
namespace DegreeSevenPolar
variable {ι : Type} [Fintype ι]
abbrev law (ι : Type) [Fintype ι] := Measure.pi (fun _ : ι => normal)
def label (u : ι → ℝ) (x : ι → ℝ) : ℝ := ∑ i, u i * x i
lemma meas_label (u : ι → ℝ) : Measurable (label u) := by
  unfold label
  exact Finset.measurable_sum _ (fun _ _ => measurable_const.mul (measurable_pi_apply _))
open Complex in
theorem fourier (u : ι → ℝ) :
    (∫ x, exp ((label u x : ℂ) * I) ∂law ι) =
      exp (-((∑ i, (u i)^2 : ℝ) : ℂ)/2) := by
  unfold label law normal
  simp_rw [ofReal_sum, Finset.sum_mul, exp_sum, ofReal_mul,
    integral_fintype_prod_eq_prod (E := fun _ : ι => ℝ)
      (f := fun i x => exp ((u i : ℂ) * (x : ℂ) * I)),
    ← charFun_apply_real, charFun_gaussianReal, ← exp_sum]
  simp [ofReal_pow, Finset.sum_div,neg_div]
open Complex in
theorem fourier_two (s t : ℝ) :
    (∫ p, exp (((s*p.1+t*p.2 : ℝ) : ℂ) * I) ∂normal.prod normal) =
      exp (-((s^2+t^2 : ℝ) : ℂ)/2) := by
  simp only [ofReal_add,ofReal_mul,add_mul,exp_add]
  rw [integral_prod_mul (fun x : ℝ => exp ((s:ℂ)*x*I)) (fun y : ℝ => exp ((t:ℂ)*y*I)),
    ← charFun_apply_real,← charFun_apply_real]
  unfold normal
  rw [charFun_gaussianReal,charFun_gaussianReal,← exp_add]
  simp only [ofReal_zero,NNReal.coe_one,ofReal_one,ofReal_pow]
  congr 1
  ring
def two (u v : ι → ℝ) (x : ι → ℝ) : ℝ × ℝ := (label u x,label v x)
def rotated (a : ℝ) (p : ℝ × ℝ) := (p.1, turn a p)
lemma meas_two (u v : ι → ℝ) : Measurable (two u v) :=
  (meas_label u).prodMk (meas_label v)
lemma meas_rotated (a : ℝ) : Measurable (rotated a) := by
  unfold rotated turn
  fun_prop
lemma expansion (L : StrongDual ℝ (ℝ × ℝ)) (x y : ℝ) :
    L (x,y) = L (1,0)*x + L (0,1)*y := by
  have h : (x,y) = x • ((1,0):ℝ × ℝ) + y • ((0,1):ℝ × ℝ) := by ext <;> simp
  rw [h,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  ring
lemma sum_square {u v : ι → ℝ} (hu : ∑ i, (u i)^2 = 1) (hv : ∑ i, (v i)^2 = 1)
    {a : ℝ} (h : ∑ i, u i * v i = Real.cos a) (s t : ℝ) :
    ∑ i, (s*u i + t*v i)^2 = (s + t*Real.cos a)^2 + (t*Real.sin a)^2 := by
  calc
    _ = ∑ i, (s^2 * (u i)^2 + (2*s*t)*(u i*v i) + t^2 * (v i)^2) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
        ← Finset.mul_sum,hu,hv,h]
      linarith only [congrArg (fun x : ℝ => t^2*x) (Real.sin_sq_add_cos_sq a)]
theorem pair_law {u v : ι → ℝ} (hu : ∑ i, (u i)^2 = 1) (hv : ∑ i, (v i)^2 = 1)
    {a : ℝ} (h : ∑ i, u i * v i = Real.cos a) :
    (law ι).map (two u v) = (normal.prod normal).map (rotated a) := by
  apply Measure.ext_of_charFunDual
  funext L
  let s := L (1,0)
  let t := L (0,1)
  have e1 : ∀ x, L (two u v x) = label (fun i => s*u i+t*v i) x := by
    intro x
    unfold two label
    rw [expansion,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold s t
    ring
  have e2 : ∀ p, L (rotated a p) = (s+t*Real.cos a)*p.1 + (t*Real.sin a)*p.2 := by
    intro p
    unfold rotated turn
    rw [expansion]
    unfold s t
    ring
  rw [charFunDual_apply,charFunDual_apply,
    integral_map (meas_two u v).aemeasurable (Measurable.aestronglyMeasurable (by fun_prop)),
    integral_map (meas_rotated a).aemeasurable (Measurable.aestronglyMeasurable (by fun_prop))]
  simp_rw [e1,e2]
  rw [fourier,fourier_two,sum_square hu hv h]
end DegreeSevenPolar
end
end

-- SevenCert
section
namespace DegreeSevenCertificate
structure Row where
  m : ℕ
  v : ℕ
  h : ℕ
structure Witness where
  p : ℕ
  a : ℕ
  b : ℕ
  z : ℕ
def Row.D (r : Row) := 50000 - 2*r.m
def Row.A (r : Row) := 100000000 - 10*r.h*r.v
def Row.left (r : Row) := r.D*r.D + r.D*10000 - (100000000 + 200000*r.h)
def Row.right (r : Row) := r.D*10000 - 200000*r.h
structure Endpoint where
  s : ℕ
  e : ℕ
  b : ℕ
  y : ℕ
  j : ℕ
def atEnd (r : Row) (q : ℕ) : Endpoint :=
  let E := r.v*q - 20000*r.A
  ⟨10000*q*r.D, E*r.D, (20000-r.m)*r.A*r.D, (q-r.A)*5000*r.D,
    10*(10000000*q-((r.D-10000)*1000*r.A+r.h*E))⟩
def validGrid (w : Witness) : Bool := w.a ≤ 20000*w.p
def goodRow (r : Row) : Bool :=
  decide (r.m < r.v) && decide (r.v < 20000) &&
  decide (0 < r.h) && decide (r.h ≤ 800) &&
  decide (10000 + 20*r.h < r.D) &&
  decide (10*r.h*r.v < 100000000) &&
  decide (2*r.A < r.right) && decide (r.right < r.left)
def clear (r : Row) (q : ℕ) : Bool :=
  decide (r.A ≤ q) &&
  decide (20000*r.A ≤ r.v*q) &&
  decide ((r.D-10000)*1000*r.A+r.h*(r.v*q-20000*r.A) ≤ 10000000*q)
def goodEnd (h : ℕ) (P : Endpoint) : Bool :=
  decide (2*P.s < 5*P.e) && decide (0 < P.j) &&
  decide (2500000*P.e + 91940*P.s < 10000000*P.j + 2000*h*P.e) &&
  decide (3190000*P.e + 11940*P.s < 10000000*P.j + 6800*h*P.e)
def goodPair (h : ℕ) (P : Endpoint) (w : Witness) : Bool :=
  w.a * P.e + (w.b+w.z)*P.b + 11940*P.s <
  10000000*P.j + 10*w.p*h*P.e + w.z*P.y
def goodStep (ws : List Witness) (r : Row) : Bool :=
  goodRow r &&
  [r.left,r.right].all fun q =>
    let P := atEnd r q
    clear r q && goodEnd r.h P && ws.all (goodPair r.h P)
def Row.old (r : Row) : ℚ := (r.m:ℚ)/10000
def Row.target (r : Row) : ℚ := (r.v:ℚ)/10000
def Row.rho (r : Row) : ℚ := (r.h:ℚ)/1000
def Row.d (r : Row) : ℚ := 5-2*r.old
def Row.E (r : Row) (x : ℚ) := r.target-2*x
def Row.B (r : Row) (x : ℚ) := (2-r.old)*x
def Row.J (r : Row) (x : ℚ) := (1-(r.d-1)*x-r.rho*r.E x)/r.d
def Row.lo (r : Row) := (1-r.rho*r.target)/(r.d*r.d+r.d-1-2*r.rho)
def Row.hi (r : Row) := (1-r.rho*r.target)/(r.d-2*r.rho)
def Witness.quantile (w : Witness) : ℚ := (w.p:ℚ)/1000
def Witness.alpha (w : Witness) : ℚ := (w.a:ℚ)/10000000
def Witness.beta (w : Witness) : ℚ := (w.b:ℚ)/10000000
def Witness.gamma (w : Witness) : ℚ := (w.z:ℚ)/10000000
def Domain (r : Row) : Prop :=
  r.old < r.target ∧ r.target < 2 ∧ 0 < r.rho ∧ r.rho ≤ 4/5 ∧
  0 < r.d-1-2*r.rho ∧ 0 < 1-r.rho*r.target ∧
  0 < r.lo ∧ r.lo < r.hi ∧ r.hi < 1/2
def Row.lowTail (r : Row) (x : ℚ) :=
  r.J x - (250/1000-r.rho/5)*r.E x-8/1000
def Row.highTail (r : Row) (x : ℚ) :=
  r.J x - (319/1000-(68/100)*r.rho)*r.E x
def Row.interior (r : Row) (w : Witness) (x : ℚ) :=
  r.J x + w.quantile*r.rho*r.E x - w.alpha*r.E x -
    w.beta*r.B x - w.gamma*(r.B x - (1-x)/2)
def Margins (ws : List Witness) (r : Row) (x : ℚ) : Prop :=
  2/5 < r.E x ∧ 0 < r.J x ∧ 1194/1000000 < r.lowTail x ∧
  1194/1000000 < r.highTail x ∧ ∀ w ∈ ws, 1194/1000000 < r.interior w x
theorem goodRow_iff {r : Row} (h : goodRow r = true) :
    r.m < r.v ∧ r.v < 20000 ∧ 0 < r.h ∧ r.h ≤ 800 ∧
    10000+20*r.h < r.D ∧ 10*r.h*r.v < 100000000 ∧
    2*r.A < r.right ∧ r.right < r.left := by
  simpa only [goodRow, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using h
theorem d_eq {r : Row} (h : goodRow r = true) : (r.D:ℚ) = 10000*r.d := by
  obtain ⟨hm,hv,_⟩ := goodRow_iff h
  rw [Row.D, Nat.cast_sub (by omega : 2*r.m ≤ 50000)]
  unfold Row.d Row.old
  push_cast
  ring
theorem coordinates {r : Row} (h : goodRow r = true) :
    (r.A:ℚ) = 100000000*(1-r.rho*r.target) ∧
    (r.left:ℚ) = 100000000*(r.d*r.d+r.d-1-2*r.rho) ∧
    (r.right:ℚ) = 100000000*(r.d-2*r.rho) := by
  obtain ⟨_,_,_,_,hD,ha,_⟩ := goodRow_iff h
  have hh : 100000000 + 200000*r.h ≤ r.D*10000 := by omega
  unfold Row.A Row.left Row.right Row.rho Row.target
  rw [Nat.cast_sub ha.le, Nat.cast_sub (by omega :
      100000000 + 200000*r.h ≤ r.D*r.D+r.D*10000),
      Nat.cast_sub (by omega : 200000*r.h ≤ r.D*10000)]
  push_cast
  rw [d_eq h]
  constructor
  · ring
  constructor <;> ring
theorem ratios {r : Row} (h : goodRow r = true) :
    r.lo = (r.A:ℚ)/r.left ∧ r.hi = (r.A:ℚ)/r.right := by
  obtain ⟨ha,hl,hr⟩ := coordinates h
  rw [ha,hl,hr]
  unfold Row.lo Row.hi
  constructor <;> rw [mul_div_mul_left _ _ (by norm_num : (100000000:ℚ) ≠ 0)]
theorem domain_ok {r : Row} (h : goodRow r = true) : Domain r := by
  obtain ⟨hm,hv,h0,h8,hD,ha,hx,he⟩ := goodRow_iff h
  have h1 : 0 < r.A := by unfold Row.A; omega
  have h2 : 0 < r.right := by omega
  have h3 : (r.m:ℚ) < r.v := by exact_mod_cast hm
  have h4 : (r.v:ℚ) < 20000 := by exact_mod_cast hv
  have h5 : 0 < (r.h:ℚ) := by exact_mod_cast h0
  have h6 : (r.h:ℚ) ≤ 800 := by exact_mod_cast h8
  have h7 : 10000+20*(r.h:ℚ) < r.D := by exact_mod_cast hD
  have h8' : 0 < (r.A:ℚ) := by exact_mod_cast h1
  have h9 : 0 < (r.right:ℚ) := by exact_mod_cast h2
  have h10 : 2*(r.A:ℚ) < r.right := by exact_mod_cast hx
  have h11 : (r.right:ℚ) < r.left := by exact_mod_cast he
  unfold Domain
  rw [(ratios h).1,(ratios h).2]
  have h12 := (coordinates h).1
  have h13 := d_eq h
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold Row.old Row.target; linarith
  · unfold Row.target; linarith
  · unfold Row.rho; linarith
  · unfold Row.rho; linarith
  · unfold Row.rho; linarith
  · linarith
  · exact div_pos h8' (h9.trans h11)
  · exact div_lt_div_of_pos_left h8' h9 h11
  · apply (div_lt_iff₀ h9).2; linarith
theorem eval_atEnd {r : Row} {q : ℕ} (h : goodRow r = true) (cl : clear r q = true)
    (hq : 0 < q) :
    let P := atEnd r q
    let x := (r.A:ℚ)/q
    0 < (P.s:ℚ) ∧
    (P.e:ℚ) = P.s*r.E x ∧
    (P.b:ℚ) = P.s*r.B x ∧
    (P.y:ℚ) = P.s*((1-x)/2) ∧
    (P.j:ℚ) = P.s*r.J x := by
  obtain ⟨hm,hv,_,_,hd,_⟩ := goodRow_iff h
  have hd' : 0 < (r.D:ℚ) := by exact_mod_cast (by omega : 0 < r.D)
  have hq' : 0 < (q:ℚ) := by exact_mod_cast hq
  have hdq : 0 < r.d := by linarith only [d_eq h, hd']
  simp only [clear, Bool.and_eq_true, decide_eq_true_eq] at cl
  obtain ⟨⟨ha,he⟩,hj⟩ := cl
  dsimp only [atEnd]
  rw [Nat.cast_mul (10:ℕ), Nat.cast_sub hj, Nat.cast_mul (r.v*q-20000*r.A),
      Nat.cast_mul ((20000-r.m)*r.A), Nat.cast_mul (20000-r.m),
      Nat.cast_mul ((q-r.A)*5000), Nat.cast_mul (q-r.A)]
  push_cast [Nat.cast_sub he, Nat.cast_sub ha,
    Nat.cast_sub (by omega : r.m ≤ 20000), Nat.cast_sub (by omega : 10000 ≤ r.D)]
  rw [d_eq h]
  refine ⟨?_,?_,?_,?_,?_⟩
  · positivity
  · unfold Row.E Row.target; field_simp; ring
  · unfold Row.B Row.old; field_simp; ring
  · field_simp; ring
  · unfold Row.J Row.E Row.target Row.rho
    field_simp
    ring
theorem eval_margins {r : Row} {P : Endpoint} {x : ℚ} {ws : List Witness}
    (eg : goodEnd r.h P = true) (wg : ws.all (goodPair r.h P) = true)
    (ev : 0 < (P.s:ℚ) ∧ (P.e:ℚ) = P.s*r.E x ∧
      (P.b:ℚ) = P.s*r.B x ∧ (P.y:ℚ) = P.s*((1-x)/2) ∧ (P.j:ℚ) = P.s*r.J x) :
    Margins ws r x := by
  obtain ⟨hS,hE,hB,hY,hJ⟩ := ev
  simp only [goodEnd, Bool.and_eq_true, decide_eq_true_eq] at eg
  obtain ⟨⟨⟨he,hj⟩,hl⟩,hh⟩ := eg
  refine ⟨?_,?_,?_,?_,?_⟩
  · have he' : 2*(P.s:ℚ) < 5*P.e := by exact_mod_cast he
    rw [hE] at he'
    apply (mul_lt_mul_iff_right₀ hS).mp
    linarith only [he']
  · have hj' : 0 < (P.j:ℚ) := by exact_mod_cast hj
    rw [hJ] at hj'
    apply (mul_lt_mul_iff_right₀ hS).mp
    simpa only [mul_zero] using hj'
  · have hl' : 2500000*(P.e:ℚ)+91940*P.s < 10000000*P.j+2000*r.h*P.e := by
      exact_mod_cast hl
    rw [hE,hJ] at hl'
    apply (mul_lt_mul_iff_right₀ hS).mp
    unfold Row.lowTail Row.rho
    linarith only [hl']
  · have hh' : 3190000*(P.e:ℚ)+11940*P.s < 10000000*P.j+6800*r.h*P.e := by
      exact_mod_cast hh
    rw [hE,hJ] at hh'
    apply (mul_lt_mul_iff_right₀ hS).mp
    unfold Row.highTail Row.rho
    linarith only [hh']
  · intro w hw
    have he := List.all_eq_true.mp wg w hw
    simp only [goodPair, decide_eq_true_eq] at he
    have he' : (w.a:ℚ)*P.e+((w.b:ℚ)+w.z)*P.b+11940*P.s <
        10000000*P.j+10*w.p*r.h*P.e+w.z*P.y := by exact_mod_cast he
    rw [hE,hJ,hB,hY] at he'
    apply (mul_lt_mul_iff_right₀ hS).mp
    unfold Row.interior Witness.quantile Witness.alpha Witness.beta Witness.gamma Row.rho
    linarith only [he']
theorem affine_margin {a b x fa fb fx c : ℚ}
    (hab : a < b) (hx : a ≤ x) (hy : x ≤ b)
    (ha : c < fa) (hb : c < fb)
    (lin : (b-x)*fa+(x-a)*fb = (b-a)*fx) : c < fx := by
  apply (mul_lt_mul_iff_right₀ (sub_pos.mpr hab)).mp
  by_cases h : a = x
  · subst x
    have k := mul_lt_mul_of_pos_left ha (sub_pos.mpr hab)
    linarith only [lin,k]
  · have k := mul_lt_mul_of_pos_left hb (sub_pos.mpr (lt_of_le_of_ne hx h))
    have j := mul_le_mul_of_nonneg_left ha.le (sub_nonneg.mpr hy)
    linarith only [lin,k,j]
theorem between {r : Row} {ws : List Witness} {x : ℚ}
    (hl : Margins ws r r.lo) (hr : Margins ws r r.hi)
    (ok : r.lo < r.hi) (hx : r.lo ≤ x) (hy : x ≤ r.hi) :
    Margins ws r x := by
  obtain ⟨he,hj,hl,hh,hw⟩ := hl
  obtain ⟨ke,kj,kl,kh,kw⟩ := hr
  refine ⟨?_,?_,?_,?_,?_⟩
  · apply affine_margin ok hx hy he ke
    unfold Row.E
    ring
  · apply affine_margin ok hx hy hj kj
    unfold Row.J Row.E
    ring
  · apply affine_margin ok hx hy hl kl
    unfold Row.lowTail Row.J Row.E
    ring
  · apply affine_margin ok hx hy hh kh
    unfold Row.highTail Row.J Row.E
    ring
  · intro w h
    apply affine_margin ok hx hy (hw w h) (kw w h)
    unfold Row.interior Row.J Row.E Row.B
    ring
theorem margins_of_step {ws : List Witness} {r : Row} (h : goodStep ws r = true) :
    Domain r ∧ ∀ x : ℚ, r.lo ≤ x → x ≤ r.hi → Margins ws r x := by
  unfold goodStep at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hr,hb⟩ := h
  have hd := domain_ok hr
  have hm : ∀ q ∈ [r.left, r.right], Margins ws r ((r.A:ℚ)/q) := by
    intro q hq
    have hcheck := List.all_eq_true.mp hb q hq
    simp only [Bool.and_eq_true] at hcheck
    obtain ⟨⟨hc,he⟩,hw⟩ := hcheck
    have q0 : 0 < q := by
      obtain ⟨_,_,_,_,_,_,hx,hl⟩ := goodRow_iff hr
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      omega
    exact eval_margins he hw (eval_atEnd hr hc q0)
  have hl := hm r.left (by simp)
  have hh := hm r.right (by simp)
  rw [← (ratios hr).1] at hl
  rw [← (ratios hr).2] at hh
  refine ⟨hd,?_⟩
  have hhx : r.lo < r.hi := hd.2.2.2.2.2.2.2.1
  exact fun _ hx hy => between hl hh hhx hx hy
def gridP : List ℕ :=
  (List.range 40).map (fun i => 200+2*i) ++
  ((List.range 67).map (fun i => 280+6*i) ++ [674,680])
def chain : ℕ → List Row → Bool
  | old, [] => old == 15010
  | old, r::tail => old == r.m && chain r.v tail
theorem advance {P : ℕ → Prop} {rs : List Row} {m : ℕ}
    (hs : chain m rs = true) (base : P m)
    (step : ∀ r ∈ rs, P r.m → P r.v) : P 15010 := by
  induction rs generalizing m with
  | nil =>
    simp only [chain, beq_iff_eq] at hs
    exact hs ▸ base
  | cons r rs ih =>
    simp only [chain, Bool.and_eq_true, beq_iff_eq] at hs
    apply ih hs.2 (step r (by simp) (hs.1 ▸ base))
    intro t ht
    exact step t (by simp [ht])
theorem of_valid {w : Witness} (h : validGrid w = true) :
    0 ≤ w.quantile ∧ 0 ≤ w.alpha ∧ 0 ≤ w.beta ∧ 0 ≤ w.gamma ∧ w.alpha ≤ 2*w.quantile := by
  simp only [validGrid,decide_eq_true_eq] at h
  have h' : (w.a:ℚ) ≤ 20000*w.p := by exact_mod_cast h
  unfold Witness.quantile Witness.alpha Witness.beta Witness.gamma
  refine ⟨by positivity,by positivity,by positivity,by positivity,?_⟩
  linarith only [h']
def rows : List Row :=
  [ ⟨10560, 10702, 350⟩,
    ⟨10702, 10827, 350⟩,
    ⟨10827, 10938, 349⟩,
    ⟨10938, 11038, 349⟩,
    ⟨11038, 11130, 346⟩,
    ⟨11130, 11215, 333⟩,
    ⟨11215, 11296, 333⟩,
    ⟨11296, 11374, 332⟩,
    ⟨11374, 11450, 331⟩,
    ⟨11450, 11524, 331⟩,
    ⟨11524, 11598, 330⟩,
    ⟨11598, 11672, 329⟩,
    ⟨11672, 11747, 329⟩,
    ⟨11747, 11824, 328⟩,
    ⟨11824, 11903, 325⟩,
    ⟨11903, 11983, 320⟩,
    ⟨11983, 12067, 316⟩,
    ⟨12067, 12147, 297⟩,
    ⟨12147, 12223, 278⟩,
    ⟨12223, 12297, 259⟩,
    ⟨12297, 12370, 236⟩,
    ⟨12370, 12434, 227⟩,
    ⟨12434, 12489, 223⟩,
    ⟨12489, 12537, 217⟩,
    ⟨12537, 12579, 217⟩,
    ⟨12579, 12617, 217⟩,
    ⟨12617, 12651, 217⟩,
    ⟨12651, 12682, 217⟩,
    ⟨12682, 12710, 217⟩,
    ⟨12710, 12735, 217⟩,
    ⟨12735, 12758, 217⟩,
    ⟨12758, 12779, 217⟩,
    ⟨12779, 12798, 217⟩,
    ⟨12798, 12816, 217⟩,
    ⟨12816, 12832, 217⟩,
    ⟨12832, 12847, 217⟩,
    ⟨12847, 12861, 217⟩,
    ⟨12861, 12874, 217⟩,
    ⟨12874, 12886, 217⟩,
    ⟨12886, 12898, 217⟩,
    ⟨12898, 12909, 218⟩,
    ⟨12909, 12919, 218⟩,
    ⟨12919, 12929, 218⟩,
    ⟨12929, 12938, 218⟩,
    ⟨12938, 12947, 218⟩,
    ⟨12947, 12955, 218⟩,
    ⟨12955, 12963, 214⟩,
    ⟨12963, 12970, 214⟩,
    ⟨12970, 12977, 214⟩,
    ⟨12977, 12984, 214⟩,
    ⟨12984, 12990, 214⟩,
    ⟨12990, 12996, 213⟩,
    ⟨12996, 13002, 213⟩,
    ⟨13002, 13008, 213⟩,
    ⟨13008, 13013, 209⟩,
    ⟨13013, 13018, 209⟩,
    ⟨13018, 13023, 209⟩,
    ⟨13023, 13028, 209⟩,
    ⟨13028, 13033, 209⟩,
    ⟨13033, 13038, 209⟩,
    ⟨13038, 13043, 209⟩,
    ⟨13043, 13047, 209⟩,
    ⟨13047, 13051, 209⟩,
    ⟨13051, 13055, 205⟩,
    ⟨13055, 13059, 205⟩,
    ⟨13059, 13063, 205⟩,
    ⟨13063, 13067, 205⟩,
    ⟨13067, 13071, 205⟩,
    ⟨13071, 13075, 204⟩,
    ⟨13075, 13079, 204⟩,
    ⟨13079, 13083, 204⟩,
    ⟨13083, 13087, 204⟩,
    ⟨13087, 13091, 204⟩,
    ⟨13091, 13095, 204⟩,
    ⟨13095, 13099, 204⟩,
    ⟨13099, 13103, 200⟩,
    ⟨13103, 13107, 200⟩,
    ⟨13107, 13111, 200⟩,
    ⟨13111, 13115, 200⟩,
    ⟨13115, 13119, 200⟩,
    ⟨13119, 13123, 200⟩,
    ⟨13123, 13127, 200⟩,
    ⟨13127, 13131, 200⟩,
    ⟨13131, 13135, 199⟩,
    ⟨13135, 13139, 199⟩,
    ⟨13139, 13143, 199⟩,
    ⟨13143, 13147, 198⟩,
    ⟨13147, 13151, 198⟩,
    ⟨13151, 13155, 198⟩,
    ⟨13155, 13159, 198⟩,
    ⟨13159, 13163, 198⟩,
    ⟨13163, 13167, 198⟩,
    ⟨13167, 13171, 198⟩,
    ⟨13171, 13175, 198⟩,
    ⟨13175, 13179, 198⟩,
    ⟨13179, 13183, 198⟩,
    ⟨13183, 13187, 197⟩,
    ⟨13187, 13191, 194⟩,
    ⟨13191, 13195, 194⟩,
    ⟨13195, 13199, 194⟩,
    ⟨13199, 13204, 194⟩,
    ⟨13204, 13209, 193⟩,
    ⟨13209, 13214, 193⟩,
    ⟨13214, 13219, 193⟩,
    ⟨13219, 13224, 193⟩,
    ⟨13224, 13229, 193⟩,
    ⟨13229, 13234, 193⟩,
    ⟨13234, 13240, 189⟩,
    ⟨13240, 13246, 189⟩,
    ⟨13246, 13252, 189⟩,
    ⟨13252, 13258, 189⟩,
    ⟨13258, 13265, 188⟩,
    ⟨13265, 13272, 188⟩,
    ⟨13272, 13279, 188⟩,
    ⟨13279, 13287, 184⟩,
    ⟨13287, 13295, 184⟩,
    ⟨13295, 13304, 184⟩,
    ⟨13304, 13313, 184⟩,
    ⟨13313, 13323, 183⟩,
    ⟨13323, 13333, 179⟩,
    ⟨13333, 13344, 179⟩,
    ⟨13344, 13356, 179⟩,
    ⟨13356, 13369, 179⟩,
    ⟨13369, 13383, 175⟩,
    ⟨13383, 13398, 174⟩,
    ⟨13398, 13414, 174⟩,
    ⟨13414, 13432, 170⟩,
    ⟨13432, 13452, 169⟩,
    ⟨13452, 13474, 165⟩,
    ⟨13474, 13499, 165⟩,
    ⟨13499, 13527, 160⟩,
    ⟨13527, 13559, 160⟩,
    ⟨13559, 13596, 155⟩,
    ⟨13596, 13639, 150⟩,
    ⟨13639, 13690, 145⟩,
    ⟨13690, 13752, 140⟩,
    ⟨13752, 13828, 131⟩,
    ⟨13828, 13924, 122⟩,
    ⟨13924, 14049, 112⟩,
    ⟨14049, 14219, 93⟩,
    ⟨14219, 14464, 73⟩,
    ⟨14464, 14853, 28⟩,
    ⟨14853, 15010, 10⟩ ]
def grid : List Witness :=
  [ ⟨200, 2605164, 0, 0⟩,
    ⟨202, 2608122, 8568, 0⟩,
    ⟨204, 2611036, 17062, 0⟩,
    ⟨206, 2613899, 25487, 0⟩,
    ⟨208, 2616704, 33848, 0⟩,
    ⟨210, 2619446, 42150, 0⟩,
    ⟨212, 2622119, 50398, 0⟩,
    ⟨214, 2624719, 58596, 0⟩,
    ⟨216, 2627243, 66746, 0⟩,
    ⟨218, 2629686, 74853, 0⟩,
    ⟨220, 2632045, 82918, 0⟩,
    ⟨222, 2634318, 90945, 0⟩,
    ⟨224, 2636503, 98937, 0⟩,
    ⟨226, 2638597, 106894, 0⟩,
    ⟨228, 2640598, 114819, 0⟩,
    ⟨230, 2642506, 122714, 0⟩,
    ⟨232, 2644319, 130580, 0⟩,
    ⟨234, 2646035, 138418, 0⟩,
    ⟨236, 2647655, 146230, 0⟩,
    ⟨238, 2649177, 154017, 0⟩,
    ⟨240, 2656219, 157767, 0⟩,
    ⟨242, 2663215, 161455, 0⟩,
    ⟨244, 2670102, 165128, 0⟩,
    ⟨246, 2676878, 168788, 0⟩,
    ⟨248, 2683544, 172434, 0⟩,
    ⟨250, 2690098, 176068, 0⟩,
    ⟨252, 2696542, 179690, 0⟩,
    ⟨254, 2702875, 183301, 0⟩,
    ⟨256, 2709097, 186901, 0⟩,
    ⟨258, 2715208, 190491, 0⟩,
    ⟨260, 2721208, 194071, 0⟩,
    ⟨262, 2727098, 197641, 0⟩,
    ⟨264, 2732878, 201202, 0⟩,
    ⟨266, 2738549, 204752, 0⟩,
    ⟨268, 2744111, 208295, 0⟩,
    ⟨270, 2749564, 211828, 0⟩,
    ⟨272, 2754910, 215352, 0⟩,
    ⟨274, 2760147, 218868, 0⟩,
    ⟨276, 2765278, 222374, 0⟩,
    ⟨278, 2770304, 225872, 0⟩,
    ⟨280, 2779166, 226544, 0⟩,
    ⟨286, 2808524, 226081, 0⟩,
    ⟨292, 2836978, 225521, 0⟩,
    ⟨298, 2864532, 224874, 0⟩,
    ⟨304, 2891187, 224147, 0⟩,
    ⟨310, 2916948, 223350, 0⟩,
    ⟨316, 2941827, 222484, 0⟩,
    ⟨322, 2965816, 221562, 0⟩,
    ⟨328, 2988918, 220593, 0⟩,
    ⟨334, 3011135, 219585, 0⟩,
    ⟨340, 3032469, 218544, 0⟩,
    ⟨346, 3052927, 217474, 0⟩,
    ⟨352, 3072798, 217304, 1128⟩,
    ⟨358, 3092354, 218965, 4502⟩,
    ⟨364, 3111098, 220824, 8125⟩,
    ⟨370, 3129744, 225227, 14847⟩,
    ⟨376, 3148192, 231846, 24262⟩,
    ⟨382, 3166298, 240155, 35736⟩,
    ⟨388, 3183725, 249082, 47948⟩,
    ⟨394, 3202000, 258146, 61502⟩,
    ⟨400, 3220211, 267759, 76154⟩,
    ⟨406, 3237595, 277775, 91208⟩,
    ⟨412, 3253740, 287868, 103267⟩,
    ⟨418, 3268026, 298305, 107180⟩,
    ⟨424, 3281397, 308184, 110785⟩,
    ⟨430, 3293780, 316218, 113468⟩,
    ⟨436, 3305053, 320289, 114221⟩,
    ⟨442, 3315439, 324316, 114905⟩,
    ⟨448, 3324938, 328303, 115521⟩,
    ⟨454, 3333551, 332252, 116069⟩,
    ⟨460, 3341276, 336167, 116549⟩,
    ⟨466, 3348112, 340051, 116962⟩,
    ⟨472, 3354060, 343905, 117307⟩,
    ⟨478, 3359118, 347732, 117585⟩,
    ⟨484, 3363286, 351536, 117796⟩,
    ⟨490, 3358169, 209020, 48390⟩,
    ⟨496, 3358252, 172665, 29397⟩,
    ⟨502, 3359103, 165240, 24100⟩,
    ⟨508, 3359065, 157893, 18782⟩,
    ⟨514, 3362250, 222210, 47483⟩,
    ⟨520, 3365086, 295984, 80626⟩,
    ⟨526, 3367012, 345561, 104014⟩,
    ⟨532, 3368026, 374833, 119203⟩,
    ⟨538, 3368126, 373208, 121954⟩,
    ⟨544, 3367308, 371058, 124414⟩,
    ⟨550, 3365570, 368376, 126579⟩,
    ⟨556, 3362910, 360819, 126711⟩,
    ⟨562, 3359324, 352520, 126462⟩,
    ⟨568, 3354811, 344248, 126139⟩,
    ⟨574, 3349366, 336008, 125741⟩,
    ⟨580, 3342987, 327803, 125270⟩,
    ⟨586, 3335670, 319638, 124726⟩,
    ⟨592, 3327413, 311514, 124110⟩,
    ⟨598, 3318212, 303438, 123423⟩,
    ⟨604, 3308065, 295410, 122666⟩,
    ⟨610, 3296966, 287436, 121840⟩,
    ⟨616, 3284913, 279517, 120944⟩,
    ⟨622, 3271901, 271660, 119982⟩,
    ⟨628, 3257929, 263863, 118953⟩,
    ⟨634, 3242990, 238438, 110781⟩,
    ⟨640, 3227081, 211429, 101883⟩,
    ⟨646, 3210197, 183201, 92406⟩,
    ⟨652, 3192334, 153751, 82348⟩,
    ⟨658, 3173486, 123076, 71707⟩,
    ⟨664, 3153652, 103378, 60483⟩,
    ⟨670, 3132823, 75465, 34584⟩,
    ⟨676, 3122435, 30814, 0⟩,
    ⟨674, 3118382, 45906, 6301⟩,
    ⟨680, 3148787, 0, 0⟩ ]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem verified : rows.all (goodStep grid) = true := by decide +kernel
set_option maxRecDepth 4096 in
theorem coverage :
    rows.length = 143 ∧ grid.length = 109 ∧ grid.map Witness.p = gridP ∧
    grid.all validGrid = true ∧ chain 10560 rows = true := by decide +kernel
theorem grid_bounds (w : Witness) (hw : w ∈ grid) :
    0 ≤ w.quantile ∧ 0 ≤ w.alpha ∧ 0 ≤ w.beta ∧ 0 ≤ w.gamma ∧ w.alpha ≤ 2*w.quantile :=
  of_valid (List.all_eq_true.mp coverage.2.2.2.1 w hw)
theorem all_margins (r : Row) (hr : r ∈ rows) :
    Domain r ∧ ∀ x : ℚ, r.lo ≤ x → x ≤ r.hi → Margins grid r x :=
  margins_of_step (List.all_eq_true.mp verified r hr)
theorem second_stage (P : ℚ → Prop) (base : P (1056/1000))
    (step : ∀ r ∈ rows, Domain r →
      (∀ x : ℚ, r.lo ≤ x → x ≤ r.hi → Margins grid r x) → P r.old → P r.target) :
    P (1501/1000) := by
  have h := advance (P:=fun i => P ((i:ℚ)/10000)) coverage.2.2.2.2
    (by norm_num; norm_num at base; exact base)
    (fun r hr => step r hr (all_margins r hr).1 (all_margins r hr).2)
  convert h using 1
  norm_num
end DegreeSevenCertificate
end

-- SevenFirst
section
namespace DegreeSevenFirst
open DegreeSevenCertificate
def pi0 : ℚ := 314159/100000
def K : ℚ := 3546/10000
def arg (v : ℚ) := v*v/(4*pi0*K*K)
def bracket (x : ℚ) : ℕ → ℚ
  | 0 => 1
  | n+1 =>
    let term := x^(n+1) / ((2*(n:ℚ)+1) * Nat.factorial (n+1))
    if n % 2 = 0 then bracket x n + term else bracket x n - term
def gain (v : ℚ) := K * bracket (arg v) 21 - v/2
def slope (r : Row) (x z : ℚ) := (r.rho*r.E x+2*z)/(r.E x+z)
def Corner (r : Row) (x z : ℚ) : Prop :=
  let v := slope r x z
  18/100 < r.E x ∧ 0 < r.J x ∧ 0 ≤ v ∧ v ≤ 2 ∧ arg v < 3 ∧
    (r.E x + z) * gain v + 16/1000000 < r.J x
def Corners (r : Row) : Prop :=
  r.hi < 3/10 ∧ Corner r r.lo 0 ∧ Corner r r.lo 2 ∧
  Corner r r.hi 0 ∧ Corner r r.hi 2
instance (r : Row) (x z : ℚ) : Decidable (Corner r x z) := by
  unfold Corner
  dsimp only
  infer_instance
instance (r : Row) : Decidable (Corners r) := by
  unfold Corners
  infer_instance
def atan6 : ℚ :=
  let x : ℚ := 1/5
  x - x^3/3 + x^5/5 - x^7/7 + x^9/9 - x^11/11
def angle : ℚ := (5/7)*K*pi0
def cosine8 (x : ℚ) := 1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320
theorem angle_arithmetic :
    pi0 < 16*atan6 - 4/239 ∧ K*(282/100) < 1 ∧ 0 < angle ∧ angle < 1 ∧
    0 < cosine8 angle ∧ 49*cosine8 angle*cosine8 angle < 24 := by
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem tail_arithmetic :
    gain (4/5) + 16/100 < 250/1000 ∧ gain 2 < 4/1000 ∧
    gain (2/5) + (2/5)*(32/100) < 319/1000 ∧
    K * (3 - 1056/1000) < 69/100 := by
  decide +kernel
theorem arg_bounds (v : ℚ) (h0 : 0 ≤ v) (h2 : v ≤ 2) :
    0 ≤ arg v ∧ arg v < 3 := by
  have h := mul_le_mul h2 h2 h0 (by norm_num : (0:ℚ) ≤ 2)
  unfold arg pi0 K
  constructor
  · positivity
  · rw [div_lt_iff₀ (by norm_num : (0:ℚ) < 4 * (314159/100000) *
      (3546/10000) * (3546/10000))]
    linarith only [h]
def rows : List Row :=
  [ ⟨0, 5400, 748⟩,
    ⟨5400, 6900, 585⟩,
    ⟨6900, 7900, 528⟩,
    ⟨7900, 8600, 486⟩,
    ⟨8600, 9100, 454⟩,
    ⟨9100, 9450, 430⟩,
    ⟨9450, 9700, 412⟩,
    ⟨9700, 9900, 399⟩,
    ⟨9900, 10050, 388⟩,
    ⟨10050, 10160, 380⟩,
    ⟨10160, 10260, 374⟩,
    ⟨10260, 10330, 369⟩,
    ⟨10330, 10390, 365⟩,
    ⟨10390, 10440, 361⟩,
    ⟨10440, 10470, 358⟩,
    ⟨10470, 10500, 357⟩,
    ⟨10500, 10520, 355⟩,
    ⟨10520, 10530, 354⟩,
    ⟨10530, 10540, 353⟩,
    ⟨10540, 10550, 352⟩,
    ⟨10550, 10555, 351⟩,
    ⟨10555, 10558, 351⟩,
    ⟨10558, 10560, 351⟩ ]
def firstChain : ℕ → List Row → Bool
  | old, [] => old == 10560
  | old, r :: tail => old == r.m && firstChain r.v tail
theorem firstAdvance {P : ℕ → Prop} {rs : List Row} {m : ℕ}
    (hs : firstChain m rs = true) (base : P m)
    (step : ∀ r ∈ rs, P r.m → P r.v) : P 10560 := by
  induction rs generalizing m with
  | nil =>
    simp only [firstChain, beq_iff_eq] at hs
    exact hs ▸ base
  | cons r rs ih =>
    simp only [firstChain, Bool.and_eq_true, beq_iff_eq] at hs
    apply ih hs.2 (step r (by simp) (hs.1 ▸ base))
    intro t ht
    exact step t (by simp [ht])
theorem coverage : rows.length = 23 ∧ firstChain 0 rows = true ∧
    rows.all goodRow = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem verified : rows.all (fun r => decide (Corners r)) = true := by decide +kernel
theorem all_corners (r : Row) (hr : r ∈ rows) : Domain r ∧ Corners r := by
  have good := List.all_eq_true.mp coverage.2.2 r hr
  have h : decide (Corners r) = true := List.all_eq_true.mp verified r hr
  exact ⟨domain_ok good, of_decide_eq_true h⟩
theorem first_stage (P : ℚ → Prop) (base : P 0)
    (step : ∀ r ∈ rows, Domain r → Corners r → P r.old → P r.target) :
    P (1056/1000) := by
  have h := firstAdvance (P := fun i => P ((i:ℚ)/10000)) coverage.2.1
    (by simpa using base)
    (fun r hr => step r hr (all_corners r hr).1 (all_corners r hr).2)
  convert h using 1
  norm_num
def residual (r : Row) (x z p k : ℚ) :=
  r.J x - ((r.E x + z)*k - (r.rho*r.E x + 2*z)*p)
theorem corner_residual (r : Row) (x z p k : ℚ) (hz : 0 ≤ z)
    (h : Corner r x z)
    (envelope : ∀ v : ℚ, 0 ≤ v → v ≤ 2 → k - v*p ≤ gain v) :
    16/1000000 < residual r x z p k := by
  obtain ⟨he, _, h0, h2, _, bound⟩ := h
  have pos : 0 < r.E x + z := by linarith
  have tang := mul_le_mul_of_nonneg_left (envelope _ h0 h2) pos.le
  have eq : (r.E x+z) * slope r x z = r.rho * r.E x + 2*z := by
    unfold slope
    rw [mul_div_cancel₀ _ pos.ne']
  rw [mul_sub, ← mul_assoc, eq] at tang
  unfold residual
  linarith only [tang, bound]
theorem edge_residual (r : Row) (x z p k : ℚ) (hz : 0 ≤ z) (hz' : z ≤ 2)
    (h : Corner r x 0) (h' : Corner r x 2)
    (envelope : ∀ v : ℚ, 0 ≤ v → v ≤ 2 → k - v*p ≤ gain v) :
    16/1000000 < residual r x z p k := by
  apply affine_margin (by norm_num : (0:ℚ) < 2) hz hz'
    (corner_residual r x 0 p k le_rfl h envelope)
    (corner_residual r x 2 p k (by norm_num) h' envelope)
  unfold residual
  ring
theorem interior_residual {r : Row} (hd : Domain r) (hc : Corners r)
    (x z p k : ℚ) (hx : r.lo ≤ x) (hx' : x ≤ r.hi)
    (hz : 0 ≤ z) (hz' : z ≤ 2)
    (envelope : ∀ v : ℚ, 0 ≤ v → v ≤ 2 → k - v*p ≤ gain v) :
    18/100 < r.E x ∧ 0 < r.J x ∧ 16/1000000 < residual r x z p k := by
  have lt : r.lo < r.hi := hd.2.2.2.2.2.2.2.1
  obtain ⟨_, l0, l2, h0, h2⟩ := hc
  refine ⟨?_, ?_, ?_⟩
  · apply affine_margin lt hx hx' l0.1 h0.1
    unfold Row.E
    ring
  · apply affine_margin lt hx hx' l0.2.1 h0.2.1
    unfold Row.J Row.E
    ring
  · apply affine_margin lt hx hx'
      (edge_residual r r.lo z p k hz hz' l0 l2 envelope)
      (edge_residual r r.hi z p k hz hz' h0 h2 envelope)
    unfold residual Row.J Row.E
    ring
theorem finite_interval_gap {r : Row} (hd : Domain r) (hc : Corners r)
    (x z p k : ℚ) (hx : r.lo ≤ x) (hx' : x ≤ r.hi)
    (hz : 0 ≤ z) (hz' : z ≤ 2) (hp : 0 ≤ p) (hk : 0 ≤ k)
    (envelope : ∀ v : ℚ, 0 ≤ v → v ≤ 2 → k-v*p ≤ gain v)
    (t N E y δN δE δJ : ℚ) (ht : 0 < t)
    (charge : N ≤ -(r.rho * r.E x + 2*z)*t + δN)
    (excess : E ≤ (r.E x + z)*t + δE)
    (crossing : r.J x * t ≤ y + δJ) :
    p*N + k*E < y - (16/1000000)*t + p*δN + k*δE + δJ := by
  have h := (interior_residual hd hc x z p k hx hx' hz hz' envelope).2.2
  unfold residual at h
  have gap := mul_lt_mul_of_pos_right h ht
  have left := mul_le_mul_of_nonneg_left charge hp
  have right := mul_le_mul_of_nonneg_left excess hk
  linarith only [gap,left,right,crossing]
theorem first_stage_uniform (P : ℚ → Prop) (base : P 0)
    (step : ∀ r ∈ rows, Domain r →
      (∀ x z p k : ℚ, r.lo ≤ x → x ≤ r.hi → 0 ≤ z → z ≤ 2 →
        (∀ v : ℚ, 0 ≤ v → v ≤ 2 → k-v*p ≤ gain v) →
        18/100 < r.E x ∧ 0 < r.J x ∧ 16/1000000 < residual r x z p k) →
      P r.old → P r.target) :
    P (1056/1000) := by
  exact first_stage P base fun r hr hd hc => step r hr hd (interior_residual hd hc)
end DegreeSevenFirst
end

-- SevenAffinity
section
namespace DegreeSevenAffinity
open Finset
variable {ι α : Type*}
noncomputable def affinity (S : Finset α) (p q : α → ℝ) : ℝ :=
  ∑ a ∈ S, Real.sqrt (p a) * Real.sqrt (q a)
def mixture (I : Finset ι) (μ : ι → α → ℝ) (b : ι → ℝ) (a : α) : ℝ :=
  ∑ i ∈ I, b i * μ i a
noncomputable def variation (S : Finset α) (p q : α → ℝ) : ℝ :=
  (∑ a ∈ S, |p a - q a|) / 2
theorem affinity_comm (S : Finset α) (p q : α → ℝ) :
    affinity S p q = affinity S q p := by
  unfold affinity
  exact sum_congr rfl (fun _ _ => mul_comm _ _)
theorem affinity_product {S : Finset α} {p q : α → ℝ} (hp : ∀ a ∈ S, 0 ≤ p a) :
    affinity S p q = ∑ a ∈ S, Real.sqrt (p a * q a) := by
  apply sum_congr rfl
  exact fun a ha => (Real.sqrt_mul (hp a ha) (q a)).symm
theorem mixture_nonnegative {I : Finset ι} {μ : ι → α → ℝ} {b : ι → ℝ} {a : α}
    (hμ : ∀ i ∈ I, 0 ≤ μ i a) (hb : ∀ i ∈ I, 0 ≤ b i) :
    0 ≤ mixture I μ b a :=
  sum_nonneg (fun i hi => mul_nonneg (hb i hi) (hμ i hi))
theorem mixture_mass {I : Finset ι} {S : Finset α} {μ : ι → α → ℝ}
    (hμ : ∀ i ∈ I, ∑ a ∈ S, μ i a = 1) (b : ι → ℝ) :
    ∑ a ∈ S, mixture I μ b a = ∑ i ∈ I, b i := by
  unfold mixture
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [← mul_sum, hμ i hi, mul_one]
theorem endpoint_bound {I : Finset ι} {μ : ι → α → ℝ} {b c : ι → ℝ} {a : α}
    (hμ : ∀ i ∈ I, 0 ≤ μ i a)
    (hb : ∀ i ∈ I, 0 ≤ b i) (hc : ∀ i ∈ I, 0 ≤ c i) :
    (∑ i ∈ I, (Real.sqrt (b i) * Real.sqrt (c i)) * μ i a) ≤
      Real.sqrt (mixture I μ b a) * Real.sqrt (mixture I μ c a) := by
  rw [← Real.sqrt_mul (mixture_nonnegative hμ hb)]
  apply Real.le_sqrt_of_sq_le
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul I
    (fun i hi => mul_nonneg (hb i hi) (hμ i hi))
    (fun i hi => mul_nonneg (hc i hi) (hμ i hi))
  intro i hi
  rw [mul_pow, mul_pow, Real.sq_sqrt (hb i hi), Real.sq_sqrt (hc i hi)]
  exact le_of_eq (by ring)
theorem affinity_mixture {I : Finset ι} {S : Finset α} {μ : ι → α → ℝ}
    {b c : ι → ℝ} (hμ : ∀ i ∈ I, ∀ a ∈ S, 0 ≤ μ i a)
    (mass : ∀ i ∈ I, ∑ a ∈ S, μ i a = 1)
    (hb : ∀ i ∈ I, 0 ≤ b i) (hc : ∀ i ∈ I, 0 ≤ c i) :
    affinity I b c ≤ affinity S (mixture I μ b) (mixture I μ c) := by
  calc
    affinity I b c = ∑ i ∈ I, ∑ a ∈ S, (Real.sqrt (b i) * Real.sqrt (c i)) * μ i a := by
      apply sum_congr rfl
      intro i hi
      rw [← mul_sum, mass i hi, mul_one]
    _ = ∑ a ∈ S, ∑ i ∈ I, (Real.sqrt (b i) * Real.sqrt (c i)) * μ i a := sum_comm
    _ ≤ affinity S (mixture I μ b) (mixture I μ c) := by
      apply sum_le_sum
      exact fun a ha => endpoint_bound (fun i hi => hμ i hi a ha) hb hc
theorem affinity_mixture_sqrt {I : Finset ι} {S : Finset α} {μ : ι → α → ℝ}
    {b c : ι → ℝ} (hμ : ∀ i ∈ I, ∀ a ∈ S, 0 ≤ μ i a)
    (mass : ∀ i ∈ I, ∑ a ∈ S, μ i a = 1)
    (hb : ∀ i ∈ I, 0 ≤ b i) (hc : ∀ i ∈ I, 0 ≤ c i) :
    (∑ i ∈ I, Real.sqrt (b i * c i)) ≤
      ∑ a ∈ S, Real.sqrt ((∑ i ∈ I, b i * μ i a) * ∑ i ∈ I, c i * μ i a) := by
  have bound := affinity_mixture hμ mass hb hc
  have nb : ∀ a ∈ S, 0 ≤ mixture I μ b a :=
    fun a ha => mixture_nonnegative (fun i hi => hμ i hi a ha) hb
  rw [affinity_product hb, affinity_product nb] at bound
  exact bound
theorem root_difference_sq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (Real.sqrt x - Real.sqrt y)^2 ≤ |x-y| := by
  rcases le_total y x with le | le
  · rw [abs_of_nonneg (sub_nonneg.mpr le)]
    have h := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt le) (Real.sqrt_nonneg y)
    nlinarith only [h, Real.sq_sqrt hx, Real.sq_sqrt hy]
  · rw [abs_of_nonpos (sub_nonpos.mpr le)]
    have h := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt le) (Real.sqrt_nonneg x)
    nlinarith only [h, Real.sq_sqrt hx, Real.sq_sqrt hy]
theorem root_distance {S : Finset α} {p q : α → ℝ}
    (hp : ∀ a ∈ S, 0 ≤ p a) (hq : ∀ a ∈ S, 0 ≤ q a) :
    (∑ a ∈ S, (Real.sqrt (p a) - Real.sqrt (q a))^2) ≤ 2 * variation S p q := by
  have h : 2 * variation S p q = ∑ a ∈ S, |p a - q a| := by unfold variation; ring
  rw [h]
  exact sum_le_sum fun a ha => root_difference_sq (hp a ha) (hq a ha)
theorem affinity_perturb_one {S : Finset α} {p q r : α → ℝ}
    (hp : ∀ a ∈ S, 0 ≤ p a) (hq : ∀ a ∈ S, 0 ≤ q a)
    (hr : ∀ a ∈ S, 0 ≤ r a) (mass : ∑ a ∈ S, r a = 1) :
    |affinity S p r - affinity S q r| ≤ Real.sqrt (2 * variation S p q) := by
  have eq : affinity S p r - affinity S q r =
      ∑ a ∈ S, (Real.sqrt (p a) - Real.sqrt (q a)) * Real.sqrt (r a) := by
    unfold affinity
    rw [← sum_sub_distrib]
    exact sum_congr rfl (fun _ _ => (sub_mul _ _ _).symm)
  have unit : ∑ a ∈ S, (Real.sqrt (r a))^2 = 1 := by
    rw [← mass]
    exact sum_congr rfl (fun a ha => Real.sq_sqrt (hr a ha))
  have cs := sum_mul_sq_le_sq_mul_sq S
    (fun a => Real.sqrt (p a) - Real.sqrt (q a)) (fun a => Real.sqrt (r a))
  rw [unit, mul_one] at cs
  rw [eq]
  exact Real.abs_le_sqrt (cs.trans (root_distance hp hq))
theorem affinity_perturb {S : Finset α} {p q p' q' : α → ℝ}
    (hp : ∀ a ∈ S, 0 ≤ p a) (hq : ∀ a ∈ S, 0 ≤ q a)
    (hp' : ∀ a ∈ S, 0 ≤ p' a) (hq' : ∀ a ∈ S, 0 ≤ q' a)
    (mp' : ∑ a ∈ S, p' a = 1) (mq : ∑ a ∈ S, q a = 1)
    {ε : ℝ} (ep : variation S p p' ≤ ε) (eq : variation S q q' ≤ ε) :
    |affinity S p q - affinity S p' q'| ≤ 2 * Real.sqrt (2 * ε) := by
  have left := (affinity_perturb_one hp hp' hq mq).trans
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ep (by norm_num : (0:ℝ) ≤ 2)))
  have right := (affinity_perturb_one hq hq' hp' mp').trans
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left eq (by norm_num : (0:ℝ) ≤ 2)))
  rw [affinity_comm S q p', affinity_comm S q' p'] at right
  rw [two_mul]
  exact (abs_sub_le _ (affinity S p' q) _).trans (add_le_add left right)
theorem mixture_perturb {I : Finset ι} {S : Finset α} {μ : ι → α → ℝ}
    {b c : ι → ℝ} (hμ : ∀ i ∈ I, ∀ a ∈ S, 0 ≤ μ i a)
    (mass : ∀ i ∈ I, ∑ a ∈ S, μ i a = 1)
    (hb : ∀ i ∈ I, 0 ≤ b i) (hc : ∀ i ∈ I, 0 ≤ c i)
    (mb : ∑ i ∈ I, b i = 1)
    {p q : α → ℝ} (hp : ∀ a ∈ S, 0 ≤ p a) (hq : ∀ a ∈ S, 0 ≤ q a)
    (mq : ∑ a ∈ S, q a = 1)
    {ε : ℝ} (ep : variation S p (mixture I μ b) ≤ ε)
    (eq : variation S q (mixture I μ c) ≤ ε) :
    affinity I b c - 2 * Real.sqrt (2 * ε) ≤ affinity S p q := by
  have nb : ∀ a ∈ S, 0 ≤ mixture I μ b a :=
    fun a ha => mixture_nonnegative (fun i hi => hμ i hi a ha) hb
  have nc : ∀ a ∈ S, 0 ≤ mixture I μ c a :=
    fun a ha => mixture_nonnegative (fun i hi => hμ i hi a ha) hc
  have err := affinity_perturb hp hq nb nc ((mixture_mass mass b).trans mb) mq ep eq
  linarith only [(abs_le.mp err).1, affinity_mixture hμ mass hb hc]
noncomputable def window (p : ℕ → α → ℝ) (L : ℕ) (a : α) : ℝ :=
  (L : ℝ)⁻¹ * ∑ i ∈ range L, p i a
theorem window_shift {S : Finset α} (p : ℕ → α → ℝ) (L : ℕ)
    (nonneg : ∀ i, ∀ a ∈ S, 0 ≤ p i a) (mass : ∀ i, ∑ a ∈ S, p i a = 1) :
    variation S (window p L) (window (fun i => p (i+1)) L) ≤ (L : ℝ)⁻¹ := by
  have hi : 0 ≤ (L : ℝ)⁻¹ := by positivity
  have bound (a : α) (ha : a ∈ S) :
      |window p L a - window (fun i => p (i+1)) L a| ≤
        (L : ℝ)⁻¹ * (p 0 a + p L a) := by
    unfold window
    rw [← mul_sub, ← sum_sub_distrib, sum_range_sub' (fun j => p j a) L,
      abs_mul, abs_of_nonneg hi]
    apply mul_le_mul_of_nonneg_left _ hi
    have h := abs_sub (p 0 a) (p L a)
    rwa [abs_of_nonneg (nonneg 0 a ha), abs_of_nonneg (nonneg L a ha)] at h
  have total := sum_le_sum bound
  rw [← mul_sum, sum_add_distrib, mass 0, mass L] at total
  unfold variation
  linarith only [total]
theorem variation_comm (S : Finset α) (p q : α → ℝ) :
    variation S p q = variation S q p := by
  unfold variation
  congr 1
  exact sum_congr rfl (fun _ _ => abs_sub_comm _ _)
theorem variation_mixture {I : Finset ι} {S : Finset α} {μ ν : ι → α → ℝ}
    {b : ι → ℝ} (hb : ∀ i ∈ I, 0 ≤ b i) (mb : ∑ i ∈ I, b i = 1)
    {ε : ℝ} (errors : ∀ i ∈ I, variation S (μ i) (ν i) ≤ ε) :
    variation S (mixture I μ b) (mixture I ν b) ≤ ε := by
  have pt (a : α) :
      |mixture I μ b a - mixture I ν b a| ≤
        ∑ i ∈ I, b i * |μ i a - ν i a| := by
    unfold mixture
    rw [← sum_sub_distrib]
    apply le_trans (abs_sum_le_sum_abs _ _)
    apply sum_le_sum
    intro i hi
    rw [← mul_sub, abs_mul, abs_of_nonneg (hb i hi)]
  have total := sum_le_sum (s := S) (fun a _ => pt a)
  rw [sum_comm (s := S) (t := I)] at total
  have agg : (∑ i ∈ I, ∑ a ∈ S, b i * |μ i a - ν i a|) ≤
      ∑ i ∈ I, b i * (2*ε) := by
    apply sum_le_sum
    intro i hi
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (hb i hi)
    have h := errors i hi
    unfold variation at h
    linarith only [h]
  rw [← sum_mul, mb, one_mul] at agg
  unfold variation
  linarith only [total,agg]
theorem shifted_endpoint_covariance {I : Finset ι} {S : Finset α}
    {μ ν ξ : ι → α → ℝ} {b c : ι → ℝ} (L : ℕ)
    (hμ : ∀ i ∈ I, ∀ a ∈ S, 0 ≤ μ i a)
    (hν : ∀ i ∈ I, ∀ a ∈ S, 0 ≤ ν i a)
    (hξ : ∀ i ∈ I, ∀ a ∈ S, 0 ≤ ξ i a)
    (mμ : ∀ i ∈ I, ∑ a ∈ S, μ i a = 1)
    (mξ : ∀ i ∈ I, ∑ a ∈ S, ξ i a = 1)
    (hb : ∀ i ∈ I, 0 ≤ b i) (hc : ∀ i ∈ I, 0 ≤ c i)
    (mb : ∑ i ∈ I, b i = 1) (mc : ∑ i ∈ I, c i = 1)
    (ep : ∀ i ∈ I, variation S (ν i) (μ i) ≤ (L : ℝ)⁻¹)
    (eq : ∀ i ∈ I, variation S (ξ i) (μ i) ≤ (L : ℝ)⁻¹) :
    affinity I b c - 2 * Real.sqrt (2 / (L : ℝ)) ≤
      affinity S (mixture I ν b) (mixture I ξ c) := by
  rw [div_eq_mul_inv]
  exact mixture_perturb hμ mμ hb hc mb
    (fun a ha => mixture_nonnegative (fun i hi => hν i hi a ha) hb)
    (fun a ha => mixture_nonnegative (fun i hi => hξ i hi a ha) hc)
    ((mixture_mass mξ c).trans mc)
    (variation_mixture hb mb ep) (variation_mixture hc mc eq)
section StarModel
variable [DecidableEq ι]
noncomputable def centerWeight (I : Finset ι) (_ : ι) : ℝ := 1 / (I.card : ℝ)
noncomputable def spokeWeight (I : Finset ι) (i : ι) (j : ℝ) (a : ι) : ℝ :=
  if a = i then (j-1)/j else 1/(j*((I.card : ℝ)-1))
omit [DecidableEq ι] in
theorem center_mass (I : Finset ι) (h : 2 ≤ I.card) :
    ∑ a ∈ I, centerWeight I a = 1 := by
  have hd : (0:ℝ) < I.card := by exact_mod_cast (by omega : 0 < I.card)
  unfold centerWeight
  rw [sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hd.ne']
theorem star_sum {I : Finset ι} {i : ι} (hi : i ∈ I)
    (f : ι → ℝ) (c : ℝ) (hc : ∀ a ∈ I, a ≠ i → f a = c) :
    ∑ a ∈ I, f a = f i + ((I.card : ℝ)-1)*c := by
  have h : 1 ≤ I.card := card_pos.mpr ⟨i,hi⟩
  have eq : ∑ a ∈ I.erase i, f a = ∑ _a ∈ I.erase i, c := by
    apply sum_congr rfl
    exact fun a ha => hc a (mem_erase.mp ha).2 (mem_erase.mp ha).1
  rw [← add_sum_erase I f hi, eq, sum_const, nsmul_eq_mul, card_erase_of_mem hi,
    Nat.cast_sub h, Nat.cast_one]
theorem spoke_mass {I : Finset ι} {i : ι} {j : ℝ} (hi : i ∈ I)
    (h : 2 ≤ I.card) (hj : 1 < j) :
    ∑ a ∈ I, spokeWeight I i j a = 1 := by
  have hd : 1 < (I.card : ℝ) := by exact_mod_cast (by omega : 1 < I.card)
  have hd' := sub_pos.mpr hd
  have hj' : 0 < j := by linarith
  rw [star_sum hi _ (1/(j*((I.card : ℝ)-1))) (by intro a _ neq; simp [spokeWeight,neq])]
  simp only [spokeWeight, if_true]
  field_simp
  ring
theorem spoke_nonneg {I : Finset ι} (i : ι) (j : ℝ) (a : ι)
    (h : 2 ≤ I.card) (hj : 1 < j) : 0 ≤ spokeWeight I i j a := by
  have hd : 1 < (I.card : ℝ) := by exact_mod_cast (by omega : 1 < I.card)
  have hd' := sub_pos.mpr hd
  have hj' : 0 < j := by linarith
  have hj1 := sub_pos.mpr hj
  unfold spokeWeight
  split <;> positivity
theorem star_center_affinity {I : Finset ι} {i : ι} {j : ℝ} (hi : i ∈ I)
    (h : 2 ≤ I.card) (hj : 1 < j) :
    affinity I (centerWeight I) (spokeWeight I i j) =
      (Real.sqrt ((I.card : ℝ)-1) + Real.sqrt (j-1)) / Real.sqrt ((I.card : ℝ)*j) := by
  have hd : 1 < (I.card : ℝ) := by exact_mod_cast (by omega : 1 < I.card)
  have hd0 : 0 < (I.card : ℝ) := by linarith
  have hj0 : 0 < j := by linarith
  have hd' := sub_pos.mpr hd
  have hj' := sub_pos.mpr hj
  unfold affinity
  rw [star_sum hi _ (Real.sqrt (1/(I.card : ℝ)) * Real.sqrt (1/(j*((I.card : ℝ)-1))))
    (by intro a _ neq; simp [spokeWeight,centerWeight,neq])]
  simp only [centerWeight, spokeWeight, if_true, Real.sqrt_div (by norm_num : (0:ℝ) ≤ 1),
    Real.sqrt_div hj'.le, Real.sqrt_one,Real.sqrt_mul hd0.le,Real.sqrt_mul hj0.le]
  have h1 := Real.sqrt_pos.mpr hd'
  have h2 := Real.sqrt_pos.mpr hd0
  have h3 := Real.sqrt_pos.mpr hj0
  field_simp
  nlinarith only [Real.sq_sqrt hd'.le]
theorem star_two_sum {I : Finset ι} {i k : ι} (hi : i ∈ I)
    (hk : k ∈ I) (neq : i ≠ k) (f : ι → ℝ) (c : ℝ)
    (hc : ∀ a ∈ I, a ≠ i → a ≠ k → f a = c) :
    ∑ a ∈ I, f a = f i + (f k + ((I.card : ℝ)-2)*c) := by
  have hk' : k ∈ I.erase i := mem_erase.mpr ⟨neq.symm,hk⟩
  have h : 1 ≤ I.card := card_pos.mpr ⟨i,hi⟩
  rw [← add_sum_erase I f hi, star_sum hk' f c (by
    intro a ha
    exact hc a (mem_erase.mp ha).2 (mem_erase.mp ha).1),
    card_erase_of_mem hi, Nat.cast_sub h, Nat.cast_one]
  ring
theorem star_spoke_affinity {I : Finset ι} {i k : ι} {j l : ℝ}
    (hi : i ∈ I) (hk : k ∈ I) (neq : i ≠ k)
    (h : 2 ≤ I.card) (hj : 1 < j) (hl : 1 < l) :
    affinity I (spokeWeight I i j) (spokeWeight I k l) =
      (((I.card : ℝ)-2) / ((I.card : ℝ)-1) +
        (Real.sqrt (j-1) + Real.sqrt (l-1)) / Real.sqrt ((I.card : ℝ)-1)) /
          Real.sqrt (j*l) := by
  have hd : 1 < (I.card : ℝ) := by exact_mod_cast (by omega : 1 < I.card)
  have hj0 : 0 < j := by linarith
  have hl0 : 0 < l := by linarith
  have hd' := sub_pos.mpr hd
  have hj' := sub_pos.mpr hj
  have hl' := sub_pos.mpr hl
  unfold affinity
  rw [star_two_sum hi hk neq _
    (Real.sqrt (1/(j*((I.card : ℝ)-1))) * Real.sqrt (1/(l*((I.card : ℝ)-1))))
    (by intro a _ ai ak; simp [spokeWeight,ai,ak])]
  simp only [spokeWeight, if_true, neq, neq.symm, if_false, Real.sqrt_div (by norm_num : (0:ℝ) ≤ 1),
    Real.sqrt_div hj'.le,Real.sqrt_div hl'.le,Real.sqrt_one,Real.sqrt_mul hl0.le,
    Real.sqrt_mul hj0.le]
  have h1 := Real.sqrt_pos.mpr hd'
  have h2 := Real.sqrt_pos.mpr hl0
  have h3 := Real.sqrt_pos.mpr hj0
  rw [show ((I.card : ℝ)-2)/((I.card : ℝ)-1) =
      ((I.card : ℝ)-2)/(Real.sqrt ((I.card : ℝ)-1))^2 by rw [Real.sq_sqrt hd'.le]]
  field_simp
  ring
end StarModel
end DegreeSevenAffinity
end

-- SevenAngle
section
namespace DegreeSevenAngle
open DegreeSevenFirst
def weight (i j : ℕ) : ℚ := K * (1 - 1/(i:ℚ) - 1/(j:ℚ))
def quarter (x : ℚ) := x/4 - (x/4)^3/6
def c (x : ℚ) := 2*(1-2*(quarter x)^2)^2-1
def CheckPair (i j : ℕ) : Prop :=
  let x := pi0 * weight i j
  0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ quarter x ∧
  (c x ^ 2 * ((i:ℚ)*j) - ((i:ℚ)+j-2))^2 ≤ 4 * ((i:ℚ)-1) * ((j:ℚ)-1)
instance (i j : ℕ) : Decidable (CheckPair i j) := by
  unfold CheckPair
  dsimp only
  infer_instance
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem all_pairs : ∀ i j : Fin 6, CheckPair (i.val+2) (j.val+2) := by
  decide +kernel
theorem pair_bounds {i j : ℕ} (hi : 2 ≤ i) (hi' : i ≤ 7) (hj : 2 ≤ j) (hj' : j ≤ 7) :
    CheckPair i j := by
  have pair := all_pairs ⟨i-2,by omega⟩ ⟨j-2,by omega⟩
  simpa only [Nat.sub_add_cancel hi,Nat.sub_add_cancel hj] using pair
open Real
theorem radical {a b d : ℝ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (ineq : (d^2*(a*b)-(a+b-2))^2 ≤ 4*(a-1)*(b-1)) :
    d ≤ (√(a-1) + √(b-1)) / √(a*b) := by
  have pa : 0 < a := by linarith
  have pb : 0 < b := by linarith
  have hsa := Real.sq_sqrt (show 0 ≤ a-1 by linarith)
  have hsb := Real.sq_sqrt (show 0 ≤ b-1 by linarith)
  have inner : d^2*(a*b)-(a+b-2) ≤ 2*√(a-1)*√(b-1) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, hsa, hsb]
    linarith only [ineq]
  rw [le_div_iff₀ (by positivity : 0 < √(a*b))]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  linarith only [inner,hsa,hsb]
theorem cosine_surrogate {i j : ℕ} (hi : 2 ≤ i) (hi' : i ≤ 7) (hj : 2 ≤ j) (hj' : j ≤ 7) :
    (c (pi0 * weight i j) : ℝ) ≤
      (√((i:ℝ)-1) + √((j:ℝ)-1)) / √((i:ℝ)*j) := by
  refine radical (by exact_mod_cast hi) (by exact_mod_cast hj) ?_
  exact_mod_cast (pair_bounds hi hi' hj hj').2.2.2
end DegreeSevenAngle
end

-- SevenArccos
section
namespace DegreeSevenAngle
open Real DegreeSevenFirst
theorem cos_bound (x : ℚ) (hx : 0 ≤ x) (ht : x ≤ 1) (hq : 0 ≤ quarter x) :
    Real.cos (x:ℝ) ≤ (c x : ℝ) := by
  have lo : 0 ≤ (x:ℝ) := by exact_mod_cast hx
  have hi : (x:ℝ) ≤ 1 := by exact_mod_cast ht
  have left : (quarter x : ℝ) ≤ Real.sin ((x:ℝ)/4) := by
    unfold quarter
    push_cast
    exact Real.sin_ge_sub_cube (by positivity)
  have nonneg : 0 ≤ (quarter x : ℝ) := by exact_mod_cast hq
  have pos : 0 ≤ Real.cos ((x:ℝ)/2) := by
    apply Real.cos_nonneg_of_mem_Icc
    constructor <;> linarith [Real.pi_gt_three]
  have lower := pow_le_pow_left₀ nonneg left 2
  have half : Real.cos ((x:ℝ)/2) ≤ 1-2*(quarter x : ℝ)^2 := by
    have step := Real.cos_two_mul_eq_one_sub ((x:ℝ)/4)
    rw [show 2*((x:ℝ)/4) = (x:ℝ)/2 by ring] at step
    linarith only [lower,step]
  have upper := pow_le_pow_left₀ pos half 2
  have step := Real.cos_two_mul ((x:ℝ)/2)
  rw [show 2*((x:ℝ)/2) = (x:ℝ) by ring] at step
  unfold c
  push_cast
  linarith only [upper,step]
theorem normalized_angle {i j : ℕ} (hi : 2 ≤ i) (hi' : i ≤ 7) (hj : 2 ≤ j) (hj' : j ≤ 7) :
    Real.arccos ((√((i:ℝ)-1) + √((j:ℝ)-1)) / √((i:ℝ)*j)) / Real.pi ≤
    (3546/10000:ℝ)*(1-1/(i:ℝ)-1/(j:ℝ)) := by
  obtain ⟨hx,ht,hq,_⟩ := pair_bounds hi hi' hj hj'
  have h := Real.arccos_le_arccos
    ((cos_bound _ hx ht hq).trans (cosine_surrogate hi hi' hj hj'))
  have lo : 0 ≤ (↑(pi0 * weight i j) : ℝ) := by exact_mod_cast hx
  have hi1 : (↑(pi0 * weight i j) : ℝ) ≤ 1 := by exact_mod_cast ht
  rw [Real.arccos_cos lo (by linarith [Real.pi_gt_three])] at h
  apply (div_le_iff₀ Real.pi_pos).mpr
  apply h.trans
  rw [Rat.cast_mul]
  have hw : 0 ≤ (weight i j : ℝ) := by
    have hp : (0:ℚ) < pi0 := by unfold pi0; norm_num
    exact_mod_cast nonneg_of_mul_nonneg_right hx hp
  have small : (pi0:ℝ) ≤ Real.pi := by
    unfold pi0
    push_cast
    linarith [Real.pi_gt_d6]
  apply (mul_le_mul_of_nonneg_right small hw).trans
  unfold weight K
  push_cast
  exact le_of_eq (mul_comm _ _)
end DegreeSevenAngle
end

-- SevenBase
section
namespace DegreeSevenIntervals
section Prefix
theorem prefix_boundary (x W D e b : ℚ)
    (inside : e = x + W + D) (degree : 2*e + b ≤ 4*x + W) :
    b ≤ 2*x - W - 2*D := by linarith
theorem legal_contact (x y Dx Dy f width : ℚ)
    (minimum : 0 ≤ width)
    (change : width = -x - 2*Dx - y - 2*Dy + 2*f) :
    x + y + 2*Dx + 2*Dy ≤ 2*f := by linarith
theorem prefix_ratio (x y Dx Dy f W m ε : ℚ)
    (contact : x + y + 2*Dx + 2*Dy ≤ 2*f)
    (capacity : f ≤ 3*y - W) (old : m*y - ε ≤ W)
    (dx : 0 ≤ Dx) (dy : 0 ≤ Dy) :
    x ≤ (5-2*m)*y + 2*ε := by linarith
theorem interval_identities
    (t x Wt Wx Dt Dx et ex b q eY u N E : ℚ)
    (full : et = t + Wt + Dt)
    (part : ex = x + Wx + Dx)
    (split : et = ex + b + eY)
    (charge : N = (t-x) + 2*(Wt-Wx) - 2*eY + 2*q)
    (excess : E = eY - (t-x) + u) :
    N = -t+x-2*Dt+2*Dx+2*b+2*q ∧
    E = Wt+Dt-Wx-Dx-b+u := by constructor <;> linarith
theorem interval_charge
    (m t x y Dt Dx Dy b q f Wy N ε : ℚ)
    (charge : N = -t+x-2*Dt+2*Dx+2*b+2*q)
    (cross : q+f ≤ 3*y-Wy)
    (old : m*y-ε ≤ Wy)
    (legal : x+y+2*Dx+2*Dy ≤ 2*f)
    (dy : 0 ≤ Dy) :
    let d := 5-2*m
    let R := (2-m)*x-b+Dt
    N ≤ -t+(d-1)*x+d*y-2*R+2*ε := by
  dsimp
  linarith
theorem interval_excess
    (m M t x Wt Wx Dt Dx b u E ε : ℚ)
    (excess : E = Wt+Dt-Wx-Dx-b+u)
    (old : m*x-ε ≤ Wx)
    (test : Wt ≤ M*t)
    (dx : 0 ≤ Dx) :
    E ≤ M*t-2*x+((2-m)*x-b+Dt)+ε+u := by linarith
theorem interval_remainder
    (m t x Wt Wx Dt Dx b ε : ℚ)
    (old : m*x-ε ≤ Wx)
    (boundary : b ≤ 2*x-Wx-2*Dx)
    (nonneg : 0 ≤ b) (dx : 0 ≤ Dx) (dt : 0 ≤ Dt)
    (degree : 2*Dt+Wt ≤ 2*t)
    (weight : -ε ≤ Wt)
    (room : (2-m)*x ≤ t) :
    let R := (2-m)*x-b+Dt
    b ≤ (2-m)*x+ε ∧ -ε ≤ R ∧ R ≤ 2*t+ε/2 := by
  dsimp
  constructor
  · linarith
  constructor <;> linarith
theorem crossing_bounds (d mNew t x y h η ε : ℚ)
    (lo : -η ≤ -t+(d-1)*x+d*y+h*(mNew*t-2*x))
    (hi : -t+(d-1)*x+d*y+h*(mNew*t-2*x) ≤ η)
    (xy : x ≤ d*y+ε) (yx : y ≤ d*x+ε)
    (dpos : 0 ≤ d) :
    (1-h*mNew)*t ≤ (d*d+d-1-2*h)*x+d*ε+η ∧
    (d-2*h)*x ≤ (1-h*mNew)*t+ε+η := by
  have hmul := mul_le_mul_of_nonneg_left yx dpos
  constructor
  · linarith only [lo, hmul]
  · linarith only [hi, xy]
theorem remove_remainder (p a N N₀ E E₀ R ε η : ℚ)
    (charge : N ≤ N₀-2*R+η) (excess : E ≤ E₀+R+η)
    (low : -ε ≤ R) (p0 : 0 ≤ p) (a0 : 0 ≤ a) (dom : a ≤ 2*p) :
    p*N+a*E ≤ p*N₀+a*E₀+(p+a)*η+(2*p-a)*ε := by
  have hp := mul_le_mul_of_nonneg_left charge p0
  have ha := mul_le_mul_of_nonneg_left excess a0
  have hR := mul_le_mul_of_nonneg_left low (sub_nonneg.mpr dom)
  linarith only [hp,ha,hR]
theorem detour_exit (j q cost N cap change : ℚ)
    (minimum : 0 ≤ change)
    (width : change ≤ cost-j)
    (nonnegative : 0 ≤ j)
    (exhausted : cost = N ∨ j = q)
    (negative : N < 0)
    (peak : cost ≤ cap) :
    q ≤ cap := by
  rcases exhausted with h | h <;> linarith
end Prefix
section SimpleGraphs
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
def into (x : V) (B : Finset V) : ℕ := (B.filter (G.Adj x)).card
def arcs (A B : Finset V) : ℕ := ∑ x ∈ A, into G x B
theorem into_eq (x : V) (B : Finset V) :
    into G x B = ((G.neighborFinset x).filter (· ∈ B)).card := by
  unfold into
  congr 1
  ext v
  simp [and_comm]
omit [Fintype V] [DecidableEq V] in
theorem arcs_comm (A B : Finset V) : arcs G A B = arcs G B A := by
  classical
  have h (v : V) (T : Finset V) :
      into G v T = ∑ w ∈ T, (if G.Adj v w then 1 else 0 : ℕ) := by
    simp [into]
  simp only [arcs, h]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro w _
  by_cases adj : G.Adj w v
  · simp [adj, adj.symm]
  · have reverse : ¬ G.Adj v w := fun h => adj h.symm
    simp [adj,reverse]
omit [Fintype V] in
theorem into_insert (x y : V) (B : Finset V) (hy : y ∉ B) :
    into G x (insert y B) = into G x B + if G.Adj x y then 1 else 0 := by
  classical
  by_cases hadj : G.Adj x y <;> simp [into, filter_insert, hadj, hy]
omit [Fintype V] in
theorem erase_arcs (B : Finset V) {v : V} (hv : v ∈ B) :
    arcs G B B = arcs G (B.erase v) (B.erase v) + 2 * into G v B := by
  classical
  let T := B.erase v
  have hn : v ∉ T := notMem_erase _ _
  have ins : insert v T = B := insert_erase hv
  have left (P : Finset V) : arcs G B P = into G v P + arcs G T P := by
    rw [← ins]
    exact sum_insert hn
  have right : arcs G T B = into G v T + arcs G T T := by
    rw [arcs_comm G T B, left T]
  have deg : into G v B = into G v T := by
    rw [← ins, into_insert G _ _ _ hn]; simp
  change arcs G B B = arcs G T T + 2 * into G v B
  rw [left B, right, deg]
  omega
omit [Fintype V] [DecidableEq V] in
theorem into_lt (A : Finset V) {v : V} (hv : v ∈ A) : into G v A < A.card := by
  apply card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨filter_subset _ _, ?_⟩
  intro eq
  have contained : v ∈ A.filter (G.Adj v) := eq.symm ▸ hv
  exact G.loopless.irrefl v (mem_filter.mp contained).2
omit [Fintype V] in
theorem degenerate_bound (B : Finset V) (large : 3 ≤ B.card)
    (noCore : ∀ U ⊆ B, U.Nonempty → ∃ v ∈ U, into G v U ≤ 3) :
    arcs G B B + 12 ≤ 6 * B.card := by
  classical
  induction B using Finset.strongInductionOn
  rename_i B ih
  by_cases small : B.card = 3
  · have bound : arcs G B B ≤ ∑ _v ∈ B, (2:ℕ) := by
      apply sum_le_sum
      intro v hv
      have := into_lt G B hv
      omega
    simp [small] at bound
    omega
  · have nonempty : B.Nonempty := card_pos.mp (by omega)
    obtain ⟨v,hv,low⟩ := noCore B (Subset.rfl) nonempty
    have size := card_erase_of_mem hv
    have prev := ih (B.erase v) (erase_ssubset hv) (by omega)
      (fun U hU ne => noCore U (hU.trans (erase_subset _ _)) ne)
    rw [erase_arcs G B hv]
    omega
theorem split_arcs (A B : Finset V) (reg : G.IsRegularOfDegree 7) :
    arcs G A B + arcs G A Bᶜ = 7 * A.card := by
  classical
  unfold arcs
  rw [← sum_add_distrib]
  have per (v : V) : into G v B + into G v Bᶜ = 7 := by
    simp only [into_eq,mem_compl]
    rw [card_filter_add_card_filter_not, SimpleGraph.card_neighborFinset_eq_degree, reg v]
  simp [per,Nat.mul_comm]
def IsCore (A : Finset V) : Prop :=
  A.Nonempty ∧ ∀ v ∈ A, 4 ≤ into G v A
def Friendly (A : Finset V) : Prop := IsCore G A ∧ IsCore G Aᶜ
omit [Fintype V] [DecidableEq V] in
theorem into_mono (x : V) {A B : Finset V} (h : A ⊆ B) :
    into G x A ≤ into G x B :=
  card_le_card (filter_subset_filter _ h)
theorem degree_split (reg : G.IsRegularOfDegree 7) (x : V) (A : Finset V) :
    into G x A + into G x Aᶜ = 7 := by
  classical
  simp only [into_eq, mem_compl]
  rw [card_filter_add_card_filter_not, SimpleGraph.card_neighborFinset_eq_degree, reg x]
theorem extend_cores (reg : G.IsRegularOfDegree 7) (U W : Finset V)
    (cu : IsCore G U) (cw : IsCore G W) (hd : Disjoint U W) :
    ∃ A : Finset V, Friendly G A := by
  classical
  let choices := (univ : Finset (Finset V)).filter
    (fun A => U ⊆ A ∧ Disjoint A W ∧ IsCore G A)
  have hU : U ∈ choices := by simp [choices, hd, cu]
  obtain ⟨A,hA,hmax⟩ := choices.exists_max_image Finset.card ⟨U,hU⟩
  obtain ⟨hUA,hAW,cA⟩ := (mem_filter.mp hA).2
  have rest : W ⊆ Aᶜ := by
    intro x hx
    exact mem_compl.mpr (fun ha => disjoint_left.mp hAW ha hx)
  refine ⟨A,cA,cw.1.mono rest,?_⟩
  intro x hx
  by_cases hW : x ∈ W
  · exact (cw.2 x hW).trans (into_mono G x rest)
  by_contra fail
  have low := degree_split G reg x A
  have four : 4 ≤ into G x A := by omega
  have ext : insert x A ∈ choices := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,hUA.trans (subset_insert _ _),?_,?_,?_⟩
    · apply disjoint_left.mpr
      intro y hy hw
      rcases mem_insert.mp hy with rfl | ha
      · exact hW hw
      · exact disjoint_left.mp hAW ha hw
    · exact ⟨x,mem_insert_self _ _⟩
    · intro y hy
      apply le_trans _ (into_mono G y (subset_insert x A))
      rcases mem_insert.mp hy with rfl | ha
      · exact four
      · exact cA.2 y ha
  have larger := hmax (insert x A) ext
  rw [card_insert_of_notMem (mem_compl.mp hx)] at larger
  omega
theorem small_core (reg : G.IsRegularOfDegree 7) (U : Finset V)
    (cu : IsCore G U) (small : 4*U.card < Fintype.card V+12) :
    ∃ A : Finset V, Friendly G A := by
  classical
  obtain ⟨u,hu⟩ := cu.1
  have minSize := into_lt G U hu
  have udeg := cu.2 u hu
  have nU : U.card ≤ Fintype.card V := card_le_univ _
  have compSize := card_compl U
  have large : 3 ≤ Uᶜ.card := by omega
  have density : 4*U.card ≤ arcs G U U := by
    calc
      _ = ∑ _v ∈ U, (4:ℕ) := by simp [Nat.mul_comm]
      _ ≤ _ := sum_le_sum cu.2
  by_contra fail
  have noCore : ∀ W ⊆ Uᶜ, W.Nonempty → ∃ v ∈ W, into G v W ≤ 3 := by
    intro W hW neW
    by_contra! minW
    apply fail
    apply extend_cores G reg U W cu ⟨neW,?_⟩
    · exact disjoint_left.mpr (fun _ hx hxW => mem_compl.mp (hW hxW) hx)
    · intro x hx
      have := minW x hx
      omega
  have sparse := degenerate_bound G Uᶜ large noCore
  have left := split_arcs G U U reg
  have right := split_arcs G Uᶜ U reg
  rw [arcs_comm G Uᶜ U] at right
  omega
theorem dense_small_set (reg : G.IsRegularOfDegree 7) (S : Finset V)
    (small : 4*S.card < Fintype.card V+12)
    (large : 3 ≤ S.card) (dense : 6*S.card < arcs G S S+12) :
    ∃ A : Finset V, Friendly G A := by
  by_contra fail
  have peel : ∀ U ⊆ S, U.Nonempty → ∃ v ∈ U, into G v U ≤ 3 := by
    intro U hU neU
    by_contra! minU
    have size := card_le_card hU
    apply fail
    apply small_core G reg U ⟨neU,?_⟩ (by omega)
    intro x hx
    have := minU x hx
    omega
  have := degenerate_bound G S large peel
  omega
omit [Fintype V] in
theorem union_arcs (P Q : Finset V) (disjoint : Disjoint P Q) :
    arcs G (P ∪ Q) (P ∪ Q) = arcs G P P + arcs G Q Q + 2*arcs G P Q := by
  have split (B : Finset V) : arcs G (P ∪ Q) B = arcs G P B + arcs G Q B :=
    sum_union disjoint
  rw [split,arcs_comm G P (P ∪ Q),arcs_comm G Q (P ∪ Q),split,split,arcs_comm G Q P]
  omega
theorem friendly_from_prefixes (reg : G.IsRegularOfDegree 7)
    (P Q : Finset V) (disjoint : Disjoint P Q)
    (large : 3 ≤ P.card+Q.card)
    (small : 4*(P.card+Q.card) < Fintype.card V+12)
    (wp wq dp dq : ℤ)
    (weights : 3*((P.card:ℤ)+Q.card) < 2*(wp+wq)+12)
    (prefixP : 2*((P.card:ℤ)+wp+dp) ≤ (arcs G P P:ℤ))
    (prefixQ : 2*((Q.card:ℤ)+wq+dq) ≤ (arcs G Q Q:ℤ))
    (cross : (P.card:ℤ)+Q.card+2*dp+2*dq ≤ 2*(arcs G P Q:ℤ))
    (nonnegative : 0 ≤ dp+dq) :
    ∃ A : Finset V, Friendly G A := by
  have size := card_union_of_disjoint disjoint
  apply dense_small_set G reg (P ∪ Q) (by omega) (by omega)
  rw [union_arcs G P Q disjoint]
  omega
end SimpleGraphs
section LegalCuts
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
def Coreless (A : Finset V) : Prop := ∀ U ⊆ A, ¬ IsCore G U
omit [Fintype V] [DecidableEq V] in
theorem coreless_mono {A B : Finset V} (ha : Coreless G A) (h : B ⊆ A) :
    Coreless G B :=
  fun U hU => ha U (hU.trans h)
theorem shared_neighbor (reg : G.IsRegularOfDegree 7)
    {U W : Finset V} (cu : IsCore G U) (cw : IsCore G W)
    {x : V} (xu : x ∈ U) (xw : x ∈ W) :
    ∃ y, y ∈ U ∧ y ∈ W ∧ G.Adj x y := by
  by_contra fail
  let I := U.filter (G.Adj x)
  let J := W.filter (G.Adj x)
  have dis : Disjoint I J := by
    apply disjoint_left.mpr
    intro y hy hz
    exact fail ⟨y,(mem_filter.mp hy).1,(mem_filter.mp hz).1,(mem_filter.mp hy).2⟩
  have inside : I ∪ J ⊆ G.neighborFinset x := by
    intro y hy
    rw [SimpleGraph.mem_neighborFinset]
    rcases mem_union.mp hy with a | a <;> exact (mem_filter.mp a).2
  have size := card_le_card inside
  rw [card_union_of_disjoint dis, SimpleGraph.card_neighborFinset_eq_degree, reg x] at size
  have iu : 4 ≤ I.card := cu.2 x xu
  have iw : 4 ≤ J.card := cw.2 x xw
  omega
theorem two_heads (reg : G.IsRegularOfDegree 7) (exc : ¬ ∃ A, Friendly G A)
    {U W : Finset V} (cu : IsCore G U) (cw : IsCore G W)
    {u v : V} (heads : ∀ x ∈ U, x ∈ W → x=u ∨ x=v) :
    u ∈ U ∧ u ∈ W ∧ v ∈ U ∧ v ∈ W ∧ G.Adj u v := by
  have intersect : ∃ x ∈ U, x ∈ W := by
    by_contra f
    apply exc
    apply extend_cores G reg U W cu cw
    exact disjoint_left.mpr (fun x hx hw => f ⟨x,hx,hw⟩)
  obtain ⟨x,hx,hx'⟩ := intersect
  obtain ⟨y,hy,hy',adj⟩ := shared_neighbor G reg cu cw hx hx'
  have neq := adj.ne
  rcases heads x hx hx' with rfl | rfl
  · rcases heads y hy hy' with h | h
    · exact (neq h.symm).elim
    · subst v
      exact ⟨hx,hx',hy,hy',adj⟩
  · rcases heads y hy hy' with h | h
    · subst u
      exact ⟨hy,hy',hx,hx',adj.symm⟩
    · exact (neq h.symm).elim
theorem enlarged_cores (reg : G.IsRegularOfDegree 7) (exc : ¬ ∃ A, Friendly G A)
    {A B U W : Finset V} (dis : Disjoint A B)
    {u v : V} (left : U ⊆ insert v A) (right : W ⊆ insert u B)
    (cu : IsCore G U) (cw : IsCore G W) :
    u ∈ U ∧ u ∈ W ∧ v ∈ U ∧ v ∈ W ∧ G.Adj u v := by
  apply two_heads G reg exc cu cw
  intro x hx hw
  rcases mem_insert.mp (left hx) with a | a
  · exact Or.inr a
  rcases mem_insert.mp (right hw) with b | b
  · exact Or.inl b
  exact (disjoint_left.mp dis a b).elim
omit [Fintype V] [DecidableEq V] in
theorem core_witness {A : Finset V} (fail : ¬ Coreless G A) :
    ∃ U ⊆ A, IsCore G U := by
  by_contra f
  exact fail (fun U h c => f ⟨U,h,c⟩)
theorem legal_heads (reg : G.IsRegularOfDegree 7) (exc : ¬ ∃ A, Friendly G A)
    {A B : Finset V} (dis : Disjoint A B)
    (ca : Coreless G A) (cb : Coreless G B)
    {u v : V} (hu : u ∈ A) (hv : v ∈ B) :
    (Coreless G (A.erase u) ∧ Coreless G (insert u B)) ∨
    (Coreless G (insert v A) ∧ Coreless G (B.erase v)) ∨
    (Coreless G (insert v (A.erase u)) ∧
      Coreless G (insert u (B.erase v)) ∧ G.Adj u v) := by
  by_cases aub : Coreless G (insert u B)
  · exact Or.inl ⟨coreless_mono G ca (erase_subset _ _),aub⟩
  by_cases bva : Coreless G (insert v A)
  · exact Or.inr (Or.inl ⟨bva,coreless_mono G cb (erase_subset _ _)⟩)
  obtain ⟨U,hU,cU⟩ := core_witness G bva
  obtain ⟨W,hW,cW⟩ := core_witness G aub
  have neq : u ≠ v := by
    intro f
    exact disjoint_left.mp dis hu (f.symm ▸ hv)
  have edge := (enlarged_cores G reg exc dis hU hW cU cW).2.2.2.2
  refine Or.inr (Or.inr ⟨?_,?_,edge⟩)
  · intro T hT cT
    have sub : T ⊆ insert v A := hT.trans (insert_subset_insert _ (erase_subset _ _))
    have inside := (enlarged_cores G reg exc dis sub hW cT cW).1
    rcases mem_insert.mp (hT inside) with same | rem
    · exact neq same
    · exact notMem_erase _ _ rem
  · intro T hT cT
    have sub : T ⊆ insert u B := hT.trans (insert_subset_insert _ (erase_subset _ _))
    have inside := (enlarged_cores G reg exc dis hU sub cU cT).2.2.2.1
    rcases mem_insert.mp (hT inside) with same | rem
    · exact neq same.symm
    · exact notMem_erase _ _ rem
def width (A : Finset V) : ℕ := arcs G A Aᶜ
theorem width_compl (A : Finset V) : width G Aᶜ = width G A := by
  unfold width
  rw [compl_compl,arcs_comm]
theorem erase_width (reg : G.IsRegularOfDegree 7)
    (A : Finset V) {x : V} (hx : x ∈ A) :
    width G (A.erase x)+7 = width G A+2*into G x A := by
  unfold width
  have before := split_arcs G A A reg
  have after := split_arcs G (A.erase x) (A.erase x) reg
  have rem := erase_arcs G A hx
  have size := card_erase_of_mem hx
  have positive : 0 < A.card := card_pos.mpr ⟨x,hx⟩
  omega
def MinimumLegal (A : Finset V) : Prop :=
  Coreless G A ∧ Coreless G Aᶜ ∧
    ∀ T, Coreless G T → Coreless G Tᶜ → width G A ≤ width G T
theorem minimum_compl {A : Finset V} (minA : MinimumLegal G A) :
    MinimumLegal G Aᶜ := by
  refine ⟨minA.2.1, by simpa using minA.1, ?_⟩
  intro T hT hC
  rw [width_compl]
  exact minA.2.2 T hT hC
theorem maximum_coreless (reg : G.IsRegularOfDegree 7)
    {A : Finset V} (best : ∀ T, width G T ≤ width G A) :
    Coreless G A := by
  intro U sub cU
  obtain ⟨x,hx⟩ := cU.1
  have high := (cU.2 x hx).trans (into_mono G x sub)
  have inc := erase_width G reg A (sub hx)
  have dec := best (A.erase x)
  omega
theorem minimum_exists (reg : G.IsRegularOfDegree 7) :
    ∃ A : Finset V, MinimumLegal G A := by
  classical
  obtain ⟨B,_,best⟩ := (univ : Finset (Finset V)).exists_max_image
    (width G) ⟨∅,mem_univ _⟩
  have l : Coreless G B := maximum_coreless G reg (fun T => best T (mem_univ _))
  have r : Coreless G Bᶜ := by
    apply maximum_coreless G reg
    intro T
    rw [width_compl]
    exact best T (mem_univ _)
  let choices := (univ : Finset (Finset V)).filter
    (fun A => Coreless G A ∧ Coreless G Aᶜ)
  have first : B ∈ choices := mem_filter.mpr ⟨mem_univ _,l,r⟩
  obtain ⟨A,hA,small⟩ := choices.exists_min_image (width G) ⟨B,first⟩
  exact ⟨A,(mem_filter.mp hA).2.1,(mem_filter.mp hA).2.2,
    fun T hT hC => small T (mem_filter.mpr ⟨mem_univ _,hT,hC⟩)⟩
theorem legal_nonempty [Nonempty V] (reg : G.IsRegularOfDegree 7)
    {A : Finset V} (minA : MinimumLegal G A) :
    A.Nonempty := by
  by_contra fail
  have empty := not_nonempty_iff_eq_empty.mp fail
  subst A
  have forbidden := minA.2.1
  rw [compl_empty] at forbidden
  apply forbidden univ Subset.rfl
  refine ⟨univ_nonempty,?_⟩
  intro x hx
  rw [into_eq]
  simp [SimpleGraph.card_neighborFinset_eq_degree,reg x]
theorem defect_exists [Nonempty V] (reg : G.IsRegularOfDegree 7)
    {A : Finset V} (minA : MinimumLegal G A) :
    ∃ x ∈ A, into G x A ≤ 3 := by
  by_contra! high
  apply minA.1 A Subset.rfl
  exact ⟨legal_nonempty G reg minA, fun x hx => high x hx⟩
theorem blocked (reg : G.IsRegularOfDegree 7)
    {A : Finset V} (minA : MinimumLegal G A)
    {x : V} (hx : x ∈ A) (low : into G x A ≤ 3) :
    ¬ Coreless G (insert x Aᶜ) := by
  intro supposed
  have fresh : (A.erase x)ᶜ = insert x Aᶜ := by
    ext v
    simp
  have comparison := minA.2.2 (A.erase x)
    (coreless_mono G minA.1 (erase_subset _ _)) (by rw [fresh]; exact supposed)
  have moved := erase_width G reg A hx
  omega
theorem opposite_defects (reg : G.IsRegularOfDegree 7) (exc : ¬ ∃ A, Friendly G A)
    {A : Finset V} (minA : MinimumLegal G A)
    {u v : V} (hu : u ∈ A) (hv : v ∈ Aᶜ)
    (du : into G u A ≤ 3) (dv : into G v Aᶜ ≤ 3) :
    G.Adj u v ∧ into G u A = 3 ∧ into G v Aᶜ = 3 := by
  have left := blocked G reg (minimum_compl G minA) hv dv
  rw [compl_compl] at left
  obtain ⟨U,hU,cU⟩ := core_witness G left
  obtain ⟨W,hW,cW⟩ := core_witness G (blocked G reg minA hu du)
  have dis : Disjoint A Aᶜ := disjoint_left.mpr (fun _ ha hc => mem_compl.mp hc ha)
  obtain ⟨uin,_,_,vin,edge⟩ := enlarged_cores G reg exc dis hU hW cU cW
  have upperU := (cU.2 u uin).trans (into_mono G u hU)
  have upperV := (cW.2 v vin).trans (into_mono G v hW)
  rw [into_insert G _ _ _ (mem_compl.mp hv), if_pos edge] at upperU
  rw [into_insert G _ _ _ (fun hc => mem_compl.mp hc hu), if_pos edge.symm] at upperV
  exact ⟨edge, by omega, by omega⟩
theorem own_minimum [Nonempty V] (reg : G.IsRegularOfDegree 7)
    (exc : ¬ ∃ A, Friendly G A) {A : Finset V} (minA : MinimumLegal G A)
    (u : V) (hu : u ∈ A) : 3 ≤ into G u A := by
  obtain ⟨v,hv,dv⟩ := defect_exists G reg (minimum_compl G minA)
  by_cases du : into G u A ≤ 3
  · exact (opposite_defects G reg exc minA hu hv du dv).2.1.ge
  · omega
theorem at_most_four_defects [Nonempty V] (reg : G.IsRegularOfDegree 7)
    (exc : ¬ ∃ A, Friendly G A) {A : Finset V} (minA : MinimumLegal G A) :
    (A.filter (fun u => into G u A ≤ 3)).card ≤ 4 := by
  obtain ⟨v,hv,dv⟩ := defect_exists G reg (minimum_compl G minA)
  have minV := own_minimum G reg exc (minimum_compl G minA) v hv
  have seven := degree_split G reg v A
  have sub : A.filter (fun u => into G u A ≤ 3) ⊆ A.filter (G.Adj v) := by
    intro u h
    obtain ⟨hu,du⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨hu,(opposite_defects G reg exc minA hu hv du dv).1.symm⟩
  exact (card_le_card sub).trans (show into G v A ≤ 4 by omega)
omit [Fintype V] in
theorem coreless_bound {A : Finset V} (ca : Coreless G A)
    (large : 3 ≤ A.card) : arcs G A A + 12 ≤ 6*A.card := by
  apply degenerate_bound G A large
  intro U sub neU
  by_contra! high
  exact ca U sub ⟨neU,fun x hx => high x hx⟩
theorem shore_size [Nonempty V] (reg : G.IsRegularOfDegree 7)
    (exc : ¬ ∃ A, Friendly G A) {A : Finset V} (minA : MinimumLegal G A) :
    Fintype.card V+12 ≤ 5*A.card := by
  obtain ⟨v,hv,dv⟩ := defect_exists G reg (minimum_compl G minA)
  have minV := own_minimum G reg exc (minimum_compl G minA) v hv
  have less := into_lt G Aᶜ hv
  have large : 3 ≤ Aᶜ.card := by omega
  have sparse := coreless_bound G minA.2.1 large
  have dense : 3*A.card ≤ arcs G A A := by
    calc
      _ = ∑ _v ∈ A, (3:ℕ) := by simp [Nat.mul_comm]
      _ ≤ _ := sum_le_sum (own_minimum G reg exc minA)
  have left := split_arcs G A A reg
  have right := split_arcs G Aᶜ A reg
  rw [arcs_comm G Aᶜ A] at right
  have size := card_compl A
  omega
def isolatedCost (A I : Finset V) : ℤ :=
  2*(arcs G I A:ℤ)-7*(I.card:ℤ)-(arcs G I I:ℤ)
omit [Fintype V] in
theorem left_union_arcs (B P Q : Finset V) (disjoint : Disjoint P Q) :
    arcs G (P ∪ Q) B = arcs G P B + arcs G Q B := sum_union disjoint
theorem joint_width (reg : G.IsRegularOfDegree 7)
    (A I J : Finset V) (hi : I ⊆ A) (hj : J ⊆ Aᶜ) :
    (width G ((A \ I) ∪ J):ℤ)-(width G A:ℤ) =
      isolatedCost G A I + isolatedCost G Aᶜ J + 2*(arcs G I J:ℤ) := by
  let P := A \ I
  have dis : Disjoint P I := disjoint_left.mpr (fun _ h => (mem_sdiff.mp h).2)
  have ds : Disjoint P J := by
    apply disjoint_left.mpr
    intro v hv hJ
    exact mem_compl.mp (hj hJ) (mem_sdiff.mp hv).1
  have parts : P ∪ I = A := by
    ext v
    constructor
    · intro h
      rcases mem_union.mp h with hp | i
      · exact (mem_sdiff.mp hp).1
      · exact hi i
    · intro h
      by_cases i : v ∈ I
      · exact mem_union.mpr (Or.inr i)
      · exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨h,i⟩))
  have size := card_union_of_disjoint dis
  have size' := card_union_of_disjoint ds
  have left := union_arcs G P I dis
  have right := union_arcs G P J ds
  have incoming := left_union_arcs G I P I dis
  have outgoing := left_union_arcs G J P I dis
  rw [parts] at size left incoming outgoing
  rw [arcs_comm G A I] at incoming
  rw [arcs_comm G A J] at outgoing
  have split := split_arcs G J A reg
  have before := split_arcs G A A reg
  have after := split_arcs G (P ∪ J) (P ∪ J) reg
  change (width G (P ∪ J):ℤ)-(width G A:ℤ) = _
  unfold width isolatedCost
  omega
theorem legal_contacts_graph (reg : G.IsRegularOfDegree 7)
    (A I J : Finset V) (hi : I ⊆ A) (hj : J ⊆ Aᶜ)
    (minA : MinimumLegal G A)
    (after : Coreless G ((A \ I) ∪ J))
    (opposite : Coreless G ((A \ I) ∪ J)ᶜ)
    (di dj : ℤ)
    (peelI : isolatedCost G A I = -(I.card:ℤ)-2*di)
    (peelJ : isolatedCost G Aᶜ J = -(J.card:ℤ)-2*dj) :
    (I.card:ℤ)+J.card+2*di+2*dj ≤ 2*(arcs G I J:ℤ) := by
  have legal := minA.2.2 _ after opposite
  have delta := joint_width G reg A I J hi hj
  omega
def degreeWeight (A P : Finset V) : ℤ :=
  (arcs G P A:ℤ)-4*(P.card:ℤ)
theorem friendly_from_legal_prefixes (reg : G.IsRegularOfDegree 7)
    (A P Q : Finset V) (hp : P ⊆ A) (hq : Q ⊆ Aᶜ)
    (minA : MinimumLegal G A)
    (after : Coreless G ((A \ P) ∪ Q))
    (opposite : Coreless G ((A \ P) ∪ Q)ᶜ)
    (large : 3 ≤ P.card+Q.card)
    (small : 4*(P.card+Q.card) < Fintype.card V+12)
    (weights : 3*((P.card:ℤ)+Q.card) <
      2*(degreeWeight G A P+degreeWeight G Aᶜ Q)+12)
    (peelP : 2*((P.card:ℤ)+degreeWeight G A P) ≤ (arcs G P P:ℤ))
    (peelQ : 2*((Q.card:ℤ)+degreeWeight G Aᶜ Q) ≤ (arcs G Q Q:ℤ)) :
    ∃ S : Finset V, Friendly G S := by
  have dis : Disjoint P Q :=
    disjoint_left.mpr (fun _ p q => mem_compl.mp (hq q) (hp p))
  have legal := minA.2.2 _ after opposite
  have delta := joint_width G reg A P Q hp hq
  apply friendly_from_prefixes G reg P Q dis large small
    (degreeWeight G A P) (degreeWeight G Aᶜ Q) 0 0 weights
  · simpa using peelP
  · simpa using peelQ
  · unfold isolatedCost at delta
    unfold degreeWeight at peelP peelQ
    omega
  · omega
end LegalCuts
end DegreeSevenIntervals
end

-- SevenMoves
section
namespace DegreeSevenIntervals
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]
def PrefixChain (A : Finset V) (P : ℕ → Finset V) (a : ℕ) : Prop :=
  P 0 = ∅ ∧ ∀ i, i < a → ∃ u ∈ A, u ∉ P i ∧ P (i+1) = insert u (P i)
section Chains
omit [Fintype V]
variable {A : Finset V} {P : ℕ → Finset V} {a : ℕ}
theorem PrefixChain.subset (hp : PrefixChain A P a) {i : ℕ} (hi : i ≤ a) :
    P i ⊆ A := by
  induction i with
  | zero => rw [hp.1]; exact empty_subset _
  | succ i ih =>
    obtain ⟨v, hv, _, he⟩ := hp.2 i hi
    rw [he]
    exact insert_subset hv (ih (by omega))
theorem PrefixChain.card (hp : PrefixChain A P a) {i : ℕ} (hi : i ≤ a) :
    (P i).card = i := by
  induction i with
  | zero => rw [hp.1]; exact card_empty
  | succ i ih =>
    obtain ⟨v, _, hv, he⟩ := hp.2 i hi
    rw [he, card_insert_of_notMem hv, ih (by omega)]
theorem PrefixChain.mono (hp : PrefixChain A P a) {i j : ℕ} (hi : i ≤ j) (hj : j ≤ a) :
    P i ⊆ P j := by
  induction j with
  | zero =>
    obtain rfl : i = 0 := by omega
    exact Subset.rfl
  | succ j ih =>
    by_cases h : i = j+1
    · subst i; exact Subset.rfl
    obtain ⟨v, _, _, he⟩ := hp.2 j hj
    rw [he]
    exact (ih (by omega) (by omega)).trans (subset_insert _ _)
theorem PrefixChain.truncate (hp : PrefixChain A P a) {i : ℕ} (hi : i ≤ a) :
    PrefixChain A P i :=
  ⟨hp.1, fun j hj => hp.2 j (lt_of_lt_of_le hj hi)⟩
end Chains
variable (G : SimpleGraph V) [DecidableRel G.Adj]
theorem interleave_step (reg : G.IsRegularOfDegree 7) (exc : ¬ ∃ S, Friendly G S)
    {A : Finset V} {P Q : ℕ → Finset V} {a b : ℕ}
    (hp : PrefixChain A P a) (hq : PrefixChain Aᶜ Q b)
    {i j : ℕ} (hi : i < a) (hj : j < b)
    (cl : Coreless G ((A \ P i) ∪ Q j)) (cr : Coreless G ((A \ P i) ∪ Q j)ᶜ) :
    ∃ x y, i ≤ x ∧ x ≤ i+1 ∧ j ≤ y ∧ y ≤ j+1 ∧ i+j < x+y ∧
      Coreless G ((A \ P x) ∪ Q y) ∧ Coreless G ((A \ P x) ∪ Q y)ᶜ := by
  obtain ⟨u, ua, un, pu⟩ := hp.2 i hi
  obtain ⟨v, vb, vn, qv⟩ := hq.2 j hj
  let L := (A \ P i) ∪ Q j
  have hv : v ∈ Lᶜ := by
    apply mem_compl.mpr
    intro h
    rcases mem_union.mp h with h | h
    · exact mem_compl.mp vb (mem_sdiff.mp h).1
    · exact vn h
  have hu : u ∈ L := mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨ua, un⟩))
  have du : u ∉ Q j := fun h => mem_compl.mp (hq.subset hj.le h) ua
  have up : (A \ P (i+1)) ∪ Q j = L.erase u := by
    rw [pu]
    ext z
    by_cases he : z = u
    · subst z; simp [du]
    · simp [L, he]
  have add (x : ℕ) : (A \ P x) ∪ Q (j+1) = insert v ((A \ P x) ∪ Q j) := by
    rw [qv]
    ext z
    by_cases he : z = v
    · subst z; simp
    · simp [he]
  have revU : (L.erase u)ᶜ = insert u Lᶜ := by
    ext z
    by_cases he : z = u
    · subst z; simp
    · simp [he]
  have revV : (insert v L)ᶜ = Lᶜ.erase v := by
    ext z
    by_cases he : z = v
    · subst z; simp
    · simp [he]
  have ne : u ≠ v := fun h => mem_compl.mp vb (h ▸ ua)
  have revUV : (insert v (L.erase u))ᶜ = insert u (Lᶜ.erase v) := by
    ext z
    by_cases he : z = u
    · subst z; simp [ne]
    · by_cases he' : z = v
      · subst z; simp [Ne.symm ne]
      · simp [he, he']
  have dis : Disjoint L Lᶜ := disjoint_left.mpr (fun _ h hc => mem_compl.mp hc h)
  rcases legal_heads G reg exc dis cl cr hu hv with r | r | r
  · refine ⟨i+1, j, by omega, by omega, by omega, by omega, by omega, ?_⟩
    rw [up, revU]
    exact r
  · refine ⟨i, j+1, by omega, by omega, by omega, by omega, by omega, ?_⟩
    rw [add]
    change Coreless G (insert v L) ∧ Coreless G (insert v L)ᶜ
    rw [revV]
    exact r
  · refine ⟨i+1, j+1, by omega, by omega, by omega, by omega, by omega, ?_⟩
    rw [add, up, revUV]
    exact ⟨r.1, r.2.1⟩
theorem interleave_until (reg : G.IsRegularOfDegree 7) (exc : ¬ ∃ S, Friendly G S)
    {A : Finset V} {P Q : ℕ → Finset V} {a b : ℕ}
    (ca : Coreless G A) (cb : Coreless G Aᶜ)
    (hp : PrefixChain A P a) (hq : PrefixChain Aᶜ Q b)
    (stop : ℕ → ℕ → Prop) (start : ¬ stop 0 0)
    (doneA : ∀ j, j ≤ b → stop a j) (doneB : ∀ i, i ≤ a → stop i b) :
    ∃ i j x y, x ≤ a ∧ y ≤ b ∧ i ≤ x ∧ x ≤ i+1 ∧ j ≤ y ∧ y ≤ j+1 ∧
       i+j < x+y ∧ ¬ stop i j ∧ stop x y ∧
       Coreless G ((A \ P i) ∪ Q j) ∧ Coreless G ((A \ P i) ∪ Q j)ᶜ ∧
       Coreless G ((A \ P x) ∪ Q y) ∧ Coreless G ((A \ P x) ∪ Q y)ᶜ := by
  by_contra bad
  have reach (k : ℕ) : ∃ i j, i ≤ a ∧ j ≤ b ∧ k ≤ i+j ∧ ¬ stop i j ∧
      Coreless G ((A \ P i) ∪ Q j) ∧ Coreless G ((A \ P i) ∪ Q j)ᶜ := by
    induction k with
    | zero =>
      refine ⟨0, 0, by omega, by omega, by omega, start, ?_⟩
      simpa [hp.1, hq.1] using And.intro ca cb
    | succ k ih =>
      obtain ⟨i,j,hi,hj,hk,hstop,cl,cr⟩ := ih
      have hia : i < a := lt_of_le_of_ne hi (by
        intro e
        subst i
        exact hstop (doneA j hj))
      have hjb : j < b := lt_of_le_of_ne hj (by
        intro e
        subst j
        exact hstop (doneB i hi))
      obtain ⟨x,y,hix,hxi,hjy,hyj,hs,cl',cr'⟩ :=
        interleave_step G reg exc hp hq hia hjb cl cr
      refine ⟨x,y,by omega,by omega,by omega,?_,cl',cr'⟩
      intro halt
      exact bad ⟨i,j,x,y,by omega,by omega,hix,hxi,hjy,hyj,hs,hstop,halt,cl,cr,cl',cr'⟩
  obtain ⟨i,j,hi,hj,hk,_⟩ := reach (a+b+1)
  omega
theorem interleave_end (reg : G.IsRegularOfDegree 7) (exc : ¬ ∃ S, Friendly G S)
    {A : Finset V} {P Q : ℕ → Finset V} {a b : ℕ}
    (ca : Coreless G A) (cb : Coreless G Aᶜ)
    (hp : PrefixChain A P a) (hq : PrefixChain Aᶜ Q b) :
    ∃ i j, i ≤ a ∧ j ≤ b ∧ (i=a ∨ j=b) ∧
      Coreless G ((A \ P i) ∪ Q j) ∧ Coreless G ((A \ P i) ∪ Q j)ᶜ := by
  by_cases hz : 0 = a ∨ 0 = b
  · refine ⟨0, 0, by omega, by omega, hz, ?_⟩
    simpa [hp.1, hq.1] using And.intro ca cb
  obtain ⟨_,_,i,j,hi,hj,_,_,_,_,_,_,stop,_,_,cl,cr⟩ :=
    interleave_until G reg exc ca cb hp hq (fun x y => x=a ∨ y=b) hz
      (fun _ _ => Or.inl rfl) (fun _ _ => Or.inr rfl)
  exact ⟨i,j,hi,hj,stop,cl,cr⟩
theorem interleave_size (reg : G.IsRegularOfDegree 7) (exc : ¬ ∃ S, Friendly G S)
    {A : Finset V} {P Q : ℕ → Finset V} {a b : ℕ}
    (ca : Coreless G A) (cb : Coreless G Aᶜ)
    (hp : PrefixChain A P a) (hq : PrefixChain Aᶜ Q b)
    (u : ℕ) (ha : u ≤ a) (hb : u ≤ b) :
    ∃ i j, i ≤ a ∧ j ≤ b ∧ u ≤ i+j ∧ i+j ≤ u+1 ∧
      Coreless G ((A \ P i) ∪ Q j) ∧ Coreless G ((A \ P i) ∪ Q j)ᶜ := by
  by_cases hz : u = 0
  · refine ⟨0, 0, by omega, by omega, by omega, by omega, ?_⟩
    simpa [hp.1, hq.1] using And.intro ca cb
  obtain ⟨x,y,i,j,hi,hj,hxi,hix,hyj,hjy,_,first,stop,_,_,cl,cr⟩ :=
    interleave_until G reg exc ca cb hp hq (fun x y => u ≤ x+y) (by omega)
      (fun _ _ => by omega) (fun _ _ => by omega)
  exact ⟨i,j,hi,hj,stop,by omega,cl,cr⟩
theorem required_peak (reg : G.IsRegularOfDegree 7) (exc : ¬ ∃ S, Friendly G S)
    {A : Finset V} {P Q : ℕ → Finset V} {a b : ℕ}
    (minA : MinimumLegal G A)
    (hp : PrefixChain A P a) (hq : PrefixChain Aᶜ Q b)
    (peel : ∀ j, j ≤ b → isolatedCost G Aᶜ (Q j) ≤ -(j:ℤ))
    (negative : isolatedCost G A (P a) + 2*(arcs G (P a) (Q b):ℤ) < 0) :
    ∃ i ≤ a, (b:ℤ) ≤ isolatedCost G A (P i) + 2*(arcs G (P i) (Q b):ℤ) := by
  obtain ⟨i,j,hi,hj,hend,cl,cr⟩ :=
    interleave_end G reg exc minA.1 minA.2.1 hp hq
  have legal := minA.2.2 _ cl cr
  have eq := joint_width G reg A (P i) (Q j) (hp.subset hi) (hq.subset hj)
  have dec := peel j hj
  have mono : arcs G (P i) (Q j) ≤ arcs G (P i) (Q b) := by
    unfold arcs
    exact sum_le_sum (fun x _ => into_mono G x (hq.mono hj le_rfl))
  have temp : (j:ℤ) ≤ isolatedCost G A (P i) + 2*(arcs G (P i) (Q b):ℤ) := by omega
  rcases hend with h | h
  · subst i
    omega
  · subst j
    exact ⟨i,hi,temp⟩
theorem contact_capacity (reg : G.IsRegularOfDegree 7)
    {A P Q : Finset V} (hp : P ⊆ A) :
    (arcs G P Q:ℤ) ≤ 3*(Q.card:ℤ) - degreeWeight G Aᶜ Q := by
  have mono : arcs G Q P ≤ arcs G Q A := by
    unfold arcs
    exact sum_le_sum (fun x _ => into_mono G x hp)
  have sum := split_arcs G Q A reg
  rw [arcs_comm G P Q]
  unfold degreeWeight
  omega
theorem low_peak_obstruction (reg : G.IsRegularOfDegree 7) (exc : ¬ ∃ S, Friendly G S)
    {A : Finset V} {P Q : ℕ → Finset V} {a b : ℕ}
    (minA : MinimumLegal G A)
    (hp : PrefixChain A P a) (hq : PrefixChain Aᶜ Q b)
    (peel : ∀ j, j ≤ b → isolatedCost G Aᶜ (Q j) ≤ -(j:ℤ))
    (low : ∀ i, i ≤ a → isolatedCost G A (P i) + 2*(arcs G (P i) (Q b):ℤ) < (b:ℤ)) :
    0 ≤ isolatedCost G A (P a) + 2*(arcs G (P a) (Q b):ℤ) := by
  by_contra! hneg
  obtain ⟨i,hi,cost⟩ := required_peak G reg exc minA hp hq peel hneg
  exact (low i hi).not_ge cost
theorem low_peak_capacity (reg : G.IsRegularOfDegree 7) (exc : ¬ ∃ S, Friendly G S)
    {A : Finset V} {P Q : ℕ → Finset V} {a b : ℕ}
    (minA : MinimumLegal G A)
    (hp : PrefixChain A P a) (hq : PrefixChain Aᶜ Q b)
    (peel : ∀ j, j ≤ b → isolatedCost G Aᶜ (Q j) ≤ -(j:ℤ))
    (low : ∀ i, i ≤ a → isolatedCost G A (P i) + 2*(arcs G (P i) (Q b):ℤ) < (b:ℤ)) :
    -(isolatedCost G A (P a)) ≤ 2*(3*(b:ℤ)-degreeWeight G Aᶜ (Q b)) := by
  have ob := low_peak_obstruction G reg exc minA hp hq peel low
  have cap := contact_capacity G reg (Q := Q b) (hp.subset (le_refl a))
  rw [hq.card (le_refl b)] at cap
  omega
theorem legal_prefix_balance (reg : G.IsRegularOfDegree 7)
    {A P Q : Finset V} (hp : P ⊆ A) (hq : Q ⊆ Aᶜ)
    (minA : MinimumLegal G A)
    (cl : Coreless G ((A \ P) ∪ Q)) (cr : Coreless G ((A \ P) ∪ Q)ᶜ)
    (peelP : isolatedCost G A P ≤ -(P.card:ℤ))
    (peelQ : isolatedCost G Aᶜ Q ≤ -(Q.card:ℤ)) :
    (P.card:ℤ) + Q.card ≤ 2*(arcs G P Q:ℤ) ∧
    (P.card:ℤ) ≤ 5*(Q.card:ℤ) - 2*degreeWeight G Aᶜ Q ∧
    (Q.card:ℤ) ≤ 5*(P.card:ℤ) - 2*degreeWeight G A P := by
  have left := contact_capacity G reg (Q := Q) hp
  have right := contact_capacity G reg (Q := P) hq
  rw [compl_compl, arcs_comm G Q P] at right
  have legal := minA.2.2 _ cl cr
  have eq := joint_width G reg A P Q hp hq
  omega
theorem legal_prefix_lengths (reg : G.IsRegularOfDegree 7)
    {A P Q : Finset V} (hp : P ⊆ A) (hq : Q ⊆ Aᶜ)
    (minA : MinimumLegal G A)
    (cl : Coreless G ((A \ P) ∪ Q)) (cr : Coreless G ((A \ P) ∪ Q)ᶜ)
    (peelP : isolatedCost G A P ≤ -(P.card:ℤ))
    (peelQ : isolatedCost G Aᶜ Q ≤ -(Q.card:ℤ)) :
    P.card + Q.card ≤ 14*P.card ∧ P.card + Q.card ≤ 14*Q.card := by
  have both := (legal_prefix_balance G reg hp hq minA cl cr peelP peelQ).1
  have left := split_arcs G P Q reg
  have right := split_arcs G Q P reg
  rw [arcs_comm G Q P] at right
  omega
end DegreeSevenIntervals
end

-- SevenPeel
section
namespace DegreeSevenIntervals
open Finset
variable {V : Type} [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
theorem peeling_step_cost {A S : Finset V} (hS : S ⊆ A)
    {v : V} (hv : v ∉ S) :
    isolatedCost G A (insert v S) =
      isolatedCost G A S + 2 * (into G v (A \ S) : ℤ) - 7 := by
  have split : into G v A = into G v (A \ S) + into G v S := by
    have hdis : Disjoint ((A \ S).filter (G.Adj v)) (S.filter (G.Adj v)) := by
      apply disjoint_left.mpr
      intro z hz hz'
      exact (mem_sdiff.mp (mem_filter.mp hz).1).2 (mem_filter.mp hz').1
    unfold into
    rw [← card_union_of_disjoint hdis, ← filter_union, sdiff_union_of_subset hS]
  have outer : arcs G (insert v S) A = into G v A + arcs G S A :=
    sum_insert hv
  have inner := erase_arcs G (insert v S) (mem_insert_self v S)
  rw [erase_insert hv, into_insert G v v S hv] at inner
  simp only [SimpleGraph.irrefl, if_false, Nat.add_zero] at inner
  unfold isolatedCost
  rw [outer, inner, card_insert_of_notMem hv]
  omega
theorem peeling_prefixes_strong (A : Finset V) (ca : Coreless G A) :
    ∃ P : ℕ → Finset V, P 0 = ∅ ∧
      (∀ i : ℕ, i < A.card → ∃ v ∈ A, v ∉ P i ∧ P (i+1) = insert v (P i) ∧
        into G v (A \ P i) ≤ 3) ∧
      ∀ i : ℕ, i ≤ A.card → P i ⊆ A ∧ (P i).card = i ∧
        isolatedCost G A (P i) ≤ -(i : ℤ) := by
  classical
  have advance (S : Finset V) :
      ∃ T : Finset V, S.card < A.card →
        ∃ v ∈ A, v ∉ S ∧ T = insert v S ∧ into G v (A \ S) ≤ 3 := by
    by_cases lt : S.card < A.card
    · have ne : (A \ S).Nonempty := by
        apply sdiff_nonempty.mpr
        exact fun sub => (Nat.not_le_of_lt lt) (card_le_card sub)
      have low : ∃ v ∈ A \ S, into G v (A \ S) ≤ 3 := by
        by_contra! high
        exact ca (A \ S) sdiff_subset ⟨ne, fun x hx => high x hx⟩
      obtain ⟨v, hv, hd⟩ := low
      exact ⟨insert v S, fun _ => ⟨v, (mem_sdiff.mp hv).1, (mem_sdiff.mp hv).2, rfl, hd⟩⟩
    · exact ⟨S, fun h => (lt h).elim⟩
  choose next hnext using advance
  let P : ℕ → Finset V := Nat.rec ∅ (fun _ S => next S)
  have step (i : ℕ) (lt : (P i).card < A.card) :
      ∃ v ∈ A, v ∉ P i ∧ P (i+1) = insert v (P i) ∧ into G v (A \ P i) ≤ 3 :=
    hnext (P i) lt
  have bounds (i : ℕ) (small : i ≤ A.card) :
      P i ⊆ A ∧ (P i).card = i ∧ isolatedCost G A (P i) ≤ -(i : ℤ) := by
    induction i with
    | zero =>
      change (∅ : Finset V) ⊆ A ∧ (∅ : Finset V).card = 0 ∧
        isolatedCost G A ∅ ≤ -((0 : ℕ) : ℤ)
      simp [isolatedCost, arcs]
    | succ i ih =>
      obtain ⟨sub, size, cost⟩ := ih (by omega)
      obtain ⟨v, hv, fresh, eq, low⟩ := step i (by omega)
      rw [eq, card_insert_of_notMem fresh, peeling_step_cost G sub fresh]
      exact ⟨insert_subset hv sub, by omega, by omega⟩
  refine ⟨P, rfl, ?_, bounds⟩
  intro i lt
  have eq := (bounds i lt.le).2.1
  exact step i (by omega)
theorem peeling_prefixes (A : Finset V) (ca : Coreless G A) :
    ∃ P : ℕ → Finset V, P 0 = ∅ ∧
      (∀ i : ℕ, i < A.card → ∃ v ∈ A, v ∉ P i ∧ P (i+1) = insert v (P i)) ∧
      ∀ i : ℕ, i ≤ A.card → isolatedCost G A (P i) ≤ -(i : ℤ) := by
  obtain ⟨P, start, step, bounds⟩ := peeling_prefixes_strong G A ca
  refine ⟨P, start, ?_, fun i hi => (bounds i hi).2.2⟩
  intro i hi
  obtain ⟨v, hv, fresh, eq, _⟩ := step i hi
  exact ⟨v, hv, fresh, eq⟩
section Defects
variable [Fintype V] [Nonempty V]
theorem uniform_weight_floor (reg : G.IsRegularOfDegree 7)
    (exc : ¬ ∃ S, Friendly G S) {A P : Finset V}
    (minA : MinimumLegal G A) (hp : P ⊆ A) :
    -4 ≤ degreeWeight G A P := by
  have bad : (P.filter (fun v => into G v A ≤ 3)).card ≤ 4 := by
    apply le_trans _ (at_most_four_defects G reg exc minA)
    exact card_le_card (filter_subset_filter _ hp)
  have total : 4 * P.card ≤ arcs G P A + (P.filter (fun v => into G v A ≤ 3)).card := by
    calc
      _ = ∑ _v ∈ P, (4 : ℕ) := by simp [Nat.mul_comm]
      _ ≤ ∑ v ∈ P, (into G v A + if into G v A ≤ 3 then 1 else 0) := by
        apply sum_le_sum
        intro v hv
        have := own_minimum G reg exc minA v (hp hv)
        split <;> omega
      _ = _ := by simp [arcs, sum_add_distrib]
  unfold degreeWeight
  omega
theorem cross_cap (reg : G.IsRegularOfDegree 7)
    (exc : ¬ ∃ S, Friendly G S) {A P Q : Finset V}
    (minA : MinimumLegal G A) (hp : P ⊆ A) (hq : Q ⊆ Aᶜ) :
    arcs G P Q ≤ 3 * P.card + 4 := by
  have floor := uniform_weight_floor G reg exc minA hp
  have split := split_arcs G P A reg
  have subset : arcs G P Q ≤ arcs G P Aᶜ :=
    sum_le_sum (fun v _ => into_mono G v hq)
  unfold degreeWeight at floor
  omega
end Defects
section Deficiency
def prefixDeficit (A P : Finset V) : ℤ :=
  (arcs G P P : ℤ) / 2 - (P.card : ℤ) - degreeWeight G A P
omit [DecidableEq V] in
theorem twice_internal_half (S : Finset V) :
    2 * ((arcs G S S : ℤ) / 2) = (arcs G S S : ℤ) := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : S.Nonempty
    · obtain ⟨v, hv⟩ := h
      have even := ih (S.erase v) (erase_ssubset hv)
      rw [erase_arcs G S hv]
      omega
    · rw [not_nonempty_iff_eq_empty.mp h]
      simp [arcs]
omit [DecidableEq V] in
theorem prefix_arcs_exact (A P : Finset V) :
    (arcs G P P : ℤ) =
      2 * ((P.card : ℤ) + degreeWeight G A P + prefixDeficit G A P) := by
  have even := twice_internal_half G P
  unfold prefixDeficit
  omega
omit [DecidableEq V] in
theorem prefix_cost_exact (A P : Finset V) :
    isolatedCost G A P = -(P.card : ℤ) - 2 * prefixDeficit G A P := by
  have eq := prefix_arcs_exact G A P
  unfold isolatedCost
  unfold degreeWeight at eq
  omega
omit [DecidableEq V] in
theorem prefix_deficit_nonneg {A P : Finset V}
    (peel : isolatedCost G A P ≤ -(P.card : ℤ)) :
    0 ≤ prefixDeficit G A P := by
  have eq := prefix_cost_exact G A P
  omega
theorem prefix_deficit_step {A P : Finset V} (hp : P ⊆ A)
    {v : V} (fresh : v ∉ P) :
    prefixDeficit G A (insert v P) =
      prefixDeficit G A P + 3 - (into G v (A \ P) : ℤ) := by
  have before := prefix_cost_exact G A P
  have after := prefix_cost_exact G A (insert v P)
  rw [card_insert_of_notMem fresh, peeling_step_cost G hp fresh] at after
  omega
theorem prefix_boundary_graph {A P Y : Finset V} (hp : P ⊆ A)
    (hy : Y ⊆ A \ P) :
    (arcs G P Y : ℤ) ≤ 2 * (P.card : ℤ) - degreeWeight G A P -
      2 * prefixDeficit G A P := by
  have bound : arcs G P Y ≤ arcs G P (A \ P) :=
    sum_le_sum (fun v _ => into_mono G v hy)
  have dis : Disjoint (A \ P) P := by
    exact disjoint_left.mpr (fun _ hx => (mem_sdiff.mp hx).2)
  have split := left_union_arcs G P (A \ P) P dis
  rw [sdiff_union_of_subset hp, arcs_comm G A P, arcs_comm G (A \ P) P] at split
  have internal := prefix_arcs_exact G A P
  unfold degreeWeight at internal ⊢
  omega
theorem prefix_degree_graph {A P : Finset V} (hp : P ⊆ A) :
    2 * prefixDeficit G A P + degreeWeight G A P ≤ 2 * (P.card : ℤ) := by
  have bound := prefix_boundary_graph G hp (Subset.rfl : A \ P ⊆ A \ P)
  omega
theorem interval_identities_graph (A : Finset V)
    {P T : Finset V} (hp : P ⊆ T) (Q : Finset V) :
    let Y := T \ P
    isolatedCost G A Y + 2 * (arcs G Y Q : ℤ) =
      -(T.card : ℤ) + (P.card : ℤ) - 2 * prefixDeficit G A T +
        2 * prefixDeficit G A P + 2 * (arcs G P Y : ℤ) + 2 * (arcs G Y Q : ℤ) ∧
    (arcs G Y Y : ℤ) / 2 - (Y.card : ℤ) =
      degreeWeight G A T + prefixDeficit G A T - degreeWeight G A P -
        prefixDeficit G A P - (arcs G P Y : ℤ) := by
  dsimp only
  have dis : Disjoint (T \ P) P := disjoint_left.mpr (fun _ hx => (mem_sdiff.mp hx).2)
  have split := union_arcs G (T \ P) P dis
  have outward := left_union_arcs G A (T \ P) P dis
  have card := card_union_of_disjoint dis
  rw [sdiff_union_of_subset hp, arcs_comm G (T \ P) P] at split
  rw [sdiff_union_of_subset hp] at outward card
  have left := prefix_arcs_exact G A P
  have right := prefix_arcs_exact G A T
  have even := twice_internal_half G (T \ P)
  unfold degreeWeight at left right ⊢
  unfold isolatedCost
  constructor <;> omega
variable [Fintype V]
theorem weight_cross_bound (reg : G.IsRegularOfDegree 7)
    {A P Q : Finset V} (hq : Q ⊆ Aᶜ) :
    (arcs G P Q : ℤ) ≤ 3 * (P.card : ℤ) - degreeWeight G A P := by
  have subset : arcs G P Q ≤ arcs G P Aᶜ :=
    sum_le_sum (fun v _ => into_mono G v hq)
  have split := split_arcs G P A reg
  unfold degreeWeight
  omega
theorem interval_cross_graph (reg : G.IsRegularOfDegree 7)
    {A P T : Finset V} (hp : P ⊆ T) (ht : T ⊆ A) (Q : Finset V) :
    (arcs G (T \ P) Q : ℤ) + (arcs G P Q : ℤ) ≤
      3 * (Q.card : ℤ) - degreeWeight G Aᶜ Q := by
  have dis : Disjoint (T \ P) P := disjoint_left.mpr (fun _ hx => (mem_sdiff.mp hx).2)
  have split := left_union_arcs G Q (T \ P) P dis
  rw [sdiff_union_of_subset hp, arcs_comm G T Q] at split
  have bound := weight_cross_bound G reg (P := Q) (A := Aᶜ)
    (show T ⊆ Aᶜᶜ by simpa using ht)
  omega
end Deficiency
end DegreeSevenIntervals
end

-- SevenEnd
section
namespace DegreeSevenTarget
def IsFriendlyPartition {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A : Finset V) : Prop :=
  A.Nonempty ∧ Aᶜ.Nonempty ∧ ∀ v,
    ((G.neighborFinset v).filter (fun w => (w ∈ A ↔ v ∈ A))).card ≥
      ((G.neighborFinset v).filter (fun w => ¬ (w ∈ A ↔ v ∈ A))).card
end DegreeSevenTarget
namespace DegreeSevenIntervals
open Finset DegreeSevenTarget
section Graph
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
theorem official_iff (reg : G.IsRegularOfDegree 7) (A : Finset V) :
    IsFriendlyPartition G A ↔ Friendly G A := by
  have h (v : V) := degree_split G reg v A
  simp only [into_eq, mem_compl] at h
  constructor
  · rintro ⟨ha, hb, ok⟩
    refine ⟨⟨ha, ?_⟩, ⟨hb, ?_⟩⟩
    · intro v hv
      have p := ok v
      simp only [hv, iff_true] at p
      rw [into_eq]
      specialize h v
      omega
    · intro v hv
      have p := ok v
      simp only [mem_compl] at hv
      simp only [hv, iff_false, not_not] at p
      simp only [into_eq, mem_compl]
      specialize h v
      omega
  · rintro ⟨⟨ha, da⟩, ⟨hb, db⟩⟩
    refine ⟨ha, hb, ?_⟩
    intro v
    specialize h v
    by_cases hv : v ∈ A
    · specialize da v hv
      rw [into_eq] at da
      simp only [hv, iff_true]
      omega
    · specialize db v (mem_compl.mpr hv)
      simp only [into_eq, mem_compl] at db
      simp only [hv, iff_false, not_not]
      omega
def Peels (A : Finset V) (P : ℕ → Finset V) : Prop :=
  PrefixChain A P A.card ∧ ∀ i, i ≤ A.card → isolatedCost G A (P i) ≤ -(i:ℤ)
end Graph
end DegreeSevenIntervals
end

-- SevenCross
section
namespace DegreeSevenIntervals
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
theorem interleave_linear (reg : G.IsRegularOfDegree 7) (exc : ¬ ∃ S, Friendly G S)
    {A : Finset V} {P Q : ℕ → Finset V} {a b : ℕ}
    (ca : Coreless G A) (cb : Coreless G Aᶜ)
    (hp : PrefixChain A P a) (hq : PrefixChain Aᶜ Q b)
    (p q c : ℚ) (pp : 0 ≤ p) (pq : 0 ≤ q) (pos : 0 < c)
    (ha : c ≤ p*a) (hb : c ≤ q*b) :
    ∃ x y, x ≤ a ∧ y ≤ b ∧
      Coreless G ((A \ P x) ∪ Q y) ∧ Coreless G ((A \ P x) ∪ Q y)ᶜ ∧
      c ≤ p*x+q*y ∧ p*x+q*y < c+(p+q) := by
  let stop : ℕ → ℕ → Prop := fun x y => c ≤ p*x + q*y
  have start : ¬ stop 0 0 := by simpa [stop] using pos
  have doneA : ∀ j, j ≤ b → stop a j := by
    intro j _
    exact le_trans ha (le_add_of_nonneg_right (mul_nonneg pq (Nat.cast_nonneg j)))
  have doneB : ∀ i, i ≤ a → stop i b := by
    intro i _
    exact le_trans hb (le_add_of_nonneg_left (mul_nonneg pp (Nat.cast_nonneg i)))
  obtain ⟨i,j,x,y,hx,hy,_,hxi,_,hyj,_,first,last,_,_,cl,cr⟩ :=
    interleave_until G reg exc ca cb hp hq stop start doneA doneB
  refine ⟨x,y,hx,hy,cl,cr,last,?_⟩
  have fi : p*(i:ℚ)+q*j < c := lt_of_not_ge first
  have rxi : (x:ℚ) ≤ (i:ℚ)+1 := by exact_mod_cast hxi
  have ryj : (y:ℚ) ≤ (j:ℚ)+1 := by exact_mod_cast hyj
  have pi := mul_le_mul_of_nonneg_left rxi pp
  have qj := mul_le_mul_of_nonneg_left ryj pq
  linarith only [fi,pi,qj]
theorem crossing_ratios (reg : G.IsRegularOfDegree 7)
    {A : Finset V} {P Q : ℕ → Finset V} {a b x y : ℕ}
    (minA : MinimumLegal G A)
    (hp : PrefixChain A P a) (hq : PrefixChain Aᶜ Q b)
    (hx : x ≤ a) (hy : y ≤ b)
    (cl : Coreless G ((A \ P x) ∪ Q y)) (cr : Coreless G ((A \ P x) ∪ Q y)ᶜ)
    (peelP : isolatedCost G A (P x) ≤ -(x:ℤ))
    (peelQ : isolatedCost G Aᶜ (Q y) ≤ -(y:ℤ))
    (m ε : ℚ)
    (oldP : m*x-ε ≤ (degreeWeight G A (P x):ℚ))
    (oldQ : m*y-ε ≤ (degreeWeight G Aᶜ (Q y):ℚ)) :
    (x:ℚ) ≤ (5-2*m)*y+2*ε ∧ (y:ℚ) ≤ (5-2*m)*x+2*ε := by
  have px : isolatedCost G A (P x) ≤ -((P x).card:ℤ) := by rw [hp.card hx]; exact peelP
  have qy : isolatedCost G Aᶜ (Q y) ≤ -((Q y).card:ℤ) := by rw [hq.card hy]; exact peelQ
  obtain ⟨_,xy,yx⟩ := legal_prefix_balance G reg (hp.subset hx) (hq.subset hy) minA cl cr px qy
  rw [hp.card hx, hq.card hy] at xy yx
  have xy' : (x:ℚ) ≤ 5*(y:ℚ)-2*(degreeWeight G Aᶜ (Q y):ℚ) := by exact_mod_cast xy
  have yx' : (y:ℚ) ≤ 5*(x:ℚ)-2*(degreeWeight G A (P x):ℚ) := by exact_mod_cast yx
  constructor
  · linarith only [xy',oldQ]
  · linarith only [yx',oldP]
theorem density_crossing (reg : G.IsRegularOfDegree 7) (exc : ¬ ∃ S, Friendly G S)
    {A : Finset V} {P Q : ℕ → Finset V} {t : ℕ}
    (minA : MinimumLegal G A)
    (hp : PrefixChain A P t) (hq : PrefixChain Aᶜ Q t)
    (peelP : ∀ i, i ≤ t → isolatedCost G A (P i) ≤ -(i:ℤ))
    (peelQ : ∀ j, j ≤ t → isolatedCost G Aᶜ (Q j) ≤ -(j:ℤ))
    (m M rho ε : ℚ)
    (oldP : ∀ i, i ≤ t → m*i-ε ≤ (degreeWeight G A (P i):ℚ))
    (oldQ : ∀ j, j ≤ t → m*j-ε ≤ (degreeWeight G Aᶜ (Q j):ℚ))
    (ht : 0 < t) (hr : 0 ≤ rho) (start : 0 < 1-rho*M)
    (room : 1-rho*M ≤ 5-2*m-1-2*rho) :
    let d := 5-2*m
    let η := d-1-2*rho+d
    ∃ x y, x ≤ t ∧ y ≤ t ∧
      Coreless G ((A \ P x) ∪ Q y) ∧ Coreless G ((A \ P x) ∪ Q y)ᶜ ∧
      0 ≤ -(t:ℚ)+(d-1)*x+d*y+rho*(M*t-2*(x:ℚ)) ∧
      -(t:ℚ)+(d-1)*x+d*y+rho*(M*t-2*(x:ℚ)) ≤ η ∧
      (1-rho*M)*t ≤ (d*d+d-1-2*rho)*x+d*(2*ε)+η ∧
      (d-2*rho)*x ≤ (1-rho*M)*t+2*ε+η := by
  let d := 5-2*m
  let p := d-1-2*rho
  let η := p+d
  have nonnegP : 0 ≤ p := le_trans start.le room
  have pd : p ≤ d := by unfold p; linarith only [hr]
  have nonnegD := le_trans nonnegP pd
  have posT : 0 < (t:ℚ) := by exact_mod_cast ht
  have a := mul_le_mul_of_nonneg_right room posT.le
  have b := mul_le_mul_of_nonneg_right (le_trans room pd) posT.le
  obtain ⟨x,y,hx,hy,cl,cr,lo,hi⟩ := interleave_linear G reg exc minA.1 minA.2.1 hp hq
    p d ((1-rho*M)*t) nonnegP nonnegD (mul_pos start posT) a b
  have lo' : 0 ≤ -(t:ℚ)+(d-1)*x+d*y+rho*(M*t-2*(x:ℚ)) := by
    unfold p at lo
    linarith only [lo]
  have hi' : -(t:ℚ)+(d-1)*x+d*y+rho*(M*t-2*(x:ℚ)) ≤ η := by
    unfold η p
    unfold p at hi
    linarith only [hi]
  obtain ⟨xy,yx⟩ := crossing_ratios G reg minA hp hq hx hy cl cr
    (peelP x hx) (peelQ y hy) m ε (oldP x hx) (oldQ y hy)
  refine ⟨x,y,hx,hy,cl,cr,lo',hi',?_⟩
  have posη : 0 ≤ η := add_nonneg nonnegP nonnegD
  exact crossing_bounds d M t x y rho η (2*ε) ((neg_nonpos.mpr posη).trans lo') hi' xy yx nonnegD
end DegreeSevenIntervals
end

-- SevenInterval
section
namespace DegreeSevenIntervals
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
theorem interval_bounds_graph (reg : G.IsRegularOfDegree 7)
    {A P Q T : Finset V} (minA : MinimumLegal G A)
    (hp : P ⊆ T) (ht : T ⊆ A) (hq : Q ⊆ Aᶜ)
    (after : Coreless G ((A \ P) ∪ Q))
    (opposite : Coreless G ((A \ P) ∪ Q)ᶜ)
    (peelP : isolatedCost G A P ≤ -(P.card : ℤ))
    (peelQ : isolatedCost G Aᶜ Q ≤ -(Q.card : ℤ))
    (peelT : isolatedCost G A T ≤ -(T.card : ℤ))
    (m M ε : ℚ)
    (oldP : m * P.card - ε ≤ (degreeWeight G A P : ℚ))
    (oldQ : m * Q.card - ε ≤ (degreeWeight G Aᶜ Q : ℚ))
    (baseT : -ε ≤ (degreeWeight G A T : ℚ))
    (test : (degreeWeight G A T : ℚ) ≤ M * T.card)
    (room : (2-m) * P.card ≤ (T.card : ℚ)) :
    let Y := T \ P
    let d := 5 - 2*m
    let R := (2-m) * P.card - (arcs G P Y : ℚ) + (prefixDeficit G A T : ℚ)
    (isolatedCost G A Y : ℚ) + 2 * (arcs G Y Q : ℚ) ≤
      -(T.card : ℚ) + (d-1)*P.card + d*Q.card - 2*R + 2*ε ∧
    (arcs G Y Y : ℚ) / 2 - (Y.card : ℚ) ≤
      M*T.card - 2*(P.card : ℚ) + R + ε ∧
    (arcs G P Y : ℚ) ≤ (2-m)*P.card + ε ∧
    -ε ≤ R ∧ R ≤ 2*(T.card : ℚ) + ε/2 := by
  let Y := T \ P
  have hpA := hp.trans ht
  have hy : Y ⊆ A \ P := by
    intro x hx
    exact mem_sdiff.mpr ⟨ht (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩
  have contact := legal_contacts_graph G reg A P Q hpA hq minA after opposite
    (prefixDeficit G A P) (prefixDeficit G Aᶜ Q)
    (prefix_cost_exact G A P) (prefix_cost_exact G Aᶜ Q)
  have dx : 0 ≤ (prefixDeficit G A P : ℚ) := by
    exact_mod_cast prefix_deficit_nonneg G peelP
  have dy : 0 ≤ (prefixDeficit G Aᶜ Q : ℚ) := by
    exact_mod_cast prefix_deficit_nonneg G peelQ
  have dt : 0 ≤ (prefixDeficit G A T : ℚ) := by
    exact_mod_cast prefix_deficit_nonneg G peelT
  have nZ := (interval_identities_graph G A hp Q).1
  have eZ := (interval_identities_graph G A hp Q).2
  have even := twice_internal_half G Y
  have eInt : (arcs G Y Y : ℤ) - 2*(Y.card : ℤ) =
      2 * (degreeWeight G A T + prefixDeficit G A T - degreeWeight G A P -
        prefixDeficit G A P - (arcs G P Y : ℤ)) := by
    unfold Y at even ⊢
    omega
  have eRat : (arcs G Y Y : ℚ) - 2*(Y.card : ℚ) =
      2 * ((degreeWeight G A T : ℚ) + (prefixDeficit G A T : ℚ) -
        (degreeWeight G A P : ℚ) - (prefixDeficit G A P : ℚ) -
        (arcs G P Y : ℚ)) := by exact_mod_cast eInt
  refine ⟨?_, ?_, ?_⟩
  · apply interval_charge m T.card P.card Q.card (prefixDeficit G A T)
      (prefixDeficit G A P) (prefixDeficit G Aᶜ Q) (arcs G P Y)
      (arcs G Y Q) (arcs G P Q) (degreeWeight G Aᶜ Q)
      ((isolatedCost G A Y : ℚ) + 2 * (arcs G Y Q : ℚ)) ε
    · exact_mod_cast nZ
    · exact_mod_cast interval_cross_graph G reg hp ht Q
    · exact oldQ
    · exact_mod_cast contact
    · exact dy
  · linarith only [eRat, dx, oldP, test]
  · apply interval_remainder m T.card P.card (degreeWeight G A T)
      (degreeWeight G A P) (prefixDeficit G A T) (prefixDeficit G A P)
      (arcs G P Y) ε oldP
    · exact_mod_cast prefix_boundary_graph G hpA hy
    · exact_mod_cast Nat.zero_le (arcs G P Y)
    · exact dx
    · exact dt
    · exact_mod_cast prefix_degree_graph G ht
    · exact baseT
    · exact room
theorem interval_crossing_estimates (reg : G.IsRegularOfDegree 7)
    {A P Q T : Finset V} (minA : MinimumLegal G A)
    (hp : P ⊆ T) (ht : T ⊆ A) (hq : Q ⊆ Aᶜ)
    (after : Coreless G ((A \ P) ∪ Q))
    (opposite : Coreless G ((A \ P) ∪ Q)ᶜ)
    (peelP : isolatedCost G A P ≤ -(P.card : ℤ))
    (peelQ : isolatedCost G Aᶜ Q ≤ -(Q.card : ℤ))
    (peelT : isolatedCost G A T ≤ -(T.card : ℤ))
    (m M ε : ℚ)
    (oldP : m * P.card - ε ≤ (degreeWeight G A P : ℚ))
    (oldQ : m * Q.card - ε ≤ (degreeWeight G Aᶜ Q : ℚ))
    (baseT : -ε ≤ (degreeWeight G A T : ℚ))
    (test : (degreeWeight G A T : ℚ) ≤ M * T.card)
    (room : (2-m) * P.card ≤ (T.card : ℚ))
    (ρ η : ℚ)
    (cross : -(T.card : ℚ) + (5-2*m-1)*P.card + (5-2*m)*Q.card +
      ρ * (M*T.card-2*(P.card : ℚ)) ≤ η) :
    let Y := T \ P
    let E₀ := M*T.card - 2*(P.card : ℚ)
    let R := (2-m) * P.card - (arcs G P Y : ℚ) + (prefixDeficit G A T : ℚ)
    (isolatedCost G A Y : ℚ) + 2 * (arcs G Y Q : ℚ) ≤
      -ρ * E₀ - 2*R + η + 2*ε ∧
    (arcs G Y Y : ℚ) / 2 - (Y.card : ℚ) ≤ E₀ + R + ε ∧
    (arcs G P Y : ℚ) ≤ (2-m)*P.card + ε ∧
    -ε ≤ R ∧ R ≤ 2*(T.card : ℚ) + ε/2 ∧
    (η + 4*ε < ρ*E₀ → isolatedCost G A Y + 2*(arcs G Y Q : ℤ) < 0) := by
  have combined := interval_bounds_graph G reg minA hp ht hq after opposite
    peelP peelQ peelT m M ε oldP oldQ baseT test room
  dsimp only at combined ⊢
  obtain ⟨c, e, b, rlo, rhi⟩ := combined
  refine ⟨?_, e, b, rlo, rhi, ?_⟩
  · linarith only [c, cross]
  · intro margin
    have bound : (isolatedCost G A (T \ P) : ℚ) +
        2 * (arcs G (T \ P) Q : ℚ) < 0 := by
      linarith only [c, cross, rlo, margin]
    exact_mod_cast bound
omit [Fintype V] in
theorem interval_weighted_graph (A P Q T : Finset V)
    (p α ρ E₀ R η ε u : ℚ)
    (charge : (isolatedCost G A (T \ P) : ℚ) + 2 * (arcs G (T \ P) Q : ℚ) ≤
      -ρ * E₀ - 2*R + η + 2*ε)
    (edges : (arcs G (T \ P) (T \ P) : ℚ) / 2 - ((T \ P).card : ℚ) ≤ E₀ + R + ε)
    (rlo : -ε ≤ R) (p0 : 0 ≤ p) (α0 : 0 ≤ α) (cap : α ≤ 2*p) :
    let Y := T \ P
    p * ((isolatedCost G A Y : ℚ) + 2 * (arcs G Y Q : ℚ)) +
      α * ((arcs G Y Y : ℚ) / 2 - (Y.card : ℚ) + u) ≤
    (α-p*ρ) * E₀ + p*(η+4*ε) + α*u := by
  have c := mul_le_mul_of_nonneg_left charge p0
  have e := mul_le_mul_of_nonneg_left edges α0
  have rr := mul_le_mul_of_nonneg_left rlo (sub_nonneg.mpr cap)
  dsimp only
  linarith only [c,e,rr]
end DegreeSevenIntervals
end

-- SevenGain
section
namespace DegreeSevenIntervals
open Finset
def GainRow (m M ρ : ℚ) : Prop :=
  let d := 5-2*m
  0 ≤ m ∧ 1/100 ≤ ρ ∧ 0 < 1-ρ*M ∧
  1-ρ*M ≤ d-1-2*ρ ∧
  1/40 ≤ (d-2*ρ)-2*(1-ρ*M) ∧ 7/10 ≤ M*(d-2*ρ)-2*(1-ρ*M)
theorem crossing_margin (m M ρ ε t x : ℚ) (row : GainRow m M ρ)
    (he : 0 ≤ ε) (large : 10000*(ε+3) ≤ t) (hx : 0 ≤ x)
    (bound : (5-2*m-2*ρ)*x ≤ (1-ρ*M)*t+2*ε+(5-2*m-1-2*ρ+(5-2*m))) :
    2*x < t ∧ (2-m)*x ≤ t ∧ t/10 ≤ M*t-2*x ∧
    (5-2*m-1-2*ρ+(5-2*m))+4*ε < ρ*(M*t-2*x) := by
  obtain ⟨hm,hρ,start,room,wide,deep⟩ := row
  have ht : 0 < t := by linarith only [he,large]
  have pos : 0 < 5-2*m-2*ρ := by linarith only [start,room]
  have wide' := mul_le_mul_of_nonneg_right wide ht.le
  have deep' := mul_le_mul_of_nonneg_right deep ht.le
  have less : 2*x < t := by
    by_contra! h
    have := mul_le_mul_of_nonneg_left h pos.le
    linarith only [this,bound,wide',hm,hρ,large,he]
  have enough : t/10 ≤ M*t - 2*x := by
    have upper : 5-2*m-2*ρ ≤ 5 := by linarith only [hm,hρ]
    have scale := mul_le_mul_of_nonneg_right upper ht.le
    by_contra! h
    have := mul_lt_mul_of_pos_left h pos
    linarith only [this,bound,deep',scale,hm,hρ,large,he]
  have cost := mul_le_mul_of_nonneg_left enough (show 0 ≤ ρ by linarith only [hρ])
  have margin := mul_le_mul_of_nonneg_right hρ ht.le
  refine ⟨less,?_,enough,?_⟩
  · have := mul_nonneg hm hx
    linarith only [this,less]
  · linarith only [cost,margin,large,he,hm,hρ]
variable {V : Type} [DecidableEq V]
theorem PrefixChain.ambient {Y A : Finset V} {S : ℕ → Finset V} {n : ℕ}
    (hs : PrefixChain Y S n) (su : Y ⊆ A) :
    PrefixChain A S n := by
  refine ⟨hs.1,?_⟩
  intro i hi
  obtain ⟨v,hv,un,eq⟩ := hs.2 i hi
  exact ⟨v,su hv,un,eq⟩
theorem PrefixChain.final_set {Y : Finset V} {S : ℕ → Finset V}
    (hs : PrefixChain Y S Y.card) : S Y.card = Y :=
  eq_of_subset_of_card_le (hs.subset le_rfl) (hs.card le_rfl).ge
variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
theorem density_obstruction (reg : G.IsRegularOfDegree 7) (exc : ¬ ∃ S, Friendly G S)
    {A : Finset V} {P Q : ℕ → Finset V} {t : ℕ}
    (minA : MinimumLegal G A)
    (hp : PrefixChain A P t) (hq : PrefixChain Aᶜ Q t)
    (peelP : ∀ i, i ≤ t → isolatedCost G A (P i) ≤ -(i:ℤ))
    (peelQ : ∀ j, j ≤ t → isolatedCost G Aᶜ (Q j) ≤ -(j:ℤ))
    (m M ρ ε : ℚ) (row : GainRow m M ρ)
    (he : 0 ≤ ε) (large : 10000*(ε+3) ≤ (t:ℚ))
    (oldP : ∀ i, i ≤ t → m*i-ε ≤ (degreeWeight G A (P i):ℚ))
    (oldQ : ∀ j, j ≤ t → m*j-ε ≤ (degreeWeight G Aᶜ (Q j):ℚ))
    (test : (degreeWeight G A (P t):ℚ) ≤ M*t) :
    let d := 5-2*m
    let η := d-1-2*ρ+d
    ∃ x y, x ≤ t ∧ y ≤ t ∧ 2*x < t ∧
      Coreless G ((A \ P x) ∪ Q y) ∧ Coreless G ((A \ P x) ∪ Q y)ᶜ ∧
      0 ≤ -(t:ℚ)+(d-1)*x+d*y+ρ*(M*t-2*(x:ℚ)) ∧
      -(t:ℚ)+(d-1)*x+d*y+ρ*(M*t-2*(x:ℚ)) ≤ η ∧
      (1-ρ*M)*t ≤ (d*d+d-1-2*ρ)*x+d*(2*ε)+η ∧
      (d-2*ρ)*x ≤ (1-ρ*M)*t+2*ε+η ∧
      let Y := P t \ P x
      let E₀ := M*t-2*(x:ℚ)
      let R := (2-m)*x-(arcs G (P x) Y:ℚ)+(prefixDeficit G A (P t):ℚ)
      (isolatedCost G A Y:ℚ)+2*(arcs G Y (Q y):ℚ) ≤ -ρ*E₀-2*R+η+2*ε ∧
      (arcs G Y Y:ℚ)/2-(Y.card:ℚ) ≤ E₀+R+ε ∧
      (arcs G (P x) Y:ℚ) ≤ (2-m)*x+ε ∧
      -ε ≤ R ∧ R ≤ 2*(t:ℚ)+ε/2 ∧
      isolatedCost G A Y + 2*(arcs G Y (Q y):ℤ) < 0 ∧
      ∀ S : ℕ → Finset V, PrefixChain Y S Y.card →
        ∃ i ≤ Y.card, (y:ℤ) ≤ isolatedCost G A (S i) + 2*(arcs G (S i) (Q y):ℤ) := by
  have ht : 0 < t := by
    have : 0 < (t:ℚ) := by linarith only [large,he]
    exact_mod_cast this
  have hm := row.1
  have hr := row.2.1
  obtain ⟨x,y,hx,hy,cl,cr,lo,hi,xlo,xhi⟩ :=
    density_crossing G reg exc minA hp hq peelP peelQ m M ρ ε oldP oldQ ht
      (by linarith only [hr]) row.2.2.1 row.2.2.2.1
  obtain ⟨half,room,_,margin⟩ :=
    crossing_margin m M ρ ε t x row he large (Nat.cast_nonneg _) xhi
  have cx := hp.card hx
  have cy := hq.card hy
  have ct := hp.card (le_refl t)
  have base : -ε ≤ (degreeWeight G A (P t):ℚ) := by
    have n := mul_nonneg hm (Nat.cast_nonneg t)
    linarith only [n,oldP t le_rfl]
  let η := 5-2*m-1-2*ρ+(5-2*m)
  have estimates := interval_crossing_estimates G reg minA
    (hp.mono hx le_rfl) (hp.subset le_rfl) (hq.subset hy) cl cr
    (by rw [cx]; exact peelP x hx) (by rw [cy]; exact peelQ y hy)
    (by rw [ct]; exact peelP t le_rfl) m M ε
    (by rw [cx]; exact oldP x hx) (by rw [cy]; exact oldQ y hy) base
    (by rw [ct]; exact test) (by rw [cx,ct]; exact room)
    ρ η (by rw [cx,cy,ct]; exact hi)
  dsimp only at estimates
  rw [cx,ct] at estimates
  obtain ⟨charge,edges,contact,rlo,rhi,neg⟩ := estimates
  have negative := neg margin
  refine ⟨x,y,hx,hy,by exact_mod_cast half,cl,cr,lo,hi,xlo,xhi,
    charge,edges,contact,rlo,rhi,negative,?_⟩
  intro S hs
  apply required_peak G reg exc minA
    (hs.ambient (sdiff_subset.trans (hp.subset (le_refl t)))) (hq.truncate hy)
    (fun j hj => peelQ j (hj.trans hy))
  rw [hs.final_set]
  exact negative
end DegreeSevenIntervals
end

-- SevenGainRows
section
namespace DegreeSevenIntervals
open DegreeSevenCertificate
instance (m M ρ : ℚ) : Decidable (GainRow m M ρ) := by
  unfold GainRow
  dsimp only
  infer_instance
theorem all_gain_rows :
    (DegreeSevenFirst.rows ++ DegreeSevenCertificate.rows).all
      (fun r => decide (GainRow r.old r.target r.rho)) = true := by
  decide +kernel
theorem gain_row (r : Row) (hr : r ∈ DegreeSevenFirst.rows ∨ r ∈ DegreeSevenCertificate.rows) :
    GainRow r.old r.target r.rho :=
  of_decide_eq_true (List.all_eq_true.mp all_gain_rows r (List.mem_append.mpr hr))
end DegreeSevenIntervals
end

-- SevenAdvance
section
namespace DegreeSevenIntervals
open Finset DegreeSevenCertificate
abbrev OrderTest := ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
  [DecidableRel G.Adj], Finset V → (ℕ → Finset V) → Prop
def HasOrders (Good : OrderTest) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsRegularOfDegree 7 → (¬ ∃ S, Friendly G S) →
    ∀ A, MinimumLegal G A → ∃ P, Peels G A P ∧ Good G A P
def GoodDensity (Good : OrderTest) (m : ℚ) : Prop :=
  ∃ B : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], G.IsRegularOfDegree 7 → (¬ ∃ S, Friendly G S) →
    ∀ A, MinimumLegal G A → ∀ P, Peels G A P → Good G A P →
      ∀ i, i ≤ A.card → i*B ≤ Fintype.card V →
        m*i-B ≤ (degreeWeight G A (P i):ℚ)
theorem prefix_floor {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (reg : G.IsRegularOfDegree 7) (exc : ¬ ∃ S, Friendly G S)
    {A : Finset V} (minA : MinimumLegal G A)
    {P : ℕ → Finset V} (hp : Peels G A P) (i : ℕ) (hi : i ≤ A.card) :
    -4 ≤ (degreeWeight G A (P i):ℚ) := by
  by_cases hz : i = 0
  · subst i
    simp [hp.1.1,degreeWeight,arcs]
  have _ : Nonempty V := Fintype.card_pos_iff.mp (by
    have := card_le_univ A
    omega)
  exact_mod_cast uniform_weight_floor G reg exc minA (hp.1.subset hi)
theorem good_initial (Good : OrderTest) : GoodDensity Good 0 := by
  refine ⟨4,?_⟩
  intro V _ _ G _ reg exc A minA P hp _ i hi _
  simpa using prefix_floor G reg exc minA hp i hi
def CrossingData {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V)
    (P Q : ℕ → Finset V) (r : Row) (B t x y : ℕ) : Prop :=
  let d := r.d
  let η := d-1-2*r.rho+d
  let Y := P t \ P x
  let E₀ := r.target*t-2*(x:ℚ)
  let R := (2-r.old)*x-(arcs G (P x) Y:ℚ)+(prefixDeficit G A (P t):ℚ)
  x ≤ t ∧ y ≤ t ∧ 2*x < t ∧
  Coreless G ((A \ P x) ∪ Q y) ∧ Coreless G ((A \ P x) ∪ Q y)ᶜ ∧
  0 ≤ -(t:ℚ)+(d-1)*x+d*y+r.rho*E₀ ∧
  -(t:ℚ)+(d-1)*x+d*y+r.rho*E₀ ≤ η ∧
  (1-r.rho*r.target)*t ≤ (d*d+d-1-2*r.rho)*x+d*(2*B)+η ∧
  (d-2*r.rho)*x ≤ (1-r.rho*r.target)*t+2*B+η ∧
  (isolatedCost G A Y:ℚ)+2*(arcs G Y (Q y):ℚ) ≤ -r.rho*E₀-2*R+η+2*B ∧
  (arcs G Y Y:ℚ)/2-(Y.card:ℚ) ≤ E₀+R+B ∧
  (arcs G (P x) Y:ℚ) ≤ (2-r.old)*x+B ∧
  -(B:ℚ) ≤ R ∧ R ≤ 2*(t:ℚ)+(B:ℚ)/2 ∧
  isolatedCost G A Y + 2*(arcs G Y (Q y):ℤ) < 0
def LowPeakAt (Good : OrderTest) (r : Row) : Prop :=
  ∀ B : ℕ, ∃ L : ℕ,
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsRegularOfDegree 7 → (¬ ∃ S, Friendly G S) →
    ∀ A, MinimumLegal G A →
    ∀ P Q, Peels G A P → Peels G Aᶜ Q → Good G A P → Good G Aᶜ Q →
    ∀ t, L ≤ t → t*L ≤ Fintype.card V → t ≤ A.card → t ≤ Aᶜ.card →
    (∀ i, i ≤ t → r.old*i-B ≤ (degreeWeight G A (P i):ℚ)) →
    (∀ j, j ≤ t → r.old*j-B ≤ (degreeWeight G Aᶜ (Q j):ℚ)) →
    ∀ x y, CrossingData G A P Q r B t x y →
      let Y := P t \ P x
      ∃ S : ℕ → Finset V, PrefixChain Y S Y.card ∧
        ∀ i, i ≤ Y.card →
          isolatedCost G A (S i) + 2*(arcs G (S i) (Q y):ℤ) < (y:ℤ)
theorem step_at_rank {r : Row} (hrow : GainRow r.old r.target r.rho)
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (reg : G.IsRegularOfDegree 7) (exc : ¬ ∃ S, Friendly G S)
    {A : Finset V} (minA : MinimumLegal G A) {P Q : ℕ → Finset V}
    (hp : Peels G A P) (hq : Peels G Aᶜ Q)
    (B t : ℕ) (large : 10000*(B+3) ≤ t) (ta : t ≤ A.card) (tb : t ≤ Aᶜ.card)
    (oldP : ∀ i, i ≤ t → r.old*i-B ≤ (degreeWeight G A (P i):ℚ))
    (oldQ : ∀ j, j ≤ t → r.old*j-B ≤ (degreeWeight G Aᶜ (Q j):ℚ))
    (cheap : ∀ x y, CrossingData G A P Q r B t x y →
      let Y := P t \ P x
      ∃ S : ℕ → Finset V, PrefixChain Y S Y.card ∧
        ∀ i, i ≤ Y.card →
          isolatedCost G A (S i) + 2*(arcs G (S i) (Q y):ℤ) < (y:ℤ)) :
    r.target*t < (degreeWeight G A (P t):ℚ) := by
  by_contra! test
  obtain ⟨x,y,hx,hy,half,cl,cr,lo,hi,xlo,xhi,cost,edges,contacts,rlo,rhi,neg,peak⟩ :=
    density_obstruction G reg exc minA (hp.1.truncate ta) (hq.1.truncate tb)
      (fun i hi => hp.2 i (hi.trans ta)) (fun j hj => hq.2 j (hj.trans tb))
      r.old r.target r.rho B hrow (Nat.cast_nonneg _) (by exact_mod_cast large)
      oldP oldQ test
  obtain ⟨S,hs,low⟩ := cheap x y
    ⟨hx,hy,half,cl,cr,lo,hi,xlo,xhi,cost,edges,contacts,rlo,rhi,neg⟩
  obtain ⟨i,hi,high⟩ := peak S hs
  exact (low i hi).not_ge high
theorem advance_density {Good : OrderTest} (orders : HasOrders Good) (r : Row)
    (hrow : GainRow r.old r.target r.rho) (domain : Domain r)
    (detours : LowPeakAt Good r) (prev : GoodDensity Good r.old) :
    GoodDensity Good r.target := by
  obtain ⟨B,wt⟩ := prev
  obtain ⟨L,cheap⟩ := detours B
  let T := 10000*(B+3)+L
  let B' := 2*T+5
  refine ⟨B',?_⟩
  intro V _ _ G _ reg exc A minA P hp goodP t ta space
  by_cases small : t < T
  · have floor := prefix_floor G reg exc minA hp t ta
    have cap := mul_le_mul_of_nonneg_right domain.2.1.le (Nat.cast_nonneg t)
    have loss : 2*(t:ℚ)+4 ≤ (B':ℚ) := by
      exact_mod_cast (show 2*t+4 ≤ B' by unfold B'; omega)
    linarith only [cap,loss,floor]
  have large : 10000*(B+3) ≤ t := by unfold T at small; omega
  have _ : Nonempty V := Fintype.card_pos_iff.mp (by have := card_le_univ A; omega)
  have cb := minimum_compl G minA
  have bs : 5 ≤ B' := by unfold B'; omega
  have tb : t ≤ Aᶜ.card := by
    have := shore_size G reg exc cb
    have h := (Nat.mul_le_mul_left t bs).trans space
    omega
  obtain ⟨Q,hq,goodQ⟩ := orders V G reg exc Aᶜ cb
  have bB : B ≤ B' := by unfold B' T; omega
  have bL : L ≤ B' := by unfold B' T; omega
  have scale : L ≤ t := by unfold T at small; omega
  have prevSpace (i : ℕ) (hi : i ≤ t) : i*B ≤ Fintype.card V :=
    (Nat.mul_le_mul hi bB).trans space
  have oldP (i : ℕ) (hi : i ≤ t) :=
    wt V G reg exc A minA P hp goodP i (hi.trans ta) (prevSpace i hi)
  have oldQ (j : ℕ) (hj : j ≤ t) :=
    wt V G reg exc Aᶜ cb Q hq goodQ j (hj.trans tb) (prevSpace j hj)
  have step := step_at_rank hrow G reg exc minA hp hq B t large ta tb oldP oldQ
    (cheap V G reg exc A minA P Q hp hq goodP goodQ t scale
      ((Nat.mul_le_mul_left t bL).trans space) ta tb oldP oldQ)
  linarith only [step,Nat.cast_nonneg (α := ℚ) B']
end DegreeSevenIntervals
end

-- SevenChunks
section
namespace DegreeSevenIntervals
open Finset
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
noncomputable def terminalIndices (P : ℕ → Finset V) (t : ℕ) : Finset ℕ := by
  classical
  exact (range t).filter fun i => ∃ v ∈ P (i+1), v ∉ P i ∧
    ∀ w ∈ P t, w ∉ P (i+1) → ¬ G.Adj v w
theorem mem_terminals {P : ℕ → Finset V} {i t : ℕ} :
    i ∈ terminalIndices G P t ↔ i < t ∧ ∃ v ∈ P (i+1), v ∉ P i ∧
      ∀ w ∈ P t, w ∉ P (i+1) → ¬ G.Adj v w := by
  classical
  simp only [terminalIndices,mem_filter,mem_range]
theorem terminals_le (P : ℕ → Finset V) (t : ℕ) :
    (terminalIndices G P t).card ≤ t := by
  unfold terminalIndices
  exact (card_filter_le _ _).trans (card_range _).le
theorem terminals_unchanged {P Q : ℕ → Finset V} {s t : ℕ}
    (same : ∀ i ≤ s, Q i = P i) (ht : t ≤ s) :
    terminalIndices G Q t = terminalIndices G P t := by
  ext i
  rw [mem_terminals,mem_terminals]
  by_cases hi : i < t
  · rw [same i (by omega),same (i+1) (by omega),same t ht]
  · simp [hi]
theorem terminals_earlier {A : Finset V} {P : ℕ → Finset V} {n s t i : ℕ}
    (hp : PrefixChain A P n) (hs : s ≤ t) (ht : t ≤ n) (hi : i < s)
    (later : i ∈ terminalIndices G P t) : i ∈ terminalIndices G P s := by
  obtain ⟨_,v,hv,hv',clear⟩ := (mem_terminals G).mp later
  exact (mem_terminals G).mpr ⟨hi,v,hv,hv',fun w hw => clear w (hp.mono hs ht hw)⟩
theorem terminals_increment {A : Finset V} {P : ℕ → Finset V} {n s t : ℕ}
    (hp : PrefixChain A P n) (hs : s ≤ t) (ht : t ≤ n) :
    (terminalIndices G P t).card ≤ (terminalIndices G P s).card + (t-s) := by
  have incl : terminalIndices G P t ⊆ terminalIndices G P s ∪ (range t \ range s) := by
    intro i hi
    by_cases h : i < s
    · exact mem_union.mpr (Or.inl (terminals_earlier G hp hs ht h hi))
    · exact mem_union.mpr (Or.inr (mem_sdiff.mpr
        ⟨mem_range.mpr ((mem_terminals G).mp hi).1,mt mem_range.mp h⟩))
  have h := (card_le_card incl).trans (card_union_le _ _)
  rwa [card_sdiff_of_subset (range_mono hs),card_range,card_range] at h
def Removes (A : Finset V) (P : ℕ → Finset V) (n : ℕ) : Prop :=
  ∀ i, i < n → ∃ v ∈ A, v ∉ P i ∧ P (i+1) = insert v (P i) ∧ into G v (A \ P i) ≤ 3
def LinkedBlock (P : ℕ → Finset V) (n : ℕ) : Prop :=
  ∀ i, i+1 < n → ∀ v ∈ P (i+1), v ∉ P i → ∃ w ∈ P n, w ∉ P (i+1) ∧ G.Adj v w
def appendBlock (P C : ℕ → Finset V) (s i : ℕ) : Finset V :=
  if i ≤ s then P i else P s ∪ C (i-s)
theorem append_before {P C : ℕ → Finset V} {s i : ℕ} (hi : i ≤ s) :
    appendBlock P C s i = P i := if_pos hi
theorem append_after {A : Finset V} {P C : ℕ → Finset V} {s m i : ℕ}
    (hc : PrefixChain (A \ P s) C m) (hi : s ≤ i) :
    appendBlock P C s i = P s ∪ C (i-s) := by
  rcases eq_or_lt_of_le hi with h | h
  · subst i
    simp [appendBlock,hc.1]
  · exact if_neg (by omega)
theorem append_removes {A : Finset V} {P C : ℕ → Finset V} {s m : ℕ}
    (ps : Removes G A P s) (hc : PrefixChain (A \ P s) C m)
    (cs : Removes G (A \ P s) C m) :
    Removes G A (appendBlock P C s) (s+m) := by
  intro i hi
  by_cases h : i < s
  · rw [append_before h.le,append_before (show i+1 ≤ s by omega)]
    exact ps i h
  have si : s ≤ i := by omega
  rw [append_after hc si,append_after hc (show s ≤ i+1 by omega)]
  obtain ⟨v,vin,fresh,next,low⟩ := cs (i-s) (by omega)
  obtain ⟨va,vp⟩ := mem_sdiff.mp vin
  refine ⟨v,va,by simp [vp,fresh],?_,?_⟩
  · rw [show i+1-s = i-s+1 by omega,next]
    ext u
    by_cases he : u = v
    · subst u; simp
    · simp [he]
  · have diff : A \ (P s ∪ C (i-s)) = (A \ P s) \ C (i-s) := by
      ext u
      simp only [mem_sdiff,mem_union,not_or, and_assoc]
    rw [diff]
    exact low
theorem append_chain {A : Finset V} {P C : ℕ → Finset V} {s m : ℕ}
    (hp : PrefixChain A P s)
    (rm : Removes G A (appendBlock P C s) (s+m)) :
    PrefixChain A (appendBlock P C s) (s+m) := by
  refine ⟨by rw [append_before (Nat.zero_le _),hp.1],?_⟩
  intro i hi
  obtain ⟨v,hv,hn,eq,_⟩ := rm i hi
  exact ⟨v,hv,hn,eq⟩
theorem append_terminal_bound {A : Finset V} {P C : ℕ → Finset V} {s m : ℕ}
    (hc : PrefixChain (A \ P s) C m) (linked : LinkedBlock G C m)
    (next : PrefixChain A (appendBlock P C s) (s+m)) :
    (terminalIndices G (appendBlock P C s) (s+m)).card ≤
      (terminalIndices G P s).card + 1 := by
  let Q := appendBlock P C s
  have old : terminalIndices G Q s = terminalIndices G P s :=
    terminals_unchanged G (fun _ hi => append_before hi) le_rfl
  have incl : terminalIndices G Q (s+m) ⊆ insert (s+m-1) (terminalIndices G P s) := by
    intro i hi
    by_cases h : i < s
    · have he := terminals_earlier G next (Nat.le_add_right s m) le_rfl h hi
      exact mem_insert.mpr (Or.inr (old ▸ he))
    obtain ⟨hit,v,hv,hn,no⟩ := (mem_terminals G).mp hi
    by_cases last : i = s+m-1
    · exact mem_insert.mpr (Or.inl last)
    have eq (j : ℕ) (hj : s ≤ j) : Q j = P s ∪ C (j-s) := append_after hc hj
    rw [eq (i+1) (by omega),show i+1-s = i-s+1 by omega] at hv
    rw [eq i (by omega)] at hn
    have np : v ∉ P s := fun p => hn (mem_union.mpr (Or.inl p))
    have vc : v ∈ C (i-s+1) := (mem_union.mp hv).resolve_left np
    have vn : v ∉ C (i-s) := fun p => hn (mem_union.mpr (Or.inr p))
    obtain ⟨w,wm,wn,adj⟩ := linked (i-s) (by omega) v vc vn
    have wp := (mem_sdiff.mp (hc.subset le_rfl wm)).2
    have win : w ∈ Q (s+m) := by
      rw [eq _ (by omega),Nat.add_sub_cancel_left]
      exact mem_union.mpr (Or.inr wm)
    have fresh : w ∉ Q (i+1) := by
      rw [eq _ (by omega),show i+1-s = i-s+1 by omega]
      simp [wp,wn]
    exact (no w win fresh adj).elim
  exact (card_le_card incl).trans (card_insert_le _ _)
theorem choose_block_scale (n s : ℕ) :
    ∃ k : ℕ, 0 < k ∧ k*k ≤ s+1 ∧ (k=1 ∨ 8^(k+3)*(s+1) < n) ∧
    ∀ h : ℕ, 0 < h → (2*h)*(2*h) ≤ s+1 → 8^(2*h+3)*(s+1) < n → 2*h ≤ k := by
  let ok : ℕ → Prop := fun k => k*k ≤ s+1 ∧ (k=1 ∨ 8^(k+3)*(s+1) < n)
  have _ : DecidablePred ok := fun k => by unfold ok; infer_instance
  have fit : 1 ≤ s+1 := by omega
  have one : ok 1 := ⟨by omega,Or.inl rfl⟩
  have best := Nat.findGreatest_spec fit one
  refine ⟨Nat.findGreatest ok (s+1),Nat.le_findGreatest fit one,best.1,best.2,?_⟩
  intro h hh sq room
  have hl : 2*h ≤ s+1 := by
    have le := Nat.mul_le_mul_left (2*h) (show 1 ≤ 2*h by omega)
    rw [Nat.mul_one] at le
    exact le.trans sq
  exact Nat.le_findGreatest hl (show ok (2*h) from ⟨sq,Or.inr room⟩)
theorem finish_arithmetic (s m h a b : ℕ)
    (count : a ≤ s) (old : 2*h*a ≤ s+8*h^3)
    (new : b ≤ a+1) (wide : (2*h)*(2*h) ≤ s+1 → 2*h ≤ m) :
    2*h*b ≤ s+m+8*h^3 := by
  by_cases large : (2*h)*(2*h) ≤ s+1
  · have step := wide large
    have inv := Nat.mul_le_mul_left (2*h) new
    rw [Nat.mul_add,Nat.mul_one] at inv
    omega
  have inv := Nat.mul_le_mul_left (2*h) (show b ≤ (2*h)*(2*h) by omega)
  rw [show 2*h*(2*h*(2*h)) = 8*h^3 by ring] at inv
  omega
theorem partial_arithmetic (s t h k m a b : ℕ)
    (before : s < t) (big : 1000*(h+1)^3 ≤ t)
    (sq : k*k ≤ s+1) (len : m ≤ 7*k)
    (old : 2*h*a ≤ s+8*h^3) (new : b ≤ a+m) :
    h*b ≤ t := by
  have small : 2*(2*h*m) ≤ t := by
    have sqt : k*k ≤ t := by omega
    have room : 784*h*h ≤ t := by
      nlinarith only [big,Nat.zero_le (h^3),Nat.zero_le (h^2),Nat.zero_le h]
    have mul := Nat.mul_le_mul_left (2*(2*h)) len
    have gap : 28*h*k ≤ t := by
      rcases le_total k (28*h) with le | le
      · have := Nat.mul_le_mul_left (28*h) le
        nlinarith only [this,room]
      · exact (Nat.mul_le_mul_right k le).trans sqt
    nlinarith only [mul,gap]
  have loss : 2*(8*h^3) ≤ t := by
    nlinarith only [big,Nat.zero_le (h^3),Nat.zero_le (h^2),Nat.zero_le h]
  have mul := Nat.mul_le_mul_left h new
  rw [Nat.mul_add] at mul
  rw [Nat.mul_assoc] at old
  rw [Nat.mul_assoc (2:ℕ) h m] at small
  omega
variable [Fintype V]
def FewThrough (P : ℕ → Finset V) (s : ℕ) : Prop :=
  ∀ h : ℕ, 0 < h → ∀ t ≤ s, 1000*(h+1)^3 ≤ t →
    8^(2*h+3)*t < Fintype.card V → h*(terminalIndices G P t).card ≤ t
def FewTerminals {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    [DecidableRel H.Adj] (A : Finset W) (P : ℕ → Finset W) : Prop :=
  Removes H A P A.card ∧ FewThrough H P A.card
def BlockBound (P : ℕ → Finset V) (s : ℕ) : Prop :=
  ∀ h : ℕ, 0 < h → 8^(2*h+3)*s < Fintype.card V →
    2*h*(terminalIndices G P s).card ≤ s+8*h^3
theorem extend_bound {A : Finset V} {P C : ℕ → Finset V} {k s m : ℕ}
    (hc : PrefixChain (A \ P s) C m)
    (linked : LinkedBlock G C m) (next : PrefixChain A (appendBlock P C s) (s+m))
    (old : BlockBound G P s) (few : FewThrough G P s)
    (hk : 0 < k) (sq : k*k ≤ s+1)
    (wide : ∀ h : ℕ, 0 < h → (2*h)*(2*h) ≤ s+1 →
      8^(2*h+3)*(s+1) < Fintype.card V → 2*h ≤ k)
    (lenlo : k ≤ m) (lenhi : m ≤ 7*k) :
    BlockBound G (appendBlock P C s) (s+m) ∧
    FewThrough G (appendBlock P C s) (s+m) := by
  let Q := appendBlock P C s
  have eq : ∀ i ≤ s, Q i = P i := fun i hi => append_before hi
  constructor
  · intro h hh space
    have space0 := lt_of_le_of_lt (Nat.mul_le_mul_left _
      (show s ≤ s+m by omega)) space
    have space1 := lt_of_le_of_lt (Nat.mul_le_mul_left _
      (show s+1 ≤ s+m by omega)) space
    exact finish_arithmetic _ _ _ _ _ (terminals_le G P s) (old h hh space0)
      (append_terminal_bound G hc linked next) (fun big => (wide h hh big space1).trans lenlo)
  · intro h hh t ht big space
    by_cases hts : t ≤ s
    · rw [terminals_unchanged G eq hts]
      exact few h hh t hts big space
    have space0 := lt_of_le_of_lt (Nat.mul_le_mul_left _
      (show s ≤ t by omega)) space
    have inc := terminals_increment G next (show s ≤ t by omega) ht
    have oldEq : terminalIndices G (appendBlock P C s) s = terminalIndices G P s :=
      terminals_unchanged G eq le_rfl
    rw [oldEq] at inc
    exact partial_arithmetic s t h k m _ _ (by omega) big sq lenhi (old h hh space0)
      (inc.trans (Nat.add_le_add_left (by omega) _))
def BlockSupply (A : Finset V) : Prop :=
  ∀ S : Finset V, S ⊆ A → ∀ k : ℕ, 0 < k →
    8^(k+3)*(S.card+1) < Fintype.card V →
    ∃ (m : ℕ) (C : ℕ → Finset V), k ≤ m ∧ m ≤ 7*k ∧
      PrefixChain (A \ S) C m ∧ Removes G (A \ S) C m ∧ LinkedBlock G C m
omit [Fintype V] in
theorem singleton_block {R : Finset V} (hr : Coreless G R) (ne : R.Nonempty) :
    ∃ (m : ℕ) (C : ℕ → Finset V), 1 ≤ m ∧ m ≤ 7*1 ∧
      PrefixChain R C m ∧ Removes G R C m ∧ LinkedBlock G C m := by
  have low : ∃ v ∈ R, into G v R ≤ 3 := by
    by_contra! all
    exact hr R Subset.rfl ⟨ne,fun v hv => all v hv⟩
  obtain ⟨v,hv,bound⟩ := low
  let C : ℕ → Finset V := fun i => if i=0 then ∅ else {v}
  refine ⟨1,C,le_rfl,by decide,⟨rfl,?_⟩,?_,?_⟩
  · intro i hi
    obtain rfl : i = 0 := by omega
    exact ⟨v,hv,notMem_empty _,rfl⟩
  · intro i hi
    obtain rfl : i = 0 := by omega
    exact ⟨v,hv,notMem_empty _,rfl,by simpa [C] using bound⟩
  · intro i hi
    omega
omit [Fintype V] in
theorem removes_cost {A : Finset V} {P : ℕ → Finset V} {s : ℕ}
    (hp : PrefixChain A P s) (rm : Removes G A P s) :
    ∀ i, i ≤ s → isolatedCost G A (P i) ≤ -(i:ℤ) := by
  intro i hi
  induction i with
  | zero => simp [hp.1,isolatedCost,arcs]
  | succ i ih =>
    obtain ⟨v,_,fresh,eq,low⟩ := rm i hi
    have prev := ih (by omega)
    rw [eq,peeling_step_cost G (hp.subset (by omega)) fresh]
    omega
theorem extend_block {A : Finset V} (ca : Coreless G A) (supply : BlockSupply G A)
    {P : ℕ → Finset V} {s : ℕ} (hs : s < A.card)
    (hp : PrefixChain A P s) (pr : Removes G A P s)
    (old : BlockBound G P s) (few : FewThrough G P s) :
    ∃ (u : ℕ) (Q : ℕ → Finset V), s < u ∧ u ≤ A.card ∧ PrefixChain A Q u ∧
      Removes G A Q u ∧ BlockBound G Q u ∧ FewThrough G Q u := by
  have sub := hp.subset (le_refl s)
  have size := hp.card (le_refl s)
  obtain ⟨k,hk,sq,req,wide⟩ := choose_block_scale (Fintype.card V) s
  have available : ∃ (m : ℕ) (C : ℕ → Finset V), k ≤ m ∧ m ≤ 7*k ∧
      PrefixChain (A \ P s) C m ∧ Removes G (A \ P s) C m ∧ LinkedBlock G C m := by
    rcases req with small | enough
    · subst k
      have ne : (A \ P s).Nonempty := by
        apply sdiff_nonempty.mpr
        intro incl
        have := card_le_card incl
        omega
      exact singleton_block G (coreless_mono G ca sdiff_subset) ne
    · exact supply _ sub k hk (by rw [size]; exact enough)
  obtain ⟨m,C,lenlo,lenhi,hc,cr,linked⟩ := available
  have rm := append_removes G pr hc cr
  have next := append_chain G hp rm
  have bound := card_le_card (next.subset le_rfl)
  rw [next.card le_rfl] at bound
  exact ⟨s+m,appendBlock P C s,by omega,bound,next,rm,
    extend_bound G hc linked next old few hk sq wide lenlo lenhi⟩
theorem chunk_order {A : Finset V} (ca : Coreless G A) (supply : BlockSupply G A) :
    ∃ P, Peels G A P ∧ FewTerminals G A P := by
  have reach (u : ℕ) (hu : u ≤ A.card) :
      ∃ (s : ℕ) (P : ℕ → Finset V), u ≤ s ∧ s ≤ A.card ∧ PrefixChain A P s ∧
        Removes G A P s ∧ BlockBound G P s ∧ FewThrough G P s := by
    induction u with
    | zero =>
      refine ⟨0,fun _ => ∅,le_rfl,Nat.zero_le _,⟨rfl,by intro i hi; omega⟩,
        by intro i hi; omega,?_,?_⟩
      · intro h _ _
        have z := terminals_le G (fun _ => ∅) 0
        rw [Nat.eq_zero_of_le_zero z,Nat.mul_zero]
        exact Nat.zero_le _
      · intro h _ t ht _ _
        have z := (terminals_le G (fun _ => ∅) t).trans ht
        rw [Nat.eq_zero_of_le_zero z,Nat.mul_zero]
        exact Nat.zero_le _
    | succ u ih =>
      obtain ⟨s,P,lo,hi,hp,pr,old,few⟩ := ih (by omega)
      by_cases enough : u+1 ≤ s
      · exact ⟨s,P,enough,hi,hp,pr,old,few⟩
      obtain ⟨t,Q,h,rest⟩ := extend_block G ca supply (by omega : s < A.card) hp pr old few
      exact ⟨t,Q,by omega,rest⟩
  obtain ⟨s,P,lo,hi,hp,pr,_,few⟩ := reach A.card le_rfl
  obtain rfl : s = A.card := by omega
  exact ⟨P,⟨hp,removes_cost G hp pr⟩,pr,few⟩
end DegreeSevenIntervals
end

-- SevenBlock
section
namespace DegreeSevenIntervals
open Finset
variable {V : Type} [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
inductive Removable (R : Finset V) : Finset V → Prop where
  | nil : Removable R ∅
  | snoc {B : Finset V} {v : V} (prev : Removable R B)
      (hv : v ∈ R) (fresh : v ∉ B) (low : into G v (R \ B) ≤ 3) :
      Removable R (insert v B)
section Removing
variable {R B C : Finset V}
theorem removable_subset (h : Removable G R B) : B ⊆ R := by
  induction h with
  | nil => exact empty_subset _
  | snoc _ hv _ _ ih => exact insert_subset hv ih
theorem removable_union (hb : Removable G R B) (hc : Removable G R C) :
    Removable G R (B ∪ C) := by
  induction hc with
  | nil => simpa
  | @snoc U v prev hv fresh low ih =>
    rw [union_insert]
    by_cases mem : v ∈ B ∪ U
    · rw [insert_eq_of_mem mem]
      exact ih
    · apply Removable.snoc ih hv mem
      have sub : R \ (B ∪ U) ⊆ R \ U :=
        sdiff_subset_sdiff Subset.rfl subset_union_right
      exact (into_mono G v sub).trans low
theorem removable_biUnion (D : Finset V) (f : V → Finset V)
    (hf : ∀ v ∈ D, Removable G R (f v)) :
    Removable G R (D.biUnion f) := by
  induction D using Finset.induction_on with
  | empty =>
    rw [biUnion_empty]
    exact Removable.nil
  | @insert v D hv ih =>
    rw [biUnion_insert]
    exact removable_union G (hf _ (mem_insert_self _ _))
      (ih fun u hu => hf _ (mem_insert_of_mem hu))
theorem removable_chain (hb : Removable G R B) :
    ∃ P : ℕ → Finset V, PrefixChain R P B.card ∧ P B.card = B ∧
      ∀ i, i < B.card → ∃ v ∈ R, v ∉ P i ∧ P (i+1) = insert v (P i) ∧
        into G v (R \ P i) ≤ 3 := by
  induction hb with
  | nil =>
    refine ⟨fun _ => ∅, ⟨rfl, ?_⟩, rfl, ?_⟩ <;> simp
  | @snoc U v prev hv fresh low ih =>
    obtain ⟨P, hp, fin, step⟩ := ih
    let Q : ℕ → Finset V := fun i => if i ≤ U.card then P i else insert v U
    have q0 : Q 0 = ∅ := by simp [Q, hp.1]
    have qlast : Q (U.card+1) = insert v U := by simp [Q]
    have qs (i : ℕ) (hi : i < U.card+1) :
        ∃ u ∈ R, u ∉ Q i ∧ Q (i+1) = insert u (Q i) ∧ into G u (R \ Q i) ≤ 3 := by
      by_cases lt : i < U.card
      · have e : Q i = P i := if_pos (by omega)
        have f : Q (i+1) = P (i+1) := if_pos lt
        rw [e,f]
        exact step i lt
      · have eq : i = U.card := by omega
        subst i
        have f : Q U.card = U := by simp [Q,fin]
        rw [qlast,f]
        exact ⟨v,hv,fresh,rfl,low⟩
    rw [card_insert_of_notMem fresh]
    refine ⟨Q, ⟨q0, ?_⟩, qlast, qs⟩
    intro i hi
    obtain ⟨u, hr, fresh, eq, _⟩ := qs i hi
    exact ⟨u,hr,fresh,eq⟩
variable {P : ℕ → Finset V} {m : ℕ}
theorem removable_prefix (hp : PrefixChain R P m)
    (step : ∀ i, i < m → ∃ v ∈ R, v ∉ P i ∧ P (i+1) = insert v (P i) ∧
      into G v (R \ P i) ≤ 3)
    {i : ℕ} (hi : i ≤ m) : Removable G R (P i) := by
  induction i with
  | zero =>
    rw [hp.1]
    exact Removable.nil
  | succ i ih =>
    obtain ⟨v,hv,fresh,eq,low⟩ := step i hi
    rw [eq]
    exact Removable.snoc (ih (by omega)) hv fresh low
theorem erase_terminal (hp : PrefixChain R P m)
    (step : ∀ i, i < m → ∃ v ∈ R, v ∉ P i ∧ P (i+1) = insert v (P i) ∧
      into G v (R \ P i) ≤ 3)
    {i : ℕ} (hi : i < m) {v : V} (hv : v ∈ P (i+1)) (fresh : v ∉ P i)
    (noLater : ∀ w ∈ P m, w ∉ P (i+1) → ¬ G.Adj v w) :
    Removable G R ((P m).erase v) := by
  have all (j : ℕ) (hl : i+1 ≤ j) (hr : j ≤ m) :
      Removable G R ((P j).erase v) := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases eq : j = i
      · subst j
        obtain ⟨x,_,_,e,_⟩ := step i hi
        rw [e] at hv ⊢
        have vx : v = x := (mem_insert.mp hv).resolve_right fresh
        subst x
        rw [erase_insert fresh]
        exact removable_prefix G hp step hi.le
      · obtain ⟨x,hx,hx',e,low⟩ := step j hr
        have vi : v ∈ P j := hp.mono (by omega : i+1 ≤ j) (by omega) hv
        have neq : x ≠ v := by
          intro h
          exact hx' (h.symm ▸ vi)
        have xm : x ∈ P m := hp.mono hr le_rfl (by rw [e]; exact mem_insert_self _ _)
        have tail : x ∉ P (i+1) :=
          fun h => hx' (hp.mono (by omega : i+1 ≤ j) (by omega) h)
        have edge := noLater x xm tail
        rw [e, erase_insert_of_ne neq]
        apply Removable.snoc (ih (by omega) (by omega)) hx
          (fun hm => hx' (mem_erase.mp hm).2)
        apply le_trans _ low
        unfold into
        apply card_le_card
        intro z hz
        obtain ⟨hz,adj⟩ := mem_filter.mp hz
        have zv : z ≠ v := fun h => edge (h ▸ adj.symm)
        obtain ⟨zR,out⟩ := mem_sdiff.mp hz
        exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨zR, fun zP => out (mem_erase.mpr ⟨zv,zP⟩)⟩,adj⟩
  exact all m hi le_rfl
theorem minimal_block_order (hb : Removable G R B) {t : V} (target : t ∈ B)
    (shortest : ∀ C : Finset V, Removable G R C → t ∈ C → B.card ≤ C.card) :
    ∃ P : ℕ → Finset V, PrefixChain R P B.card ∧
      (∀ i, i < B.card → ∃ v ∈ R, v ∉ P i ∧ P (i+1) = insert v (P i) ∧
        into G v (R \ P i) ≤ 3) ∧
      ∀ i, i+1 < B.card → ∀ v ∈ P (i+1), v ∉ P i →
        ∃ w ∈ P B.card, w ∉ P (i+1) ∧ G.Adj v w := by
  obtain ⟨P,hp,fin,step⟩ := removable_chain G hb
  refine ⟨P,hp,step,?_⟩
  intro i hi v hv fresh
  by_contra! noLater
  have tn : t ≠ v := by
    intro eq
    subst t
    have small := shortest _ (removable_prefix G hp step hi.le) hv
    rw [hp.card hi.le] at small
    omega
  have rm := erase_terminal G hp step (by omega : i < B.card) hv fresh noLater
  rw [fin] at rm
  have mem : v ∈ B := by
    have := hp.mono hi.le le_rfl hv
    rwa [fin] at this
  have shorter := shortest _ rm (mem_erase.mpr ⟨tn,target⟩)
  have strict := card_lt_card (erase_ssubset mem)
  omega
end Removing
section Neighborhoods
variable [Fintype V]
def blockBall (D : Finset V) : ℕ → Finset V
  | 0 => D
  | n+1 => blockBall D n ∪ (blockBall D n).biUnion (fun v => G.neighborFinset v)
theorem blockBall_mono (D : Finset V) {i j : ℕ} (h : i ≤ j) :
    blockBall G D i ⊆ blockBall G D j := by
  induction j with
  | zero =>
    have eq : i = 0 := by omega
    subst i
    exact Subset.rfl
  | succ j ih =>
    by_cases eq : i = j+1
    · subst i
      exact Subset.rfl
    · rw [blockBall.eq_2]
      exact (ih (by omega)).trans subset_union_left
theorem blockBall_size (reg : G.IsRegularOfDegree 7) (D : Finset V) (n : ℕ) :
    (blockBall G D n).card ≤ 8^n * D.card := by
  induction n with
  | zero => simp [blockBall]
  | succ n ih =>
    let F := blockBall G D n
    have sum : (F.biUnion (fun v => G.neighborFinset v)).card ≤ F.card * 7 := by
      apply le_trans card_biUnion_le
      have deg (u : V) : (G.neighborFinset u).card = 7 :=
        (SimpleGraph.card_neighborFinset_eq_degree G u).trans (reg u)
      simp [deg]
    have size := card_union_le F (F.biUnion (fun v => G.neighborFinset v))
    rw [blockBall, Nat.pow_succ, Nat.mul_right_comm]
    change (F ∪ F.biUnion (fun v => G.neighborFinset v)).card ≤ 8^n * D.card * 8
    change F.card ≤ 8^n * D.card at ih
    omega
theorem removable_near {A S B : Finset V} (hb : Removable G (A \ S) B) :
    B ⊆ blockBall G (S ∪ A.filter (fun x => into G x A ≤ 3)) B.card := by
  let D := S ∪ A.filter (fun x => into G x A ≤ 3)
  change B ⊆ blockBall G D B.card
  induction hb with
  | nil => exact empty_subset _
  | @snoc U v prev hv fresh low ih =>
    rw [card_insert_of_notMem fresh]
    have keep : blockBall G D U.card ⊆ blockBall G D (U.card + 1) :=
      blockBall_mono G D (by omega)
    have start : D ⊆ blockBall G D U.card := blockBall_mono G D (Nat.zero_le _)
    refine insert_subset ?_ (ih.trans keep)
    by_cases defect : into G v A ≤ 3
    · exact keep (start (mem_union_right _ (mem_filter.mpr ⟨(mem_sdiff.mp hv).1, defect⟩)))
    have hit : ∃ u ∈ S ∪ U, G.Adj v u := by
      by_contra! missed
      apply defect
      apply le_trans _ low
      unfold into
      apply card_le_card
      intro z hz
      obtain ⟨az,edge⟩ := mem_filter.mp hz
      have zs : z ∉ S := fun h => missed z (mem_union_left _ h) edge
      have zu : z ∉ U := fun h => missed z (mem_union_right _ h) edge
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨az,zs⟩,zu⟩,edge⟩
    obtain ⟨u,hu,edge⟩ := hit
    have near : u ∈ blockBall G D U.card := by
      rcases mem_union.mp hu with hs | hU
      · exact start (mem_union_left _ hs)
      · exact ih hU
    rw [blockBall]
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨u,near, by rw [SimpleGraph.mem_neighborFinset]; exact edge.symm⟩)
def HardVertex (R : Finset V) (k : ℕ) (t : V) : Prop :=
  ∀ B : Finset V, Removable G R B → t ∈ B → k ≤ B.card
theorem hard_vertex_exists [Nonempty V] (reg : G.IsRegularOfDegree 7)
    (exc : ¬ ∃ T, Friendly G T) {A S : Finset V} (minA : MinimumLegal G A)
    (k : ℕ) (large : 8^(k+3)*(S.card+1) < Fintype.card V) :
    ∃ t ∈ A \ S, HardVertex G (A \ S) k t := by
  classical
  by_contra! easy
  let D := S ∪ A.filter (fun x => into G x A ≤ 3)
  have near : A ⊆ blockBall G D k := by
    intro t ht
    by_cases hs : t ∈ S
    · have base : D ⊆ blockBall G D k := blockBall_mono G D (Nat.zero_le _)
      exact base (mem_union_left _ hs)
    have h := easy t (mem_sdiff.mpr ⟨ht,hs⟩)
    unfold HardVertex at h
    push Not at h
    obtain ⟨B,hb,mem,small⟩ := h
    exact blockBall_mono G D small.le (removable_near G hb mem)
  have defBound := at_most_four_defects G reg exc minA
  have sb := card_union_le S (A.filter (fun x => into G x A ≤ 3))
  have dcard : D.card ≤ 4*(S.card+1) := by unfold D; omega
  have localBound := (card_le_card near).trans (blockBall_size G reg D k)
  have scaled := localBound.trans (Nat.mul_le_mul_left (8^k) dcard)
  have whole := shore_size G reg exc minA
  have scale : 8^k * (4*(S.card+1)) = 4 * (8^k * (S.card+1)) := by ring
  have scale' : 8^(k+3) * (S.card+1) = 512 * (8^k * (S.card+1)) := by
    rw [pow_add]; ring
  rw [scale] at scaled
  rw [scale'] at large
  omega
end Neighborhoods
section HardTarget
variable [Fintype V]
theorem hard_target_cover (reg : G.IsRegularOfDegree 7)
    {R : Finset V} (noCore : Coreless G R) (k : ℕ) (hk : 0 < k)
    (hard : ∃ t ∈ R, HardVertex G R k t) :
    ∃ t ∈ R, HardVertex G R k t ∧
      ∃ B : Finset V, Removable G R B ∧ t ∈ B ∧ B.card ≤ 7*k := by
  classical
  let H := R.filter (HardVertex G R k)
  have hsub : H ⊆ R := filter_subset _ _
  have ne : H.Nonempty := by
    obtain ⟨t,ht,ht'⟩ := hard
    exact ⟨t,mem_filter.mpr ⟨ht,ht'⟩⟩
  have low : ∃ t ∈ H, into G t H ≤ 3 := by
    by_contra! high
    exact noCore H hsub ⟨ne,fun x hx => high x hx⟩
  obtain ⟨t,ht,lt⟩ := low
  obtain ⟨tR,tHard⟩ := mem_filter.mp ht
  let D := (R \ H).filter (G.Adj t)
  have easy (u : V) : ∃ B : Finset V, u ∈ D →
      Removable G R B ∧ u ∈ B ∧ B.card < k := by
    by_cases hu : u ∈ D
    · have parts := mem_sdiff.mp (mem_filter.mp hu).1
      have nothard : ¬ HardVertex G R k u :=
        fun h => parts.2 (mem_filter.mpr ⟨parts.1,h⟩)
      unfold HardVertex at nothard
      push Not at nothard
      obtain ⟨B,hb,mem,small⟩ := nothard
      exact ⟨B,fun _ => ⟨hb,mem,small⟩⟩
    · exact ⟨∅,fun h => (hu h).elim⟩
  choose f hf using easy
  let U := D.biUnion f
  have rU : Removable G R U := removable_biUnion G D f fun v hv => (hf v hv).1
  have fresh : t ∉ U := by
    intro h
    obtain ⟨u,hu,tmem⟩ := mem_biUnion.mp h
    exact (hf u hu).2.2.not_ge (tHard _ (hf u hu).1 tmem)
  have peel : into G t (R \ U) ≤ 3 := by
    apply le_trans _ lt
    unfold into
    apply card_le_card
    intro u hu
    obtain ⟨rem,edge⟩ := mem_filter.mp hu
    obtain ⟨ur,un⟩ := mem_sdiff.mp rem
    refine mem_filter.mpr ⟨?_,edge⟩
    by_contra outside
    have hd : u ∈ D := mem_filter.mpr ⟨mem_sdiff.mpr ⟨ur,outside⟩,edge⟩
    exact un (mem_biUnion.mpr ⟨u,hd,(hf u hd).2.1⟩)
  have num : D.card ≤ 7 := by
    have sub : D ⊆ G.neighborFinset t := by
      intro u hu
      rw [SimpleGraph.mem_neighborFinset]
      exact (mem_filter.mp hu).2
    have bound := card_le_card sub
    rwa [SimpleGraph.card_neighborFinset_eq_degree, reg t] at bound
  have usize : U.card ≤ 7*(k-1) := by
    calc
      U.card ≤ ∑ u ∈ D, (f u).card := card_biUnion_le
      _ ≤ ∑ _u ∈ D, (k-1) := by
        apply sum_le_sum
        intro u hu
        have h := (hf u hu).2.2
        omega
      _ = D.card*(k-1) := by simp
      _ ≤ 7*(k-1) := Nat.mul_le_mul_right _ num
  refine ⟨t,tR,tHard,insert t U, Removable.snoc rU tR fresh peel, mem_insert_self _ _, ?_⟩
  rw [card_insert_of_notMem fresh]
  omega
theorem peel_block (reg : G.IsRegularOfDegree 7) (exc : ¬ ∃ T, Friendly G T)
    {A S : Finset V} (minA : MinimumLegal G A) (_sub : S ⊆ A)
    (k : ℕ) (hk : 0 < k) (large : 8^(k+3)*(S.card+1) < Fintype.card V) :
    ∃ (m : ℕ) (P : ℕ → Finset V), k ≤ m ∧ m ≤ 7*k ∧
      PrefixChain (A \ S) P m ∧
      (∀ i, i < m → ∃ v ∈ A \ S, v ∉ P i ∧ P (i+1) = insert v (P i) ∧
        into G v ((A \ S) \ P i) ≤ 3) ∧
      ∀ i, i+1 < m → ∀ v ∈ P (i+1), v ∉ P i →
        ∃ w ∈ P m, w ∉ P (i+1) ∧ G.Adj v w := by
  classical
  let inst : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hard := hard_vertex_exists G reg exc minA k large
  have noCore := coreless_mono G minA.1 (sdiff_subset : A \ S ⊆ A)
  obtain ⟨t,_,ht,C,rC,mem,bound⟩ := hard_target_cover G reg noCore k hk hard
  let choices := (univ : Finset (Finset V)).filter
    (fun B => Removable G (A \ S) B ∧ t ∈ B)
  have has : C ∈ choices := mem_filter.mpr ⟨mem_univ _,rC,mem⟩
  obtain ⟨B,hb,best⟩ := choices.exists_min_image Finset.card ⟨C,has⟩
  obtain ⟨rB,tB⟩ := (mem_filter.mp hb).2
  have minimal (U : Finset V) (rU : Removable G (A \ S) U) (tu : t ∈ U) :
      B.card ≤ U.card := best U (mem_filter.mpr ⟨mem_univ _,rU,tu⟩)
  obtain ⟨P,chain,steps,linked⟩ := minimal_block_order G rB tB minimal
  exact ⟨B.card,P,ht _ rB tB,(best C has).trans bound,chain,steps,linked⟩
end HardTarget
end DegreeSevenIntervals
end

-- SevenOrdered
section
namespace DegreeSevenIntervals
theorem has_few_terminals : HasOrders FewTerminals := by
  intro V _ _ G _ reg exc A minA
  apply chunk_order G minA.1
  intro S sub k hk large
  exact peel_block G reg exc minA sub k hk large
end DegreeSevenIntervals
end

-- SevenFamilies
section
namespace DegreeSevenIntervals
open Finset
variable {V ι : Type} [DecidableEq V] {A : Finset V} {P : ℕ → Finset V} {n t x : ℕ}
theorem last_in_prefix (hp : PrefixChain A P n) {B : Finset V} (ne : B.Nonempty)
    (inc : B ⊆ P t) :
    ∃ i < t, B ⊆ P (i+1) ∧ ∃ v ∈ B, v ∉ P i := by
  let times := (range (t+1)).filter (fun j => B ⊆ P j)
  have mem : t ∈ times := mem_filter.mpr ⟨mem_range.mpr (by omega),inc⟩
  obtain ⟨j,hj,early⟩ := times.exists_min_image id ⟨t,mem⟩
  obtain ⟨r,h⟩ := mem_filter.mp hj
  have le := mem_range.mp r
  cases j with
  | zero =>
    rw [hp.1] at h
    obtain ⟨v,hv⟩ := ne
    exact (notMem_empty v (h hv)).elim
  | succ j =>
    refine ⟨j,by omega,h,not_subset.mp ?_⟩
    intro earlier
    have bad : j+1 ≤ j := early j (mem_filter.mpr ⟨mem_range.mpr (by omega),earlier⟩)
    omega
theorem first_in_prefix (hp : PrefixChain A P n) {B : Finset V} (ne : B.Nonempty)
    (inc : B ⊆ P t) :
    ∃ i < t, Disjoint B (P i) ∧ ∃ v ∈ B, v ∈ P (i+1) := by
  let times := (range (t+1)).filter (fun j => ¬Disjoint B (P j))
  obtain ⟨v,hv⟩ := ne
  have mem : t ∈ times := mem_filter.mpr
    ⟨mem_range.mpr (by omega),not_disjoint_iff.mpr ⟨v,hv,inc hv⟩⟩
  obtain ⟨j,hj,early⟩ := times.exists_min_image id ⟨t,mem⟩
  obtain ⟨r,h⟩ := mem_filter.mp hj
  have le := mem_range.mp r
  cases j with
  | zero => simp [hp.1] at h
  | succ j =>
    refine ⟨j,by omega,?_,not_disjoint_iff.mp h⟩
    by_contra earlier
    have bad : j+1 ≤ j := early j (mem_filter.mpr ⟨mem_range.mpr (by omega),earlier⟩)
    omega
omit [DecidableEq V] in
theorem disjoint_hitting (I : Finset ι) (B : ι → Finset V) (D : Finset V)
    (pair : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (B i) (B j))
    (hit : ∀ i ∈ I, ∃ v ∈ B i, v ∈ D) : I.card ≤ D.card := by
  classical
  by_cases ne : I.Nonempty
  · obtain ⟨i,hi⟩ := ne
    obtain ⟨v,_⟩ := hit i hi
    let _ : Nonempty V := ⟨v⟩
    choose! f hf hd using hit
    apply card_le_card_of_injOn f
    · exact fun j hj => hd j hj
    · intro j hj k hk same
      by_contra diff
      have fj : f j ∈ B k := same.symm ▸ hf k hk
      exact disjoint_left.mp (pair j hj k hk diff) (hf j hj) fj
  · simp [not_nonempty_iff_eq_empty.mp ne]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
noncomputable def terminalVertices (P : ℕ → Finset V) (t : ℕ) : Finset V :=
  (terminalIndices G P t).biUnion (fun i => P (i+1) \ P i)
theorem terminal_card (hp : PrefixChain A P n) (ht : t ≤ n) :
    (terminalVertices G P t).card ≤ (terminalIndices G P t).card := by
  unfold terminalVertices
  calc
    _ ≤ ∑ i ∈ terminalIndices G P t, (P (i+1) \ P i).card := card_biUnion_le
    _ ≤ ∑ _i ∈ terminalIndices G P t, 1 := by
      apply sum_le_sum
      intro i hi
      have lt : i < n := ((mem_terminals G).mp hi).1.trans_le ht
      rw [card_sdiff_of_subset (hp.mono (Nat.le_succ i) lt),
        hp.card (show i+1 ≤ n from lt),hp.card lt.le]
      omega
    _ = _ := by simp
theorem interval_terminal (hp : PrefixChain A P n) (ht : t ≤ n) (hx : x ≤ t)
    {B : Finset V} (ne : B.Nonempty) (inc : B ⊆ P t \ P x)
    (closed : ∀ v ∈ B, ∀ w ∈ P t \ P x, G.Adj v w → w ∈ B) :
    ∃ v ∈ B, v ∈ terminalVertices G P t := by
  obtain ⟨i,hi,cover,v,hv,out⟩ := last_in_prefix hp ne (inc.trans sdiff_subset)
  have xle : x ≤ i := by
    by_contra! bad
    have xt : x ≤ n := hx.trans ht
    exact (mem_sdiff.mp (inc hv)).2 (hp.mono bad xt (cover hv))
  have key : i ∈ terminalIndices G P t := by
    refine (mem_terminals G).mpr ⟨hi,v,cover hv,out,?_⟩
    intro w wt late adj
    have wx : w ∉ P x := fun a => late (hp.mono (by omega) (by omega) a)
    exact late (cover (closed v hv w (mem_sdiff.mpr ⟨wt,wx⟩) adj))
  exact ⟨v,hv,mem_biUnion.mpr ⟨i,key,mem_sdiff.mpr ⟨cover hv,out⟩⟩⟩
theorem interval_components (hp : PrefixChain A P n) (ht : t ≤ n) (hx : x ≤ t)
    (I : Finset ι) (B : ι → Finset V)
    (pair : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (B i) (B j))
    (ne : ∀ i ∈ I, (B i).Nonempty)
    (inc : ∀ i ∈ I, B i ⊆ P t \ P x)
    (closed : ∀ i ∈ I, ∀ v ∈ B i, ∀ w ∈ P t \ P x, G.Adj v w → w ∈ B i) :
    I.card ≤ (terminalIndices G P t).card := by
  refine le_trans (disjoint_hitting I B (terminalVertices G P t) pair ?_)
    (terminal_card G hp ht)
  exact fun i hi => interval_terminal G hp ht hx (ne i hi) (inc i hi) (closed i hi)
omit [DecidableEq V] in
theorem touched_card (Y X : Finset V) :
    (Y.filter (fun v => 0 < into G v X)).card ≤ arcs G X Y := by
  rw [arcs_comm G X Y]
  have upper : (∑ v ∈ Y, if 0 < into G v X then (1:ℕ) else 0) ≤ arcs G Y X := by
    apply sum_le_sum
    intro v _
    split <;> omega
  simpa using upper
theorem has_earlier (rm : Removes G A P n)
    {i : ℕ} (hi : i < n) {v : V} (hv : v ∈ P (i+1)) (fresh : v ∉ P i)
    (nd : 4 ≤ into G v A) : ∃ w ∈ P i, G.Adj v w := by
  obtain ⟨z,_,_,step,low⟩ := rm i hi
  rw [step] at hv
  have eq := (mem_insert.mp hv).resolve_right fresh
  subst z
  by_contra no
  have inc : A.filter (G.Adj v) ⊆ (A \ P i).filter (G.Adj v) := by
    intro w hw
    obtain ⟨wa,adj⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨wa,fun h => no ⟨w,h,adj⟩⟩,adj⟩
  have bound : into G v A ≤ into G v (A \ P i) := card_le_card inc
  omega
theorem interval_attachment (hp : PrefixChain A P n) (rm : Removes G A P n)
    (ht : t ≤ n) (hx : x ≤ t) {B : Finset V} (ne : B.Nonempty)
    (inc : B ⊆ P t \ P x)
    (one : ∀ a ∈ B, ∀ u ∈ P t \ P x, u ∉ B → G.Adj a u →
      ∀ b ∈ B, ∀ v ∈ P t \ P x, v ∉ B → G.Adj b v → u = v) :
    ∃ v ∈ B, v ∈ terminalVertices G P t ∪
      ((P t \ P x).filter (fun z => 0 < into G z (P x)) ∪
       A.filter (fun z => into G z A ≤ 3)) := by
  obtain ⟨i,hi,dis,a,ha,ain⟩ := first_in_prefix hp ne (inc.trans sdiff_subset)
  have ax := (mem_sdiff.mp (inc ha)).2
  have av : a ∈ A := hp.subset ht (mem_sdiff.mp (inc ha)).1
  by_cases bad : into G a A ≤ 3
  · exact ⟨a,ha,mem_union.mpr (Or.inr
      (mem_union.mpr (Or.inr (mem_filter.mpr ⟨av,bad⟩))))⟩
  obtain ⟨u,hu,adj⟩ :=
    has_earlier G rm (hi.trans_le ht) ain (disjoint_left.mp dis ha) (by omega)
  by_cases ux : u ∈ P x
  · have pos : 0 < into G a (P x) := card_pos.mpr ⟨u,mem_filter.mpr ⟨ux,adj⟩⟩
    exact ⟨a,ha,mem_union.mpr (Or.inr
      (mem_union.mpr (Or.inl (mem_filter.mpr ⟨inc ha,pos⟩))))⟩
  have uY : u ∈ P t \ P x := mem_sdiff.mpr ⟨hp.mono hi.le ht hu,ux⟩
  have out : u ∉ B := fun ub => disjoint_left.mp dis ub hu
  obtain ⟨j,hj,cover,b,hb,fresh⟩ := last_in_prefix hp ne (inc.trans sdiff_subset)
  have ij : i ≤ j := by
    by_contra! earlier
    exact disjoint_left.mp dis hb (hp.mono earlier (hi.trans_le ht).le (cover hb))
  have xj : x ≤ j := by
    by_contra! earlier
    exact ax (hp.mono earlier (hx.trans ht) (cover ha))
  have key : j ∈ terminalIndices G P t := by
    refine (mem_terminals G).mpr ⟨hj,b,cover hb,fresh,?_⟩
    intro v vt late edge
    have vx : v ∉ P x := fun h => late (hp.mono (by omega) (by omega) h)
    have eq := one a ha u uY out adj b hb v (mem_sdiff.mpr ⟨vt,vx⟩)
      (fun vb => late (cover vb)) edge
    subst v
    exact late (hp.mono (by omega) (by omega) hu)
  have hit : b ∈ terminalVertices G P t :=
    mem_biUnion.mpr ⟨j,key,mem_sdiff.mpr ⟨cover hb,fresh⟩⟩
  exact ⟨b,hb,mem_union.mpr (Or.inl hit)⟩
variable [Fintype V]
theorem interval_flags [Nonempty V] (reg : G.IsRegularOfDegree 7)
    (exc : ¬ ∃ S, Friendly G S) (minA : MinimumLegal G A)
    (peel : Peels G A P) (good : FewTerminals G A P)
    (ht : t ≤ A.card) (hx : x ≤ t)
    (F : Finset V) (B : V → Finset V)
    (pair : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → Disjoint (B i) (B j))
    (ne : ∀ i ∈ F, (B i).Nonempty)
    (inc : ∀ i ∈ F, B i ⊆ P t \ P x)
    (outside : ∀ i ∈ F, ∀ v ∈ B i, ∀ w ∈ P t \ P x, w ∉ B i → G.Adj v w → w = i) :
    F.card ≤ arcs G (P x) (P t \ P x) + (terminalIndices G P t).card + 4 := by
  let T := terminalVertices G P t
  let D := A.filter fun v => into G v A ≤ 3
  let C := (P t \ P x).filter fun v => 0 < into G v (P x)
  have hit : F.card ≤ (T ∪ (C ∪ D)).card := by
    apply disjoint_hitting F B _ pair
    intro i hi
    apply interval_attachment G peel.1 good.1 ht hx (ne i hi) (inc i hi)
    intro a ha u hu ou au b hb v hv ov bv
    exact (outside i hi a ha u hu ou au).trans (outside i hi b hb v hv ov bv).symm
  have sb : T.card ≤ (terminalIndices G P t).card := terminal_card G peel.1 ht
  have db : D.card ≤ 4 := at_most_four_defects G reg exc minA
  have cb : C.card ≤ arcs G (P x) (P t \ P x) := touched_card G _ _
  have top := card_union_le T (C ∪ D)
  have mid := card_union_le C D
  omega
theorem terminal_budget (hp : FewTerminals G A P)
    (h : ℕ) (hh : 0 < h) (ht : t ≤ A.card)
    (large : 1000*(2*h+1)^3 ≤ t)
    (space : 8^(2*(2*h)+3)*t < Fintype.card V) :
    h*((terminalIndices G P t).card + 4) ≤ t := by
  have term := hp.2 (2*h) (by omega) t ht large space
  rw [Nat.mul_assoc] at term
  have le : 8*h ≤ t := by
    nlinarith only [large,Nat.zero_le (h^3),Nat.zero_le (h^2),Nat.zero_le h]
  rw [Nat.mul_add]
  omega
end DegreeSevenIntervals
end

-- SevenTwoCore
section
namespace DegreeSevenIntervals
open Finset
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
omit [DecidableEq V] in
def doubleExcess (S : Finset V) : ℤ :=
  (arcs G S S:ℤ) - 2*(S.card:ℤ)
def IsTwoCore (Y K : Finset V) : Prop :=
  K ⊆ Y ∧ (∀ v ∈ K, 2 ≤ into G v K) ∧
  (∀ S ⊆ Y, (∀ v ∈ S, 2 ≤ into G v S) → S ⊆ K) ∧
  ∀ S ⊆ Y, doubleExcess G S ≤ doubleExcess G (S ∩ K)
theorem leaf_strip (Y : Finset V) : ∃ K, IsTwoCore G Y K := by
  classical
  induction Y using Finset.strongInductionOn with
  | _ Y ih =>
    by_cases closed : ∀ v ∈ Y, 2 ≤ into G v Y
    · refine ⟨Y,Subset.rfl,closed,fun _ h _ => h,?_⟩
      intro S sub
      rw [inter_eq_left.mpr sub]
    push Not at closed
    obtain ⟨v,hv,low⟩ := closed
    obtain ⟨K,sub,core,maximal,keep⟩ := ih (Y.erase v) (erase_ssubset hv)
    have vk : v ∉ K := fun h => notMem_erase _ _ (sub h)
    refine ⟨K,sub.trans (erase_subset _ _),core,?_,?_⟩
    · intro S inc deg
      apply maximal S _ deg
      intro w hw
      have ne : w ≠ v := by
        intro same
        subst w
        exact (not_le_of_gt low) ((deg _ hw).trans (into_mono G v inc))
      exact mem_erase.mpr ⟨ne,inc hw⟩
    · intro S inc
      have small : S.erase v ⊆ Y.erase v := erase_subset_erase _ inc
      have e : S.erase v ∩ K = S ∩ K := by
        rw [erase_inter]
        exact erase_eq_of_notMem (fun h => vk (mem_inter.mp h).2)
      have bound := keep _ small
      rw [e] at bound
      refine le_trans ?_ bound
      by_cases inside : v ∈ S
      · have le := (into_mono G v inc).trans_lt low
        have size := card_erase_of_mem inside
        have pos := card_pos.mpr (show S.Nonempty from ⟨v,inside⟩)
        have ar := erase_arcs G S inside
        unfold doubleExcess
        omega
      · rw [erase_eq_of_notMem inside]
theorem core_difference {Y K : Finset V} (core : IsTwoCore G Y K) :
    arcs G (Y \ K) (Y \ K) + 2*arcs G (Y \ K) K ≤ 2*(Y \ K).card := by
  have gain := core.2.2.2 Y Subset.rfl
  rw [inter_eq_right.mpr core.1] at gain
  let H := Y \ K
  have d : Disjoint H K := disjoint_left.mpr (fun _ h => (mem_sdiff.mp h).2)
  have e := union_arcs G H K d
  have c := card_union_of_disjoint d
  have hu : H ∪ K = Y := sdiff_union_of_subset core.1
  rw [hu] at e c
  unfold doubleExcess at gain
  change arcs G H H + 2*arcs G H K ≤ 2*H.card
  omega
variable {A : Finset V} {P : ℕ → Finset V} {n x t : ℕ}
theorem later_budget (hp : PrefixChain A P n) (ht : t ≤ n)
    (K H : Finset V) (inc : H ⊆ P t)
    (cover : ∀ i < t, ∀ v ∈ H, v ∈ P (i+1) → v ∉ P i →
      ∀ w ∈ P t, w ∉ P (i+1) → w ∈ H ∪ K) :
    2*H.card ≤ arcs G H H + 2*arcs G H K + 2*(H ∩ terminalVertices G P t).card := by
  classical
  let D := terminalVertices G P t
  induction H using Finset.strongInductionOn with
  | _ H ih =>
    by_cases ne : H.Nonempty
    · obtain ⟨i,hi,dis,v,hv,atI⟩ := first_in_prefix hp ne inc
      have before := disjoint_left.mp dis hv
      have nextCover : ∀ j < t, ∀ u ∈ H.erase v, u ∈ P (j+1) → u ∉ P j →
          ∀ w ∈ P t, w ∉ P (j+1) → w ∈ H.erase v ∪ K := by
        intro j hj u ur uj uf w wt wf
        have uh := (mem_erase.mp ur).2
        have le : i ≤ j := by
          by_contra! bad
          exact disjoint_left.mp dis uh (hp.mono bad (hi.le.trans ht) uj)
        have diff : w ≠ v := by
          intro same
          subst w
          exact wf (hp.mono (by omega) (by omega) atI)
        rcases mem_union.mp (cover j hj u uh uj uf w wt wf) with wh | wk
        · exact mem_union.mpr (Or.inl (mem_erase.mpr ⟨diff,wh⟩))
        · exact mem_union.mpr (Or.inr wk)
      have rest := ih (H.erase v) (erase_ssubset hv) ((erase_subset _ _).trans inc) nextCover
      have size := card_erase_of_mem hv
      have pos := card_pos.mpr ne
      have internal := erase_arcs G H hv
      have cross : arcs G H K = into G v K + arcs G (H.erase v) K := by
        calc
          arcs G H K = arcs G (insert v (H.erase v)) K := by rw [insert_erase hv]
          _ = _ := sum_insert (notMem_erase _ _)
      change 2*H.card ≤ arcs G H H + 2*arcs G H K + 2*(H ∩ D).card
      change 2*(H.erase v).card ≤ arcs G (H.erase v) (H.erase v) +
        2*arcs G (H.erase v) K + 2*(H.erase v ∩ D).card at rest
      rw [erase_inter] at rest
      by_cases td : v ∈ D
      · have z : v ∈ H ∩ D := mem_inter.mpr ⟨hv,td⟩
        have eq := card_erase_of_mem z
        have someElem := card_pos.mpr (show (H ∩ D).Nonempty from ⟨v,z⟩)
        omega
      · have eq : (H ∩ D).erase v = H ∩ D :=
          erase_eq_of_notMem (fun h => td (mem_inter.mp h).2)
        rw [eq] at rest
        have out : 0 < into G v H + into G v K := by
          by_contra! zero
          apply td
          have key : i ∈ terminalIndices G P t := by
            refine (mem_terminals G).mpr ⟨hi,v,atI,before,?_⟩
            intro w wt wf adj
            rcases mem_union.mp (cover i hi v hv atI before w wt wf) with wh | wk
            · have h : 0 < into G v H := card_pos.mpr ⟨w,mem_filter.mpr ⟨wh,adj⟩⟩
              omega
            · have h : 0 < into G v K := card_pos.mpr ⟨w,mem_filter.mpr ⟨wk,adj⟩⟩
              omega
          exact mem_biUnion.mpr ⟨i,key,mem_sdiff.mpr ⟨atI,before⟩⟩
        omega
    · simp [not_nonempty_iff_eq_empty.mp ne]
theorem interval_excess_upper (hp : PrefixChain A P n) (ht : t ≤ n) (hx : x ≤ t)
    {K : Finset V} (inc : K ⊆ P t \ P x) :
    doubleExcess G K ≤ doubleExcess G (P t \ P x) + 2*((terminalIndices G P t).card:ℤ) := by
  let Y := P t \ P x
  let H := Y \ K
  have cover : ∀ i < t, ∀ v ∈ H, v ∈ P (i+1) → v ∉ P i →
      ∀ w ∈ P t, w ∉ P (i+1) → w ∈ H ∪ K := by
    intro i _ v vh vi _ w wt wf
    have vx := (mem_sdiff.mp (mem_sdiff.mp vh).1).2
    have xi : x ≤ i := by
      by_contra! bad
      exact vx (hp.mono bad (hx.trans ht) vi)
    have wx : w ∉ P x := fun z => wf (hp.mono (by omega) (by omega) z)
    have hu : H ∪ K = Y := sdiff_union_of_subset inc
    rw [hu]
    exact mem_sdiff.mpr ⟨wt,wx⟩
  have later := later_budget G hp ht K H (sdiff_subset.trans sdiff_subset) cover
  have d : Disjoint H K := disjoint_left.mpr (fun _ h => (mem_sdiff.mp h).2)
  have e := union_arcs G H K d
  have c := card_union_of_disjoint d
  have hu : H ∪ K = Y := sdiff_union_of_subset inc
  rw [hu] at e c
  have lim : (H ∩ terminalVertices G P t).card ≤ (terminalIndices G P t).card :=
    (card_le_card inter_subset_right).trans (terminal_card G hp ht)
  change doubleExcess G K ≤ doubleExcess G Y + _
  unfold doubleExcess
  omega
theorem two_in_prefix (hp : PrefixChain A P n) (rm : Removes G A P n) (ht : t ≤ n)
    {v : V} (hv : v ∈ P t) :
    2 ≤ into G v (P t) + (if v ∈ terminalVertices G P t then 1 else 0) +
      (if into G v A ≤ 3 then 1 else 0) := by
  obtain ⟨i,hi,dis,u,hu,atI⟩ :=
    first_in_prefix hp (singleton_nonempty v) (singleton_subset_iff.mpr hv)
  obtain rfl := mem_singleton.mp hu
  have fresh := disjoint_left.mp dis (mem_singleton_self _)
  have late (notT : u ∉ terminalVertices G P t) :
      ∃ w ∈ P t, w ∉ P (i+1) ∧ G.Adj u w := by
    by_contra no
    have key : i ∈ terminalIndices G P t := by
      exact (mem_terminals G).mpr ⟨hi,u,atI,fresh,fun w wt wf adj => no ⟨w,wt,wf,adj⟩⟩
    exact notT (mem_biUnion.mpr ⟨i,key,mem_sdiff.mpr ⟨atI,fresh⟩⟩)
  by_cases deficit : into G u A ≤ 3
  · by_cases terminal : u ∈ terminalVertices G P t
    · simp [deficit,terminal]
    · obtain ⟨w,wt,_,adj⟩ := late terminal
      have h : 0 < into G u (P t) := card_pos.mpr ⟨w,mem_filter.mpr ⟨wt,adj⟩⟩
      simp only [if_neg terminal,if_pos deficit]
      omega
  · obtain ⟨w,wi,adj⟩ := has_earlier G rm (hi.trans_le ht) atI fresh (by omega)
    have wt := hp.mono hi.le ht wi
    by_cases terminal : u ∈ terminalVertices G P t
    · have h : 0 < into G u (P t) := card_pos.mpr ⟨w,mem_filter.mpr ⟨wt,adj⟩⟩
      simp only [if_pos terminal,if_neg deficit]
      omega
    · obtain ⟨z,zt,zf,uz⟩ := late terminal
      have ne : w ≠ z := by
        intro e
        subst z
        exact zf (hp.mono (by omega) (by omega) wi)
      have sub : ({w,z} : Finset V) ⊆ (P t).filter (G.Adj u) :=
        insert_subset (mem_filter.mpr ⟨wt,adj⟩)
          (singleton_subset_iff.mpr (mem_filter.mpr ⟨zt,uz⟩))
      have h : 2 ≤ into G u (P t) := by simpa [into,ne] using card_le_card sub
      omega
variable [Fintype V] [Nonempty V]
theorem prefix_incidence (reg : G.IsRegularOfDegree 7) (exc : ¬ ∃ S, Friendly G S)
    (minA : MinimumLegal G A) (peel : Peels G A P) (good : FewTerminals G A P)
    (ht : t ≤ A.card) {H : Finset V} (inc : H ⊆ P t) :
    2*H.card ≤ arcs G H (P t) + (terminalIndices G P t).card + 4 := by
  have total : 2*H.card ≤ arcs G H (P t) +
      (H.filter (fun v => v ∈ terminalVertices G P t)).card +
      (H.filter (fun v => into G v A ≤ 3)).card := by
    calc
      _ = ∑ _v ∈ H, (2:ℕ) := by simp [Nat.mul_comm]
      _ ≤ ∑ v ∈ H, (into G v (P t) + (if v ∈ terminalVertices G P t then 1 else 0)
            + if into G v A ≤ 3 then 1 else 0) :=
        sum_le_sum (fun v hv => two_in_prefix G peel.1 good.1 ht (inc hv))
      _ = _ := by simp only [arcs,sum_add_distrib,sum_boole,Nat.cast_id]
  have a : (H.filter (fun v => v ∈ terminalVertices G P t)).card ≤
      (terminalIndices G P t).card :=
    (card_le_card (show H.filter (fun v => v ∈ terminalVertices G P t) ⊆
      terminalVertices G P t from fun _ h => (mem_filter.mp h).2)).trans
      (terminal_card G peel.1 ht)
  have b : (H.filter (fun v => into G v A ≤ 3)).card ≤ 4 :=
    (card_le_card (filter_subset_filter _ (inc.trans (peel.1.subset ht)))).trans
      (at_most_four_defects G reg exc minA)
  omega
theorem core_contact_bound (reg : G.IsRegularOfDegree 7) (exc : ¬ ∃ S, Friendly G S)
    (minA : MinimumLegal G A) (peel : Peels G A P) (good : FewTerminals G A P)
    (ht : t ≤ A.card) (hx : x ≤ t) {K : Finset V}
    (core : IsTwoCore G (P t \ P x) K) :
    arcs G K ((P t \ P x) \ K) ≤
      arcs G (P x) (P t \ P x) + (terminalIndices G P t).card + 4 := by
  let Y := P t \ P x
  let H := Y \ K
  have inc : H ⊆ Y := sdiff_subset
  have iy : Y ⊆ P t := sdiff_subset
  have total := prefix_incidence G reg exc minA peel good ht (inc.trans iy)
  have d : Disjoint H K := disjoint_left.mpr (fun _ h => (mem_sdiff.mp h).2)
  have dx : Disjoint Y (P x) := disjoint_left.mpr (fun _ h => (mem_sdiff.mp h).2)
  have first := left_union_arcs G H H K d
  have second := left_union_arcs G H Y (P x) dx
  have hu : H ∪ K = Y := sdiff_union_of_subset core.1
  have yu : Y ∪ P x = P t := sdiff_union_of_subset (peel.1.mono hx ht)
  rw [hu, arcs_comm G Y H, arcs_comm G K H] at first
  rw [yu, arcs_comm G (P t) H, arcs_comm G Y H] at second
  have bound := core_difference G core
  have early : arcs G (P x) H ≤ arcs G (P x) Y :=
    sum_le_sum (fun v _ => into_mono G v inc)
  change arcs G H H + 2*arcs G H K ≤ 2*H.card at bound
  change arcs G K H ≤ arcs G (P x) Y + (terminalIndices G P t).card + 4
  rw [arcs_comm G K H]
  omega
theorem two_core_resources (reg : G.IsRegularOfDegree 7) (exc : ¬ ∃ S, Friendly G S)
    (minA : MinimumLegal G A) (peel : Peels G A P) (good : FewTerminals G A P)
    (ht : t ≤ A.card) (hx : x ≤ t) :
    let Y := P t \ P x
    let z := (terminalIndices G P t).card
    ∃ K, IsTwoCore G Y K ∧
      doubleExcess G K ≤ doubleExcess G Y + 2*(z:ℤ) ∧
      (K.filter (fun v => 0 < into G v (Y \ K))).card ≤ arcs G (P x) Y + z + 4 ∧
      arcs G K (Y \ K) ≤ arcs G (P x) Y + z + 4 := by
  obtain ⟨K,core⟩ := leaf_strip G (P t \ P x)
  have contacts := core_contact_bound G reg exc minA peel good ht hx core
  have flags := touched_card G K ((P t \ P x) \ K)
  rw [arcs_comm G _ K] at flags
  exact ⟨K,core,interval_excess_upper G peel.1 ht hx core.1,flags.trans contacts,contacts⟩
end DegreeSevenIntervals
end

-- SevenWalk
section
namespace DegreeSevenWalk
open Finset DegreeSevenAffinity DegreeSevenIntervals
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
def neighbors (K : Finset V) (x : V) : Finset V := K.filter (G.Adj x)
noncomputable def branch (K : Finset V) : ℕ → V → V → V → ℝ
  | 0, _, y, a => if a = y then 1 else 0
  | n+1, x, y, a =>
    let D := (neighbors G K y).erase x
    (D.card : ℝ)⁻¹ * ∑ z ∈ D, branch K n y z a
noncomputable def law (K : Finset V) (x y : V) (L : ℕ) : V → ℝ :=
  window (fun n => branch G K n x y) L
noncomputable def shiftedLaw (K : Finset V) (x y : V) (L : ℕ) : V → ℝ :=
  window (fun n => branch G K (n+1) x y) L
noncomputable def endpoint (K : Finset V) (x : V) (L : ℕ) : V → ℝ :=
  mixture (neighbors G K x) (fun y => law G K x y L) (centerWeight (neighbors G K x))
variable {K Y : Finset V} {x y z : V} {L : ℕ}
theorem branch_nonneg (K : Finset V) (n : ℕ) (x y a : V) :
    0 ≤ branch G K n x y a := by
  induction n generalizing x y with
  | zero => simp only [branch]; split <;> norm_num
  | succ n ih =>
    rw [branch]
    exact mul_nonneg (by positivity) (sum_nonneg fun u _ => ih y u)
theorem branch_mass (core : IsTwoCore G Y K) (n : ℕ)
    (yK : y ∈ K) (x : V) : ∑ a ∈ K, branch G K n x y a = 1 := by
  induction n generalizing x y with
  | zero => simp [branch, yK]
  | succ n ih =>
    let D := (neighbors G K y).erase x
    have size : 2 ≤ (neighbors G K y).card := core.2.1 y yK
    have pos : 0 < D.card := by
      by_cases h : x ∈ neighbors G K y
      · unfold D
        rw [card_erase_of_mem h]
        omega
      · unfold D
        rw [erase_eq_of_notMem h]
        omega
    have dpos : 0 < (D.card : ℝ) := by exact_mod_cast pos
    have one : ∀ z ∈ D, ∑ a ∈ K, branch G K n y z a = 1 :=
      fun z hz => ih (mem_filter.mp (mem_erase.mp hz).2).1 y
    change (∑ a ∈ K, (D.card : ℝ)⁻¹ * ∑ z ∈ D, branch G K n y z a) = 1
    rw [← mul_sum, sum_comm, sum_congr rfl one, sum_const, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ dpos.ne'
theorem law_nonneg (K : Finset V) (x y a : V) (L : ℕ) :
    0 ≤ law G K x y L a := by
  unfold law window
  exact mul_nonneg (by positivity) (sum_nonneg fun n _ => branch_nonneg G K n x y a)
theorem law_mass (core : IsTwoCore G Y K) (x : V) (yK : y ∈ K) (pos : 0 < L) :
    ∑ a ∈ K, law G K x y L a = 1 := by
  unfold law window
  have one : ∀ n ∈ range L, ∑ a ∈ K, branch G K n x y a = 1 :=
    fun n _ => branch_mass G core n yK x
  rw [← mul_sum, sum_comm, sum_congr rfl one, sum_const, card_range, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (by positivity : (L : ℝ) ≠ 0)
theorem law_shift_tv (core : IsTwoCore G Y K) (x : V) (yK : y ∈ K) (L : ℕ) :
    variation K (law G K x y L) (shiftedLaw G K x y L) ≤ (L : ℝ)⁻¹ :=
  window_shift (fun n => branch G K n x y) L
    (fun n a _ => branch_nonneg G K n x y a) (fun n => branch_mass G core n yK x)
theorem endpoint_nonneg (K : Finset V) (x a : V) (L : ℕ) :
    0 ≤ endpoint G K x L a :=
  mixture_nonnegative (fun y _ => law_nonneg G K x y a L)
    (fun _ _ => by unfold centerWeight; positivity)
theorem endpoint_mass (core : IsTwoCore G Y K) (xK : x ∈ K) (pos : 0 < L) :
    ∑ a ∈ K, endpoint G K x L a = 1 := by
  have one : ∀ y ∈ neighbors G K x, ∑ a ∈ K, law G K x y L a = 1 :=
    fun y hy => law_mass G core x (mem_filter.mp hy).1 pos
  exact (mixture_mass one _).trans (center_mass _ (core.2.1 x xK))
theorem endpoint_unit (core : IsTwoCore G Y K) (xK : x ∈ K) (pos : 0 < L) :
    ∑ a ∈ K, Real.sqrt (endpoint G K x L a)^2 = 1 := by
  exact (sum_congr rfl (fun a _ => Real.sq_sqrt (endpoint_nonneg G K x a L))).trans
    (endpoint_mass G core xK pos)
theorem shifted_times (core : IsTwoCore G Y K) (xK : x ∈ K) (yK : y ∈ K)
    (adj : G.Adj x y) (L : ℕ) (a : V) :
    ((into G y K : ℝ)-1) * shiftedLaw G K x y L a =
      ∑ z ∈ (neighbors G K y).erase x, law G K y z L a := by
  let D := (neighbors G K y).erase x
  have xmem : x ∈ neighbors G K y := mem_filter.mpr ⟨xK,adj.symm⟩
  have size : 2 ≤ (neighbors G K y).card := core.2.1 y yK
  have dc : (D.card : ℝ) = (into G y K : ℝ) - 1 := by
    unfold D
    rw [card_erase_of_mem xmem, Nat.cast_sub (by omega : 1 ≤ (neighbors G K y).card),
      Nat.cast_one]
    rfl
  have pos : (D.card : ℝ) ≠ 0 := by
    have hc : 0 < D.card := by
      unfold D
      rw [card_erase_of_mem xmem]
      omega
    positivity
  rw [← dc]
  unfold shiftedLaw law window
  rw [← mul_sum, sum_comm (s := D) (t := range L), mul_left_comm]
  congr 1
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  change (D.card : ℝ) * ((D.card : ℝ)⁻¹ * ∑ z ∈ D, branch G K i y z a) = _
  rw [mul_inv_cancel_left₀ pos]
theorem actual_split (core : IsTwoCore G Y K) (xK : x ∈ K) (yK : y ∈ K)
    (adj : G.Adj x y) (L : ℕ) (a : V) :
    let j := (into G y K : ℝ)
    endpoint G K y L a =
      ((j-1)/j) * shiftedLaw G K x y L a + (1/j) * law G K y x L a := by
  have xmem : x ∈ neighbors G K y := mem_filter.mpr ⟨xK,adj.symm⟩
  have hs := shifted_times G core xK yK adj L a
  unfold endpoint mixture centerWeight
  rw [← mul_sum, ← add_sum_erase _ _ xmem, ← hs]
  change (1 / (into G y K : ℝ)) * _ = _
  dsimp only
  ring
noncomputable def model (K : Finset V) (x y : V) (L : ℕ) : V → ℝ :=
  mixture (neighbors G K x) (fun u => law G K x u L)
    (spokeWeight (neighbors G K x) y (into G y K : ℝ))
theorem model_split (core : IsTwoCore G Y K) (xK : x ∈ K) (yK : y ∈ K)
    (adj : G.Adj x y) (L : ℕ) (a : V) :
    let j := (into G y K : ℝ)
    model G K x y L a =
      ((j-1)/j) * law G K x y L a + (1/j) * shiftedLaw G K y x L a := by
  let I := neighbors G K x
  let j := (into G y K : ℝ)
  let d := (I.card : ℝ)
  have ym : y ∈ I := mem_filter.mpr ⟨yK,adj⟩
  have hd : 1 < d := by unfold d; exact_mod_cast (show 1 < I.card from core.2.1 x xK)
  have hj : 1 < j := by unfold j; exact_mod_cast (show 1 < into G y K from core.2.1 y yK)
  have dm := sub_pos.mpr hd
  have j0 : 0 < j := by linarith
  have hs : (d-1) * shiftedLaw G K y x L a = ∑ z ∈ I.erase y, law G K x z L a :=
    shifted_times G core yK xK adj.symm L a
  have rest : (∑ z ∈ I.erase y, spokeWeight I y j z * law G K x z L a) =
      ∑ z ∈ I.erase y, (1/(j*(d-1))) * law G K x z L a := by
    apply sum_congr rfl
    intro z hz
    simp [spokeWeight,(mem_erase.mp hz).1,d]
  change (∑ z ∈ I, spokeWeight I y j z * law G K x z L a) =
      (j-1)/j * law G K x y L a + 1/j * shiftedLaw G K y x L a
  rw [← add_sum_erase _ _ ym, rest, ← mul_sum, ← hs]
  simp only [spokeWeight, if_true]
  congr 1
  field_simp
omit [DecidableEq V] in
theorem variation_blend {a b ε : ℝ} {D : Finset V} {p q f g h k : V → ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (sum : a+b=1)
    (pdef : ∀ z, p z = a*f z + b*h z) (qdef : ∀ z, q z = a*g z + b*k z)
    (left : variation D f g ≤ ε) (right : variation D h k ≤ ε) :
    variation D p q ≤ ε := by
  have pt (z : V) :
      |p z - q z| ≤ a * |f z - g z| + b * |h z - k z| := by
    have eq : p z - q z = a * (f z - g z) + b * (h z - k z) := by
      rw [pdef, qdef]
      ring
    rw [eq]
    apply le_trans (abs_add_le _ _)
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have all := sum_le_sum (s := D) (fun z _ => pt z)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at all
  unfold variation at left right ⊢
  have hh := mul_le_mul_of_nonneg_left left ha
  have kk := mul_le_mul_of_nonneg_left right hb
  have unit := congrArg (fun r : ℝ => r * ε) sum
  linarith only [all,hh,kk,unit]
theorem endpoint_model_tv (core : IsTwoCore G Y K) (xK : x ∈ K) (yK : y ∈ K)
    (adj : G.Adj x y) (L : ℕ) :
    variation K (endpoint G K y L) (model G K x y L) ≤ (L : ℝ)⁻¹ := by
  have hj : 1 < (into G y K : ℝ) := by
    exact_mod_cast (show 1 < into G y K from core.2.1 y yK)
  have h1 := sub_pos.mpr hj
  have h0 : 0 < (into G y K : ℝ) := by linarith
  have left := law_shift_tv G core x yK L
  rw [variation_comm] at left
  apply variation_blend (a := ((into G y K : ℝ)-1)/(into G y K : ℝ))
    (b := 1/(into G y K : ℝ)) (by positivity) (by positivity) _
    (actual_split G core xK yK adj L) (model_split G core xK yK adj L)
    left (law_shift_tv G core y xK L)
  field_simp
  ring
theorem center_spoke_covariance (core : IsTwoCore G Y K) (xK : x ∈ K)
    (yK : y ∈ K) (adj : G.Adj x y) (pos : 0 < L) :
    (Real.sqrt ((into G x K : ℝ)-1) + Real.sqrt ((into G y K : ℝ)-1)) /
        Real.sqrt ((into G x K : ℝ)*(into G y K : ℝ)) -
      Real.sqrt (2/(L : ℝ)) ≤
    affinity K (endpoint G K x L) (endpoint G K y L) := by
  let I := neighbors G K x
  let μ := fun u => law G K x u L
  have ym : y ∈ I := mem_filter.mpr ⟨yK,adj⟩
  have hi : 2 ≤ I.card := core.2.1 x xK
  have hj : 1 < (into G y K : ℝ) := by
    exact_mod_cast (show 1 < into G y K from core.2.1 y yK)
  have nn : ∀ i ∈ I, ∀ a ∈ K, 0 ≤ μ i a :=
    fun i _ a _ => law_nonneg G K x i a L
  have mass : ∀ i ∈ I, ∑ a ∈ K, μ i a = 1 :=
    fun i hi => law_mass G core x (mem_filter.mp hi).1 pos
  have co : ∀ i ∈ I, 0 ≤ centerWeight I i :=
    fun i _ => by unfold centerWeight; positivity
  have sp : ∀ i ∈ I, 0 ≤ spokeWeight I y (into G y K : ℝ) i :=
    fun i _ => spoke_nonneg y _ i hi hj
  have mix := affinity_mixture nn mass co sp
  rw [star_center_affinity ym hi hj] at mix
  have mn : ∀ a ∈ K, 0 ≤ model G K x y L a :=
    fun a ha => mixture_nonnegative (fun i hi => nn i hi a ha) sp
  have err := affinity_perturb_one (fun a _ => endpoint_nonneg G K y a L)
    mn (fun a _ => endpoint_nonneg G K x a L) (endpoint_mass G core xK pos)
  have small := err.trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
    (endpoint_model_tv G core xK yK adj L) (by norm_num : (0:ℝ) ≤ 2)))
  rw [affinity_comm K (endpoint G K y L), affinity_comm K (model G K x y L),
    ← div_eq_mul_inv] at small
  change (Real.sqrt ((into G x K : ℝ)-1) + Real.sqrt ((into G y K : ℝ)-1)) /
      Real.sqrt ((into G x K : ℝ)*(into G y K : ℝ)) ≤
      affinity K (endpoint G K x L) (model G K x y L) at mix
  linarith only [mix, (abs_le.mp small).1]
theorem spoke_spoke_covariance (core : IsTwoCore G Y K) (xK : x ∈ K)
    (yK : y ∈ K) (zK : z ∈ K) (xy : G.Adj x y) (xz : G.Adj x z) (neq : y ≠ z)
    (pos : 0 < L) :
    let d := (into G x K : ℝ)
    let j := (into G y K : ℝ)
    let l := (into G z K : ℝ)
    ((d-2)/(d-1) + (Real.sqrt (j-1) + Real.sqrt (l-1))/Real.sqrt (d-1)) /
        Real.sqrt (j*l) - 2*Real.sqrt (2/(L : ℝ)) ≤
    affinity K (endpoint G K y L) (endpoint G K z L) := by
  let I := neighbors G K x
  let μ := fun u => law G K x u L
  have ym : y ∈ I := mem_filter.mpr ⟨yK,xy⟩
  have zm : z ∈ I := mem_filter.mpr ⟨zK,xz⟩
  have hi : 2 ≤ I.card := core.2.1 x xK
  have hj : 1 < (into G y K : ℝ) := by
    exact_mod_cast (show 1 < into G y K from core.2.1 y yK)
  have hl : 1 < (into G z K : ℝ) := by
    exact_mod_cast (show 1 < into G z K from core.2.1 z zK)
  have nn : ∀ i ∈ I, ∀ a ∈ K, 0 ≤ μ i a :=
    fun i _ a _ => law_nonneg G K x i a L
  have mass : ∀ i ∈ I, ∑ a ∈ K, μ i a = 1 :=
    fun i hi => law_mass G core x (mem_filter.mp hi).1 pos
  have sp : ∀ i ∈ I, 0 ≤ spokeWeight I y (into G y K : ℝ) i :=
    fun i _ => spoke_nonneg y _ i hi hj
  have sq : ∀ i ∈ I, 0 ≤ spokeWeight I z (into G z K : ℝ) i :=
    fun i _ => spoke_nonneg z _ i hi hl
  have result := mixture_perturb nn mass sp sq (spoke_mass ym hi hj)
    (fun a _ => endpoint_nonneg G K y a L) (fun a _ => endpoint_nonneg G K z a L)
    (endpoint_mass G core zK pos)
    (endpoint_model_tv G core xK yK xy L) (endpoint_model_tv G core xK zK xz L)
  rw [star_spoke_affinity ym zm neq hi hj hl, ← div_eq_mul_inv (2:ℝ) (L:ℝ)] at result
  exact result
end DegreeSevenWalk
end

-- SevenCertEdges
section
namespace DegreeSevenCertificate
structure Kind where
  degree : ℕ
  level : ℕ
  flag : Bool
def kinds : List Kind :=
  [⟨2,0,false⟩,⟨2,1,false⟩,⟨3,0,false⟩,⟨3,1,false⟩,
   ⟨4,0,false⟩,⟨4,1,false⟩,⟨4,2,false⟩,⟨5,1,false⟩,⟨5,2,false⟩,
   ⟨6,2,false⟩,⟨6,3,false⟩,⟨7,3,false⟩,
   ⟨2,0,true⟩,⟨3,0,true⟩,⟨4,0,true⟩,⟨5,0,true⟩,⟨6,0,true⟩]
def withRepetition : List Kind → List (Kind × Kind)
  | [] => []
  | i :: tail => ((i::tail).map fun j => (i,j)) ++ withRepetition tail
def typePairs := withRepetition kinds
def Kind.flagged (i : Kind) : ℕ := if i.flag then 1 else 0
def Kind.high (i : Kind) : ℕ := if 6 ≤ i.degree then 1 else 0
def Kind.low (i : Kind) : ℕ := if i.degree < 6 then 1 else 0
def Kind.amplitude (i : Kind) : ℕ :=
  if i.flag then 0 else
  match i.degree,i.level with
  | 2,0 => 140
  | 3,0 => 50
  | 4,0 => 50
  | 4,1 => 40
  | 5,1 => 40
  | 6,2 => 30
  | _,_ => 0
def ramp (p : ℕ) := min 160 (min (2*(p-200)) (680-p))
def Kind.offset (i : Kind) (w : Witness) := i.amplitude * ramp w.p * 625
def Kind.shift (i : Kind) (w : Witness) := if 2 < i.degree then i.offset w else 0
def passPair (w : Witness) (ij : Kind × Kind) (v : ℕ) : Bool :=
  let i := ij.1
  let j := ij.2
  let d := i.degree
  let e := j.degree
  let u := i.shift w
  let t := j.shift w
  10*v*d*e + 10*(2*i.level+1)*u*e + 10*(2*j.level+1)*t*d +
    100*w.a*(d+e) + 350*w.z*(i.high*e+j.high*d) + 69*w.z*i.low*j.low*d*e <
  100*w.a*d*e + 100*w.b*(i.flagged*e+j.flagged*d) + 100*w.z*i.high*j.high*d*e +
    1000*d*e + 10*d*e*(u+t) + 69*w.z*i.low*j.low*(d+e)
def allPaired {α β : Type} (f : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | x :: xs, y :: ys => f x y && allPaired f xs ys
  | _, _ => false
def passLine (w : Witness) (vs : List ℕ) : Bool :=
  allPaired (passPair w) typePairs vs
def Kind.d (i : Kind) : ℚ := i.degree
def Kind.shiftTerm (i : Kind) (w : Witness) : ℚ :=
  (2*(i.level:ℚ)+1-i.d)*((i.shift w:ℚ)/100000000)/i.d
def edgeCharge (w : Witness) (i j : Kind) (v : ℕ) : ℚ :=
  (v:ℚ)/100000000 + i.shiftTerm w + j.shiftTerm w
def omegaColumn (i j : Kind) : ℚ := 1 - 1/i.d - 1/j.d
def flagColumn (i j : Kind) : ℚ := (i.flagged:ℚ)/i.d + (j.flagged:ℚ)/j.d
def highColumn (i j : Kind) : ℚ :=
  (i.high:ℚ)*j.high - (7/2)*((i.high:ℚ)/i.d+(j.high:ℚ)/j.d)
    - (69/100)*i.low*j.low*omegaColumn i j
def edgeBound (w : Witness) (ij : Kind × Kind) (v : ℕ) : Prop :=
  let i := ij.1
  let j := ij.2
  edgeCharge w i j v <
    w.alpha*omegaColumn i j + w.beta*flagColumn i j + w.gamma*highColumn i j + 1/1000000
set_option maxHeartbeats 1000000 in
theorem decode_pair (w : Witness) (i j : Kind) (v : ℕ)
    (hd : 0 < i.degree) (he : 0 < j.degree)
    (h : passPair w (i,j) v = true) : edgeBound w (i,j) v := by
  have hd' : 0 < (i.degree:ℚ) := by exact_mod_cast hd
  have he' : 0 < (j.degree:ℚ) := by exact_mod_cast he
  simp only [passPair, decide_eq_true_eq] at h
  have hw := (Nat.cast_lt (α:=ℚ)).mpr h
  push_cast at hw
  dsimp only [edgeBound,edgeCharge,Kind.shiftTerm,omegaColumn,flagColumn,highColumn,
    Kind.d,Witness.alpha,Witness.beta,Witness.gamma]
  field_simp
  linarith only [hw]
theorem paired_to_forall {α β : Type} {f : α → β → Bool} {P : α → β → Prop}
    {xs : List α} {ys : List β}
    (h : allPaired f xs ys = true)
    (hp : ∀ x ∈ xs, ∀ y, f x y = true → P x y) :
    List.Forall₂ P xs ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact .nil
    | cons => simp [allPaired] at h
  | cons x xs ih =>
    cases ys with
    | nil => simp [allPaired] at h
    | cons y ys =>
      simp only [allPaired,Bool.and_eq_true] at h
      exact .cons (hp x (by simp) y h.1)
        (ih h.2 (fun a ha => hp a (List.mem_cons_of_mem x ha)))
theorem kind_degrees : typePairs.all (fun pair =>
    decide (0 < pair.1.degree) && decide (0 < pair.2.degree)) = true := by decide +kernel
theorem decode_line (w : Witness) (vs : List ℕ) (h : passLine w vs = true) :
    List.Forall₂ (edgeBound w) typePairs vs := by
  apply paired_to_forall h
  rintro ⟨i,j⟩ hij v hv
  have hk := List.all_eq_true.mp kind_degrees (i,j) hij
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hk
  exact decode_pair w i j v hk.1 hk.2 hv
theorem sizes : kinds.length = 17 ∧ typePairs.length = 153 := by decide +kernel
theorem paired_at {α β : Type} {P : α → β → Prop} {xs : List α} {ys : List β}
    {x : α} {y : β} (hs : List.Forall₂ P xs ys)
    (k : ℕ) (hx : xs[k]? = some x) (hy : ys[k]? = some y) : P x y := by
  induction hs generalizing k with
  | nil => simp at hx
  | cons h _ ih =>
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at hx hy
      exact hx ▸ hy ▸ h
    | succ k =>
      exact ih k (by simpa using hx) (by simpa using hy)
theorem paired_member {α β : Type} {P : α → β → Prop} {xs : List α} {ys : List β}
    (hs : List.Forall₂ P xs ys) (x : α) (hx : x ∈ xs) :
    ∃ y ∈ ys, P x y := by
  induction hs with
  | nil => simp at hx
  | cons h _ ih =>
    rcases List.mem_cons.mp hx with hx | hx
    · subst x
      exact ⟨_,List.mem_cons_self,h⟩
    · obtain ⟨y,hy,hxy⟩ := ih hx
      exact ⟨y,List.mem_cons_of_mem _ hy,hxy⟩
theorem listed_pair {ks : List Kind} {i j : Kind} (hi : i ∈ ks) (hj : j ∈ ks) :
    (i,j) ∈ withRepetition ks ∨ (j,i) ∈ withRepetition ks := by
  induction ks with
  | nil => simp at hi
  | cons k ks ih =>
    simp only [withRepetition,List.mem_append]
    rcases List.mem_cons.mp hi with hik | hi
    · subst i
      exact Or.inl (Or.inl (List.mem_map.mpr ⟨j,hj,rfl⟩))
    rcases List.mem_cons.mp hj with hjk | hj
    · subst j
      exact Or.inr (Or.inl (List.mem_map.mpr ⟨i,List.mem_cons_of_mem _ hi,rfl⟩))
    exact (ih hi hj).imp Or.inr Or.inr
end DegreeSevenCertificate
end

-- SevenSum
section
namespace DegreeSevenCertificate
open Finset DegreeSevenIntervals
variable {ι : Type*}
def omegaSum (edges : Finset ι) (ij : ι → Kind × Kind) :=
  ∑ i ∈ edges, omegaColumn (ij i).1 (ij i).2
def flagSum (edges : Finset ι) (ij : ι → Kind × Kind) :=
  ∑ i ∈ edges, flagColumn (ij i).1 (ij i).2
def highSum (edges : Finset ι) (ij : ι → Kind × Kind) :=
  ∑ i ∈ edges, highColumn (ij i).1 (ij i).2
end DegreeSevenCertificate
end

-- SevenClamp
section
namespace DegreeSevenIntervals
open Finset DegreeSevenCertificate
def clampLoss (B : ℕ) : ℚ := 1000*((B:ℚ)+1)
theorem clamp_interval (a b x t L : ℚ) (hab : a ≤ b) (ht : 0 < t)
    (hL : 0 ≤ L) (ha : a*t ≤ x+L) (hb : x ≤ b*t+L) :
    ∃ X : ℚ, a ≤ X ∧ X ≤ b ∧ |X*t-x| ≤ L := by
  by_cases h : x ≤ a*t
  · exact ⟨a,le_rfl,hab,abs_le.mpr ⟨by linarith,by linarith⟩⟩
  by_cases k : b*t ≤ x
  · exact ⟨b,hab,le_rfl,abs_le.mpr ⟨by linarith,by linarith⟩⟩
  refine ⟨x/t,(le_div_iff₀ ht).2 (le_of_not_ge h),
    (div_le_iff₀ ht).2 (le_of_not_ge k),?_⟩
  rw [div_mul_cancel₀ _ ht.ne',sub_self,abs_zero]
  exact hL
theorem crossing_rank (r : Row) (hd : Domain r) (x t B : ℚ) (ht : 0 < t)
    (hB : 0 ≤ B)
    (low : (1-r.rho*r.target)*t ≤ (r.d*r.d+r.d-1-2*r.rho)*x+
        r.d*(2*B)+(r.d-1-2*r.rho+r.d))
    (high : (r.d-2*r.rho)*x ≤ (1-r.rho*r.target)*t+2*B+
        (r.d-1-2*r.rho+r.d)) :
    ∃ X : ℚ, r.lo ≤ X ∧ X ≤ r.hi ∧ |X*t-x| ≤ 10*(B+1) := by
  obtain ⟨_,_,hr,_,hD,_,_,hl,_⟩ := hd
  have hm : 0 ≤ r.old := by unfold Row.old; positivity
  have hd1 : 1 ≤ r.d := by linarith only [hD,hr]
  have hd5 : r.d ≤ 5 := by unfold Row.d; linarith only [hm]
  have dd := one_le_mul_of_one_le_of_one_le hd1 hd1
  have hp : 1 ≤ r.d*r.d+r.d-1-2*r.rho := by linarith only [dd,hD]
  have hq : 1 ≤ r.d-2*r.rho := by linarith only [hD]
  have hL : 0 ≤ 10*(B+1) := by positivity
  apply clamp_interval r.lo r.hi x t (10*(B+1)) hl.le ht hL
  · unfold Row.lo
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by linarith only [hp] : 0 < r.d*r.d+r.d-1-2*r.rho)).2
    have he := mul_le_mul_of_nonneg_right hp hL
    have hu := mul_le_mul_of_nonneg_right hd5 hB
    linarith only [low,he,hu,hd5,hr]
  · unfold Row.hi
    rw [div_mul_eq_mul_div,← sub_le_iff_le_add]
    apply (le_div_iff₀ (by linarith only [hq] : 0 < r.d-2*r.rho)).2
    have he := mul_le_mul_of_nonneg_right hq hL
    linarith only [high,he,hB,hr,hd5]
theorem crossing_J (r : Row) (hd : Domain r) (X x y t L : ℚ)
    (hL : 0 ≤ L) (hx : x-X*t ≤ L)
    (cross : 0 ≤ -t+(r.d-1)*x+r.d*y+r.rho*(r.target*t-2*x)) :
    r.J X*t ≤ y+L := by
  obtain ⟨_,_,hr,_,hD,_⟩ := hd
  have hd0 : 0 < r.d := by linarith only [hr,hD]
  have h := mul_le_mul_of_nonneg_left hx hD.le
  have g := mul_le_mul_of_nonneg_right
    (show r.d-1-2*r.rho ≤ r.d by linarith only [hr]) hL
  unfold Row.J Row.E
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hd0).2
  linarith only [cross,h,g]
theorem crossing_clamp {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A : Finset V}
    {P Q : ℕ → Finset V} {r : Row} {B t x y : ℕ} (hd : Domain r) (ht : 0 < t)
    (cross : CrossingData G A P Q r B t x y) :
    let Y := P t \ P x
    let R := (2-r.old)*x-(arcs G (P x) Y:ℚ)+(prefixDeficit G A (P t):ℚ)
    ∃ X z : ℚ, r.lo ≤ X ∧ X ≤ r.hi ∧ 0 ≤ z ∧ z ≤ 2 ∧
      r.J X*t ≤ y+clampLoss B ∧
      (isolatedCost G A Y:ℚ)+2*(arcs G Y (Q y):ℚ) ≤
        -(r.rho*r.E X+2*z)*t+clampLoss B ∧
      (arcs G Y Y:ℚ)/2-(Y.card:ℚ) ≤ (r.E X+z)*t+clampLoss B ∧
      (arcs G (P x) Y:ℚ) ≤ r.B X*t+clampLoss B ∧
      |X*t-x| ≤ clampLoss B ∧ |R-z*t| ≤ clampLoss B := by
  let Y := P t \ P x
  let R := (2-r.old)*x-(arcs G (P x) Y:ℚ)+(prefixDeficit G A (P t):ℚ)
  obtain ⟨_,_,_,_,_,lo,_,xl,xh,cost,ex,contacts,rl,rh,_⟩ := cross
  have B0 : 0 ≤ (B:ℚ) := Nat.cast_nonneg _
  have t0 : 0 < (t:ℚ) := by exact_mod_cast ht
  obtain ⟨X,hX,kX,hXx⟩ := crossing_rank r hd x t B t0 B0 xl xh
  have hRlo : -(B:ℚ) ≤ R := rl
  have hRhi : R ≤ 2*(t:ℚ)+(B:ℚ)/2 := rh
  obtain ⟨z,hz,kz,hzR⟩ := clamp_interval 0 2 R t B (by norm_num) t0 B0
    (by linarith only [hRlo]) (by linarith only [hRhi,B0])
  have hcost : (isolatedCost G A Y:ℚ)+2*(arcs G Y (Q y):ℚ) ≤
      -r.rho*(r.target*t-2*(x:ℚ))-2*R+(r.d-1-2*r.rho+r.d)+2*B := cost
  have hex : (arcs G Y Y:ℚ)/2-(Y.card:ℚ) ≤
      r.target*t-2*(x:ℚ)+R+B := ex
  have hc : (arcs G (P x) Y:ℚ) ≤ (2-r.old)*x+B := contacts
  have hm : 0 ≤ r.old := by unfold Row.old; positivity
  have m2 : r.old < 2 := lt_trans hd.1 hd.2.1
  have hr : 0 < r.rho := hd.2.2.1
  have hu : r.rho ≤ 4/5 := hd.2.2.2.1
  have hD : r.d ≤ 5 := by unfold Row.d; linarith only [hm]
  have hL : 0 ≤ 10*((B:ℚ)+1) := by positivity
  have hLL : 10*((B:ℚ)+1) ≤ clampLoss B := by
    unfold clampLoss
    linarith only [B0]
  have hx : (x:ℚ)-X*t ≤ 10*((B:ℚ)+1) := by
    linarith only [(abs_le.mp hXx).1]
  have hy := crossing_J r hd X x y t _ hL hx lo
  have hg := mul_le_mul_of_nonneg_left hx hr.le
  have hs := mul_le_mul_of_nonneg_right hu hL
  have hb := mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr m2.le)
  have hv := mul_nonneg hm hL
  change ∃ X z : ℚ, r.lo ≤ X ∧ X ≤ r.hi ∧ 0 ≤ z ∧ z ≤ 2 ∧
      r.J X*t ≤ y+clampLoss B ∧
      (isolatedCost G A Y:ℚ)+2*(arcs G Y (Q y):ℚ) ≤
        -(r.rho*r.E X+2*z)*t+clampLoss B ∧
      (arcs G Y Y:ℚ)/2-(Y.card:ℚ) ≤ (r.E X+z)*t+clampLoss B ∧
      (arcs G (P x) Y:ℚ) ≤ r.B X*t+clampLoss B ∧
      |X*t-x| ≤ clampLoss B ∧ |R-z*t| ≤ clampLoss B
  refine ⟨X,z,hX,kX,hz,kz,hy.trans (add_le_add_right hLL _),
    ?_,?_,?_,hXx.trans hLL,?_⟩
  · unfold Row.E clampLoss
    linarith only [hcost,hg,hs,(abs_le.mp hzR).2,B0,hr,hD]
  · unfold Row.E clampLoss
    linarith only [hex,(abs_le.mp hXx).2,(abs_le.mp hzR).1,B0]
  · unfold Row.B clampLoss
    linarith only [hc,hb,hv,B0]
  · rw [abs_sub_comm]
    exact hzR.trans (by unfold clampLoss; linarith only [B0])
end DegreeSevenIntervals
end

-- SevenBridge
section
namespace DegreeSevenIntervals
open Finset DegreeSevenCertificate
open DegreeSevenFirst (gain)
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
def cost (A W S : Finset V) : ℚ :=
  (isolatedCost G A S : ℚ) + 2*(arcs G S W : ℚ)
def rawExcess (Y : Finset V) : ℚ := (arcs G Y Y : ℚ)/2 - Y.card
def BasicSample (A Y W : Finset V) (_b t : ℕ) : Prop :=
  ∃ S : ℕ → Finset V, PrefixChain Y S Y.card ∧
    ∀ i, i ≤ Y.card → ∃ p k : ℚ, 0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ k ∧ k ≤ 1 ∧
      (∀ v : ℚ, 0 ≤ v → v ≤ 2 → k-v*p ≤ gain v) ∧
      cost G A W (S i) ≤ p*cost G A W Y + k*rawExcess G Y + (t:ℚ)/1000000
abbrev SampleTest := ∀ {V : Type} [DecidableEq V] (G : SimpleGraph V)
  [DecidableRel G.Adj], Finset V → Finset V → Finset V → ℕ → ℕ → Prop
def AtScale (Good : OrderTest) (r : Row) (test : SampleTest) : Prop :=
  ∀ B : ℕ, ∃ L : ℕ,
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsRegularOfDegree 7 → (¬ ∃ S, Friendly G S) →
    ∀ A, MinimumLegal G A →
    ∀ P Q, Peels G A P → Peels G Aᶜ Q → Good G A P → Good G Aᶜ Q →
    ∀ t, L ≤ t → t*L ≤ Fintype.card V → t ≤ A.card → t ≤ Aᶜ.card →
    (∀ i, i ≤ t → r.old*i-B ≤ (degreeWeight G A (P i):ℚ)) →
    (∀ j, j ≤ t → r.old*j-B ≤ (degreeWeight G Aᶜ (Q j):ℚ)) →
    ∀ x y, CrossingData G A P Q r B t x y →
      let Y := P t \ P x
      test G A Y (Q y) (arcs G (P x) Y) t
omit [Fintype V] [DecidableEq V] in
theorem int_cost_lt {A W S : Finset V} {y : ℕ}
    (h : cost G A W S < y) :
    isolatedCost G A S + 2*(arcs G S W:ℤ) < (y:ℤ) := by
  unfold cost at h
  exact_mod_cast h
omit [Fintype V] in
theorem basic_peak {A Y W : Finset V} {b t y : ℕ} {r : Row}
    (hd : Domain r) (hc : DegreeSevenFirst.Corners r)
    (h : BasicSample G A Y W b t)
    {X z θ : ℚ} (xl : r.lo ≤ X) (xh : X ≤ r.hi) (zl : 0 ≤ z) (zh : z ≤ 2)
    (ht : 0 < (t:ℚ)) (hn : 0 ≤ θ) (loss : 1000000*θ ≤ (t:ℚ))
    (charge : cost G A W Y ≤ -(r.rho*r.E X+2*z)*t+θ)
    (excess : rawExcess G Y ≤ (r.E X+z)*t+θ)
    (crossing : r.J X*t ≤ (y:ℚ)+θ) :
    ∃ S : ℕ → Finset V, PrefixChain Y S Y.card ∧
      ∀ i, i ≤ Y.card → isolatedCost G A (S i)+2*(arcs G (S i) W:ℤ) < (y:ℤ) := by
  obtain ⟨S,chain,hS⟩ := h
  refine ⟨S,chain,?_⟩
  intro i hi
  obtain ⟨p,k,hp,hp',hk,hk',env,upper⟩ := hS i hi
  have gap := DegreeSevenFirst.finite_interval_gap hd hc X z p k xl xh zl zh hp hk env
    t (cost G A W Y) (rawExcess G Y) y θ θ θ ht charge excess crossing
  apply int_cost_lt G
  linarith only [upper, gap, loss, ht, mul_le_mul_of_nonneg_right hp' hn,
    mul_le_mul_of_nonneg_right hk' hn]
theorem loss_scale (B t : ℕ) (large : 1000000000*(B+1) ≤ t) :
    0 < t ∧ 0 ≤ clampLoss B ∧ 1000000*clampLoss B ≤ (t:ℚ) := by
  have lifted : 1000000000*((B:ℚ)+1) ≤ t := by exact_mod_cast large
  unfold clampLoss
  exact ⟨by omega, by positivity, by linarith⟩
theorem basic_detour (Good : OrderTest) (r : Row) (hd : Domain r)
    (hc : DegreeSevenFirst.Corners r) (data : AtScale Good r BasicSample) :
    LowPeakAt Good r := by
  intro B
  let H := 1000000000*(B+1)
  obtain ⟨L,result⟩ := data B
  refine ⟨max H L,?_⟩
  intro V _ _ G _ reg exc A mn P Q hp hq gp gq t big space ha hb oldp oldq x y cross
  have large := (le_max_left _ _).trans big
  have ll := le_max_right H L
  have data := result V G reg exc A mn P Q hp hq gp gq t
    (ll.trans big) ((Nat.mul_le_mul_left _ ll).trans space) ha hb oldp oldq x y cross
  obtain ⟨ht,hn,loss⟩ := loss_scale B t large
  obtain ⟨X,z,xl,xh,zl,zh,hJ,hN,hE,cap,pos,_⟩ := crossing_clamp G hd ht cross
  have posT : 0 < (t:ℚ) := by exact_mod_cast ht
  exact basic_peak G hd hc data xl xh zl zh posT hn loss hN hE hJ
end DegreeSevenIntervals
end

-- SevenMesh
section
namespace DegreeSevenIntervals
open Finset
open DegreeSevenFirst (gain)
variable {V : Type} [DecidableEq V]
theorem extend_to_mesh_set {Y T : Finset V} {P : ℕ → Finset V} {a : ℕ}
    (sub : T ⊆ Y) (chain : PrefixChain Y P a) (ha : P a ⊆ T) :
    ∃ Q : ℕ → Finset V, PrefixChain Y Q T.card ∧
      Q T.card = T ∧ ∀ j, j ≤ a → Q j = P j := by
  have step (b : ℕ) (ab : a ≤ b) (bt : b ≤ T.card) :
      ∃ Q : ℕ → Finset V, PrefixChain Y Q b ∧ Q b ⊆ T ∧
        ∀ j, j ≤ a → Q j = P j := by
    induction b with
    | zero =>
      have eq : a = 0 := by omega
      subst a
      exact ⟨P,chain,ha,fun _ _ => rfl⟩
    | succ b ih =>
      by_cases e : a = b+1
      · subst a
        exact ⟨P,chain,ha,fun _ _ => rfl⟩
      obtain ⟨Q,hq,hs,hp⟩ := ih (by omega) (by omega)
      have fresh : (T \ Q b).Nonempty := by
        apply sdiff_nonempty.mpr
        intro inc
        have sizes := card_le_card inc
        rw [hq.card le_rfl] at sizes
        omega
      obtain ⟨v,hv⟩ := fresh
      obtain ⟨vt,vq⟩ := mem_sdiff.mp hv
      let U := fun i => if i = b+1 then insert v (Q b) else Q i
      have old (i : ℕ) (hi : i ≤ b) : U i = Q i := if_neg (by omega)
      have last : U (b+1) = insert v (Q b) := if_pos rfl
      refine ⟨U,⟨(old 0 (by omega)).trans hq.1,?_⟩,?_,?_⟩
      · intro i hi
        by_cases hb : i = b
        · subst i
          rw [last,old b le_rfl]
          exact ⟨v,sub vt,vq,rfl⟩
        · rw [old i (by omega),old (i+1) (by omega)]
          exact hq.2 i (by omega)
      · rw [last]
        exact insert_subset vt hs
      · intro j hj
        exact (old j (by omega)).trans (hp j hj)
  have ab := card_le_card ha
  rw [chain.card le_rfl] at ab
  obtain ⟨Q,hq,hs,hp⟩ := step T.card ab le_rfl
  exact ⟨Q,hq,eq_of_subset_of_card_le hs (hq.card le_rfl).ge,hp⟩
theorem refine_mesh {Y : Finset V} (S : ℕ → Finset V) (n : ℕ)
    (start : S 0 = ∅) (last : S n ⊆ Y)
    (nested : ∀ j, j < n → S j ⊆ S (j+1)) :
    ∃ P : ℕ → Finset V, PrefixChain Y P (S n).card ∧
      ∀ j, j ≤ n → P (S j).card = S j := by
  induction n with
  | zero =>
    refine ⟨fun _ => ∅,⟨rfl,?_⟩,?_⟩
    · simp [start]
    · intro j hj
      obtain rfl : j = 0 := by omega
      exact start.symm
  | succ n ih =>
    have sn := nested n (Nat.lt_succ_self n)
    obtain ⟨P,hp,hj⟩ := ih (sn.trans last) (fun j hj => nested j (by omega))
    have sub : P (S n).card ⊆ S (n+1) := by rw [hj n le_rfl]; exact sn
    obtain ⟨Q,hq,hf,old⟩ := extend_to_mesh_set last hp sub
    refine ⟨Q,hq,?_⟩
    intro j h
    by_cases e : j = n+1
    · rw [e,hf]
    · have le : j ≤ n := by omega
      have mono : S j ⊆ S n := by
        have m (k : ℕ) (jk : j ≤ k) (kn : k ≤ n) : S j ⊆ S k := by
          induction k with
          | zero =>
            obtain rfl : j = 0 := by omega
            exact Subset.rfl
          | succ k ihk =>
            by_cases eq : j = k+1
            · rw [eq]
            exact (ihk (by omega) (by omega)).trans (nested k (by omega))
        exact m n le le_rfl
      exact (old _ (card_le_card mono)).trans (hj j le)
theorem predecessor_mesh (a : ℕ → ℕ) (n i : ℕ) (g : ℚ)
    (h0 : a 0 = 0) (last : i ≤ a n) (hg : 0 ≤ g)
    (gaps : ∀ j, j < n → (a (j+1):ℚ) ≤ a j + g) :
    ∃ j, j ≤ n ∧ a j ≤ i ∧ (i:ℚ) ≤ a j + g := by
  induction n with
  | zero =>
    have e : i = 0 := by omega
    exact ⟨0,le_rfl,by omega,by simpa [h0,e] using hg⟩
  | succ n ih =>
    by_cases h : i ≤ a n
    · obtain ⟨j,hj,small,large⟩ := ih h (fun k hk => gaps k (by omega))
      exact ⟨j,by omega,small,large⟩
    · have hi : (i:ℚ) ≤ a (n+1) := by exact_mod_cast last
      exact ⟨n,by omega,by omega,hi.trans (gaps n (Nat.lt_succ_self n))⟩
theorem mesh_concentration {α : Type} (Ω : Finset α) (n : ℕ)
    (U V : α → ℕ → ℚ) (τ : ℚ) (hτ : 0 < τ)
    (second : (∑ ω ∈ Ω, ∑ j ∈ range (n+1), ((U ω j)^2+(V ω j)^2)) <
      (Ω.card:ℚ)*τ^2) :
    ∃ ω ∈ Ω, ∀ j, j ≤ n → |U ω j| < τ ∧ |V ω j| < τ := by
  have someGood : ∃ ω ∈ Ω,
      (∑ j ∈ range (n+1), ((U ω j)^2+(V ω j)^2)) < τ^2 := by
    by_contra! h
    have z := Finset.sum_le_sum h
    rw [sum_const,nsmul_eq_mul] at z
    exact second.not_ge z
  obtain ⟨ω,hω,h⟩ := someGood
  refine ⟨ω,hω,?_⟩
  intro j hj
  have ht : (U ω j)^2+(V ω j)^2 < τ^2 := by
    refine lt_of_le_of_lt ?_ h
    exact single_le_sum (f:=fun k => (U ω k)^2+(V ω k)^2)
      (fun k _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (mem_range.mpr (by omega))
  constructor
  · rw [← abs_of_pos hτ,← sq_lt_sq]
    linarith only [ht,sq_nonneg (V ω j)]
  · rw [← abs_of_pos hτ,← sq_lt_sq]
    linarith only [ht,sq_nonneg (U ω j)]
variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
theorem cost_one_move (reg : G.IsRegularOfDegree 7)
    {A S W : Finset V} (sub : S ⊆ A) (opp : W ⊆ Aᶜ)
    {v : V} (fresh : v ∉ S) :
    |cost G A W (insert v S) - cost G A W S| ≤ 7 := by
  have deg := degree_split G reg v A
  have h1 : into G v (A \ S) ≤ into G v A := into_mono G v sdiff_subset
  have h2 := into_mono G v opp
  have h3 : (into G v (A \ S):ℚ) + (into G v W:ℚ) ≤ 7 := by
    exact_mod_cast (show into G v (A \ S) + into G v W ≤ 7 by omega)
  have add : arcs G (insert v S) W = into G v W + arcs G S W := sum_insert fresh
  unfold cost
  rw [peeling_step_cost G sub fresh,add]
  push_cast
  apply abs_le.mpr
  constructor
  · have ha : 0 ≤ (into G v (A \ S):ℚ) := by positivity
    have hw : 0 ≤ (into G v W:ℚ) := by positivity
    linarith only [ha,hw]
  · linarith only [h3]
theorem cost_chain_bound (reg : G.IsRegularOfDegree 7)
    {A Y W : Finset V} (sub : Y ⊆ A) (opp : W ⊆ Aᶜ)
    {P : ℕ → Finset V} (chain : PrefixChain Y P Y.card)
    {a b : ℕ} (ab : a ≤ b) (last : b ≤ Y.card) :
    cost G A W (P b) ≤ cost G A W (P a) + 7*((b:ℚ)-a) := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := by omega
    simp
  | succ b ih =>
    by_cases h : a = b+1
    · simp [h]
    have hc := ih (by omega) (by omega)
    obtain ⟨v,_,fresh,hv⟩ := chain.2 b last
    have step := cost_one_move G reg
      ((chain.subset (show b ≤ Y.card by omega)).trans sub) opp fresh
    rw [hv,Nat.cast_succ]
    linarith only [hc,(abs_le.mp step).2]
omit [Fintype V] in
def Mesh (A Y W : Finset V) (n : ℕ) (upper : ℕ → ℚ) (δ : ℚ) : Prop :=
  ∃ (Ω : Finset ℕ) (M : ℕ → ℕ → Finset V)
      (μ ν : ℕ → ℚ) (τ g : ℚ),
    Ω.Nonempty ∧
    (∀ ω ∈ Ω, M ω 0 = ∅ ∧ M ω n = Y ∧ ∀ j, j < n → M ω j ⊆ M ω (j+1)) ∧
    (∀ j, j ≤ n → μ j ≤ upper j) ∧
    (∀ j, j < n → ν (j+1) ≤ ν j + g) ∧
    0 < τ ∧ 0 ≤ g ∧ τ+7*(g+2*τ) ≤ δ ∧
    (∑ ω ∈ Ω, ∑ j ∈ range (n+1),
      ((cost G A W (M ω j)-μ j)^2+(((M ω j).card:ℚ)-ν j)^2)) <
       (Ω.card:ℚ)*τ^2
theorem mesh_order (reg : G.IsRegularOfDegree 7)
    {A Y W : Finset V} (sub : Y ⊆ A) (opp : W ⊆ Aᶜ)
    {n : ℕ} {upper : ℕ → ℚ} {δ : ℚ} (h : Mesh G A Y W n upper δ) :
    ∃ P : ℕ → Finset V, PrefixChain Y P Y.card ∧
      ∀ i, i ≤ Y.card → ∃ j, j ≤ n ∧ cost G A W (P i) ≤ upper j + δ := by
  obtain ⟨Ω,M,μ,ν,τ,g,_,chains,means,gaps,hτ,hg,budget,second⟩ := h
  obtain ⟨ω,hω,near⟩ := mesh_concentration Ω n
    (fun ω j => cost G A W (M ω j)-μ j)
    (fun ω j => ((M ω j).card:ℚ)-ν j) τ hτ second
  obtain ⟨start,last,nested⟩ := chains ω hω
  obtain ⟨P,hp,hj⟩ := refine_mesh (Y:=Y) (M ω) n start last.subset nested
  rw [last] at hp
  have gap (j : ℕ) (lt : j < n) :
      ((M ω (j+1)).card:ℚ) ≤ (M ω j).card + (g+2*τ) := by
    have left := (abs_lt.mp (near j lt.le).2).1
    have right := (abs_lt.mp (near (j+1) lt).2).2
    linarith only [left,right,gaps j lt]
  refine ⟨P,hp,?_⟩
  intro i hi
  obtain ⟨j,hjn,ji,close⟩ := predecessor_mesh (fun k => (M ω k).card) n i (g+2*τ)
    (by rw [start,card_empty]) (by rw [last]; exact hi) (by positivity) gap
  have base := (abs_lt.mp (near j hjn).1).2
  have inc := cost_chain_bound G reg sub opp hp ji hi
  rw [hj j hjn] at inc
  exact ⟨j,hjn,by linarith only [base,inc,means j hjn,close,budget]⟩
end DegreeSevenIntervals
end

-- SevenHigh
section
namespace DegreeSevenIntervals
open Finset
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
omit [DecidableEq V] in
def lowOmega (K I : Finset V) : ℚ :=
  ∑ v ∈ I, ((into G v I:ℚ)/2 - (into G v I:ℚ)/(into G v K:ℚ))
omit [DecidableEq V] in
theorem low_omega_bound {K I B : Finset V}
    (high : ∀ v ∈ K, 2 ≤ into G v K) (ik : I ⊆ K) (bi : B ⊆ I) :
    (doubleExcess G B:ℚ)/2 ≤ lowOmega G K I := by
  have identity : (doubleExcess G B:ℚ)/2 =
      ∑ v ∈ B, ((into G v B:ℚ)/2 - 1) := by
    unfold doubleExcess arcs
    simp only [sum_sub_distrib,div_eq_mul_inv,← sum_mul]
    simp
    ring
  rw [identity]
  unfold lowOmega
  calc
    _ ≤ ∑ v ∈ B, ((into G v I:ℚ)/2 - (into G v I:ℚ)/(into G v K:ℚ)) := by
      apply sum_le_sum
      intro v hv
      have d : 2 ≤ (into G v K:ℚ) := by exact_mod_cast high v (ik (bi hv))
      have h : (into G v I:ℚ) ≤ (into G v K:ℚ) := by exact_mod_cast into_mono G v ik
      have h' : (into G v B:ℚ) ≤ (into G v I:ℚ) := by exact_mod_cast into_mono G v bi
      have one := (div_le_one (by linarith only [d] : 0 < (into G v K:ℚ))).mpr h
      linarith only [one,h']
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg bi
      intro v hv _
      have d : 2 ≤ (into G v K:ℚ) := by exact_mod_cast high v (ik hv)
      exact sub_nonneg.mpr (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) d)
theorem subset_excess_weight {Y H K S : Finset V} (core : IsTwoCore G Y K)
    (sub : S ⊆ Y \ H) :
    (doubleExcess G S:ℚ)/2 ≤ lowOmega G K (K \ H) := by
  have keep := core.2.2.2 S (sub.trans sdiff_subset)
  have inc : S ∩ K ⊆ K \ H := by
    intro v hv
    obtain ⟨vs,vk⟩ := mem_inter.mp hv
    exact mem_sdiff.mpr ⟨vk,(mem_sdiff.mp (sub vs)).2⟩
  have le : (doubleExcess G S:ℚ) ≤ (doubleExcess G (S ∩ K):ℚ) := by exact_mod_cast keep
  exact le_trans (div_le_div_of_nonneg_right le (by norm_num : (0:ℚ) ≤ 2))
    (low_omega_bound G core.2.1 sdiff_subset inc)
variable {A : Finset V} {P Q : ℕ → Finset V} {n x t : ℕ}
theorem removal_cost_interval (hp : PrefixChain A P n) (rm : Removes G A P n)
    (hx : x ≤ t) (ht : t ≤ n) :
    isolatedCost G A (P t) + (t:ℤ) ≤ isolatedCost G A (P x) + (x:ℤ) := by
  induction t with
  | zero =>
    obtain rfl : x = 0 := by omega
    exact le_rfl
  | succ i ih =>
    by_cases e : x = i+1
    · subst x; exact le_rfl
    have prev := ih (by omega) (by omega)
    obtain ⟨v,_,fresh,step,low⟩ := rm i ht
    rw [step,peeling_step_cost G (hp.subset (by omega)) fresh]
    omega
theorem isolated_split (A I J : Finset V) (dis : Disjoint I J) :
    isolatedCost G A (I ∪ J) = isolatedCost G A I + isolatedCost G A J -
      2*(arcs G I J:ℤ) := by
  unfold isolatedCost
  rw [left_union_arcs G A I J dis,card_union_of_disjoint dis,union_arcs G I J dis]
  omega
theorem shifted_subset_cost (hp : PrefixChain A P n) (rm : Removes G A P n)
    (hx : x ≤ t) (ht : t ≤ n) {H : Finset V} (inc : H ⊆ P t \ P x) :
    let Y := P t \ P x
    isolatedCost G A (Y \ H) ≤ -(Y.card:ℤ)+7*(H.card:ℤ)-(arcs G H H:ℤ)+
      2*(arcs G (P x) Y:ℤ) := by
  let Y := P t \ P x
  let L := Y \ H
  have dy : Disjoint (P x) Y := disjoint_left.mpr (fun _ h hy => (mem_sdiff.mp hy).2 h)
  have dl : Disjoint H L := disjoint_left.mpr (fun _ h hl => (mem_sdiff.mp hl).2 h)
  have xy : P x ∪ Y = P t := by rw [union_comm]; exact sdiff_union_of_subset (hp.mono hx ht)
  have hl : H ∪ L = Y := by rw [union_comm]; exact sdiff_union_of_subset inc
  have c := card_union_of_disjoint dy
  have ys := isolated_split G A _ _ dy
  have ls := isolated_split G A _ _ dl
  have degree := left_union_arcs G H H L dl
  rw [xy] at c ys
  rw [hl] at ls degree
  rw [arcs_comm G Y H,arcs_comm G L H] at degree
  have decl := removal_cost_interval G hp rm hx ht
  have cx := hp.card (hx.trans ht)
  have ct := hp.card ht
  have ya : Y ⊆ A := sdiff_subset.trans (hp.subset ht)
  have degreeA : arcs G H Y ≤ arcs G H A :=
    sum_le_sum (fun v _ => into_mono G v ya)
  have iso : isolatedCost G A H = 2*(arcs G H A:ℤ)-7*(H.card:ℤ)-(arcs G H H:ℤ) := rfl
  change isolatedCost G A L ≤ -(Y.card:ℤ)+7*(H.card:ℤ)-(arcs G H H:ℤ)+
    2*(arcs G (P x) Y:ℤ)
  omega
theorem first_integer_above (z : ℚ) (hz : 0 ≤ z) (cap : z < t) :
    ∃ j ≤ t, z < j ∧ (j:ℚ) ≤ z+1 := by
  let J := (range (t+1)).filter fun i : ℕ => z < (i:ℚ)
  have has : t ∈ J := mem_filter.mpr ⟨mem_range.mpr (by omega),cap⟩
  obtain ⟨j,hj,first⟩ := J.exists_min_image id ⟨t,has⟩
  obtain ⟨lim,lo⟩ := mem_filter.mp hj
  have jt := mem_range.mp lim
  refine ⟨j,by omega,lo,?_⟩
  cases j with
  | zero => simp at lo; linarith only [lo,hz]
  | succ i =>
    have last : (i:ℚ) ≤ z := by
      by_contra! bad
      have : i+1 ≤ i := first i (mem_filter.mpr ⟨mem_range.mpr (by omega),bad⟩)
      omega
    rw [Nat.cast_succ]
    exact add_le_add_left last _
variable [Fintype V]
theorem subset_excess_range (reg : G.IsRegularOfDegree 7) {L S : Finset V}
    (core : IsTwoCore G L S) (bound : L.card ≤ t) :
    0 ≤ (doubleExcess G S:ℚ)/2 ∧ (doubleExcess G S:ℚ)/2 ≤ 5*(t:ℚ)/2 := by
  have num := (card_le_card core.1).trans bound
  have lower : 2*S.card ≤ arcs G S S := by
    calc
      _ = ∑ _v ∈ S, (2:ℕ) := by simp [Nat.mul_comm]
      _ ≤ _ := sum_le_sum (fun v hv => core.2.1 v hv)
  have upper := split_arcs G S S reg
  have range : 0 ≤ doubleExcess G S ∧ doubleExcess G S ≤ 5*(t:ℤ) := by
    unfold doubleExcess
    omega
  have r : (0:ℚ) ≤ (doubleExcess G S:ℚ) ∧ (doubleExcess G S:ℚ) ≤ 5*(t:ℚ) := by
    exact_mod_cast range
  constructor <;> linarith only [r.1,r.2]
def SubsetOrders (A L S : Finset V) (Q : ℕ → Finset V) (t : ℕ) (δ : ℚ) : Prop :=
  ∀ j ≤ t, isolatedCost G A L + 2*(arcs G L (Q j):ℤ) < 0 →
    ∃ U : ℕ → Finset V, PrefixChain L U L.card ∧
      ∀ i ≤ L.card, (isolatedCost G A (U i):ℚ) + 2*(arcs G (U i) (Q j):ℚ) ≤
        (1773/5000)*((doubleExcess G S:ℚ)/2) + δ
theorem charge_from_subset_order (reg : G.IsRegularOfDegree 7)
    (exc : ¬ ∃ D, Friendly G D) (minA : MinimumLegal G A)
    (hq : Peels G Aᶜ Q) (tq : t ≤ Aᶜ.card)
    {L S : Finset V} (la : L ⊆ A) (bound : L.card ≤ t) (core : IsTwoCore G L S)
    (δ ε m : ℚ) (slack : 0 ≤ δ) (scale : 10*δ < (t:ℚ)) (hm : 132/125 ≤ m)
    (old : ∀ j, j ≤ t → m*j-ε ≤ (degreeWeight G Aᶜ (Q j):ℚ))
    (orders : SubsetOrders G A L S Q t δ) :
    -(isolatedCost G A L:ℚ)/2 ≤
      (69/100)*((doubleExcess G S:ℚ)/2) + (243/125)*(δ+1)+ε := by
  obtain ⟨elo,ehi⟩ := subset_excess_range G reg core bound
  let z := (1773/5000)*((doubleExcess G S:ℚ)/2) + δ
  have hz : 0 ≤ z := by unfold z; linarith only [elo,slack]
  have cap : z < t := by unfold z; linarith only [ehi,slack,scale]
  obtain ⟨j,hj,lo,hi⟩ := first_integer_above z hz cap
  have jq := hj.trans tq
  have nonneg : 0 ≤ isolatedCost G A L + 2*(arcs G L (Q j):ℤ) := by
    by_contra! neg
    obtain ⟨U,hu,small⟩ := orders j hj neg
    have final : isolatedCost G A (U L.card) + 2*(arcs G (U L.card) (Q j):ℤ) < 0 := by
      rw [hu.final_set]
      exact neg
    obtain ⟨i,hi',bad⟩ := required_peak G reg exc minA (hu.ambient la)
      (hq.1.truncate jq) (fun l hl => hq.2 l (hl.trans jq)) final
    have bad' : (j:ℚ) ≤ (isolatedCost G A (U i):ℚ) + 2*(arcs G (U i) (Q j):ℚ) := by
      exact_mod_cast bad
    exact lo.not_ge (bad'.trans (small i hi'))
  have capacity := contact_capacity G reg (Q := Q j) la
  rw [hq.1.card jq] at capacity
  have det : -(isolatedCost G A L) ≤ 2*(3*(j:ℤ)-degreeWeight G Aᶜ (Q j)) := by omega
  have det' : -(isolatedCost G A L:ℚ) ≤ 2*(3*(j:ℚ)-(degreeWeight G Aᶜ (Q j):ℚ)) := by
    exact_mod_cast det
  have mj := mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg j)
  unfold z at hi
  linarith only [elo,det',old j hj,mj,hi]
theorem interval_high_bound (reg : G.IsRegularOfDegree 7)
    (exc : ¬ ∃ D, Friendly G D) (minA : MinimumLegal G A)
    (hp : Peels G A P) (hq : Peels G Aᶜ Q) (good : FewTerminals G A P)
    (hx : x ≤ t) (ta : t ≤ A.card) (tb : t ≤ Aᶜ.card)
    {K H : Finset V} (core : IsTwoCore G (P t \ P x) K) (hk : H ⊆ K)
    (δ ε m : ℚ) (slack : 0 ≤ δ) (scale : 10*δ < (t:ℚ)) (hm : 132/125 ≤ m)
    (old : ∀ j, j ≤ t → m*j-ε ≤ (degreeWeight G Aᶜ (Q j):ℚ))
    (orders : ∀ S, IsTwoCore G ((P t \ P x) \ H) S →
      SubsetOrders G A ((P t \ P x) \ H) S Q t δ) :
    let Y := P t \ P x
    (arcs G H H:ℚ)/2 - (7/2)*(H.card:ℚ) - (69/100)*lowOmega G K (K \ H) ≤
      (arcs G (P x) Y:ℚ) - (Y.card:ℚ)/2 + (243/125)*(δ+1)+ε := by
  let Y := P t \ P x
  let L := Y \ H
  obtain ⟨S,coreS⟩ := leaf_strip G L
  have sub : L ⊆ P t := sdiff_subset.trans sdiff_subset
  have bound := (card_le_card sub).trans (hp.1.card ta).le
  have charge := charge_from_subset_order G reg exc minA hq tb
    (sub.trans (hp.1.subset ta)) bound coreS δ ε m slack scale hm old (orders S coreS)
  have excess := subset_excess_weight G core (H := H) coreS.1
  have raw := shifted_subset_cost G hp.1 good.1 hx ta (hk.trans core.1)
  have raw' : (isolatedCost G A L:ℚ) ≤ -(Y.card:ℚ)+7*(H.card:ℚ)-
      (arcs G H H:ℚ)+2*(arcs G (P x) Y:ℚ) := by exact_mod_cast raw
  change (arcs G H H:ℚ)/2 - (7/2)*(H.card:ℚ) - (69/100)*lowOmega G K (K \ H) ≤
      (arcs G (P x) Y:ℚ) - (Y.card:ℚ)/2 + (243/125)*(δ+1)+ε
  linarith only [raw',charge,excess]
end DegreeSevenIntervals
end

-- SevenLaws
section
namespace DegreeSevenIntervals
open Finset DegreeSevenCertificate
open DegreeSevenFirst (gain)
def BasicAt (T : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], G.IsRegularOfDegree 7 →
    ∀ (A Y W K : Finset V) (t : ℕ), T ≤ t → Y.card ≤ t →
    Y ⊆ A → W ⊆ Aᶜ → IsTwoCore G Y K →
    ∃ (n : ℕ) (p k : ℕ → ℚ),
      (∀ j, j ≤ n → 0 ≤ p j ∧ p j ≤ 1 ∧ 0 ≤ k j ∧ k j ≤ 1773/5000 ∧
        ∀ v : ℚ, 0 ≤ v → v ≤ 2 → k j-v*p j ≤ gain v) ∧
      Mesh G A Y W n (fun j =>
        p j*cost G A W Y + k j*((doubleExcess G K:ℚ)/2) + (t:ℚ)/20000000) ((t:ℚ)/20000000)
def BasicLaw : Prop := ∃ T, BasicAt T
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
def highSet (K : Finset V) : Finset V := K.filter fun v => 6 ≤ into G v K
variable [Fintype V] {A : Finset V} {P Q : ℕ → Finset V} {t x y : ℕ}
omit [DecidableEq V] [Fintype V] in
theorem core_to_raw {K Y : Finset V} {u : ℕ}
    (h : doubleExcess G K ≤ doubleExcess G Y + 2*(u:ℤ))
    (small : 10000000*(u+4) ≤ t) :
    (doubleExcess G K:ℚ)/2 ≤ rawExcess G Y + (t:ℚ)/10000000 := by
  have cast : (doubleExcess G K:ℚ) ≤ (doubleExcess G Y:ℚ)+2*u := by exact_mod_cast h
  have hs : 10000000*((u:ℚ)+4) ≤ t := by exact_mod_cast small
  have val : (doubleExcess G Y:ℚ) = 2*rawExcess G Y := by
    unfold doubleExcess rawExcess
    push_cast
    ring
  linarith only [val,cast,hs]
theorem enough_space (T B h : ℕ) :
    ∃ L : ℕ, ∀ a n : ℕ, L ≤ a → a*L ≤ n →
      T ≤ a ∧ 10000000*(B+4) ≤ a ∧ 1000*(2*h+1)^3 ≤ a ∧
      8^(2*(2*h)+3)*a < n := by
  let q := 8^(2*(2*h)+3)
  let L := T+10000000*(B+4)+1000*(2*h+1)^3+q+1
  refine ⟨L,?_⟩
  intro a n hL hn
  have aux (a q c : ℕ) (ha : T+10000000*(B+4)+c+q+1 ≤ a) :
      0 < a ∧ T ≤ a ∧ 10000000*(B+4) ≤ a ∧ c ≤ a := by omega
  obtain ⟨pos,h1,h2,h3⟩ := aux a q (1000*(2*h+1)^3) hL
  have sm : q < L := Nat.lt_succ_of_le (Nat.le_add_left _ _)
  have less := Nat.mul_lt_mul_of_pos_left sm pos
  rw [Nat.mul_comm a q] at less
  exact ⟨h1,h2,h3,lt_of_lt_of_le less hn⟩
theorem first_from_law (law : BasicLaw) (r : Row) :
    AtScale FewTerminals r BasicSample := by
  obtain ⟨T,base⟩ := law
  intro B
  obtain ⟨h,he⟩ : ∃ h : ℕ, 10000000 ≤ h := ⟨_,le_rfl⟩
  obtain ⟨L,lim⟩ := enough_space T B h
  refine ⟨L,?_⟩
  intro V _ _ G _ reg exc A mn P Q hp hq gp gq t big space ta tb oldp oldq x y cross
  obtain ⟨tg,_,large,far⟩ := lim t _ big space
  have small := (Nat.mul_le_mul_right _ he).trans
    (terminal_budget G gp h (by omega) ta large far)
  have _ : Nonempty V := Fintype.card_pos_iff.mp (by have := card_le_univ A; have := cross.2.2.1; omega)
  obtain ⟨K,core,edge,_,_⟩ := two_core_resources G reg exc mn hp gp ta cross.1
  let Y := P t \ P x
  have sub : Y ⊆ A := sdiff_subset.trans (hp.1.subset ta)
  have sz : Y.card ≤ t := (card_le_card (sdiff_subset : Y ⊆ P t)).trans (hp.1.card ta).le
  have opp := hq.1.subset (cross.2.1.trans tb)
  obtain ⟨n,p,k,par,mesh⟩ := base V G reg A Y (Q y) K t tg sz sub opp core
  obtain ⟨S,chain,hS⟩ := mesh_order G reg sub opp mesh
  refine ⟨S,chain,?_⟩
  intro i hi
  obtain ⟨j,hj,c⟩ := hS i hi
  obtain ⟨lp,up,lk,uk,env⟩ := par j hj
  refine ⟨p j,k j,lp,up,lk,by linarith only [uk],env,?_⟩
  have a := mul_le_mul_of_nonneg_left (core_to_raw G edge small) lk
  have b := mul_le_mul_of_nonneg_right uk (Nat.cast_nonneg (α:=ℚ) t)
  change cost G A (Q y) (S i) ≤ p j*cost G A (Q y) Y + k j*rawExcess G Y + (t:ℚ)/1000000
  linarith only [a,b,c,Nat.cast_nonneg (α:=ℚ) t]
end DegreeSevenIntervals
end

-- SevenIncidence
section
namespace DegreeSevenIntervals
open Finset DegreeSevenCertificate
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
noncomputable def starEdges (K : Finset V) : Finset (V × V) :=
  ((K ×ˢ K).filter (fun e => G.Adj e.1 e.2)).filter
    (fun e => Fintype.equivFin V e.1 < Fintype.equivFin V e.2)
omit [DecidableEq V] in
theorem mem_starEdges {K : Finset V} {e : V × V} :
    e ∈ starEdges G K ↔
    ((e.1 ∈ K ∧ e.2 ∈ K) ∧ G.Adj e.1 e.2) ∧
      Fintype.equivFin V e.1 < Fintype.equivFin V e.2 := by
  simp only [starEdges,mem_filter,mem_product]
omit [DecidableEq V] in
theorem starEdges_unique {K : Finset V} {v w : V} (hv : v ∈ K) (hw : w ∈ K)
    (adj : G.Adj v w) :
    ((v,w) ∈ starEdges G K ∧ (w,v) ∉ starEdges G K) ∨
    ((w,v) ∈ starEdges G K ∧ (v,w) ∉ starEdges G K) := by
  have ne := (Fintype.equivFin V).injective.ne adj.ne
  rcases lt_or_gt_of_ne ne with h | h
  · exact Or.inl ⟨(mem_starEdges G).mpr ⟨⟨⟨hv,hw⟩,adj⟩,h⟩,
      fun f => h.not_ge ((mem_starEdges G).mp f).2.le⟩
  · exact Or.inr ⟨(mem_starEdges G).mpr ⟨⟨⟨hw,hv⟩,adj.symm⟩,h⟩,
      fun f => h.not_ge ((mem_starEdges G).mp f).2.le⟩
theorem starEdges_restrict {K I : Finset V} (inc : I ⊆ K) :
    (starEdges G K).filter (fun e => e.1 ∈ I ∧ e.2 ∈ I) = starEdges G I := by
  ext e
  rw [mem_filter,mem_starEdges,mem_starEdges]
  constructor
  · rintro ⟨⟨⟨_,adj⟩,lt⟩,m⟩
    exact ⟨⟨m,adj⟩,lt⟩
  · rintro ⟨⟨m,adj⟩,lt⟩
    exact ⟨⟨⟨⟨inc m.1,inc m.2⟩,adj⟩,lt⟩,m⟩
omit [DecidableEq V] in
theorem starEdges_endpoints (K : Finset V) (f : V → ℚ) :
    (∑ e ∈ starEdges G K, (f e.1 + f e.2)) =
      ∑ v ∈ K, (into G v K:ℚ)*f v := by
  let D := (K ×ˢ K).filter (fun e => G.Adj e.1 e.2)
  let R : V × V → Prop := fun e => Fintype.equivFin V e.1 < Fintype.equivFin V e.2
  let _ : DecidablePred R := fun _ => by unfold R; infer_instance
  have rev : (∑ e ∈ D.filter R, f e.2) =
      ∑ e ∈ D.filter (fun e => ¬ R e), f e.1 := by
    refine sum_bij' (fun e _ => e.swap) (fun e _ => e.swap) ?_ ?_ ?_ ?_ ?_
    · intro e he
      obtain ⟨hd,lt⟩ := mem_filter.mp he
      obtain ⟨pair,adj⟩ := mem_filter.mp hd
      have pair' := mem_product.mp pair
      refine mem_filter.mpr ⟨?_,?_⟩
      · exact mem_filter.mpr ⟨mem_product.mpr ⟨pair'.2,pair'.1⟩,adj.symm⟩
      · exact not_lt_of_ge (le_of_lt lt)
    · intro e he
      obtain ⟨hd,nlt⟩ := mem_filter.mp he
      obtain ⟨pair,adj⟩ := mem_filter.mp hd
      have pair' := mem_product.mp pair
      have neq := (Fintype.equivFin V).injective.ne adj.ne
      refine mem_filter.mpr ⟨?_,?_⟩
      · exact mem_filter.mpr ⟨mem_product.mpr ⟨pair'.2,pair'.1⟩,adj.symm⟩
      · exact lt_of_le_of_ne (le_of_not_gt nlt) neq.symm
    · intro e _; exact Prod.swap_swap e
    · intro e _; exact Prod.swap_swap e
    · intro e _; rfl
  have both := sum_filter_add_sum_filter_not D R (fun e => f e.1)
  change (∑ e ∈ D.filter R, (f e.1 + f e.2)) = _
  rw [sum_add_distrib,rev,both]
  unfold D
  rw [sum_filter,sum_product]
  apply sum_congr rfl
  intro v _
  have h : (∑ w ∈ K.filter (G.Adj v), f v) = (into G v K:ℚ)*f v := by
    rw [sum_const,nsmul_eq_mul]; rfl
  rw [sum_filter] at h
  exact h
omit [DecidableEq V] in
theorem starEdges_card (K : Finset V) :
    ((starEdges G K).card:ℚ) = (arcs G K K:ℚ)/2 := by
  have h := starEdges_endpoints G K (fun _ => 1)
  simp only [sum_add_distrib,sum_const,nsmul_one,mul_one] at h
  unfold arcs
  rw [Nat.cast_sum]
  linarith only [h]
def Typed (Y K : Finset V) (τ : V → Kind) : Prop :=
  ∀ v ∈ K, (τ v).degree = into G v K ∧
    ((τ v).flag = true ↔ 0 < into G v (Y \ K)) ∧ τ v ∈ kinds
noncomputable def starKinds (τ : V → Kind) (e : V × V) : Kind × Kind := by
  classical
  exact if (τ e.1,τ e.2) ∈ typePairs then (τ e.1,τ e.2) else (τ e.2,τ e.1)
variable {Y K I : Finset V} {τ : V → Kind}
theorem starKinds_listed (typed : Typed G Y K τ) :
    ∀ e ∈ starEdges G K, starKinds τ e ∈ typePairs := by
  classical
  intro e he
  obtain ⟨hx,hy⟩ := ((mem_starEdges G).mp he).1.1
  have key : (τ e.1,τ e.2) ∈ typePairs ∨ (τ e.2,τ e.1) ∈ typePairs :=
    listed_pair (typed _ hx).2.2 (typed _ hy).2.2
  unfold starKinds
  split
  · assumption
  · exact key.resolve_left (by assumption)
omit [Fintype V] [DecidableEq V] in
theorem starKinds_columns (τ : V → Kind) (e : V × V) :
    omegaColumn (starKinds τ e).1 (starKinds τ e).2 = omegaColumn (τ e.1) (τ e.2) ∧
    flagColumn (starKinds τ e).1 (starKinds τ e).2 = flagColumn (τ e.1) (τ e.2) ∧
    highColumn (starKinds τ e).1 (starKinds τ e).2 = highColumn (τ e.1) (τ e.2) := by
  classical
  unfold starKinds
  split
  · exact ⟨rfl,rfl,rfl⟩
  · dsimp only [omegaColumn,flagColumn,highColumn]
    exact ⟨by ring,by ring,by ring⟩
theorem star_low_omega (typed : Typed G Y K τ) (inc : I ⊆ K) :
    (∑ e ∈ starEdges G I, omegaColumn (τ e.1) (τ e.2)) = lowOmega G K I := by
  let f : V → ℚ := fun v => 1/2-1/(τ v).d
  calc
    _ = ∑ e ∈ starEdges G I, (f e.1+f e.2) := by
      apply sum_congr rfl
      intro e _
      unfold omegaColumn f
      ring
    _ = ∑ v ∈ I, (into G v I:ℚ)*f v := starEdges_endpoints G I f
    _ = _ := by
      unfold lowOmega
      apply sum_congr rfl
      intro v hv
      unfold f Kind.d
      rw [(typed v (inc hv)).1]
      ring
theorem star_omega (core : IsTwoCore G Y K) (typed : Typed G Y K τ) :
    omegaSum (starEdges G K) (starKinds τ) = (doubleExcess G K:ℚ)/2 := by
  calc
    _ = ∑ e ∈ starEdges G K, omegaColumn (τ e.1) (τ e.2) :=
      sum_congr rfl (fun e _ => (starKinds_columns τ e).1)
    _ = lowOmega G K K := star_low_omega G typed Subset.rfl
    _ = ∑ v ∈ K, ((into G v K:ℚ)/2-1) := by
      apply sum_congr rfl
      intro v hv
      have h : 0 < (into G v K:ℚ) := by
        exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) (core.2.1 v hv))
      rw [div_self h.ne']
    _ = _ := by
      unfold doubleExcess arcs
      simp only [sum_sub_distrib,div_eq_mul_inv,← sum_mul]
      simp
      ring
theorem star_marker (core : IsTwoCore G Y K)
    (f : V → ℕ) (p : V → Prop) [DecidablePred p]
    (hf : ∀ v ∈ K, f v = if p v then 1 else 0) :
    (∑ e ∈ starEdges G K, ((f e.1:ℚ)/(into G e.1 K:ℚ) +
      (f e.2:ℚ)/(into G e.2 K:ℚ))) = ((K.filter p).card:ℚ) := by
  rw [starEdges_endpoints G K (fun v => (f v:ℚ)/(into G v K:ℚ))]
  calc
    _ = ∑ v ∈ K, if p v then (1:ℚ) else 0 := by
      apply sum_congr rfl
      intro v hv
      have h : 0 < (into G v K:ℚ) := by
        exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) (core.2.1 v hv))
      rw [mul_div_cancel₀ _ h.ne', hf v hv]
      split <;> norm_num
    _ = _ := sum_boole p K
theorem star_flags (core : IsTwoCore G Y K) (typed : Typed G Y K τ) :
    flagSum (starEdges G K) (starKinds τ) =
      ((K.filter (fun v => 0 < into G v (Y \ K))).card:ℚ) := by
  let p : V → Prop := fun v => 0 < into G v (Y \ K)
  let _ : DecidablePred p := fun _ => by unfold p; infer_instance
  have h : ∀ v ∈ K, (τ v).flagged = if p v then 1 else 0 := by
    intro v hv
    simp only [Kind.flagged,p,(typed v hv).2.1]
  rw [← star_marker G core (fun v => (τ v).flagged) p h]
  unfold flagSum
  apply sum_congr rfl
  intro e he
  obtain ⟨hx,hy⟩ := ((mem_starEdges G).mp he).1.1
  rw [(starKinds_columns τ e).2.1]
  unfold flagColumn Kind.d
  rw [(typed _ hx).1,(typed _ hy).1]
theorem star_high (core : IsTwoCore G Y K) (typed : Typed G Y K τ) :
    let H := highSet G K
    highSum (starEdges G K) (starKinds τ) =
      (arcs G H H:ℚ)/2 - (7/2)*(H.card:ℚ) - (69/100)*lowOmega G K (K \ H) := by
  let H := highSet G K
  let J := K \ H
  have hk : H ⊆ K := filter_subset _ _
  have jk : J ⊆ K := sdiff_subset
  let f : V → ℕ := fun v => (τ v).high
  let p : V → Prop := fun v => 6 ≤ into G v K
  let _ : DecidablePred p := fun _ => by unfold p; infer_instance
  have h : ∀ v ∈ K, f v = if p v then 1 else 0 := by
    intro v hv
    simp only [f,Kind.high,p,(typed v hv).1]
  have highMark := star_marker G core f p h
  let Hterm : V × V → ℚ := fun e => if e.1 ∈ H ∧ e.2 ∈ H then 1 else 0
  let Jterm : V × V → ℚ := fun e =>
    if e.1 ∈ J ∧ e.2 ∈ J then omegaColumn (τ e.1) (τ e.2) else 0
  let middle : V × V → ℚ := fun e =>
    (f e.1:ℚ)/(into G e.1 K:ℚ)+(f e.2:ℚ)/(into G e.2 K:ℚ)
  have hsum : (∑ e ∈ starEdges G K, Hterm e) = (arcs G H H:ℚ)/2 := by
    unfold Hterm
    rw [← sum_filter,starEdges_restrict G hk,sum_const,nsmul_one,starEdges_card]
  have jsum : (∑ e ∈ starEdges G K, Jterm e) = lowOmega G K J := by
    unfold Jterm
    rw [← sum_filter,starEdges_restrict G jk,star_low_omega G typed jk]
  have msum : (∑ e ∈ starEdges G K, middle e) = (H.card:ℚ) := highMark
  have split_edge (e : V × V) (he : e ∈ starEdges G K) :
      highColumn (starKinds τ e).1 (starKinds τ e).2 =
        Hterm e - (7/2)*middle e - (69/100)*Jterm e := by
    obtain ⟨hx,hy⟩ := ((mem_starEdges G).mp he).1.1
    rw [(starKinds_columns τ e).2.2]
    have ht1 := (typed _ hx).1
    have ht2 := (typed _ hy).1
    unfold highColumn Hterm Jterm middle f J H highSet
    simp only [Kind.high,Kind.low,Kind.d,ht1,ht2,mem_filter,mem_sdiff,hx,hy,true_and]
    by_cases x : 6 ≤ into G e.1 K <;> by_cases y : 6 ≤ into G e.2 K <;>
      simp [x,y,lt_iff_not_ge]
  calc
    _ = ∑ e ∈ starEdges G K, (Hterm e - (7/2)*middle e - (69/100)*Jterm e) :=
      sum_congr rfl split_edge
    _ = _ := by rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum,hsum,msum,jsum]
theorem star_incidence (reg : G.IsRegularOfDegree 7) {t : ℕ} (small : Y.card ≤ t)
    (core : IsTwoCore G Y K) (typed : Typed G Y K τ) :
    let H := highSet G K
    let edges := starEdges G K
    let ij := starKinds τ
    (∀ e ∈ edges, ij e ∈ typePairs) ∧
    2*(edges.card:ℚ) ≤ 7*t ∧
    omegaSum edges ij = (doubleExcess G K:ℚ)/2 ∧
    flagSum edges ij = ((K.filter (fun v => 0 < into G v (Y \ K))).card:ℚ) ∧
    highSum edges ij = (arcs G H H:ℚ)/2 - (7/2)*(H.card:ℚ) -
      (69/100)*lowOmega G K (K \ H) := by
  refine ⟨starKinds_listed G typed,?_,star_omega G core typed,star_flags G core typed,
    star_high G core typed⟩
  have deg := split_arcs G K K reg
  have kt := (card_le_card core.1).trans small
  have cap : (arcs G K K:ℚ) ≤ 7*(t:ℚ) := by
    exact_mod_cast (show arcs G K K ≤ 7*t by omega)
  rw [starEdges_card]
  linarith only [cap]
def vertexKind (A Y W K : Finset V) (v : V) : Kind :=
  let d := into G v K
  let h := into G v A + into G v W - 4
  if 0 < into G v (Y \ K) then ⟨d,0,true⟩ else ⟨d,min h (d/2),false⟩
theorem listed_unflagged (d l : ℕ) (lo : 2 ≤ d) (hi : d ≤ 7)
    (lower : d ≤ l+4) (upper : l ≤ d/2) : (⟨d,l,false⟩ : Kind) ∈ kinds := by
  have cases : d=2 ∨ d=3 ∨ d=4 ∨ d=5 ∨ d=6 ∨ d=7 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [kinds] <;> omega
theorem listed_flag (d : ℕ) (lo : 2 ≤ d) (hi : d ≤ 6) :
    (⟨d,0,true⟩ : Kind) ∈ kinds := by
  have cases : d=2 ∨ d=3 ∨ d=4 ∨ d=5 ∨ d=6 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl <;> simp [kinds]
theorem vertexKind_typed (reg : G.IsRegularOfDegree 7)
    (A Y W K : Finset V) (sub : Y ⊆ A) (core : IsTwoCore G Y K) :
    Typed G Y K (vertexKind G A Y W K) := by
  intro v hv
  have deg := core.2.1 v hv
  have maxdeg := degree_split G reg v A
  have inc := into_mono G v (core.1.trans sub)
  have maxK : into G v K ≤ 7 := by omega
  unfold vertexKind
  dsimp only
  split
  · rename_i flag
    have extra : into G v (Y \ K) + into G v K = into G v Y := by
      have dis : Disjoint ((Y \ K).filter (G.Adj v)) (K.filter (G.Adj v)) := by
        apply disjoint_left.mpr
        intro w hw hw'
        exact (mem_sdiff.mp (mem_filter.mp hw).1).2 (mem_filter.mp hw').1
      unfold into
      rw [← card_union_of_disjoint dis,← filter_union,sdiff_union_of_subset core.1]
    have ya := into_mono G v sub
    exact ⟨rfl,iff_of_true rfl flag,listed_flag _ deg (by omega)⟩
  · rename_i notFlag
    refine ⟨rfl,iff_of_false (by simp) notFlag,listed_unflagged _ _ deg maxK ?_ ?_⟩
    · omega
    · exact min_le_right _ _
end DegreeSevenIntervals
end

-- SevenTotal
section
namespace DegreeSevenAngle
open Real Finset Filter DegreeSevenIntervals DegreeSevenAffinity
open DegreeSevenWalk DegreeSevenCertificate
noncomputable def modelCorr (i j : ℕ) :=
  (√((i:ℝ)-1) + √((j:ℝ)-1)) / √((i:ℝ)*j)
theorem angle_uniform {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, ∀ i j : ℕ, 2 ≤ i → i ≤ 7 → 2 ≤ j → j ≤ 7 →
      arccos (modelCorr i j - √(2/(L:ℝ))) / π ≤
        (3546/10000:ℝ)*(1-1/(i:ℝ)-1/(j:ℝ)) + ε := by
  have lim (r : ℝ) : Tendsto (fun L : ℕ => arccos (r - √(2/(L:ℝ))) / π)
      atTop (nhds (arccos r / π)) := by
    simpa only [Real.sqrt_zero,sub_zero] using
      ((tendsto_const_nhds (x:=r)).sub
        (tendsto_const_div_atTop_nhds_zero_nat (2:ℝ)).sqrt).arccos.div_const π
  have all : ∀ᶠ L : ℕ in atTop, ∀ i j : Fin 6,
      arccos (modelCorr (i.val+2) (j.val+2) - √(2/(L:ℝ))) / π <
      arccos (modelCorr (i.val+2) (j.val+2)) / π + ε := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    exact (lim _).eventually_lt_const (lt_add_of_pos_right _ he)
  apply all.mono
  intro L h i j h1 h2 h3 h4
  have hh := h ⟨i-2,by omega⟩ ⟨j-2,by omega⟩
  simp only [Nat.sub_add_cancel h1, Nat.sub_add_cancel h3] at hh
  exact hh.le.trans (add_le_add_left (normalized_angle h1 h2 h3 h4) _)
theorem total_angle {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, ∀ (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj], G.IsRegularOfDegree 7 →
    ∀ Y K : Finset V, IsTwoCore G Y K →
    (∑ e ∈ starEdges G K,
      arccos (affinity K (endpoint G K e.1 L) (endpoint G K e.2 L)) / π) ≤
      (3546/10000:ℝ) * ((doubleExcess G K:ℝ)/2) + ε*Y.card := by
  apply ((angle_uniform (show 0 < ε/4 by positivity)).and
    (eventually_gt_atTop (0:ℕ))).mono
  rintro L ⟨ang,pos⟩ V _ _ G _ reg Y K core
  let τ := vertexKind G Y Y ∅ K
  have ty : Typed G Y K τ := vertexKind_typed G reg Y Y ∅ K Subset.rfl core
  obtain ⟨_,sz,wt,_,_⟩ := star_incidence G reg (show Y.card ≤ Y.card from le_rfl) core ty
  let w := fun e : V × V => omegaColumn (starKinds τ e).1 (starKinds τ e).2
  have weights : (∑ e ∈ starEdges G K, (w e:ℝ)) = (doubleExcess G K:ℝ)/2 := by
    change (∑ e ∈ starEdges G K, w e) = _ at wt
    exact_mod_cast wt
  have size : 2*((starEdges G K).card:ℝ) ≤ 7*(Y.card:ℝ) := by exact_mod_cast sz
  have edge (e : V × V) (h : e ∈ starEdges G K) :
      arccos (affinity K (endpoint G K e.1 L) (endpoint G K e.2 L)) / π ≤
      (3546/10000:ℝ)*(w e:ℝ) + ε/4 := by
    obtain ⟨⟨⟨hi,hj⟩,adj⟩,_⟩ := (mem_starEdges G).mp h
    have i := degree_split G reg e.1 K
    have j := degree_split G reg e.2 K
    have hcov := center_spoke_covariance G core hi hj adj pos
    refine (div_le_div_of_nonneg_right (Real.arccos_le_arccos hcov) Real.pi_pos.le).trans ?_
    unfold w
    rw [(starKinds_columns τ e).1]
    unfold omegaColumn Kind.d
    rw [(ty e.1 hi).1, (ty e.2 hj).1]
    push_cast
    exact ang _ _ (core.2.1 e.1 hi) (by omega) (core.2.1 e.2 hj) (by omega)
  apply (sum_le_sum edge).trans
  rw [sum_add_distrib,← mul_sum,weights,sum_const,nsmul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_right size he.le,
    mul_nonneg he.le (Nat.cast_nonneg (α:=ℝ) Y.card)]
end DegreeSevenAngle
end

-- SevenDirected
section
open MeasureTheory Set ProbabilityTheory Real
open scoped ENNReal
noncomputable section
namespace DegreeSevenPolar
variable {ι : Type} [Fintype ι]
theorem normal_label {u : ι → ℝ} (hu : ∑ i, (u i)^2 = 1) :
    (law ι).map (label u) = normal := by
  have eq : ∑ i, u i * u i = cos 0 := by simp only [← sq,hu,cos_zero]
  have h := congrArg (Measure.map (Prod.fst : ℝ × ℝ → ℝ)) (pair_law hu hu eq)
  rw [Measure.map_map measurable_fst (meas_two ..),
    Measure.map_map measurable_fst (meas_rotated ..)] at h
  change (law ι).map (label u) = (normal.prod normal).map Prod.fst at h
  simpa using h
theorem label_cdf {u : ι → ℝ} (hu : ∑ i, (u i)^2 = 1) (z : ℝ) :
    (law ι).real {x | label u x ≤ z} = cdf normal z := by
  rw [cdf_eq_real, ← normal_label (ι:=ι) hu]
  rw [measureReal_def, measureReal_def]
  rw [Measure.map_apply (meas_label u) measurableSet_Iic]
  rfl
theorem directed {u v : ι → ℝ} (hu : ∑ i, (u i)^2 = 1) (hv : ∑ i, (v i)^2 = 1)
    (z : ℝ) :
    (law ι).real {x | label u x ≤ z ∧ z < label v x} ≤
      (rexp (-(z^2/2))/2) * (arccos (∑ i, u i*v i) / π) := by
  let a := arccos (∑ i, u i*v i)
  let R : Set (ℝ × ℝ) := {p | z < p.1 ∧ p.2 ≤ z}
  have m : MeasurableSet R :=
    (measurableSet_lt measurable_const measurable_fst).inter
       (measurableSet_le measurable_snd measurable_const)
  have range : (∑ i, u i*v i)^2 ≤ 1 := by
    simpa only [hu,hv,one_mul] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  have eq : ∑ i, v i*u i = cos a := by
    unfold a
    rw [cos_arccos (by nlinarith) (by nlinarith)]
    exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  have h := congrArg (fun μ : Measure (ℝ × ℝ) => μ R) (pair_law hv hu eq)
  rw [Measure.map_apply (meas_two ..) m,Measure.map_apply (meas_rotated ..) m] at h
  have out : (law ι) {x | label u x ≤ z ∧ z < label v x} =
      (normal.prod normal) (event a z) := by
    rw [← show rotated a ⁻¹' R = event a z from rfl, ← h]
    congr 1
    ext x
    exact and_comm
  rw [measureReal_def,out]
  apply (ENNReal.toReal_mono ENNReal.ofReal_ne_top (wedge (arccos_nonneg _) z)).trans
  rw [ENNReal.toReal_ofReal (by have := arccos_nonneg (∑ i, u i*v i); positivity),neg_div]
  exact le_of_eq (by ring)
end DegreeSevenPolar
end
end

-- SevenNormalGainPoly
section
namespace DegreeSevenNormal
open MeasureTheory Set Real DegreeSevenFirst
open scoped BigOperators
noncomputable def poly (n : ℕ) (u : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, (-u)^i / (i.factorial:ℝ)
theorem poly_add (n : ℕ) (u : ℝ) :
    poly (n+1) u = poly n u + (-u)^n/(n.factorial:ℝ) := by
  exact Finset.sum_range_succ _ n
theorem poly_continuous (n : ℕ) : Continuous (poly n) := by
  unfold poly
  exact continuous_finsetSum _ (fun _ _ => by fun_prop)
theorem integrate_poly (n : ℕ) (u : ℝ) :
    poly (n+1) u = 1 - ∫ x in (0:ℝ)..u, poly n x := by
  induction n with
  | zero => simp [poly]
  | succ n ih =>
    have h := (poly_continuous n).intervalIntegrable (μ:=volume) 0 u
    have g : IntervalIntegrable (fun x : ℝ => (-1:ℝ)^n / (n.factorial:ℝ) * x^n)
        volume 0 u := (by fun_prop : Continuous _).intervalIntegrable _ _
    have eq (x : ℝ) : poly (n+1) x =
        poly n x + ((-1:ℝ)^n / (n.factorial:ℝ))*x^n := by
      rw [poly_add,neg_pow]
      ring
    rw [poly_add (n+1),ih]
    simp_rw [eq]
    rw [intervalIntegral.integral_add h g,intervalIntegral.integral_const_mul,
        integral_pow,zero_pow (Nat.succ_ne_zero _),sub_zero]
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
    rw [neg_pow, pow_succ (-1:ℝ),div_mul_eq_div_div]
    ring
theorem alternating_bound (n : ℕ) :
    ∀ u : ℝ, 0 ≤ u →
      (n % 2 = 0 → poly n u ≤ exp (-u)) ∧
      (n % 2 = 1 → exp (-u) ≤ poly n u) := by
  induction n with
  | zero =>
    intro u _
    simp [poly,(exp_pos (-u)).le]
  | succ n ih =>
    intro u hu
    have hexp : exp (-u) = 1 - ∫ x in (0:ℝ)..u, exp (-x) := by
      rw [intervalIntegral.integral_comp_neg exp,integral_exp,neg_zero,exp_zero]
      ring
    have h := (poly_continuous n).intervalIntegrable (μ:=volume) 0 u
    have g : IntervalIntegrable (fun x : ℝ => exp (-x)) volume 0 u :=
      (by fun_prop : Continuous (fun x : ℝ => exp (-x))).intervalIntegrable _ _
    rw [integrate_poly n,hexp]
    constructor
    · intro he
      apply sub_le_sub_left
      exact intervalIntegral.integral_mono_on hu g h (fun x hx => (ih x hx.1).2 (by omega))
    · intro ho
      apply sub_le_sub_left
      exact intervalIntegral.integral_mono_on hu h g (fun x hx => (ih x hx.1).1 (by omega))
theorem exp_majorant (u : ℝ) (hu : 0 ≤ u) : exp (-u) ≤ poly 21 u :=
  (alternating_bound 21 u hu).2 rfl
theorem triangle_term (b : ℝ) (n : ℕ) :
    (∫ x in (0:ℝ)..b, (b-x)*((-(x^2/2))^n/(n.factorial:ℝ))) =
    (-1:ℝ)^n*(b^2/2)^(n+1) /
      ((2*(n:ℝ)+1)*((n+1).factorial:ℝ)) := by
  let c : ℝ := (-1:ℝ)^n / (2^n * (n.factorial:ℝ))
  have eq (x : ℝ) : (b-x)*((-(x^2/2))^n/(n.factorial:ℝ)) =
      c * (b*x^(2*n) - x^(2*n+1)) := by
    unfold c
    rw [neg_pow,div_pow,pow_succ x (2*n),pow_mul,div_mul_eq_div_div]
    ring
  have h₁ : IntervalIntegrable (fun x : ℝ => b*x^(2*n)) volume 0 b :=
    (by fun_prop : Continuous (fun x : ℝ => b*x^(2*n))).intervalIntegrable _ _
  have h₂ : IntervalIntegrable (fun x : ℝ => x^(2*n+1)) volume 0 b :=
    (by fun_prop : Continuous (fun x : ℝ => x^(2*n+1))).intervalIntegrable _ _
  simp_rw [eq]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub h₁ h₂,
      intervalIntegral.integral_const_mul,integral_pow,integral_pow]
  simp only [zero_pow (Nat.succ_ne_zero _),sub_zero,Nat.factorial_succ,
    Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
  unfold c
  rw [pow_succ b (2*n+1),pow_succ b (2*n),pow_mul,div_pow,pow_succ (b^2),pow_succ (2:ℝ)]
  have f : 0 < (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
  field_simp
  ring
theorem triangle_polynomial (b : ℝ) (q : ℚ) (hq : b^2/2 = (q:ℝ)) (n : ℕ) :
    1 + (∫ x in (0:ℝ)..b, (b-x)*poly n (x^2/2)) =
      (bracket q n:ℝ) := by
  induction n with
  | zero => simp [poly,bracket]
  | succ n ih =>
    have h₁ : Continuous (fun x : ℝ => (b-x)*poly n (x^2/2)) :=
      (continuous_const.sub continuous_id).mul ((poly_continuous n).comp (by fun_prop))
    have h₂ : Continuous (fun x : ℝ => (b-x)*((-(x^2/2))^n/(n.factorial:ℝ))) := by
      fun_prop
    have eq (x : ℝ) : (b-x)*poly (n+1) (x^2/2) =
        (b-x)*poly n (x^2/2) + (b-x)*((-(x^2/2))^n/(n.factorial:ℝ)) := by
      rw [poly_add,mul_add]
    simp_rw [eq]
    rw [intervalIntegral.integral_add (h₁.intervalIntegrable 0 b)
      (h₂.intervalIntegrable 0 b), ← add_assoc, ih,triangle_term,hq,bracket]
    have hs : (-1:ℝ)^n = if n % 2 = 0 then 1 else -1 := by
      split
      · exact Even.neg_one_pow (Nat.even_iff.mpr (by assumption))
      · exact Odd.neg_one_pow (Nat.not_even_iff_odd.mp (fun e =>
          (by assumption : ¬ n % 2 = 0) (Nat.even_iff.mp e)))
    rw [hs]
    split <;> push_cast <;> ring
theorem triangle_majorant (b : ℝ) (q : ℚ) (hb : 0 ≤ b) (hq : b^2/2 = (q:ℝ)) :
    1 + (∫ x in (0:ℝ)..b, (b-x)*exp (-(x^2/2))) ≤ (bracket q 21:ℝ) := by
  rw [← triangle_polynomial b q hq 21]
  apply add_le_add_right
  have h₁ : Continuous (fun x : ℝ => (b-x)*exp (-(x^2/2))) := by fun_prop
  have h₂ : Continuous (fun x : ℝ => (b-x)*poly 21 (x^2/2)) :=
    (continuous_const.sub continuous_id).mul ((poly_continuous 21).comp (by fun_prop))
  exact intervalIntegral.integral_mono_on hb (h₁.intervalIntegrable 0 b)
    (h₂.intervalIntegrable 0 b) fun x hx =>
      mul_le_mul_of_nonneg_left (exp_majorant _ (by positivity)) (sub_nonneg.mpr hx.2)
end DegreeSevenNormal
end

-- SevenNormalGainCDF
section
namespace DegreeSevenNormal
open MeasureTheory Set Real ProbabilityTheory
noncomputable def bell (x : ℝ) := exp (-(x^2/2))
theorem bell_deriv (x : ℝ) : HasDerivAt bell (-x*bell x) x := by
  have h : HasDerivAt (fun t : ℝ => -(t^2/2)) (-x) x := by
    have e := (((hasDerivAt_id' x).pow 2).div_const 2).neg
    convert! e using 1
    norm_num
  unfold bell
  rw [mul_comm (-x)]
  exact h.exp
theorem bell_continuous : Continuous bell :=
  continuous_iff_continuousAt.mpr (fun x => (bell_deriv x).continuousAt)
theorem bell_pos (x : ℝ) : 0 < bell x := exp_pos _
theorem bell_neg (x : ℝ) : bell (-x) = bell x := by
  simp [bell]
theorem pdf_bell (x : ℝ) :
    gaussianPDFReal 0 1 x = (1 / √(2 * π)) * bell x := by
  unfold gaussianPDFReal bell
  simp only [NNReal.coe_one,mul_one,sub_zero,neg_div,one_div]
theorem normal_zero_integral :
    ∫ x in Iic (0:ℝ), gaussianPDFReal 0 1 x = 1/2 := by
  have mirror := integral_comp_neg_Iic 0 (gaussianPDFReal 0 1)
  have same (x : ℝ) : gaussianPDFReal 0 1 (-x) = gaussianPDFReal 0 1 x := by
    rw [pdf_bell,pdf_bell,bell_neg]
  simp only [neg_zero,same] at mirror
  have total := integral_add_compl (measurableSet_Iic (a:=(0:ℝ))) (integrable_gaussianPDFReal 0 1)
  rw [compl_Iic,integral_gaussianPDFReal_eq_one 0 one_ne_zero,← mirror] at total
  linarith only [total]
theorem normal_cdf (z : ℝ) :
    cdf (gaussianReal 0 1) z =
    1/2 + (1/√(2*π)) * ∫ x in (0:ℝ)..z, bell x := by
  have h : 0 ≤ ∫ x in Iic z, gaussianPDFReal 0 1 x :=
    integral_nonneg (gaussianPDFReal_nonneg 0 1)
  rw [cdf_eq_real, Measure.real, gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal h]
  have hv := integrable_gaussianPDFReal 0 1
  have e := intervalIntegral.integral_Iic_sub_Iic (a:=0) (b:=z)
    hv.integrableOn hv.integrableOn
  rw [normal_zero_integral] at e
  rw [← intervalIntegral.integral_const_mul]
  simp_rw [← pdf_bell]
  linarith only [e]
theorem reflected_cdf (y : ℝ) :
    cdf (gaussianReal 0 1) (-y) =
    1/2 - (1/√(2*π)) * ∫ x in (0:ℝ)..y, bell x := by
  have e := intervalIntegral.integral_comp_neg (a:=0) (b:=y) bell
  simp only [bell_neg,neg_zero] at e
  rw [normal_cdf,e,intervalIntegral.integral_symm (-y) 0]
  ring
theorem area_identity (a y : ℝ) :
    bell y + a*(∫ x in (0:ℝ)..y, bell x) =
    1 + ∫ x in (0:ℝ)..y, (a-x)*bell x := by
  have c : Continuous (fun x => -x*bell x) := continuous_id.neg.mul bell_continuous
  have d : Continuous (fun x => a*bell x) := continuous_const.mul bell_continuous
  have deriv := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=bell) (f':=fun x => -x*bell x)
    (fun x _ => bell_deriv x) (c.intervalIntegrable (μ:=volume) 0 y)
  have bell0 : bell 0 = 1 := by simp [bell]
  have split (x : ℝ) : (a-x)*bell x = a*bell x + -x*bell x := by ring
  simp_rw [split]
  rw [intervalIntegral.integral_add (d.intervalIntegrable 0 y)
    (c.intervalIntegrable 0 y),intervalIntegral.integral_const_mul,deriv,bell0]
  ring
theorem triangle_max (a y : ℝ) :
    (∫ x in (0:ℝ)..y, (a-x)*bell x) ≤ ∫ x in (0:ℝ)..a, (a-x)*bell x := by
  have c : Continuous (fun x => (a-x)*bell x) :=
    (continuous_const.sub continuous_id).mul bell_continuous
  rcases le_total y a with h | h
  · have p := intervalIntegral.integral_nonneg (μ:=volume)
      (f:=fun x => (a-x)*bell x) h
      (fun x hx => mul_nonneg (sub_nonneg.mpr hx.2) (bell_pos x).le)
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (c.intervalIntegrable 0 y) (c.intervalIntegrable y a)]
    linarith only [p]
  · have p := intervalIntegral.integral_mono_on (μ:=volume)
      (f:=fun x => (a-x)*bell x) (g:=fun _ => (0:ℝ)) h
      (c.intervalIntegrable a y) (continuous_const.intervalIntegrable a y)
      (fun x hx => mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx.1) (bell_pos x).le)
    rw [intervalIntegral.integral_zero] at p
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (c.intervalIntegrable 0 a) (c.intervalIntegrable a y)]
    linarith only [p]
theorem upper_triangle (a b y : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    bell y + a*(∫ x in (0:ℝ)..y, bell x) ≤
    1 + ∫ x in (0:ℝ)..b, (b-x)*bell x := by
  have c (z : ℝ) : Continuous (fun x => (z-x)*bell x) :=
    (continuous_const.sub continuous_id).mul bell_continuous
  rw [area_identity]
  apply add_le_add_right
  refine (triangle_max a y).trans (le_trans ?_ (triangle_max b a))
  apply intervalIntegral.integral_mono_on ha
    ((c a).intervalIntegrable 0 a) ((c b).intervalIntegrable 0 a)
  exact fun x _ => mul_le_mul_of_nonneg_right (sub_le_sub hab le_rfl) (bell_pos x).le
end DegreeSevenNormal
end

-- SevenNormalGain
section
namespace DegreeSevenNormal
open ProbabilityTheory Real DegreeSevenFirst
theorem K_pos : (0:ℝ) < K := by norm_num [K]
theorem pi0_bounds : (0:ℝ) < pi0 ∧ (pi0:ℝ) ≤ π := by
  constructor
  · norm_num [pi0]
  · have h := pi_gt_d6
    unfold pi0
    push_cast
    linarith only [h]
theorem gaussian_gain (z : ℝ) (v : ℚ) (hv : 0 ≤ v) :
    (K:ℝ) * exp (-(z^2/2)) - (v:ℝ)*cdf (gaussianReal 0 1) z ≤ (gain v:ℝ) := by
  let a : ℝ := (v:ℝ)/((K:ℝ)*√(2*π))
  let b : ℝ := (v:ℝ)/((K:ℝ)*√(2*(pi0:ℝ)))
  have hk := K_pos
  obtain ⟨hπ,hπ'⟩ := pi0_bounds
  have hv' : 0 ≤ (v:ℝ) := by exact_mod_cast hv
  have hsq : 0 < √(2*(pi0:ℝ)) := Real.sqrt_pos.2 (by positivity)
  have hsq' : √(2*(pi0:ℝ)) ≤ √(2*π) := by
    exact sqrt_le_sqrt (mul_le_mul_of_nonneg_left hπ' (by norm_num))
  have ha : 0 ≤ a := div_nonneg hv' (mul_nonneg hk.le (Real.sqrt_nonneg _))
  have hab : a ≤ b := div_le_div_of_nonneg_left hv' (mul_pos hk hsq)
    (mul_le_mul_of_nonneg_left hsq' hk.le)
  have hq : b^2/2 = (arg v:ℝ) := by
    unfold b arg
    push_cast
    rw [div_pow,mul_pow,Real.sq_sqrt (by positivity : 0 ≤ 2*(pi0:ℝ))]
    field_simp
    ring
  have area := upper_triangle a b (-z) ha hab
  have tri := triangle_majorant b (arg v) (ha.trans hab) hq
  have h := mul_le_mul_of_nonneg_left (area.trans tri) hk.le
  have ec := reflected_cdf (-z)
  rw [neg_neg] at ec
  have scale : (K:ℝ)*a = (v:ℝ)*(1/√(2*π)) := by
    unfold a
    field_simp
  rw [bell_neg,mul_add,← mul_assoc (K:ℝ) a,scale] at h
  change (K:ℝ)*bell z - (v:ℝ)*cdf (gaussianReal 0 1) z ≤ _
  rw [ec,gain]
  push_cast
  linarith only [h]
theorem normal_density_range (z : ℝ) :
    0 < (K:ℝ)*bell z ∧ (K:ℝ)*bell z ≤ (K:ℝ) := by
  refine ⟨mul_pos K_pos (bell_pos z),?_⟩
  have h : bell z ≤ 1 := by
    unfold bell
    rw [Real.exp_le_one_iff]
    exact neg_nonpos.mpr (by positivity)
  exact mul_le_of_le_one_right K_pos.le h
end DegreeSevenNormal
end

-- SevenTrees
section
namespace DegreeSevenIntervals
open Finset
variable {V : Type} [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
def treeArc (K : Finset V) (f : V → V) (v u : V) : ℕ :=
  if G.Adj v u ∧ (v ∉ K ∨ u ∉ K) ∧ f v ≠ f u then 1 else 0
def treeError (K Y : Finset V) (f : V → V) : ℕ :=
  ∑ v ∈ Y, ∑ u ∈ Y, treeArc G K f v u
def treeMass (Y : Finset V) (w : V → ℕ) (f : V → V) (z : V) : ℕ :=
  ∑ u ∈ Y, if f u = z then w u else 0
def treeAdd (w : V → ℕ) (p : V) (c : ℕ) : V → ℕ :=
  fun u => w u + if u = p then c else 0
theorem treeArc_symm (K : Finset V) (f : V → V) (v u : V) :
    treeArc G K f v u = treeArc G K f u v := by
  unfold treeArc
  have iff : (G.Adj v u ∧ (v ∉ K ∨ u ∉ K) ∧ f v ≠ f u) ↔
      (G.Adj u v ∧ (u ∉ K ∨ v ∉ K) ∧ f u ≠ f v) :=
    ⟨fun h => ⟨h.1.symm,h.2.1.symm,Ne.symm h.2.2⟩,
     fun h => ⟨h.1.symm,h.2.1.symm,Ne.symm h.2.2⟩⟩
  exact if_congr iff rfl rfl
theorem treeError_eq (K T : Finset V) (f g : V → V)
    (eq : ∀ v ∈ T, f v = g v) :
    treeError G K T f = treeError G K T g := by
  apply sum_congr rfl
  intro v hv
  apply sum_congr rfl
  intro u hu
  simp only [treeArc,eq v hv,eq u hu]
theorem treeError_insert (K T : Finset V) (f : V → V) {v : V} (out : v ∉ T) :
    treeError G K (insert v T) f =
      treeError G K T f + 2*(∑ u ∈ T, treeArc G K f v u) := by
  unfold treeError
  have diagonal : treeArc G K f v v = 0 := by simp [treeArc]
  rw [sum_insert out]
  simp only [sum_insert out,diagonal,zero_add,sum_add_distrib]
  have rev : (∑ u ∈ T, treeArc G K f u v) = ∑ u ∈ T, treeArc G K f v u :=
    sum_congr rfl (fun u _ => treeArc_symm G K f u v)
  rw [rev]
  omega
theorem treeError_grow (K T : Finset V) {v : V} (out : v ∉ T)
    (f g : V → V) (same : ∀ u ∈ T, f u = g u) :
    treeError G K (insert v T) f ≤ treeError G K T g + 2*into G v T := by
  have le : (∑ u ∈ T, treeArc G K f v u) ≤ into G v T := by
    unfold into
    rw [card_filter]
    apply sum_le_sum
    intro u _
    by_cases h : G.Adj v u
    · simp only [treeArc,if_pos h]
      split <;> omega
    · simp [treeArc,h]
  rw [treeError_insert G K T f out,treeError_eq G K T f g same]
  omega
theorem treeError_merge (K T : Finset V) {v : V} (out : v ∉ T)
    (f g : V → V) (same : ∀ u ∈ T, f u = g u)
    (close : ∀ u ∈ T, G.Adj v u → f v = f u) :
    treeError G K (insert v T) f = treeError G K T g := by
  have zero : (∑ u ∈ T, treeArc G K f v u) = 0 := by
    apply sum_eq_zero
    intro u hu
    by_cases h : G.Adj v u
    · simp [treeArc,close u hu h]
    · simp [treeArc,h]
  rw [treeError_insert G K T f out,zero,treeError_eq G K T f g same]
  omega
theorem treeAdd_sum (T : Finset V) (w : V → ℕ) {p : V} (hp : p ∈ T) (c : ℕ) :
    (∑ u ∈ T, treeAdd w p c u) = (∑ u ∈ T, w u) + c := by
  unfold treeAdd
  rw [sum_add_distrib]
  have bonus := sum_ite_eq' T p (fun _ => c)
  rw [if_pos hp] at bonus
  rw [bonus]
theorem treeMass_add (T : Finset V) (w : V → ℕ) {p : V} (hp : p ∈ T)
    (c : ℕ) (g : V → V) (z : V) :
    treeMass T (treeAdd w p c) g z =
      treeMass T w g z + if g p = z then c else 0 := by
  have part (u : V) :
      (if g u = z then treeAdd w p c u else 0) =
        (if g u = z then w u else 0) +
          (if u = p then (if g p = z then c else 0) else 0) := by
    by_cases same : u = p
    · subst u
      by_cases h : g p = z <;> simp [treeAdd,h]
    · simp [treeAdd,same]
  have bonus := sum_ite_eq' T p (fun _ => if g p = z then c else 0)
  rw [if_pos hp] at bonus
  unfold treeMass
  simp only [part,sum_add_distrib]
  rw [bonus]
theorem treeMass_insert (T : Finset V) (w : V → ℕ) {v : V} (out : v ∉ T)
    (f g : V → V) (same : ∀ u ∈ T, f u = g u) (z : V) :
    treeMass (insert v T) w f z =
      treeMass T w g z + if f v = z then w v else 0 := by
  unfold treeMass
  rw [sum_insert out,add_comm]
  congr 1
  exact sum_congr rfl (fun u hu => by rw [same u hu])
structure TreeLabels (K Y : Finset V) (f : V → V) : Prop where
  maps : ∀ u ∈ Y, f u ∈ Y
  fixed : ∀ u ∈ K, f u = u
  idem : ∀ u ∈ Y, f (f u) = f u
  flags : ∀ u ∈ Y, u ∉ K → f u ∈ K → ∃ w ∈ Y \ K, G.Adj (f u) w
omit [DecidableRel G.Adj] in
theorem tree_labels_extend {K T : Finset V} {v : V} (inc : K ⊆ T)
    {f g : V → V} (labels : TreeLabels G K T g)
    (same : ∀ u ∈ T, f u = g u) (out : v ∉ T)
    (root : f v = v ∨ ∃ p ∈ T, G.Adj v p ∧ f v = g p) :
    TreeLabels G K (insert v T) f := by
  have off : v ∉ K := fun h => out (inc h)
  constructor
  · intro u hu
    rcases mem_insert.mp hu with e | h
    · subst u
      rcases root with r | ⟨p,hp,_,r⟩
      · rw [r]; exact mem_insert_self _ _
      · rw [r]; exact mem_insert_of_mem (labels.maps p hp)
    · rw [same u h]
      exact mem_insert_of_mem (labels.maps u h)
  · exact fun u h => (same u (inc h)).trans (labels.fixed u h)
  · intro u hu
    rcases mem_insert.mp hu with e | h
    · subst u
      rcases root with r | ⟨p,hp,_,r⟩
      · rw [r,r]
      · rw [r,same (g p) (labels.maps p hp),labels.idem p hp]
    · rw [same u h,same (g u) (labels.maps u h),labels.idem u h]
  · have keep (p : V) (hp : p ∈ T) (np : p ∉ K) (gp : g p ∈ K) :
        ∃ w ∈ insert v T \ K, G.Adj (g p) w := by
      obtain ⟨w,hw,adj⟩ := labels.flags p hp np gp
      obtain ⟨wt,nk⟩ := mem_sdiff.mp hw
      exact ⟨w,mem_sdiff.mpr ⟨mem_insert_of_mem wt,nk⟩,adj⟩
    intro u hu nu fu
    rcases mem_insert.mp hu with e | h
    · subst u
      rcases root with r | ⟨p,hp,adj,r⟩
      · exact (off (r ▸ fu)).elim
      · rw [r] at fu ⊢
        by_cases pcore : p ∈ K
        · rw [labels.fixed p pcore]
          exact ⟨v,mem_sdiff.mpr ⟨mem_insert_self _ _,off⟩,adj.symm⟩
        · exact keep p hp pcore fu
    · rw [same u h] at fu ⊢
      exact keep u h nu fu
structure TreeCertificate (K Y : Finset V) (H : ℕ) (w : V → ℕ) (f : V → V)
    : Prop extends TreeLabels G K Y f where
  mass : ∀ z : V, treeMass Y w f z ≤ 7*H+1
  cuts : H*treeError G K Y f ≤ 2*(∑ u ∈ Y, w u)
variable {K Y T : Finset V} {v p : V} {H : ℕ} {w : V → ℕ} {g : V → V}
theorem tree_detach (inc : K ⊆ T) (out : v ∉ T)
    (small : w v ≤ 7*H+1) (pays : H*into G v T ≤ w v)
    (cert : TreeCertificate G K T H w g) :
    ∃ f, TreeCertificate G K (insert v T) H w f := by
  let f : V → V := fun u => if u = v then v else g u
  have same (u : V) (hu : u ∈ T) : f u = g u :=
    if_neg (fun e : u = v => out (e ▸ hu))
  have fv : f v = v := if_pos rfl
  refine ⟨f, tree_labels_extend G inc cert.toTreeLabels same out (Or.inl fv), ?_, ?_⟩
  · intro z
    rw [treeMass_insert T w out f g same z,fv]
    by_cases h : v = z
    · subst z
      have empty : treeMass T w g v = 0 := by
        apply sum_eq_zero
        intro u hu
        exact if_neg (fun e : g u = v => out (e ▸ cert.maps u hu))
      rw [empty,if_pos rfl,zero_add]
      exact small
    · rw [if_neg h,add_zero]
      exact cert.mass z
  · have le := Nat.mul_le_mul_left H (treeError_grow G K T out f g same)
    rw [sum_insert out]
    have cap := cert.cuts
    rw [Nat.mul_add,show H*(2*into G v T) = 2*(H*into G v T) by ring] at le
    omega
theorem tree_merge (inc : K ⊆ T) (out : v ∉ T) (hp : p ∈ T)
    (edge : G.Adj v p) (low : into G v T ≤ 1)
    (cert : TreeCertificate G K T H (treeAdd w p (w v)) g) :
    ∃ f, TreeCertificate G K (insert v T) H w f := by
  let f : V → V := fun u => if u = v then g p else g u
  have same (u : V) (hu : u ∈ T) : f u = g u :=
    if_neg (fun e : u = v => out (e ▸ hu))
  have fv : f v = g p := if_pos rfl
  have root : ∃ a ∈ T, G.Adj v a ∧ f v = g a := ⟨p,hp,edge,fv⟩
  refine ⟨f, tree_labels_extend G inc cert.toTreeLabels same out (Or.inr root), ?_, ?_⟩
  · intro z
    rw [treeMass_insert T w out f g same z,fv,← treeMass_add T w hp]
    exact cert.mass z
  · have close (u : V) (hu : u ∈ T) (vu : G.Adj v u) : f v = f u := by
      have eq : u = p := card_le_one.mp low u (mem_filter.mpr ⟨hu,vu⟩)
        p (mem_filter.mpr ⟨hp,edge⟩)
      rw [same u hu,fv,eq]
    have paid := cert.cuts
    rw [treeError_merge G K T out f g same close,sum_insert out]
    rw [treeAdd_sum T w hp] at paid
    omega
theorem tree_base (small : ∀ u ∈ K, w u + H*into G u K ≤ 7*H+1) :
    ∃ f, TreeCertificate G K K H w f := by
  refine ⟨id, ⟨fun u hu => hu,fun _ _ => rfl,fun _ _ => rfl,
    fun _ hu bad => (bad hu).elim⟩, ?_, ?_⟩
  · intro z
    unfold treeMass
    simp only [id_eq, sum_ite_eq']
    by_cases hz : z ∈ K
    · rw [if_pos hz]
      exact (Nat.le_add_right _ _).trans (small z hz)
    · rw [if_neg hz]
      exact Nat.zero_le _
  · have zero : treeError G K K id = 0 := by
      apply sum_eq_zero
      intro u hu
      apply sum_eq_zero
      intro v hv
      simp [treeArc,hu,hv]
    rw [zero,Nat.mul_zero]
    exact Nat.zero_le _
theorem merge_capacity (out : v ∉ T) (edge : G.Adj v p)
    (light : w v ≤ H)
    (old : ∀ u ∈ insert v T, w u + H*into G u (insert v T) ≤ 7*H+1) :
    ∀ u ∈ T, treeAdd w p (w v) u + H*into G u T ≤ 7*H+1 := by
  intro u hu
  have upper := old u (mem_insert_of_mem hu)
  rw [into_insert G u v T out] at upper
  unfold treeAdd
  by_cases eq : u = p
  · subst u
    rw [if_pos edge.symm,Nat.mul_add,Nat.mul_one] at upper
    rw [if_pos rfl]
    omega
  · rw [if_neg eq,Nat.add_zero]
    have d := Nat.mul_le_mul_left H (Nat.le_add_right (into G u T)
      (if G.Adj u v then 1 else 0))
    omega
theorem tree_leaf (core : IsTwoCore G Y K) (inc : K ⊆ T) (sub : T ⊆ Y)
    (diff : T ≠ K) : ∃ v ∈ T, v ∉ K ∧ into G v T ≤ 1 := by
  by_contra bad
  have min2 : ∀ v ∈ T, 2 ≤ into G v T := by
    intro u hu
    by_cases h : u ∈ K
    · exact (core.2.1 u h).trans (into_mono G u inc)
    · by_contra! low
      exact bad ⟨u,hu,h,by omega⟩
  exact diff (Subset.antisymm (core.2.2.1 T sub min2) inc)
theorem tree_split_weighted (core : IsTwoCore G Y K) (H : ℕ)
    (T : Finset V) (inc : K ⊆ T) (sub : T ⊆ Y) (w : V → ℕ)
    (small : ∀ u ∈ T, w u + H*into G u T ≤ 7*H+1) :
    ∃ f, TreeCertificate G K T H w f := by
  classical
  induction T using Finset.strongInductionOn generalizing w with
  | _ T ih =>
    by_cases done : T = K
    · subst T
      exact tree_base G small
    obtain ⟨v,hv,vk,low⟩ := tree_leaf G core inc sub done
    let R := T.erase v
    have out : v ∉ R := notMem_erase _ _
    have ins : insert v R = T := insert_erase hv
    have kr : K ⊆ R := by
      intro u hu
      exact mem_erase.mpr ⟨fun h => vk (h ▸ hu),inc hu⟩
    have rt : R ⊆ T := erase_subset _ _
    have step := ih R (erase_ssubset hv) kr (rt.trans sub)
    have deg := (into_mono G v rt).trans low
    by_cases pay : H*into G v R ≤ w v
    · have cap (u : V) (hu : u ∈ R) : w u + H*into G u R ≤ 7*H+1 :=
        (Nat.add_le_add_left (Nat.mul_le_mul_left H (into_mono G u rt)) _).trans
          (small u (rt hu))
      obtain ⟨g,cert⟩ := step w cap
      have bound : w v ≤ 7*H+1 := (Nat.le_add_right _ _).trans (small v hv)
      rw [← ins]
      exact tree_detach G kr out bound pay cert
    · have pos : 0 < into G v R := by
        by_contra! zero
        rw [Nat.eq_zero_of_le_zero zero,Nat.mul_zero] at pay
        exact pay (Nat.zero_le _)
      obtain ⟨p,hp⟩ := card_pos.mp pos
      obtain ⟨pr,edge⟩ := mem_filter.mp hp
      have light : w v ≤ H := by
        have le := Nat.mul_le_mul_left H deg
        rw [Nat.mul_one] at le
        omega
      have cap := merge_capacity G out edge light (by rw [ins]; exact small)
      obtain ⟨g,cert⟩ := step (treeAdd w p (w v)) cap
      rw [← ins]
      exact tree_merge G kr out pr edge deg cert
variable [Fintype V]
theorem tree_split (reg : G.IsRegularOfDegree 7) (core : IsTwoCore G Y K)
    (H : ℕ) :
    ∃ f : V → V, TreeLabels G K Y f ∧
      (∀ z : V, (Y.filter (fun u => f u = z)).card ≤ 7*H+1) ∧
      H*treeError G K Y f ≤ 2*Y.card := by
  have bound (u : V) (_hu : u ∈ Y) : 1+H*into G u Y ≤ 7*H+1 := by
    have d := degree_split G reg u Y
    have le := Nat.mul_le_mul_left H (show into G u Y ≤ 7 by omega)
    omega
  obtain ⟨f,cert⟩ := tree_split_weighted G core H Y core.1 Subset.rfl
    (fun _ => 1) bound
  refine ⟨f,cert.toTreeLabels,?_,?_⟩
  · intro z
    rw [card_filter]
    exact cert.mass z
  · simpa using cert.cuts
theorem forest_chopping (reg : G.IsRegularOfDegree 7) (core : IsTwoCore G Y K)
    {H : ℕ} (pos : 0 < H) :
    ∃ f : V → V, (∀ u ∈ K, f u = u) ∧
      (∀ u ∈ Y, f u ∈ Y) ∧ (∀ u ∈ Y, f (f u) = f u) ∧
      (∀ u ∈ Y, u ∉ K → f u ∈ K → 0 < into G (f u) (Y \ K)) ∧
      (∀ z : V, (Y.filter (fun u => f u = z)).card ≤ 7*H+1) ∧
      treeError G K Y f ≤ 2*Y.card/H := by
  obtain ⟨f,labels,mass,cuts⟩ := tree_split G reg core H
  refine ⟨f,labels.fixed,labels.maps,labels.idem,?_,mass,?_⟩
  · intro u hu off attached
    obtain ⟨v,hv,edge⟩ := labels.flags u hu off attached
    exact card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,edge⟩⟩
  · apply (Nat.le_div_iff_mul_le pos).mpr
    rw [Nat.mul_comm]
    exact cuts
end DegreeSevenIntervals
end

-- SevenSelect
section
open MeasureTheory Set ProbabilityTheory Real Filter DegreeSevenNormal
open scoped ENNReal Topology
noncomputable section
namespace DegreeSevenPolar
theorem exists_cut {p : ℚ} (hp : 0 < p) (hq : p < 1) :
    ∃ z : ℝ, cdf normal z = (p:ℝ) := by
  have cont : Continuous (cdf normal) := by
    have repr : ⇑(cdf normal) = fun z => 1/2 + (1/√(2*π)) * ∫ x in (0:ℝ)..z, bell x :=
      funext normal_cdf
    rw [repr]
    exact continuous_const.add (continuous_const.mul
      (intervalIntegral.continuous_primitive (fun a b => bell_continuous.intervalIntegrable a b) 0))
  obtain ⟨a,ha⟩ := ((tendsto_cdf_atBot normal).eventually_lt_const (show (0:ℝ) < p by
    exact_mod_cast hp)).exists
  obtain ⟨b,hb⟩ := ((tendsto_cdf_atTop normal).eventually_const_lt (show (p:ℝ) < 1 by
    exact_mod_cast hq)).exists
  exact intermediate_value_univ a b cont (show (p:ℝ) ∈ Icc _ _ from ⟨ha.le,hb.le⟩)
def cut (p : ℚ) : ℝ := if h : 0 < p ∧ p < 1 then (exists_cut h.1 h.2).choose else 0
theorem cut_spec {p : ℚ} (hp : 0 < p) (hq : p < 1) : cdf normal (cut p) = (p:ℝ) := by
  rw [cut,dif_pos ⟨hp,hq⟩]
  exact (exists_cut hp hq).choose_spec
def chosen (p : ℚ) (x : ℝ) : Prop := 0 < p ∧ (1 ≤ p ∨ x ≤ cut p)
lemma chosen_mono {p q : ℚ} (hpq : p ≤ q) {x : ℝ} (h : chosen p x) : chosen q x := by
  rcases hpq.eq_or_lt with rfl|lt
  · exact h
  refine ⟨h.1.trans lt,?_⟩
  rcases le_or_gt 1 q with hq|hq
  · exact Or.inl hq
  have sub : cut p ≤ cut q := by
    by_contra! bad
    have e := monotone_cdf normal bad.le
    rw [cut_spec (h.1.trans lt) hq,cut_spec h.1 (lt.trans hq)] at e
    exact (not_le_of_gt (show (p:ℝ) < q by exact_mod_cast lt)) e
  exact Or.inr ((h.2.resolve_left (not_le.mpr (lt.trans hq))).trans sub)
variable {V : Type} [Fintype V]
theorem chosen_prob {u : V → ℝ} (hu : ∑ i, (u i)^2 = 1)
    {p : ℚ} (lp : 0 ≤ p) (up : p ≤ 1) :
    (law V).real {x | chosen p (label u x)} = (p:ℝ) := by
  rcases lp.eq_or_lt with e|hp
  · subst p; simp [chosen]
  rcases up.eq_or_lt with e|hq
  · subst p; simp [chosen]
  simpa only [chosen,hp,true_and,not_le.mpr hq,false_or]
    using (label_cdf hu (cut p)).trans (cut_spec hp hq)
def height (p : ℚ) : ℝ := if 0 < p ∧ p < 1 then exp (-((cut p)^2/2)) else 0
lemma height_bounds (p : ℚ) : 0 ≤ height p ∧ height p ≤ 1 := by
  unfold height
  split
  · exact ⟨(exp_pos _).le,exp_le_one_iff.mpr (by have := sq_nonneg (cut p); linarith)⟩
  · norm_num
theorem chosen_edge {u v : V → ℝ} (hu : ∑ i, (u i)^2 = 1) (hv : ∑ i, (v i)^2 = 1) (p : ℚ) :
    (law V).real {x | chosen p (label u x) ∧ ¬chosen p (label v x)} ≤
    (height p / 2) * (arccos (∑ i, u i*v i) / π) := by
  by_cases h : 0 < p ∧ p < 1
  · simpa only [height,chosen,h.1,h.2,true_and,if_true,not_le.mpr h.2,false_or,not_le]
      using directed hu hv (cut p)
  · rcases not_and_or.mp h with lp|up
    · simp [chosen,lp,height]
    · have pp : 0 < p := lt_of_lt_of_le zero_lt_one (not_lt.mp up)
      simp [chosen,not_lt.mp up,height,pp,up]
open DegreeSevenIntervals DegreeSevenWalk DegreeSevenAffinity Finset
variable [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
def weights (K : Finset V) (L : ℕ) (u a : V) : ℝ :=
  if u ∈ K then (if a ∈ K then √(endpoint G K u L a) else 0)
  else (if a = u then 1 else 0)
theorem weights_unit {Y K : Finset V} (core : IsTwoCore G Y K) {L : ℕ} (pos : 0 < L)
    (u : V) : ∑ a, (weights G K L u a)^2 = 1 := by
  by_cases hu : u ∈ K
  · simp only [weights,if_pos hu,ite_pow,zero_pow (by decide : 2 ≠ 0),sum_ite_mem,Finset.univ_inter]
    exact endpoint_unit G core hu pos
  · simp [weights,hu]
theorem weights_dot {K : Finset V} {u v : V} (hu : u ∈ K) (hv : v ∈ K) (L : ℕ) :
    ∑ a, weights G K L u a * weights G K L v a =
    affinity K (endpoint G K u L) (endpoint G K v L) := by
  simp only [weights,if_pos hu,if_pos hv,ite_mul,mul_ite,zero_mul,mul_zero,
    sum_ite_mem,Finset.univ_inter,Finset.inter_self,affinity]
def pick (Y K : Finset V) (L : ℕ) (f : V → V) (p : ℚ) (x : V → ℝ) : Finset V := by
  classical
  exact Y.filter (fun u => chosen p (label (weights G K L (f u)) x))
theorem mem_pick {Y K : Finset V} {L : ℕ} {f : V → V} {p : ℚ} {x : V → ℝ} {u : V} :
    u ∈ pick G Y K L f p x ↔ u ∈ Y ∧ chosen p (label (weights G K L (f u)) x) := by
  classical
  exact mem_filter
theorem measurable_pick (Y K : Finset V) (L : ℕ) (f : V → V) (p : ℚ) (u : V) :
    MeasurableSet {x | u ∈ pick G Y K L f p x} := by
  simp only [mem_pick,chosen,Set.ofPred_and,Set.ofPred_or]
  exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
    ((MeasurableSet.const _).union (measurableSet_le (meas_label _) measurable_const)))
theorem pick_subset (Y K : Finset V) (L : ℕ) (f : V → V) (p : ℚ) (x : V → ℝ) :
    pick G Y K L f p x ⊆ Y := fun _ h => (mem_pick G |>.mp h).1
theorem pick_prob {Y K : Finset V} (core : IsTwoCore G Y K) {L : ℕ} (pos : 0 < L)
    (f : V → V) {p : ℚ} (lp : 0 ≤ p) (up : p ≤ 1) (v : V) (hv : v ∈ Y) :
    (law V).real {x | v ∈ pick G Y K L f p x} = (p:ℝ) := by
  simp only [mem_pick,hv,true_and]
  exact chosen_prob (weights_unit G core pos _) lp up
theorem pick_edges {Y K : Finset V} (core : IsTwoCore G Y K) {L : ℕ} (pos : 0 < L)
    {f : V → V} (hf : TreeLabels G K Y f) (p : ℚ) :
    (∑ e ∈ starEdges G K, (law V).real {x | e.1 ∈ pick G Y K L f p x ∧
      e.2 ∉ pick G Y K L f p x}) ≤ (height p / 2) *
      (∑ e ∈ starEdges G K, arccos (affinity K (endpoint G K e.1 L)
          (endpoint G K e.2 L)) / π) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun e he => ?_)
  obtain ⟨⟨⟨hu,hv⟩,_⟩,_⟩ := (mem_starEdges G).mp he
  simp only [mem_pick,core.1 hu,core.1 hv,true_and,hf.fixed _ hu,hf.fixed _ hv]
  rw [← weights_dot G hu hv L]
  exact chosen_edge (weights_unit G core pos _) (weights_unit G core pos _) p
end DegreeSevenPolar
end
end

-- SevenRealMesh
section
namespace DegreeSevenIntervals
open Finset MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω]
noncomputable def secondMoment (μ : Measure Ω) (f : Ω → ℝ) : ℝ :=
  ∫ ω, (f ω - (∫ u, f u ∂μ))^2 ∂μ
theorem bounded_observable_integrable (μ : Measure Ω) [IsFiniteMeasure μ]
    {α : Type*} [Fintype α] (H : α → ℝ) (Z : Ω → α)
    (h : Measurable (fun ω => H (Z ω))) :
    Integrable (fun ω => H (Z ω)) μ := by
  classical
  refine (integrable_const (∑ i : α, ‖H i‖)).mono' h.aestronglyMeasurable ?_
  apply ae_of_all
  intro ω
  exact single_le_sum (f:=fun i => ‖H i‖) (fun i _ => norm_nonneg _) (mem_univ (Z ω))
theorem square_observable_integrable (μ : Measure Ω) [IsFiniteMeasure μ]
    {α : Type*} [Fintype α] (H : α → ℝ) (Z : Ω → α)
    (h : Measurable (fun ω => H (Z ω))) :
    Integrable (fun ω => (H (Z ω) - ∫ u, H (Z u) ∂μ)^2) μ :=
  bounded_observable_integrable μ (fun i => (H i - ∫ u, H (Z u) ∂μ)^2) Z
    ((h.sub_const _).pow_const (2:ℕ))
theorem simultaneous_sample (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n : ℕ) (C S : ℕ → Ω → ℝ) (good : Ω → Prop)
    (τ L : ℝ) (hτ : 0 < τ) (enough : ((n:ℝ)+1)*(2*L) < τ^2)
    (chains : ∀ᵐ ω ∂μ, good ω)
    (intg : ∀ j, j ≤ n →
      Integrable (fun ω => (C j ω - ∫ u, C j u ∂μ)^2) μ ∧
      Integrable (fun ω => (S j ω - ∫ u, S j u ∂μ)^2) μ)
    (moments : ∀ j, j ≤ n → secondMoment μ (C j) ≤ L ∧ secondMoment μ (S j) ≤ L) :
    ∃ ω, good ω ∧ ∀ j, j ≤ n →
      |C j ω - ∫ u, C j u ∂μ| < τ ∧ |S j ω - ∫ u, S j u ∂μ| < τ := by
  let F := fun (j : ℕ) (ω : Ω) =>
    (C j ω - ∫ u, C j u ∂μ)^2 + (S j ω - ∫ u, S j u ∂μ)^2
  have ints : ∀ j ∈ range (n+1), Integrable (F j) μ := by
    intro j hj
    obtain ⟨a,b⟩ := intg j (Nat.le_of_lt_succ (mem_range.mp hj))
    exact a.add b
  have low : (∫ ω, ∑ j ∈ range (n+1), F j ω ∂μ) < τ^2 := by
    rw [integral_finsetSum _ ints]
    calc
      _ ≤ ∑ _ ∈ range (n+1), 2*L := by
        apply sum_le_sum
        intro j hj
        have le := Nat.le_of_lt_succ (mem_range.mp hj)
        obtain ⟨a,b⟩ := intg j le
        obtain ⟨c,d⟩ := moments j le
        unfold F
        rw [integral_add a b,two_mul]
        exact add_le_add c d
      _ < _ := by
        rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_succ]
        exact enough
  have goodOne : ∃ ω, good ω ∧ (∑ j ∈ range (n+1), F j ω) < τ^2 := by
    by_contra! bad
    have ge : (fun _ : Ω => τ^2) ≤ᵐ[μ] (fun ω => ∑ j ∈ range (n+1), F j ω) :=
      chains.mono (fun ω hw => bad ω hw)
    have cap := integral_mono_ae (integrable_const (τ^2)) (integrable_finsetSum _ ints) ge
    rw [integral_const,probReal_univ,one_smul] at cap
    exact low.not_ge cap
  obtain ⟨ω,hg,hs⟩ := goodOne
  refine ⟨ω,hg,?_⟩
  intro j hj
  have small : F j ω < τ^2 := by
    apply lt_of_le_of_lt _ hs
    exact single_le_sum (f:=fun i => F i ω)
      (fun i _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (mem_range.mpr (by omega))
  unfold F at small
  constructor
  · rw [← abs_of_pos hτ,← sq_lt_sq]
    linarith only [small,sq_nonneg (S j ω - ∫ u, S j u ∂μ)]
  · rw [← abs_of_pos hτ,← sq_lt_sq]
    linarith only [small,sq_nonneg (C j ω - ∫ u, C j u ∂μ)]
variable {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]
noncomputable def realCost (A W : Finset V) (M : Ω → ℕ → Finset V)
    (j : ℕ) (ω : Ω) : ℝ := (cost G A W (M ω j) : ℝ)
noncomputable def realSize (M : Ω → ℕ → Finset V) (j : ℕ) (ω : Ω) : ℝ :=
  ((M ω j).card:ℝ)
structure RealMeshData (A Y W : Finset V) (n t : ℕ) (upper : ℕ → ℚ)
    (μ : Measure Ω) (M : Ω → ℕ → Finset V) (D : ℝ) : Prop where
  chains : ∀ᵐ ω ∂μ, M ω 0 = ∅ ∧ M ω n = Y ∧ ∀ j, j < n → M ω j ⊆ M ω (j+1)
  meas : ∀ j, j ≤ n → Measurable (realCost G A W M j) ∧ Measurable (realSize M j)
  mean : ∀ j, j ≤ n → (∫ ω, realCost G A W M j ω ∂μ) ≤ (upper j:ℝ)+(t:ℝ)/40000000
  growth : ∀ j, j < n → (∫ ω, realSize M (j+1) ω ∂μ) ≤
    (∫ ω, realSize M j ω ∂μ) + (t:ℝ)/1000000000
  variance : ∀ j, j ≤ n → secondMoment μ (realCost G A W M j) ≤ D*t ∧
    secondMoment μ (realSize M j) ≤ D*t
theorem singleton_mesh {A Y W : Finset V} {n t : ℕ} {upper : ℕ → ℚ}
    (M : ℕ → Finset V) (ht : 0 < (t:ℚ))
    (chain : M 0 = ∅ ∧ M n = Y ∧ ∀ j, j < n → M j ⊆ M (j+1))
    (price : ∀ j, j ≤ n → cost G A W (M j) ≤ upper j+(t:ℚ)/20000000)
    (gaps : ∀ j, j < n → ((M (j+1)).card:ℚ) ≤ (M j).card + 3*t/1000000000) :
    Mesh G A Y W n (fun j => upper j+(t:ℚ)/20000000) ((t:ℚ)/20000000) := by
  refine ⟨{0},fun _ => M,fun j => cost G A W (M j),fun j => ((M j).card:ℚ),
    (t:ℚ)/1000000000,3*(t:ℚ)/1000000000,singleton_nonempty _,
    fun _ _ => chain,price,gaps,by positivity,by positivity,by linarith only [ht],?_⟩
  simp only [sub_self,zero_pow (by decide : 2 ≠ 0),add_zero,sum_const_zero,
    card_singleton,Nat.cast_one,one_mul]
  positivity
variable [Fintype V]
theorem real_mesh (μ : Measure Ω) [IsProbabilityMeasure μ]
    {A Y W : Finset V} {n t : ℕ} {upper : ℕ → ℚ}
    {M : Ω → ℕ → Finset V} {D : ℝ} (data : RealMeshData G A Y W n t upper μ M D)
    (hD : 0 ≤ D) (large : 10^20*((n:ℝ)+1)*D < (t:ℝ)) :
    Mesh G A Y W n (fun j => upper j+(t:ℚ)/20000000) ((t:ℚ)/20000000) := by
  classical
  have ht : 0 < (t:ℝ) := lt_of_le_of_lt (by positivity) large
  have scale : ((n:ℝ)+1)*(2*(D*t)) < ((t:ℝ)/1000000000)^2 := by
    have h := mul_lt_mul_of_pos_right large ht
    linarith only [h,sq_pos_of_pos ht]
  have intg : ∀ j, j ≤ n →
      Integrable (fun ω => (realCost G A W M j ω - ∫ u, realCost G A W M j u ∂μ)^2) μ ∧
      Integrable (fun ω => (realSize M j ω - ∫ u, realSize M j u ∂μ)^2) μ := by
    intro j hj
    obtain ⟨c,s⟩ := data.meas j hj
    exact ⟨square_observable_integrable μ (fun S => (cost G A W S:ℝ)) (fun ω => M ω j) c,
      square_observable_integrable μ (fun S : Finset V => (S.card:ℝ)) (fun ω => M ω j) s⟩
  obtain ⟨ω,chain,close⟩ := simultaneous_sample μ n (realCost G A W M) (realSize M)
    (fun ω => M ω 0 = ∅ ∧ M ω n = Y ∧ ∀ j, j < n → M ω j ⊆ M ω (j+1))
    ((t:ℝ)/1000000000) (D*t) (by positivity) scale data.chains intg data.variance
  apply singleton_mesh G (M ω) (by exact_mod_cast ht) chain
  · intro j hj
    have hi := (abs_lt.mp (close j hj).1).2
    have h : realCost G A W M j ω ≤ (upper j:ℝ)+(t:ℝ)/20000000 := by
      linarith only [hi,data.mean j hj,ht]
    apply (Rat.cast_le (K:=ℝ)).mp
    push_cast
    exact h
  · intro j hj
    have hi := (abs_lt.mp (close (j+1) hj).2).2
    have lo := (abs_lt.mp (close j hj.le).2).1
    have h : realSize M (j+1) ω ≤ realSize M j ω + 3*(t:ℝ)/1000000000 := by
      linarith only [hi,lo,data.growth j hj]
    apply (Rat.cast_le (K:=ℝ)).mp
    push_cast
    exact h
end DegreeSevenIntervals
end

-- SevenRound
section
namespace DegreeSevenNormal
open DegreeSevenFirst ProbabilityTheory Filter Topology
theorem gain_nonneg {v : ℚ} (hv : 0 ≤ v) : 0 ≤ gain v := by
  have hlim : Tendsto (fun z : ℝ =>
      -(v:ℝ)*cdf (gaussianReal 0 1) z) atBot (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_cdf_atBot (gaussianReal 0 1)).const_mul (-(v:ℝ))
  have lower : (0:ℝ) ≤ (gain v:ℝ) := by
    apply le_of_tendsto' hlim
    intro z
    have e := gaussian_gain z v hv
    have h := (normal_density_range z).1
    unfold bell at h
    linarith only [e,h]
  exact_mod_cast lower
theorem round_down {c ε : ℝ} (hc : 0 ≤ c) (hε : 0 < ε) :
    ∃ k : ℚ, 0 ≤ k ∧ (k:ℝ) ≤ c ∧ c ≤ (k:ℝ)+ε := by
  rcases hc.eq_or_lt with e | pos
  · subst c
    exact ⟨0,le_rfl,by norm_num,by simpa using hε.le⟩
  · have h : max 0 (c-ε) < c := max_lt pos (sub_lt_self _ hε)
    obtain ⟨k,hk,hc⟩ := exists_rat_btwn h
    have h0 : (0:ℝ) ≤ k := (le_max_left _ _).trans hk.le
    have h1 : c-ε ≤ (k:ℝ) := (le_max_right _ _).trans hk.le
    exact ⟨k,by exact_mod_cast h0,hc.le,by linarith only [h1]⟩
theorem round_coeff {p : ℚ} {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ (K:ℝ))
    (he : ∀ v : ℚ, 0 ≤ v → v ≤ 2 → c - (v:ℝ)*p ≤ (gain v:ℝ)) :
    ∃ k : ℚ, 0 ≤ k ∧ k ≤ 1773/5000 ∧
      (∀ v : ℚ, 0 ≤ v → v ≤ 2 → k-v*p ≤ gain v) ∧ c ≤ (k:ℝ) + 1/1000000000 := by
  obtain ⟨k,hk,hkc,hck⟩ := round_down hc (by norm_num : (0:ℝ) < 1/1000000000)
  have hK : k ≤ K := by exact_mod_cast hkc.trans hc'
  have eq : K = 1773/5000 := by norm_num [K]
  refine ⟨k,hk,hK.trans_eq eq,?_,hck⟩
  intro v hv hu
  have h : (k:ℝ) - (v:ℝ)*p ≤ (gain v:ℝ) :=
    (sub_le_sub hkc le_rfl).trans (he v hv hu)
  exact_mod_cast h
end DegreeSevenNormal
end

-- SevenGrid
section
open MeasureTheory ProbabilityTheory Filter Real DegreeSevenNormal
open DegreeSevenIntervals DegreeSevenFirst Finset
noncomputable section
namespace DegreeSevenPolar
def step (j : ℕ) : ℚ := (j:ℚ)/1000000000
lemma step_nonneg (j : ℕ) : 0 ≤ step j := by unfold step; positivity
lemma step_mono (j : ℕ) : step j ≤ step (j+1) := by
  unfold step
  push_cast
  linarith
lemma step_le {j : ℕ} (h : j ≤ 1000000000) : step j ≤ 1 := by
  have hj : (j:ℚ) ≤ 1000000000 := by exact_mod_cast h
  unfold step
  linarith only [hj]
theorem coefficient (p : ℚ) (hp : 0 ≤ p) :
    ∃ k : ℚ, 0 ≤ k ∧ k ≤ 1773/5000 ∧
      (∀ v : ℚ, 0 ≤ v → v ≤ 2 → k-v*p ≤ gain v) ∧
      (K:ℝ) * height p ≤ (k:ℝ)+1/1000000000 := by
  refine round_coeff (mul_nonneg K_pos.le (height_bounds p).1)
    (mul_le_of_le_one_right K_pos.le (height_bounds p).2) ?_
  intro v hv _
  unfold height
  split
  next h =>
    have e := gaussian_gain (cut p) v hv
    rw [show cdf (gaussianReal 0 1) (cut p) = (p:ℝ) from cut_spec h.1 h.2] at e
    exact e
  next =>
    have b : (0:ℝ) ≤ gain v := by exact_mod_cast gain_nonneg hv
    have lv : (0:ℝ) ≤ v := by exact_mod_cast hv
    have lp : (0:ℝ) ≤ p := by exact_mod_cast hp
    linarith only [b,mul_nonneg lv lp]
def coeff (j : ℕ) := (coefficient (step j) (step_nonneg j)).choose
lemma coeff_spec (j : ℕ) :
    0 ≤ coeff j ∧ coeff j ≤ 1773/5000 ∧
    (∀ v : ℚ, 0 ≤ v → v ≤ 2 → coeff j-v*step j ≤ gain v) ∧
    (K:ℝ) * height (step j) ≤ (coeff j:ℝ)+1/1000000000 :=
  (coefficient (step j) (step_nonneg j)).choose_spec
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
def sample (Y K : Finset V) (L : ℕ) (f : V → V) (x : V → ℝ) (j : ℕ) :=
  pick G Y K L f (step j) x
theorem sample_chain (Y K : Finset V) (L : ℕ) (f : V → V) (x : V → ℝ) :
    sample G Y K L f x 0 = ∅ ∧ sample G Y K L f x 1000000000 = Y ∧
    ∀ j, j < 1000000000 → sample G Y K L f x j ⊆ sample G Y K L f x (j+1) := by
  refine ⟨?_,?_,?_⟩
  · ext v
    simp [sample,mem_pick,chosen,step]
  · ext v
    simp [sample,mem_pick,chosen,step]
  · intro j _ v hv
    obtain ⟨hy,sel⟩ := (mem_pick G).mp hv
    exact (mem_pick G).mpr ⟨hy,chosen_mono (step_mono j) sel⟩
variable {Y K : Finset V} {L : ℕ}
theorem sample_mean_size (core : IsTwoCore G Y K) (pos : 0 < L) (f : V → V)
    (j : ℕ) (hj : j ≤ 1000000000) :
    (∫ x, realSize (sample G Y K L f) j x ∂law V) = (Y.card:ℝ)*(step j:ℝ) := by
  classical
  let S := fun x => pick G Y K L f (step j) x
  let E := fun v => {x | v ∈ S x}
  have m (v : V) : MeasurableSet (E v) := measurable_pick G Y K L f (step j) v
  have h : ∀ x, realSize (sample G Y K L f) j x =
      ∑ v ∈ Y, (E v).indicator (1 : (V → ℝ) → ℝ) x := by
    intro x
    change ((S x).card:ℝ) = _
    have ev (v : V) : (E v).indicator (1 : (V → ℝ) → ℝ) x =
        if v ∈ S x then (1:ℝ) else 0 := by
      by_cases hh : v ∈ S x
      · rw [Set.indicator_of_mem (show x ∈ E v from hh),if_pos hh]; rfl
      · rw [Set.indicator_of_notMem (show x ∉ E v from hh),if_neg hh]
    have inc : S x ⊆ Y := pick_subset G Y K L f (step j) x
    simp only [ev,sum_boole,filter_mem_eq_inter,inter_eq_right.mpr inc]
  simp_rw [h]
  have it (v : V) (_ : v ∈ Y) : Integrable ((E v).indicator (1 : (V → ℝ) → ℝ)) (law V) :=
    (integrable_const (1:ℝ)).indicator (m v)
  rw [integral_finsetSum _ it]
  have term (v : V) (hv : v ∈ Y) :
      (∫ x, (E v).indicator (1 : (V → ℝ) → ℝ) x ∂law V) = (step j:ℝ) := by
    rw [integral_indicator_one (m v)]
    exact pick_prob G core pos f (step_nonneg j) (step_le hj) v hv
  rw [sum_congr rfl term,sum_const,nsmul_eq_mul]
theorem sample_growth (core : IsTwoCore G Y K) (pos : 0 < L) (f : V → V)
    {t : ℕ} (small : Y.card ≤ t) (j : ℕ) (hj : j < 1000000000) :
    (∫ x, realSize (sample G Y K L f) (j+1) x ∂law V) ≤
    (∫ x, realSize (sample G Y K L f) j x ∂law V) + (t:ℝ)/1000000000 := by
  rw [sample_mean_size G core pos f _ hj,sample_mean_size G core pos f _ hj.le]
  have bound : (Y.card:ℝ) ≤ t := by exact_mod_cast small
  unfold step
  push_cast
  linarith only [bound]
end DegreeSevenPolar
end
end

-- SevenTreeMean
section
namespace DegreeSevenIntervals
open Finset MeasureTheory
variable {V : Type} [DecidableEq V]
noncomputable def treeBit (S : Finset V) (v : V) : ℝ :=
  if v ∈ S then 1 else 0
noncomputable def treeDrop (S : Finset V) (e : V × V) : ℝ :=
  if e.1 ∈ S ∧ e.2 ∉ S then 1 else 0
noncomputable def treeDiff (S : Finset V) (e : V × V) : ℝ :=
  2 * treeDrop S e + treeBit S e.2 - treeBit S e.1
theorem treeDiff_eq (S : Finset V) (e : V × V) :
    treeDiff S e = treeBit S e.1 + treeBit S e.2 -
      2 * (if e.1 ∈ S ∧ e.2 ∈ S then 1 else 0) := by
  by_cases hx : e.1 ∈ S <;> by_cases hy : e.2 ∈ S <;>
    norm_num [treeDiff,treeBit,treeDrop,hx,hy]
theorem treeDiff_le (S : Finset V) (e : V × V) : treeDiff S e ≤ 1 := by
  by_cases hx : e.1 ∈ S <;> by_cases hy : e.2 ∈ S <;>
    norm_num [treeDiff,treeBit,treeDrop,hx,hy]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
noncomputable def treeWeight (A W Y : Finset V) (v : V) : ℝ :=
  2 * (into G v A : ℝ) - 7 + 2 * (into G v W : ℝ) - into G v Y
variable {Y K S : Finset V}
theorem treeWeight_sum (A W : Finset V) (sub : S ⊆ Y) :
    (∑ v ∈ Y, treeBit S v * treeWeight G A W Y v) =
      (cost G A W S : ℝ) + (arcs G S S : ℝ) - (arcs G S Y : ℝ) := by
  simp only [treeBit,ite_mul,one_mul,zero_mul,← sum_filter,
    filter_mem_eq_inter,inter_eq_right.mpr sub]
  unfold treeWeight cost isolatedCost arcs
  push_cast
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  ring
omit [DecidableEq V] in
theorem treeWeight_full (A W Y : Finset V) :
    (∑ v ∈ Y, treeWeight G A W Y v) = (cost G A W Y : ℝ) := by
  unfold treeWeight cost isolatedCost arcs
  push_cast
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  ring
variable [Fintype V]
theorem treeDiff_sum (sub : S ⊆ Y) :
    (∑ e ∈ starEdges G Y, treeDiff S e) = (arcs G S Y : ℝ) - (arcs G S S : ℝ) := by
  have h := starEdges_endpoints G Y (fun v => if v ∈ S then (1:ℚ) else 0)
  simp only [mul_ite,mul_one,mul_zero,← sum_filter,filter_mem_eq_inter,
    inter_eq_right.mpr sub,← Nat.cast_sum] at h
  have h1 := congrArg (fun r : ℚ => (r : ℝ)) h
  have h2 := congrArg (fun r : ℚ => (r : ℝ)) (starEdges_card G S)
  push_cast at h1 h2
  simp only [apply_ite (fun r : ℚ => (r : ℝ)),Rat.cast_one,Rat.cast_zero,← Nat.cast_sum] at h1
  simp only [treeDiff_eq,treeBit,sum_sub_distrib,← mul_sum,← sum_filter,
    starEdges_restrict G sub,sum_const,nsmul_one]
  rw [h1,h2]
  unfold arcs
  ring
theorem tree_cost (A W : Finset V) (sub : S ⊆ Y) :
    (cost G A W S : ℝ) =
      (∑ v ∈ Y, treeBit S v * treeWeight G A W Y v) +
        ∑ e ∈ starEdges G Y, treeDiff S e := by
  rw [treeWeight_sum G A W sub,treeDiff_sum G sub]
  ring
theorem treeArc_count (K Y : Finset V) (f : V → V) :
    2 * (∑ e ∈ starEdges G Y, treeArc G K f e.1 e.2) = treeError G K Y f := by
  let D := (Y ×ˢ Y).filter (fun e => G.Adj e.1 e.2)
  let R : V × V → Prop := fun e => Fintype.equivFin V e.1 < Fintype.equivFin V e.2
  let _ : DecidablePred R := fun _ => by unfold R; infer_instance
  have rev : (∑ e ∈ D.filter R, treeArc G K f e.1 e.2) =
      ∑ e ∈ D.filter (fun e => ¬ R e), treeArc G K f e.1 e.2 := by
    refine sum_bij' (fun e _ => e.swap) (fun e _ => e.swap) ?_ ?_ ?_ ?_ ?_
    · intro e he
      obtain ⟨hd,lt⟩ := mem_filter.mp he
      obtain ⟨pair,adj⟩ := mem_filter.mp hd
      have pair' := mem_product.mp pair
      refine mem_filter.mpr ⟨?_,?_⟩
      · exact mem_filter.mpr ⟨mem_product.mpr ⟨pair'.2,pair'.1⟩,adj.symm⟩
      · exact not_lt_of_ge (le_of_lt lt)
    · intro e he
      obtain ⟨hd,nlt⟩ := mem_filter.mp he
      obtain ⟨pair,adj⟩ := mem_filter.mp hd
      have pair' := mem_product.mp pair
      have neq := (Fintype.equivFin V).injective.ne adj.ne
      refine mem_filter.mpr ⟨?_,?_⟩
      · exact mem_filter.mpr ⟨mem_product.mpr ⟨pair'.2,pair'.1⟩,adj.symm⟩
      · exact lt_of_le_of_ne (le_of_not_gt nlt) neq.symm
    · intro e _; exact Prod.swap_swap e
    · intro e _; exact Prod.swap_swap e
    · intro e _; exact treeArc_symm G K f e.1 e.2
  have both := sum_filter_add_sum_filter_not D R (fun e => treeArc G K f e.1 e.2)
  rw [← rev] at both
  change 2 * (∑ e ∈ D.filter R, treeArc G K f e.1 e.2) = _
  rw [two_mul,both]
  unfold D treeError
  rw [sum_filter,sum_product]
  refine sum_congr rfl (fun v _ => sum_congr rfl (fun w _ => ?_))
  by_cases h : G.Adj v w <;> simp [h,treeArc]
theorem treeDiff_bound (inc : K ⊆ Y) (f : V → V)
    (same : ∀ v ∈ Y, v ∈ S ↔ f v ∈ S) :
    (∑ e ∈ starEdges G Y, treeDiff S e) ≤
      (∑ e ∈ starEdges G K, treeDiff S e) + (treeError G K Y f : ℝ) / 2 := by
  have h : (∑ e ∈ starEdges G Y, treeDiff S e) ≤
      ∑ e ∈ starEdges G Y, ((if e.1 ∈ K ∧ e.2 ∈ K then treeDiff S e else 0) +
        (treeArc G K f e.1 e.2 : ℝ)) := by
    refine sum_le_sum (fun e he => ?_)
    obtain ⟨⟨h₁,h₂⟩,adj⟩ := ((mem_starEdges G).mp he).1
    by_cases k : e.1 ∈ K ∧ e.2 ∈ K
    · rw [if_pos k]
      exact le_add_of_nonneg_right (Nat.cast_nonneg _)
    rw [if_neg k,zero_add]
    have out : e.1 ∉ K ∨ e.2 ∉ K := or_iff_not_imp_left.mpr (fun a b => k ⟨not_not.mp a,b⟩)
    by_cases eq : f e.1 = f e.2
    · have iff : e.1 ∈ S ↔ e.2 ∈ S := by rw [same _ h₁,same _ h₂,eq]
      simp [treeDiff,treeDrop,treeBit,iff]
    · simpa [treeArc,adj,out,eq] using treeDiff_le S e
  rw [sum_add_distrib,← sum_filter,starEdges_restrict G inc,← Nat.cast_sum] at h
  rw [← treeArc_count G K Y f]
  push_cast
  push_cast at h
  linarith only [h]
section Mean
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
variable (Z : Ω → Finset V) {p E : ℝ}
omit [Fintype V] in
theorem treeBit_mean (v : V) (h : MeasurableSet {x | v ∈ Z x}) :
    Integrable (fun x => treeBit (Z x) v) μ ∧
    (∫ x, treeBit (Z x) v ∂μ) = μ.real {x | v ∈ Z x} := by
  have eq : (fun x => treeBit (Z x) v) = {x | v ∈ Z x}.indicator (fun _ => (1 : ℝ)) := by
    funext x
    by_cases hx : v ∈ Z x <;> simp [treeBit,Set.indicator,hx]
  rw [eq]
  exact ⟨(integrable_const _).indicator h,integral_indicator_one h⟩
omit [Fintype V] in
theorem treeDrop_mean (e : V × V) (h : MeasurableSet {x | e.1 ∈ Z x})
    (g : MeasurableSet {x | e.2 ∈ Z x}) :
    Integrable (fun x => treeDrop (Z x) e) μ ∧
    (∫ x, treeDrop (Z x) e ∂μ) = μ.real {x | e.1 ∈ Z x ∧ e.2 ∉ Z x} := by
  have ht : MeasurableSet {x | e.1 ∈ Z x ∧ e.2 ∉ Z x} := h.inter g.compl
  have eq : (fun x => treeDrop (Z x) e) =
      {x | e.1 ∈ Z x ∧ e.2 ∉ Z x}.indicator (fun _ => (1 : ℝ)) := by
    funext x
    by_cases hx : e.1 ∈ Z x ∧ e.2 ∉ Z x <;> simp [treeDrop,Set.indicator,hx]
  rw [eq]
  exact ⟨(integrable_const _).indicator ht,integral_indicator_one ht⟩
omit [Fintype V] in
theorem treeDiff_mean (e : V × V) (h : MeasurableSet {x | e.1 ∈ Z x})
    (g : MeasurableSet {x | e.2 ∈ Z x})
    (eq : μ.real {x | e.1 ∈ Z x} = μ.real {x | e.2 ∈ Z x}) :
    Integrable (fun x => treeDiff (Z x) e) μ ∧
    (∫ x, treeDiff (Z x) e ∂μ) = 2 * μ.real {x | e.1 ∈ Z x ∧ e.2 ∉ Z x} := by
  obtain ⟨ha,va⟩ := treeBit_mean μ Z e.1 h
  obtain ⟨hb,vb⟩ := treeBit_mean μ Z e.2 g
  obtain ⟨hc,vc⟩ := treeDrop_mean μ Z e h g
  unfold treeDiff
  refine ⟨((hc.const_mul 2).add hb).sub ha,?_⟩
  have hadd : Integrable (fun x => 2 * treeDrop (Z x) e + treeBit (Z x) e.2) μ :=
    (hc.const_mul 2).add hb
  rw [integral_sub hadd ha,integral_add (hc.const_mul 2) hb,
    integral_const_mul,vc,vb,va,eq,add_sub_cancel_right]
theorem treeDiff_mean_sum (meas : ∀ v ∈ Y, MeasurableSet {x | v ∈ Z x})
    (marg : ∀ v ∈ Y, μ.real {x | v ∈ Z x} = p) (inc : K ⊆ Y) :
    Integrable (fun x => ∑ e ∈ starEdges G K, treeDiff (Z x) e) μ ∧
    (∫ x, ∑ e ∈ starEdges G K, treeDiff (Z x) e ∂μ) =
      2 * ∑ e ∈ starEdges G K, μ.real {x | e.1 ∈ Z x ∧ e.2 ∉ Z x} := by
  have one : ∀ e ∈ starEdges G K, Integrable (fun x => treeDiff (Z x) e) μ ∧
      (∫ x, treeDiff (Z x) e ∂μ) = 2 * μ.real {x | e.1 ∈ Z x ∧ e.2 ∉ Z x} := by
    intro e he
    obtain ⟨a,b⟩ := ((mem_starEdges G).mp he).1.1
    exact treeDiff_mean μ Z e (meas _ (inc a)) (meas _ (inc b))
      ((marg _ (inc a)).trans (marg _ (inc b)).symm)
  have hi : ∀ e ∈ starEdges G K, Integrable (fun x => treeDiff (Z x) e) μ :=
    fun e he => (one e he).1
  refine ⟨integrable_finsetSum _ hi,?_⟩
  rw [integral_finsetSum _ hi,mul_sum]
  exact sum_congr rfl fun e he => (one e he).2
omit [Fintype V] in
theorem treeWeight_mean_sum (A W : Finset V)
    (meas : ∀ v ∈ Y, MeasurableSet {x | v ∈ Z x})
    (marg : ∀ v ∈ Y, μ.real {x | v ∈ Z x} = p) :
    Integrable (fun x => ∑ v ∈ Y, treeBit (Z x) v * treeWeight G A W Y v) μ ∧
    (∫ x, ∑ v ∈ Y, treeBit (Z x) v * treeWeight G A W Y v ∂μ) =
      p * (cost G A W Y : ℝ) := by
  have hi : ∀ v ∈ Y, Integrable (fun x => treeBit (Z x) v * treeWeight G A W Y v) μ :=
    fun v hv => (treeBit_mean μ Z v (meas v hv)).1.mul_const _
  refine ⟨integrable_finsetSum _ hi,?_⟩
  rw [integral_finsetSum _ hi,← treeWeight_full G A W Y,mul_sum]
  apply sum_congr rfl
  intro v hv
  rw [integral_mul_const,(treeBit_mean μ Z v (meas v hv)).2,marg v hv]
theorem tree_mean_exact (A W : Finset V)
    (sub : ∀ x, Z x ⊆ Y)
    (meas : ∀ v ∈ Y, MeasurableSet {x | v ∈ Z x})
    (marg : ∀ v ∈ Y, μ.real {x | v ∈ Z x} = p) :
    Integrable (fun x => (cost G A W (Z x) : ℝ)) μ ∧
    (∫ x, (cost G A W (Z x) : ℝ) ∂μ) = p * (cost G A W Y : ℝ) +
      (∫ x, ∑ e ∈ starEdges G Y, treeDiff (Z x) e ∂μ) := by
  obtain ⟨hw,vw⟩ := treeWeight_mean_sum G μ Z A W meas marg
  have hd := (treeDiff_mean_sum G μ Z meas marg (Subset.refl Y)).1
  have key : (fun x => (cost G A W (Z x) : ℝ)) =
      (fun x => (∑ v ∈ Y, treeBit (Z x) v * treeWeight G A W Y v) +
        ∑ e ∈ starEdges G Y, treeDiff (Z x) e) :=
    funext fun x => tree_cost G A W (sub x)
  rw [key]
  exact ⟨hw.add hd,by rw [integral_add hw hd,vw]⟩
theorem tree_mean (A W : Finset V) (f : V → V) {H : ℕ}
    (inc : K ⊆ Y) (pos : 0 < H) (err : H * treeError G K Y f ≤ 2 * Y.card)
    (sub : ∀ x, Z x ⊆ Y)
    (same : ∀ x, ∀ v ∈ Y, v ∈ Z x ↔ f v ∈ Z x)
    (meas : ∀ v ∈ Y, MeasurableSet {x | v ∈ Z x})
    (marg : ∀ v ∈ Y, μ.real {x | v ∈ Z x} = p)
    (bound : (∑ e ∈ starEdges G K, μ.real {x | e.1 ∈ Z x ∧ e.2 ∉ Z x}) ≤ E / 2) :
    (∫ x, (cost G A W (Z x) : ℝ) ∂μ) ≤ p * (cost G A W Y : ℝ) + E + (Y.card : ℝ)/H := by
  rw [(tree_mean_exact G μ Z A W sub meas marg).2,add_assoc]
  refine add_le_add le_rfl ?_
  have hy := (treeDiff_mean_sum G μ Z meas marg (Subset.refl Y)).1
  obtain ⟨hk,vk⟩ := treeDiff_mean_sum G μ Z meas marg inc
  have diff : (∫ x, ∑ e ∈ starEdges G Y, treeDiff (Z x) e ∂μ) ≤
      ∫ x, (∑ e ∈ starEdges G K, treeDiff (Z x) e) + (treeError G K Y f : ℝ) / 2 ∂μ :=
    integral_mono hy (hk.add (integrable_const _)) (fun x => treeDiff_bound G inc f (same x))
  rw [integral_add hk (integrable_const _),vk,integral_const] at diff
  have univ : μ.real Set.univ = 1 := by simp [Measure.real]
  rw [univ,one_smul] at diff
  refine diff.trans (add_le_add ?_ ?_)
  · linarith only [bound]
  · have hp : (0 : ℝ) < H := by exact_mod_cast pos
    have he : (H : ℝ) * treeError G K Y f ≤ 2 * Y.card := by exact_mod_cast err
    rw [le_div_iff₀ hp]
    linarith only [he]
end Mean
end DegreeSevenIntervals
end

-- SevenBasicMean
section
open DegreeSevenIntervals DegreeSevenWalk DegreeSevenAffinity
open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace DegreeSevenPolar
def AngleOK (L : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], G.IsRegularOfDegree 7 →
    ∀ Y K : Finset V, IsTwoCore G Y K →
    (∑ e ∈ starEdges G K,
      arccos (affinity K (endpoint G K e.1 L) (endpoint G K e.2 L)) / π) ≤
      (3546/10000:ℝ) * ((doubleExcess G K:ℝ)/2) + (1/1000000000:ℝ)*Y.card
theorem choose_radius : ∃ L : ℕ, 0 < L ∧ AngleOK L := by
  exact ((eventually_gt_atTop (0:ℕ)).and
    (DegreeSevenAngle.total_angle (by norm_num : (0:ℝ) < 1/1000000000))).exists
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {Y K : Finset V} {L : ℕ}
def upper (A W Y K : Finset V) (j : ℕ) : ℚ :=
  step j * cost G A W Y + coeff j * ((doubleExcess G K:ℚ)/2)
theorem core_estimate (reg : G.IsRegularOfDegree 7)
    (core : IsTwoCore G Y K) (pos : 0 < L) (ok : AngleOK L)
    {f : V → V} (hf : TreeLabels G K Y f) (j : ℕ) :
    (∑ e ∈ starEdges G K, (law V).real {x | e.1 ∈ pick G Y K L f (step j) x ∧
      e.2 ∉ pick G Y K L f (step j) x}) ≤
    ((coeff j:ℝ) * ((doubleExcess G K:ℝ)/2) + (Y.card:ℝ)/200000000) / 2 := by
  have eh : 0 ≤ (doubleExcess G K:ℝ)/2 ∧ (doubleExcess G K:ℝ)/2 ≤ 5*(Y.card:ℝ)/2 := by
    obtain ⟨a,b⟩ := subset_excess_range G reg core (le_refl Y.card)
    have aa := (Rat.cast_le (K := ℝ)).mpr a
    have bb := (Rat.cast_le (K := ℝ)).mpr b
    push_cast at aa bb
    exact ⟨aa,bb⟩
  have hh := height_bounds (step j)
  have hb := mul_le_mul_of_nonneg_right hh.2 (Nat.cast_nonneg (α:=ℝ) Y.card)
  have co := (coeff_spec j).2.2.2
  unfold DegreeSevenFirst.K at co
  push_cast at co
  have est := mul_le_mul_of_nonneg_right co eh.1
  refine (pick_edges G core pos hf (step j)).trans ?_
  apply (mul_le_mul_of_nonneg_left (ok V G reg Y K core) (div_nonneg hh.1 (by norm_num))).trans
  linarith only [est,eh.2,hb,Nat.cast_nonneg (α:=ℝ) Y.card]
theorem sample_mean (reg : G.IsRegularOfDegree 7) (A W : Finset V)
    (core : IsTwoCore G Y K) (pos : 0 < L) (ok : AngleOK L)
    {f : V → V} (hf : TreeLabels G K Y f)
    (err : 100000000 * treeError G K Y f ≤ 2 * Y.card)
    {t : ℕ} (small : Y.card ≤ t) (j : ℕ) (hj : j ≤ 1000000000) :
    (∫ x, realCost G A W (sample G Y K L f) j x ∂law V) ≤
      (upper G A W Y K j:ℝ) + (t:ℝ)/40000000 := by
  let Z := pick G Y K L f (step j)
  have same (x : V → ℝ) (v : V) (hv : v ∈ Y) : v ∈ Z x ↔ f v ∈ Z x := by
    simp only [Z,mem_pick, hv,hf.maps v hv,hf.idem v hv]
  have mean := tree_mean G (law V) Z A W f core.1
    (by decide : 0 < 100000000) err (pick_subset G Y K L f (step j))
    same (fun v _ => measurable_pick G Y K L f (step j) v)
    (pick_prob G core pos f (step_nonneg j) (step_le hj))
    (core_estimate G reg core pos ok hf j)
  apply mean.trans
  have sz : (Y.card:ℝ) ≤ t := by exact_mod_cast small
  unfold upper
  push_cast
  linarith only [sz,Nat.cast_nonneg (α:=ℝ) t]
end DegreeSevenPolar
end
end

-- SevenSupport
section
namespace DegreeSevenWalk
open Finset DegreeSevenAffinity DegreeSevenIntervals
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
def walkBall (L : ℕ) (x : V) : Finset V := blockBall G {x} L
def walkSupport (Y : Finset V) (f : V → V) (L : ℕ) (v : V) : Finset V :=
  (insert v (neighbors G Y v)).biUnion (fun u => walkBall G L (f u))
def walkDegree (H L : ℕ) : ℕ := 64 * (7 * H + 1) * 8 ^ (2*L)
variable {K Y : Finset V} {x y a : V} {L H : ℕ}
theorem walkBall_mono {i j : ℕ} (x : V) (h : i ≤ j) :
    walkBall G i x ⊆ walkBall G j x := blockBall_mono G {x} h
theorem walkBall_self (L : ℕ) (x : V) : x ∈ walkBall G L x :=
  walkBall_mono G x (Nat.zero_le L) (by simp [walkBall,blockBall])
theorem walkBall_size (reg : G.IsRegularOfDegree 7) (L : ℕ) (x : V) :
    (walkBall G L x).card ≤ 8 ^ L := by
  simpa [walkBall] using blockBall_size G reg {x} L
theorem walkBall_step (h : y ∈ walkBall G L x) (e : G.Adj y a) :
    a ∈ walkBall G (L + 1) x := by
  unfold walkBall
  rw [blockBall]
  exact mem_union.mpr (Or.inr (mem_biUnion.mpr
    ⟨y,h,(SimpleGraph.mem_neighborFinset G y a).mpr e⟩))
theorem walkBall_adj (e : G.Adj x y) (L : ℕ) :
    walkBall G L y ⊆ walkBall G (L+1) x := by
  induction L with
  | zero =>
    intro a ha
    have eq : a = y := by simpa [walkBall,blockBall] using ha
    subst a
    exact walkBall_step G (walkBall_self G 0 x) e
  | succ n ih =>
    intro a ha
    unfold walkBall at ha
    rw [blockBall] at ha
    rcases mem_union.mp ha with m | m
    · exact walkBall_mono G x (Nat.le_succ _) (ih m)
    obtain ⟨b,hb,adj⟩ := mem_biUnion.mp m
    exact walkBall_step G (ih hb) ((SimpleGraph.mem_neighborFinset G b a).mp adj)
theorem walkBall_reverse (h : a ∈ walkBall G L x) : x ∈ walkBall G L a := by
  induction L generalizing a with
  | zero => simpa [walkBall,blockBall,eq_comm] using h
  | succ n ih =>
    unfold walkBall at h
    rw [blockBall] at h
    rcases mem_union.mp h with m | m
    · exact walkBall_mono G a (Nat.le_succ _) (ih m)
    obtain ⟨b,hb,adj⟩ := mem_biUnion.mp m
    exact walkBall_adj G ((SimpleGraph.mem_neighborFinset G b a).mp adj).symm n (ih hb)
theorem branch_outside (K : Finset V) (x : V) (out : a ∉ walkBall G L y) :
    branch G K L x y a = 0 := by
  induction L generalizing x y with
  | zero =>
    have ne : a ≠ y := fun e => out (e ▸ walkBall_self G 0 a)
    simp [branch,ne]
  | succ n ih =>
    rw [branch]
    refine mul_eq_zero_of_right _ (sum_eq_zero (fun z hz => ?_))
    have adj : G.Adj y z := (mem_filter.mp (mem_erase.mp hz).2).2
    exact ih y (fun mem => out (walkBall_adj G adj n mem))
theorem endpoint_outside (K : Finset V) (out : a ∉ walkBall G L x) :
    endpoint G K x L a = 0 := by
  unfold endpoint mixture
  apply sum_eq_zero
  intro y hy
  have adj : G.Adj x y := (mem_filter.mp hy).2
  unfold law window
  refine mul_eq_zero_of_right _ (mul_eq_zero_of_right _ (sum_eq_zero (fun n hn => ?_)))
  exact branch_outside G K x (fun mem => out
    (walkBall_mono G x (mem_range.mp hn) (walkBall_adj G adj n mem)))
theorem walkSupport_self (Y : Finset V) (f : V → V) (L : ℕ) (v : V) :
    walkBall G L (f v) ⊆ walkSupport G Y f L v := by
  intro a ha
  exact mem_biUnion.mpr ⟨v,mem_insert_self _ _,ha⟩
theorem walkSupport_neighbor (f : V → V) (L : ℕ) (hy : y ∈ Y) (adj : G.Adj x y) :
    walkBall G L (f y) ⊆ walkSupport G Y f L x := by
  intro a ha
  exact mem_biUnion.mpr ⟨y,mem_insert_of_mem (mem_filter.mpr ⟨hy,adj⟩),ha⟩
theorem walkSupport_mono (Y : Finset V) (f : V → V) {i j : ℕ} (v : V) (h : i ≤ j) :
    walkSupport G Y f i v ⊆ walkSupport G Y f j v := by
  intro a ha
  obtain ⟨u,hu,m⟩ := mem_biUnion.mp ha
  exact mem_biUnion.mpr ⟨u,hu,walkBall_mono G (f u) h m⟩
theorem walkClosed_size (reg : G.IsRegularOfDegree 7) (Y : Finset V) (x : V) :
    (insert x (neighbors G Y x)).card ≤ 8 := by
  have h : neighbors G Y x ⊆ G.neighborFinset x := by
    intro y hy
    rw [SimpleGraph.mem_neighborFinset]
    exact (mem_filter.mp hy).2
  have h1 := card_le_card h
  rw [SimpleGraph.card_neighborFinset_eq_degree,reg x] at h1
  exact (card_insert_le _ _).trans (Nat.succ_le_succ h1)
omit [Fintype V] in
theorem walkUnion_size {ι : Type*} {I : Finset ι} {b c : ℕ} {F : ι → Finset V}
    (size : I.card ≤ b) (fibers : ∀ i ∈ I, (F i).card ≤ c) :
    (I.biUnion F).card ≤ b * c := by
  calc
    _ ≤ ∑ i ∈ I, (F i).card := card_biUnion_le
    _ ≤ ∑ _ ∈ I, c := sum_le_sum fibers
    _ = I.card * c := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ size
theorem walkSupport_size (reg : G.IsRegularOfDegree 7) (Y : Finset V) (f : V → V)
    (L : ℕ) (v : V) : (walkSupport G Y f L v).card ≤ 8 * 8 ^ L :=
  walkUnion_size (walkClosed_size G reg Y v) (fun u _ => walkBall_size G reg L (f u))
def walkUsers (Y : Finset V) (f : V → V) (L : ℕ) (a : V) : Finset V :=
  (walkBall G L a).biUnion fun z =>
    (Y.filter fun u => f u = z).biUnion fun u => insert u (neighbors G Y u)
theorem walkUsers_size (reg : G.IsRegularOfDegree 7) {f : V → V}
    (fib : ∀ z, (Y.filter fun u => f u = z).card ≤ 7 * H + 1) (L : ℕ) (a : V) :
    (walkUsers G Y f L a).card ≤ 8 ^ L * ((7*H+1) * 8) := by
  unfold walkUsers
  apply walkUnion_size (walkBall_size G reg L a)
  intro z _
  exact walkUnion_size (fib z) (fun u _ => walkClosed_size G reg Y u)
theorem mem_walkUsers {f : V → V} (hx : x ∈ Y) (ha : a ∈ walkSupport G Y f L x) :
    x ∈ walkUsers G Y f L a := by
  obtain ⟨u,hu,m⟩ := mem_biUnion.mp ha
  refine mem_biUnion.mpr ⟨f u,walkBall_reverse G m,?_⟩
  rcases mem_insert.mp hu with eq|adj
  · subst u
    exact mem_biUnion.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩,mem_insert_self _ _⟩
  obtain ⟨hy,e⟩ := mem_filter.mp adj
  exact mem_biUnion.mpr ⟨u,mem_filter.mpr ⟨hy,rfl⟩,
    mem_insert_of_mem (mem_filter.mpr ⟨hx,e.symm⟩)⟩
theorem walkSupport_degree (reg : G.IsRegularOfDegree 7) {f : V → V}
    (fib : ∀ z, (Y.filter fun u => f u = z).card ≤ 7 * H + 1) (L : ℕ) (v : V) :
    (Y.filter fun w => (walkSupport G Y f L v ∩ walkSupport G Y f L w).Nonempty).card ≤
      walkDegree H L := by
  let U := (walkSupport G Y f L v).biUnion (walkUsers G Y f L)
  have sub : (Y.filter fun w => (walkSupport G Y f L v ∩ walkSupport G Y f L w).Nonempty) ⊆ U := by
    intro w hw
    obtain ⟨hy,a,ha⟩ := mem_filter.mp hw
    obtain ⟨hv,m⟩ := mem_inter.mp ha
    exact mem_biUnion.mpr ⟨a,hv,mem_walkUsers G hy m⟩
  refine (card_le_card sub).trans ?_
  have bound : U.card ≤ 8 * 8 ^ L * (8 ^ L * ((7 * H + 1) * 8)) :=
    walkUnion_size (walkSupport_size G reg Y f L v) (fun a _ => walkUsers_size G reg fib L a)
  refine bound.trans_eq ?_
  unfold walkDegree
  rw [two_mul,pow_add]
  ring
end DegreeSevenWalk
end

-- SevenLocal
section
open DegreeSevenIntervals DegreeSevenWalk DegreeSevenAffinity
open Finset Real
noncomputable section
namespace DegreeSevenPolar
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
theorem label_eq {Y K : Finset V} {f : V → V} {v u : V} {L : ℕ}
    {x y : V → ℝ} (same : ∀ j ∈ walkSupport G Y f L v, x j = y j)
    (hy : u ∈ Y) (adj : v = u ∨ G.Adj v u) :
    label (weights G K L (f u)) x = label (weights G K L (f u)) y := by
  have hu : u ∈ insert v (neighbors G Y v) :=
    mem_insert.mpr (adj.imp Eq.symm fun e => mem_filter.mpr ⟨hy,e⟩)
  apply sum_congr rfl
  intro j _
  by_cases hj : j ∈ walkBall G L (f u)
  · rw [same j (mem_biUnion.mpr ⟨u,hu,hj⟩)]
  · have neq : j ≠ f u := fun e => hj (e.symm ▸ walkBall_self G L (f u))
    simp [weights, endpoint_outside G K hj,neq]
theorem pick_depends (Y K : Finset V) (L : ℕ) (f : V → V) (p : ℚ) (v : V) (_ : v ∈ Y)
    (x y : V → ℝ) (same : ∀ j ∈ walkSupport G Y f L v, x j = y j)
    (w : V) (hw : w ∈ Y) (adj : v = w ∨ G.Adj v w) :
    w ∈ pick G Y K L f p x ↔ w ∈ pick G Y K L f p y := by
  rw [mem_pick,mem_pick,label_eq G (K:=K) same hw adj]
end DegreeSevenPolar
end
end

-- SevenDependence
section
namespace DegreeSevenIntervals
open Finset
variable {V : Type} [DecidableEq V]
def meshBit (S : Finset V) (i : V) : ℚ := if i ∈ S then 1 else 0
theorem meshBit_sum {S Y : Finset V} (sub : S ⊆ Y) :
    (S.card:ℚ) = ∑ i ∈ Y, meshBit S i := by
  simp only [meshBit,sum_boole,filter_mem_eq_inter,inter_eq_right.mpr sub]
theorem meshBit_diameter (S T : Finset V) (i : V) :
    meshBit S i - meshBit T i ≤ 1 := by
  unfold meshBit
  split <;> split <;> norm_num
variable (G : SimpleGraph V) [DecidableRel G.Adj]
def meshCharge (A W S : Finset V) (i : V) : ℚ :=
  if i ∈ S then
    2*(into G i A:ℚ)-7-(into G i S:ℚ)+2*(into G i W:ℚ)
  else 0
theorem meshCharge_sum {S Y : Finset V} (A W : Finset V) (sub : S ⊆ Y) :
    cost G A W S = ∑ i ∈ Y, meshCharge G A W S i := by
  unfold meshCharge
  rw [sum_ite_mem,inter_eq_right.mpr sub]
  unfold cost isolatedCost arcs
  push_cast
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  ring
variable [Fintype V]
theorem charge_range (reg : G.IsRegularOfDegree 7) {A W S : Finset V}
    (sub : S ⊆ A) (opp : W ⊆ Aᶜ) (i : V) :
    -7 ≤ meshCharge G A W S i ∧ meshCharge G A W S i ≤ 7 := by
  unfold meshCharge
  split
  · have h1 : (into G i A:ℚ) + into G i Aᶜ = 7 := by
      exact_mod_cast degree_split G reg i A
    have h2 : (into G i S:ℚ) ≤ into G i A := by exact_mod_cast into_mono G i sub
    have h3 : (into G i W:ℚ) ≤ into G i Aᶜ := by exact_mod_cast into_mono G i opp
    have h4 : 0 ≤ (into G i W:ℚ) := by positivity
    have h5 : 0 ≤ (into G i S:ℚ) := by positivity
    constructor <;> linarith only [h1,h2,h3,h4,h5]
  · norm_num
end DegreeSevenIntervals
end

-- SevenRealVariance
section
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal BigOperators
noncomputable section
namespace DegreeSevenVariance
variable {V Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem bounded_L2 {f : Ω → ℝ} (hm : Measurable f) (hb : ∀ ω, |f ω| ≤ 7) :
    MemLp f 2 μ :=
  MemLp.of_bound hm.aestronglyMeasurable 7
    (Filter.Eventually.of_forall fun ω => by simpa only [Real.norm_eq_abs] using hb ω)
theorem sum_integrable (Y : Finset V) (X : V → Ω → ℝ)
    (hm : ∀ v ∈ Y, Measurable (X v)) (hb : ∀ v ∈ Y, ∀ ω, |X v ω| ≤ 7) :
    Integrable (fun ω => ∑ v ∈ Y, X v ω) μ :=
  integrable_finsetSum Y (fun v hv =>
    (bounded_L2 (hm v hv) (hb v hv)).integrable (by norm_num))
theorem centered_bound {f : Ω → ℝ} (hb : ∀ ω, |f ω| ≤ 7) (ω : Ω) :
    |f ω - ∫ x, f x ∂μ| ≤ 14 := by
  have e := norm_integral_le_of_norm_le_const (μ := μ) (f := f) (C := 7)
    (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hb x)
  rw [Real.norm_eq_abs,probReal_univ,mul_one] at e
  exact (abs_sub _ _).trans ((add_le_add (hb ω) e).trans (by norm_num))
theorem covariance_bound {f g : Ω → ℝ}
    (hf : ∀ ω, |f ω| ≤ 7) (hg : ∀ ω, |g ω| ≤ 7) :
    covariance f g μ ≤ 196 := by
  have e := norm_integral_le_of_norm_le_const (μ := μ)
    (f := fun ω => (f ω - ∫ x, f x ∂μ)*(g ω - ∫ y, g y ∂μ)) (C := 196)
    (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs,abs_mul]
      exact (mul_le_mul (centered_bound (μ := μ) hf ω) (centered_bound (μ := μ) hg ω)
        (abs_nonneg _) (by norm_num)).trans (by norm_num))
  rw [Real.norm_eq_abs,probReal_univ,mul_one] at e
  exact (le_abs_self _).trans e
theorem variance_bound (Y : Finset V) (X : V → Ω → ℝ)
    (hm : ∀ v ∈ Y, Measurable (X v)) (hb : ∀ v ∈ Y, ∀ ω, |X v ω| ≤ 7)
    (near : V → V → Prop) [DecidableRel near] (D : ℕ)
    (hd : ∀ v ∈ Y, (Y.filter (near v)).card ≤ D)
    (hi : ∀ v ∈ Y, ∀ w ∈ Y, ¬ near v w → IndepFun (X v) (X w) μ) :
    (∫ ω, ((∑ v ∈ Y, X v ω) - ∫ z, ∑ v ∈ Y, X v z ∂μ)^2 ∂μ) ≤
      196 * (D : ℝ) * (Y.card : ℝ) := by
  have l2 (v : V) (hv : v ∈ Y) : MemLp (X v) 2 μ := bounded_L2 (hm v hv) (hb v hv)
  have row (v : V) (hv : v ∈ Y) : ∑ w ∈ Y, covariance (X v) (X w) μ ≤ 196 * (D : ℝ) := by
    calc
      _ ≤ ∑ w ∈ Y, if near v w then (196:ℝ) else 0 := by
        apply sum_le_sum
        intro w hw
        split_ifs with h
        · exact covariance_bound (hb v hv) (hb w hw)
        · exact ((hi v hv w hw h).covariance_eq_zero (l2 v hv) (l2 w hw)).le
      _ = ((Y.filter (near v)).card : ℝ) * 196 := by
        rw [← sum_filter, sum_const, nsmul_eq_mul]
      _ ≤ _ := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hd v hv)) (by norm_num)
  rw [← variance_eq_integral (sum_integrable (μ := μ) Y X hm hb).aemeasurable]
  have eq : (fun ω => ∑ v ∈ Y, X v ω) = (fun ω => ∑ v : Y, X v.val ω) := by
    funext ω
    exact (sum_coe_sort Y (fun v => X v ω)).symm
  rw [eq,variance_fun_sum (X := fun v : Y => X v.val) (fun v => l2 v.val v.property)]
  calc
    _ ≤ ∑ _v : Y, (196:ℝ) * D := by
      apply sum_le_sum
      intro v _
      rw [sum_coe_sort Y (fun w => covariance (X v.val) (X w) μ)]
      exact row v.val v.property
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_coe,mul_comm]
end DegreeSevenVariance
end
end

-- SevenLocalVariance
section
open MeasureTheory ProbabilityTheory Finset DegreeSevenPolar DegreeSevenVariance
noncomputable section
namespace DegreeSevenIntervals
variable {V : Type} [DecidableEq V] [Fintype V]
omit [DecidableEq V] in
theorem measurable_selection {Ω : Type*} [MeasurableSpace Ω] {S : Ω → Finset V}
    (hm : ∀ v, MeasurableSet {x | v ∈ S x}) (H : Finset V → ℝ) :
    Measurable (fun x => H (S x)) := by
  intro U _
  have eq : (fun x => H (S x)) ⁻¹' U =
      ⋃ t : Finset V, {x | S x = t} ∩ { _x : Ω | H t ∈ U} := by
    ext x
    simp
  rw [eq]
  apply MeasurableSet.iUnion
  intro t
  apply MeasurableSet.inter _ (MeasurableSet.const _)
  simp only [Finset.ext_iff,Set.ofPred_forall]
  exact MeasurableSet.iInter (fun v => (hm v).iff (MeasurableSet.const _))
def fillSupport (B : Finset V) (x : B → ℝ) (j : V) :=
  if hj : j ∈ B then x ⟨j,hj⟩ else 0
omit [Fintype V] in
theorem measurable_fillSupport (B : Finset V) : Measurable (fillSupport B) := by
  apply measurable_pi_lambda
  intro j
  by_cases hj : j ∈ B
  · simp only [fillSupport,dif_pos hj]
    exact measurable_pi_apply _
  · simp only [fillSupport,dif_neg hj]
    exact measurable_const
omit [Fintype V] in
theorem local_factor {B : Finset V} {f : (V → ℝ) → ℝ}
    (h : ∀ x y, (∀ j ∈ B, x j = y j) → f x = f y) :
    (f ∘ fillSupport B) ∘ (fun x : V → ℝ => fun j : B => x j.val) = f := by
  funext x
  apply h
  intro j hj
  simp [fillSupport,hj]
theorem local_independence {B C : Finset V} {f g : (V → ℝ) → ℝ}
    (disj : Disjoint B C) (fm : Measurable f) (gm : Measurable g)
    (fl : ∀ x y, (∀ j ∈ B, x j = y j) → f x = f y)
    (gl : ∀ x y, (∀ j ∈ C, x j = y j) → g x = g y) :
    IndepFun f g (law V) := by
  have a : iIndepFun (fun (j : V) (x : V → ℝ) => x j) (law V) :=
    iIndepFun_pi (μ := fun _ : V => normal) (X := fun _ => id)
      (fun _ => measurable_id.aemeasurable)
  have b := a.indepFun_finset B C disj (fun j => measurable_pi_apply j)
  have c := b.comp (fm.comp (measurable_fillSupport B)) (gm.comp (measurable_fillSupport C))
  rw [local_factor fl,local_factor gl] at c
  exact c
theorem local_sum_variance (Y : Finset V) (B : V → Finset V) (D : ℕ)
    (hd : ∀ v ∈ Y, (Y.filter fun w => ¬ Disjoint (B v) (B w)).card ≤ D)
    (X : V → (V → ℝ) → ℝ)
    (hm : ∀ v ∈ Y, Measurable (X v)) (hb : ∀ v ∈ Y, ∀ x, |X v x| ≤ 7)
    (hl : ∀ v ∈ Y, ∀ x y, (∀ j ∈ B v, x j = y j) → X v x = X v y) :
    secondMoment (law V) (fun x => ∑ v ∈ Y, X v x) ≤ 196 * (D:ℝ) * (Y.card:ℝ) := by
  apply variance_bound Y X hm hb (fun v w => ¬ Disjoint (B v) (B w)) D hd
  intro v hv w hw disj
  exact local_independence (not_not.mp disj) (hm v hv) (hm w hw) (hl v hv) (hl w hw)
theorem local_variance (G : SimpleGraph V) [DecidableRel G.Adj]
    (reg : G.IsRegularOfDegree 7) {A Y W : Finset V} (sub : Y ⊆ A) (opp : W ⊆ Aᶜ)
    (S : (V → ℝ) → Finset V) (hs : ∀ x, S x ⊆ Y)
    (hm : ∀ v, MeasurableSet {x | v ∈ S x})
    (B : V → Finset V) (D : ℕ)
    (hd : ∀ v ∈ Y, (Y.filter fun w => ¬ Disjoint (B v) (B w)).card ≤ D)
    (hl : ∀ v ∈ Y, ∀ x y, (∀ j ∈ B v, x j = y j) → ∀ w ∈ Y,
      (v = w ∨ G.Adj v w) → (w ∈ S x ↔ w ∈ S y)) :
    (Measurable (fun x => (cost G A W (S x) : ℝ)) ∧
      Measurable (fun x => ((S x).card : ℝ))) ∧
    secondMoment (law V) (fun x => (cost G A W (S x) : ℝ)) ≤ 196 * (D:ℝ) * (Y.card:ℝ) ∧
    secondMoment (law V) (fun x => ((S x).card : ℝ)) ≤ 196 * (D:ℝ) * (Y.card:ℝ) := by
  refine ⟨⟨measurable_selection hm (fun s => (cost G A W s : ℝ)),
    measurable_selection hm (fun s => (s.card:ℝ))⟩, ?_, ?_⟩
  · let X := fun v x => (meshCharge G A W (S x) v : ℝ)
    have eq : (fun x => (cost G A W (S x):ℝ)) = (fun x => ∑ v ∈ Y, X v x) := by
      funext x
      rw [meshCharge_sum G A W (hs x),Rat.cast_sum]
    rw [eq]
    refine local_sum_variance Y B D hd X
      (fun v _ => measurable_selection hm (fun s => (meshCharge G A W s v:ℝ))) ?_ ?_
    · intro v _ x
      apply abs_le.mpr
      unfold X
      exact_mod_cast charge_range G reg ((hs x).trans sub) opp v
    · intro v hv x y same
      have m := hl v hv x y same v hv (Or.inl rfl)
      have e : (S x).filter (G.Adj v) = (S y).filter (G.Adj v) := by
        ext w
        simp only [mem_filter]
        exact ⟨fun a => ⟨(hl v hv x y same w (hs x a.1) (Or.inr a.2)).mp a.1,a.2⟩,
          fun a => ⟨(hl v hv x y same w (hs y a.1) (Or.inr a.2)).mpr a.1,a.2⟩⟩
      simp only [X,meshCharge,m,into,e]
  · let X := fun v x => (meshBit (S x) v : ℝ)
    have eq : (fun x => ((S x).card:ℝ)) = (fun x => ∑ v ∈ Y, X v x) := by
      funext x
      have cast := congrArg (fun q : ℚ => (q:ℝ)) (meshBit_sum (hs x))
      simpa only [Rat.cast_natCast,Rat.cast_sum] using cast
    rw [eq]
    refine local_sum_variance Y B D hd X
      (fun v _ => measurable_selection hm (fun s => (meshBit s v:ℝ))) ?_ ?_
    · intro v _ x
      unfold X meshBit
      split <;> norm_num
    · intro v hv x y same
      simp only [X,meshBit,hl v hv x y same v hv (Or.inl rfl)]
end DegreeSevenIntervals
end
end

-- SevenBasic
section
open Finset MeasureTheory DegreeSevenIntervals DegreeSevenWalk
noncomputable section
namespace DegreeSevenPolar
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
theorem near_bound (reg : G.IsRegularOfDegree 7) {Y : Finset V} {H : ℕ} {f : V → V}
    (fib : ∀ z, (Y.filter fun u => f u = z).card ≤ 7 * H + 1) (L : ℕ) (v : V) :
    (Y.filter fun w => ¬ Disjoint (walkSupport G Y f L v) (walkSupport G Y f L w)).card ≤
      walkDegree H L := by
  refine (card_le_card ?_).trans (walkSupport_degree G reg fib L v)
  intro w ww
  obtain ⟨hy,h⟩ := mem_filter.mp ww
  refine mem_filter.mpr ⟨hy,?_⟩
  obtain ⟨a,hv,hw⟩ := Finset.not_disjoint_iff.mp h
  exact ⟨a,mem_inter.mpr ⟨hv,hw⟩⟩
theorem data (reg : G.IsRegularOfDegree 7) {A Y W K : Finset V}
    (sub : Y ⊆ A) (opp : W ⊆ Aᶜ) (core : IsTwoCore G Y K)
    {t L : ℕ} (small : Y.card ≤ t) (pos : 0 < L) (ok : AngleOK L)
    {f : V → V} (hf : TreeLabels G K Y f)
    (fib : ∀ z, (Y.filter fun u => f u = z).card ≤ 7 * 100000000 + 1)
    (err : 100000000 * treeError G K Y f ≤ 2 * Y.card) :
    RealMeshData G A Y W 1000000000 t (upper G A W Y K) (law V) (sample G Y K L f)
      (196 * (walkDegree 100000000 L:ℝ)) := by
  have loc (j : ℕ) :=
    local_variance G reg sub opp (pick G Y K L f (step j))
      (pick_subset G Y K L f (step j)) (measurable_pick G Y K L f (step j))
      (walkSupport G Y f L) (walkDegree 100000000 L)
      (fun v _ => near_bound G reg fib L v)
      (pick_depends G Y K L f (step j))
  refine ⟨ae_of_all _ (sample_chain G Y K L f),fun j _ => (loc j).1,
    sample_mean G reg A W core pos ok hf err small,
    sample_growth G core pos f small,?_⟩
  intro j _
  have sz : (Y.card:ℝ) ≤ t := by exact_mod_cast small
  have inc := mul_le_mul_of_nonneg_left sz
    (show 0 ≤ 196 * (walkDegree 100000000 L : ℝ) by positivity)
  exact ⟨(loc j).2.1.trans inc,(loc j).2.2.trans inc⟩
theorem basic_law : BasicLaw := by
  obtain ⟨L,pos,ok⟩ := choose_radius
  let D := 196 * (walkDegree 100000000 L : ℝ)
  obtain ⟨T,large⟩ := exists_nat_gt (10^20*((1000000000:ℝ)+1)*D)
  refine ⟨T,?_⟩
  intro V _ _ G _ reg A Y W K t ht small sub opp core
  obtain ⟨f,hf,fib,err⟩ := tree_split G reg core 100000000
  have lim : 10^20*((1000000000:ℕ)+1:ℝ)*D < (t:ℝ) := by
    push_cast
    exact large.trans_le (by exact_mod_cast ht)
  have h := data G reg sub opp core small pos ok hf fib err
  refine ⟨1000000000,step,coeff,?_,real_mesh G (law V) h (by positivity) lim⟩
  intro j hj
  obtain ⟨lo,hi,env,_⟩ := coeff_spec j
  exact ⟨step_nonneg j,step_le hj,lo,hi,env⟩
end DegreeSevenPolar
end
end

open Finset DegreeSevenIntervals DegreeSevenCertificate
open DegreeSevenPolar

namespace PrefixEstimates

def Sufficient (r : Row) : Prop :=
  ∃ T : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], G.IsRegularOfDegree 7 →
    ∀ (A Y W : Finset V), Y ⊆ A → W ⊆ Aᶜ → ∀ t ≥ T, Y.card ≤ t →
    let L := fun q => ∃ U : ℕ → Finset V, PrefixChain Y U Y.card ∧
      ∀ i ≤ Y.card, cost G A W (U i) ≤ q
    ∀ K ⊆ Y, (∀ v ∈ K, 2 ≤ into G v K) → (∀ S ⊆ Y, (∀ v ∈ S, 2 ≤ into G v S) → S ⊆ K) →
    let H := highSet G K
    let E := (doubleExcess G K:ℚ)/2
    let u := (t:ℚ)/1000000
    (cost G A W Y < 0 → L (1773/5000*E+u/10)) ∧
    ∀ x z : ℚ, r.lo ≤ x → x ≤ r.hi → 0 ≤ z → z ≤ 2 →
      cost G A W Y ≤ -(r.rho*r.E x+2*z)*t+u → E ≤ (r.E x+z)*t+2*u →
      (132/125 ≤ r.old → (∀ v ∈ Y, 4 ≤ into G v A+into G v W) ∧
        ((K.filter fun v => 0 < into G v (Y \ K)).card:ℚ) ≤ r.B x*t+2*u ∧
        (arcs G H H:ℚ)/2-7/2*H.card-69/100*lowOmega G K (K \ H) ≤
          r.B x*t+2*u-(1-x)*t/2+u) →
      L (r.J x*t-2*u)

set_option maxHeartbeats 1600000 in
theorem sufficient_of_laws (basic : BasicLaw) 
    (r : Row) (hr : r ∈ DegreeSevenFirst.rows) : Sufficient r := by
  obtain ⟨T,base⟩ := basic
  refine ⟨T+1,?_⟩
  intro V _ _ G _ reg A Y W sub opp t big small _ K ky deg closed _ _ _
  have ht : 0 < (t:ℚ) := by exact_mod_cast (show 0 < t by omega)
  have core : IsTwoCore G Y K := by
    obtain ⟨K',ck⟩ := leaf_strip G Y
    have eq : K = K' := Subset.antisymm (ck.2.2.1 K ky deg) (closed K' ck.1 ck.2.1)
    exact eq.symm ▸ ck
  obtain ⟨n,p,k,par,mesh⟩ := base V G reg A Y W K t (by omega) small sub opp core
  obtain ⟨S,chain,Hs⟩ := mesh_order G reg sub opp mesh
  let u := (t:ℚ)/1000000
  have hu : 0 ≤ u := by unfold u; positivity
  constructor
  · intro neg
    refine ⟨S,chain,?_⟩
    intro i hi
    obtain ⟨j,hj,co⟩ := Hs i hi
    obtain ⟨lp,_,_,uk,_⟩ := par j hj
    have n1 := mul_nonpos_of_nonneg_of_nonpos lp neg.le
    have n2 := mul_le_mul_of_nonneg_right uk (subset_excess_range G reg core small).1
    change cost G A W (S i) ≤ 1773/5000*((doubleExcess G K:ℚ)/2)+(t:ℚ)/1000000/10
    linarith only [co,n1,n2]
  intro x z xl xh zl zh charge excess extra
  change (doubleExcess G K:ℚ)/2 ≤ (r.E x+z)*t+2*u at excess
  · obtain ⟨hd,hc⟩ := DegreeSevenFirst.all_corners r hr
    refine ⟨S,chain,?_⟩
    intro i hi
    obtain ⟨j,hj,co⟩ := Hs i hi
    obtain ⟨lp,up,lk,uk,env⟩ := par j hj
    have gap := DegreeSevenFirst.finite_interval_gap hd hc x z (p j) (k j) xl xh zl zh lp lk env
      t (cost G A W Y) ((doubleExcess G K:ℚ)/2) (r.J x*t) u (2*u) 0 ht charge excess
      (by simp)
    have a := mul_le_mul_of_nonneg_right up hu
    have b := mul_le_mul_of_nonneg_right uk hu
    change cost G A W (S i) ≤ r.J x*t-2*u
    unfold u at *
    linarith only [co,gap,a,b,ht]

end PrefixEstimates

open Finset DegreeSevenIntervals DegreeSevenCertificate DegreeSevenPolar PrefixEstimates
set_option maxHeartbeats 1600000 in
theorem component : componentGoal := by
  intro P start step
  refine DegreeSevenFirst.firstAdvance (P := P) DegreeSevenFirst.coverage.2.1 start ?_
  intro r hr prev
  have hd := (DegreeSevenFirst.all_corners r hr).1
  obtain ⟨_,hrho,hk,kd,kw,ke⟩ := gain_row r (Or.inl hr)
  exact step r.m r.v r.h prev hd.1 hd.2.1 hrho hd.2.2.2.1 hk kd kw ke
    (sufficient_of_laws basic_law r hr)

end Component2

theorem OMA.solution : OMA.R_opg_friendly_partitions_R2_H2_R1_H1_R1.H2 := ⟨Component1.component, Component2.component⟩
