import OMAReductions.R_Erdos128_erdos_128_R1_H2_R3_H1_R1_H2_R2
import Mathlib

/-!
A finite argument for the C4-free branch of the sparse halves reduction.
Fix a vertex v of maximum degree d and keep its independent neighbourhood.
For d ≤ 3 grow the set by adding a cheapest vertex other than v.
For d ≥ 4 start with everything except v and prune the non-neighbours.
The girth conditions control the edge loss at each step. Integer rounding
at each step is useful here. The finite calculation checks only pairs of
integers (order and maximum degree), never graphs.
-/
open Finset SimpleGraph
open OMA.R_Erdos128_erdos_128_R1

namespace GirthHalf

private def top (n d : ℕ) := min (n*d/2) (Nat.sqrt (n * (n*(n-1))) / 2)

private def grow (n d : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 =>
    let j := d+i
    let t := n-1-j
    ((t-2)*grow n d i + (j-1)*d) / t

private def prune (n d : ℕ) : ℕ → ℕ
  | 0 => top n d - d
  | i+1 =>
    let t := n-1-i-d
    ((t-2)*prune n d i + t) / t

private def bound (n d : ℕ) :=
  if d ≤ 3 then grow n d (n/2-d) else prune n d (n-1-n/2)

private theorem numeric (n d : ℕ) (hn : n < 40) (hd : 2*d+1 < n) :
    50 * bound n d ≤ n^2 := by
  have h : ∀ n : Fin 40, ∀ d : Fin 20, 2*d.val+1 < n.val →
      50 * bound n.val d.val ≤ n.val^2 := by decide +kernel
  exact h ⟨n,hn⟩ ⟨d,by omega⟩ hd

private theorem orderBound (n e : ℕ) (hl : 2*n^2 < 25*e)
    (h : (2*e)^2 ≤ n * (n*(n-1))) : n < 40 := by
  by_contra! hn
  have he : (4*n^2)^2 < (25*(2*e))^2 :=
    Nat.pow_lt_pow_left (by omega) (by decide)
  have bad : 16*n^2 < 625*(n-1) := by
    apply Nat.lt_of_mul_lt_mul_left (a := n^2)
    nlinarith only [he, h]
  have nn : n-1 ≤ n := Nat.sub_le _ _
  nlinarith

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
private abbrev N (v : V) := (univ : Finset V).filter (G.Adj v)
private abbrev D (S : Finset V) (v : V) := (S.filter (G.Adj v)).card
private noncomputable abbrev E (S : Finset V) := (G.induce (S : Set V)).edgeSet.ncard
private def CFree : Prop :=
  ∀ a b c d : V, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a = c ∨ b = d

private theorem once (hc : CFree G) {v x : V} (hne : x ≠ v) :
    D G (N G v) x ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  obtain ⟨ha,xa⟩ := mem_filter.mp ha
  obtain ⟨hb,xb⟩ := mem_filter.mp hb
  exact (hc x a v b xa (mem_filter.mp ha).2.symm (mem_filter.mp hb).2 xb.symm).resolve_left hne

private theorem emptyN (hf : G.CliqueFree 3) (v : V) (x : V) (hx : x ∈ N G v) :
    D G (N G v) x = 0 := by
  apply card_eq_zero.mpr
  apply filter_eq_empty_iff.mpr
  intro y hy e
  exact hf {v,x,y} (is3Clique_triple_iff.mpr ⟨(mem_filter.mp hx).2,(mem_filter.mp hy).2,e⟩)

private theorem swap (I J : Finset V) : (∑ i ∈ I, D G J i) = ∑ j ∈ J, D G I j := by
  simp only [D,card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  simp only [G.adj_comm]

private theorem adjSum (hf : G.CliqueFree 3) (hc : CFree G) (v : V) :
    ∑ u ∈ N G v, (N G u).card ≤ Fintype.card V - 1 := by
  let I := N G v
  have hv : v ∈ Iᶜ := by simp [I,N]
  have hs : D G I v = I.card := congrArg card
    (filter_eq_self.mpr fun x hx => (mem_filter.mp hx).2)
  have t : (∑ x ∈ Iᶜ.erase v, D G I x) ≤ (Iᶜ.erase v).card := by
    simpa using (sum_le_sum (s := Iᶜ.erase v) (g := fun _ => (1 : ℕ))
      (fun x hx => once G hc (v := v) (x := x) (mem_erase.mp hx).1))
  rw [card_erase_of_mem hv,card_compl] at t
  have hi := card_le_univ I
  have hi' : 0 < Iᶜ.card := card_pos.mpr ⟨v,hv⟩
  rw [card_compl] at hi'
  change (∑ u ∈ I, D G univ u) ≤ _
  rw [swap,← sum_add_sum_compl I, sum_eq_zero (emptyN G hf v),zero_add,
    ← sum_erase_add _ _ hv,hs]
  omega

private theorem girthBound (hf : G.CliqueFree 3) (hc : CFree G) :
    (2 * G.edgeSet.ncard)^2 ≤ Fintype.card V * (Fintype.card V * (Fintype.card V - 1)) := by
  have eq : (∑ v : V, ∑ u ∈ N G v, (N G u).card) = ∑ u : V, (N G u).card^2 := by
    simp only [N,sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    simp_rw [show ∀ v, G.Adj v u ↔ G.Adj u v from fun v => G.adj_comm v u]
    rw [← sum_filter, sum_const, smul_eq_mul, sq]
  have ht : (∑ u : V, (N G u).card^2) ≤ Fintype.card V * (Fintype.card V - 1) := by
    rw [← eq]
    simpa using (sum_le_sum (s := (univ : Finset V)) fun v _ => adjSum G hf hc v)
  have h := sq_sum_le_card_mul_sum_sq (s := (univ : Finset V)) (f := fun x => (N G x).card)
  rw [card_univ] at h
  rw [← deg_sum_univ G]
  exact h.trans (Nat.mul_le_mul_left _ ht)

private theorem eraseE (S : Finset V) {x : V} (hx : x ∈ S) :
    E G S = E G (S.erase x) + D G S x := by
  have e := deg_sum_erase G S hx
  rw [← two_mul_induce,← two_mul_induce] at e
  unfold E D
  omega

private theorem chooseSmall (T : Finset V) (ht : T.Nonempty) (f : V → ℕ) (b : ℕ)
    (h : (∑ x ∈ T, f x) ≤ b) : ∃ x ∈ T, f x ≤ b/T.card := by
  obtain ⟨x,hx,hm⟩ := exists_min_image T f ht
  refine ⟨x,hx,(Nat.le_div_iff_mul_le (card_pos.mpr ht)).mpr ?_⟩
  rw [mul_comm]
  simpa using (sum_le_sum hm).trans h

-- Bound a sum of costs after adding or removing a vertex.
private theorem roundStep {x b t k a : ℕ} (ht : 2 ≤ t) (hx : x ≤ b)
    (ha : a + 2*x ≤ t*x + k) : a ≤ (t-2)*b + k := by
  have ht' : t*x = (t-2)*x + 2*x := by
    rw [← add_mul,Nat.sub_add_cancel ht]
  have := Nat.mul_le_mul_left (t-2) hx
  omega

private theorem upwards (hf : G.CliqueFree 3) (v : V) (n d : ℕ)
    (hn : Fintype.card V = n) (hd : (N G v).card = d) (hdp : 0 < d)
    (hm : ∀ w, (N G w).card ≤ d) (i : ℕ) (hi : d+i ≤ n/2) :
    ∃ S : Finset V, N G v ⊆ S ∧ v ∉ S ∧ S.card = d+i ∧ E G S ≤ grow n d i := by
  induction i with
  | zero =>
    refine ⟨N G v,Subset.rfl,by simp [N],hd,?_⟩
    have hh := two_mul_induce G (N G v)
    rw [sum_eq_zero (emptyN G hf v)] at hh
    unfold E
    omega
  | succ i ih =>
    obtain ⟨S,hNs,hv,hs,he⟩ := ih (by omega)
    let T := Sᶜ.erase v
    have vc : v ∈ Sᶜ := mem_compl.mpr hv
    have ht : T.card = n-1-(d+i) := by
      dsimp only [T]
      rw [card_erase_of_mem vc,card_compl,hn,hs]
      omega
    have ht2 : 2 ≤ T.card := by omega
    have hvs : D G S v = d := by
      have heq : S.filter (G.Adj v) = N G v := by
        exact Subset.antisymm (filter_subset_filter _ (subset_univ _))
          (fun _ hx => mem_filter.mpr ⟨hNs hx,(mem_filter.mp hx).2⟩)
      unfold D
      rw [heq,hd]
    have cap : (∑ x ∈ T, D G S x) + 2 * E G S ≤ (d+i-1)*d := by
      have u : (∑ x ∈ S, D G univ x) ≤ (d+i)*d := by
        simpa [hs] using (sum_le_sum (s := S) fun x _ => hm x)
      rw [swap,← sum_add_sum_compl S,← two_mul_induce,← sum_erase_add _ _ vc,hvs] at u
      have hh : (d+i)*d = (d+i-1)*d + d := by
        rw [Nat.sub_mul,one_mul,Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ (by omega))]
      change 2 * E G S + ((∑ x ∈ T, D G S x) + d) ≤ _ at u
      omega
    have tot : (∑ x ∈ T, (E G S + D G S x)) ≤ (T.card-2) * grow n d i + (d+i-1)*d := by
      refine roundStep ht2 he ?_
      rw [sum_add_distrib,sum_const,smul_eq_mul]
      omega
    obtain ⟨x,hx,hx'⟩ := chooseSmall T (card_pos.mp (by omega)) _ _ tot
    obtain ⟨xv,hxc⟩ := mem_erase.mp hx
    have xs := mem_compl.mp hxc
    refine ⟨insert x S,hNs.trans (subset_insert _ _),by simp [Ne.symm xv,hv],?_,?_⟩
    · rw [card_insert_of_notMem xs,hs]; omega
    · have et := eraseE G (insert x S) (mem_insert_self x S)
      have hD : D G (insert x S) x = D G S x := by simp [D,filter_insert]
      rw [erase_insert xs,hD] at et
      rw [ht] at hx'
      rw [grow,et]
      exact hx'

private theorem downwards (hf : G.CliqueFree 3) (hc : CFree G) (v : V) (n d : ℕ)
    (hn : Fintype.card V = n) (hd : (N G v).card = d) (hdn : 2*d+1 < n)
    (hb : G.edgeSet.ncard ≤ top n d) (i : ℕ) (hi : i ≤ n-1-n/2) :
    ∃ S : Finset V, N G v ⊆ S ∧ v ∉ S ∧ S.card = n-1-i ∧ E G S ≤ prune n d i := by
  induction i with
  | zero =>
    refine ⟨univ.erase v,?_,notMem_erase _ _,?_,?_⟩
    · intro x hx
      exact mem_erase.mpr ⟨(mem_filter.mp hx).2.ne.symm,mem_univ _⟩
    · rw [card_erase_of_mem (mem_univ _),card_univ,hn,Nat.sub_zero]
    · have h := deg_sum_erase G univ (mem_univ v)
      rw [deg_sum_univ,← two_mul_induce] at h
      unfold N at hd
      unfold E
      rw [prune]
      omega
  | succ i ih =>
    obtain ⟨S,hNs,hv,hs,he⟩ := ih (by omega)
    let T := S \ N G v
    have ht : T.card = n-1-i-d := by
      dsimp only [T]
      rw [card_sdiff_of_subset hNs,hs,hd]
    have ht2 : 2 ≤ T.card := by omega
    have sub : T ⊆ S := sdiff_subset
    have cost : (∑ x ∈ N G v, D G S x) ≤ T.card := by
      rw [swap,← sum_sdiff hNs, sum_eq_zero (emptyN G hf v),add_zero]
      have vu (x : V) (hx : x ∈ T) : x ≠ v := fun e => hv (e ▸ sub hx)
      simpa using (sum_le_sum (s := T) (g := fun _ => (1 : ℕ))
        (fun x hx => once G hc (vu x hx)))
    have splitS : (∑ x ∈ T, D G S x) + (∑ x ∈ N G v, D G S x) = 2 * E G S :=
      (sum_sdiff hNs).trans (two_mul_induce G S).symm
    have tot : (∑ x ∈ T, E G (S.erase x)) ≤ (T.card-2)*prune n d i + T.card := by
      refine roundStep ht2 he ?_
      have bal : (∑ x ∈ T, E G (S.erase x)) + (∑ x ∈ T, D G S x) = T.card * E G S := by
        rw [← sum_add_distrib]
        calc
          _ = ∑ _x ∈ T, E G S := sum_congr rfl fun x hx => (eraseE G S (sub hx)).symm
          _ = _ := by simp
      omega
    obtain ⟨x,hx,hx'⟩ := chooseSmall T (card_pos.mp (by omega)) _ _ tot
    refine ⟨S.erase x,?_,fun h => hv (mem_erase.mp h).2,?_,?_⟩
    · exact fun y hy => mem_erase.mpr
        ⟨fun e => (mem_sdiff.mp hx).2 (e ▸ hy), hNs hy⟩
    · rw [card_erase_of_mem (sub hx),hs]; omega
    · rw [ht] at hx'
      rw [prune]
      exact hx'

private theorem finish (hf : G.CliqueFree 3) (hc : CFree G)
    (maxdeg : ∀ v, 2 * (N G v).card + 1 < Fintype.card V)
    (lo : 2 * Fintype.card V ^ 2 < 25 * G.edgeSet.ncard)
    (hi : 5 * G.edgeSet.ncard < Fintype.card V ^ 2) :
    ∃ S : Finset V, 2*S.card+1 ≥ Fintype.card V ∧
      25 * (∑ v ∈ S, D G S v) ≤ Fintype.card V^2 := by
  have pos : 0 < Fintype.card V := Nat.pos_of_ne_zero fun h => by rw [h] at hi; omega
  obtain ⟨v,_,hm⟩ := exists_max_image (univ : Finset V) (fun w => (N G w).card)
    (card_pos.mp (by rwa [card_univ]))
  let n := Fintype.card V
  let d := (N G v).card
  have hdn : 2*d+1 < n := maxdeg v
  have cap : ∀ w, (N G w).card ≤ d := fun w => hm w (mem_univ _)
  have hand : 2*G.edgeSet.ncard ≤ n*d := by
    rw [← deg_sum_univ]
    simpa [n] using (sum_le_sum (s := (univ : Finset V)) fun w _ => cap w)
  have hdp : 0 < d := Nat.pos_of_ne_zero fun h => by rw [h,mul_zero] at hand; omega
  have cs := girthBound G hf hc
  have hn := orderBound n G.edgeSet.ncard lo cs
  have hb : G.edgeSet.ncard ≤ top n d := by
    apply le_min
    · exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by omega)
    · apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
      rw [mul_comm]
      exact Nat.le_sqrt.mpr (by rw [← sq]; exact cs)
  have num := numeric n d hn hdn
  have ex : ∃ S : Finset V, S.card = n/2 ∧ 50 * E G S ≤ n^2 := by
    unfold bound at num
    split at num
    · obtain ⟨S,_,_,hs,he⟩ := upwards G hf v n d rfl rfl hdp cap (n/2-d) (by omega)
      exact ⟨S,by omega,by omega⟩
    · obtain ⟨S,_,_,hs,he⟩ := downwards G hf hc v n d rfl rfl hdn hb (n-1-n/2) le_rfl
      exact ⟨S,by omega,by omega⟩
  obtain ⟨S,hcard,he⟩ := ex
  refine ⟨S,show 2*S.card+1 ≥ n by omega,?_⟩
  change 25 * (∑ v ∈ S, (S.filter (G.Adj v)).card) ≤ n^2
  rw [← two_mul_induce]
  unfold E at he
  omega

end GirthHalf

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R3_H1_R1_H2_R2.H1 := by
  intro V _ G hf _ hdeg lo hi hc
  classical
  apply GirthHalf.finish G hf hc _ lo hi
  intro v
  simpa only [SimpleGraph.neighborFinset_eq_filter] using hdeg v
