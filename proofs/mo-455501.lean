import OMAStatements.S_mo_455501

namespace OMA.S_mo_455501
open Finset SimpleGraph
variable {V : Type} [Fintype V]

private lemma mem_neighbors {G : SimpleGraph V} {v w : V} :
    w ∈ neighbors G v ↔ G.Adj v w := by
  classical exact G.mem_neighborFinset v w

private lemma rowCount (G : SimpleGraph V) (v : V) (hv : v ∈ active G) :
    (∑ j ∈ neighbors G v, (neighbors G j).card) + (active G).card ≤ totalDegree G + 1 := by
  classical
  let N := neighbors G v
  let R := (active G).erase v \ N
  have hN : N ⊆ (active G).erase v := by
    intro j hj
    have h := mem_neighbors.mp hj
    exact mem_erase.mpr ⟨h.ne.symm, mem_filter.mpr ⟨mem_univ _, ⟨v,mem_neighbors.mpr h.symm⟩⟩⟩
  have hcard : R.card + N.card = ((active G).erase v).card := by rw [card_sdiff_of_subset hN,Nat.sub_add_cancel (card_le_card hN)]
  have hcards := card_erase_add_one hv
  have hdis : Disjoint N R := disjoint_sdiff
  have hun : N ∪ R = (active G).erase v := union_sdiff_of_subset hN
  have hR : R.card ≤ ∑ j ∈ R,(neighbors G j).card := by
    calc _ = ∑ _j ∈ R,1 := by simp
         _ ≤ _ := sum_le_sum fun j hj => by
           have hj' := (mem_erase.mp (mem_sdiff.mp hj).1).2
           exact card_pos.mpr (mem_filter.mp hj').2
  have hsum := sum_union (f := fun j => (neighbors G j).card) hdis
  rw [hun] at hsum
  have he := sum_erase_add (active G) (fun j => (neighbors G j).card) hv
  have hl : (∑ j ∈ active G, (neighbors G j).card) ≤ totalDegree G :=
    sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  change (∑ j ∈ N, (neighbors G j).card) + (active G).card ≤ _
  change _ + N.card = _ at he
  omega

private lemma hong {G : SimpleGraph V} {e : ℝ} (h : eigenvalue G e) (hn : (active G).Nonempty) :
    e^2 + (active G).card ≤ (totalDegree G : ℝ) + 1 := by
  classical
  obtain ⟨x,hx,hv⟩ := h
  obtain ⟨w,hw⟩ : ∃ w, x w ≠ 0 := Function.ne_iff.mp hx
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun v => |x v|) ⟨w,mem_univ _⟩
  have hp : 0 < |x i| := (abs_pos.mpr hw).trans_le (hi w (mem_univ _))
  have hpositive (u : V) : 0 ≤ |x u| := abs_nonneg _
  by_cases hz : e=0
  · subst e
    have hs : (active G).card ≤ totalDegree G := by
      calc _ = ∑ _v ∈ active G,1 := by simp
           _ ≤ ∑ v ∈ active G,(neighbors G v).card :=
             sum_le_sum fun v hv' => card_pos.mpr (mem_filter.mp hv').2
           _ ≤ _ := sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
    exact_mod_cast Nat.le_succ_of_le hs
  have hact : i ∈ active G := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    by_contra hempty
    have ht := hv i
    rw [not_nonempty_iff_eq_empty.mp hempty] at ht
    simp [hz,abs_pos.mp hp] at ht
  have hh : ∀ u, |e| * |x u| ≤ (neighbors G u).card * |x i| := by
    intro u
    calc _ = |∑ j ∈ neighbors G u, x j| := by rw [hv,abs_mul]
         _ ≤ ∑ j ∈ neighbors G u, |x j| := abs_sum_le_sum_abs _ _
         _ ≤ ∑ _j ∈ neighbors G u, |x i| := sum_le_sum fun j _ => hi j (mem_univ _)
         _ = _ := by simp
  have hi' : |e| * |x i| ≤ ∑ j ∈ neighbors G i, |x j| := by
    rw [← abs_mul,← hv]; exact abs_sum_le_sum_abs _ _
  have hle : |e| * (|e| * |x i|) ≤ (∑ j ∈ neighbors G i,(neighbors G j).card : ℕ) * |x i| := by
    calc _ ≤ |e| * ∑ j ∈ neighbors G i, |x j| := mul_le_mul_of_nonneg_left hi' (abs_nonneg _)
         _ = ∑ j ∈ neighbors G i, |e| * |x j| := mul_sum _ _ _
         _ ≤ ∑ j ∈ neighbors G i, ((neighbors G j).card:ℝ)*|x i| := sum_le_sum fun j _ => hh j
         _ = _ := by push_cast; rw [sum_mul]
  rw [← mul_assoc,← sq, sq_abs] at hle
  have hrow : ((∑ j ∈ neighbors G i,(neighbors G j).card : ℕ):ℝ) + (active G).card ≤ (totalDegree G:ℝ)+1 := by exact_mod_cast rowCount G i hact
  linarith [le_of_mul_le_mul_right hle hp]

private lemma sharp_bound {G : SimpleGraph V} {r : ℝ} (h : eigenvalue G r) (hn : (active G).Nonempty) :
    4*((active G).card-1:ℝ)*r^2 ≤ (totalDegree G:ℝ)^2 := by
  have h0 : (1:ℝ) ≤ (active G).card := by exact_mod_cast card_pos.mpr hn
  have hh := hong h hn
  nlinarith [mul_nonneg (sub_nonneg.mpr h0) (sub_nonneg.mpr hh),
    sq_nonneg ((totalDegree G:ℝ)-2*((active G).card-1))]

end OMA.S_mo_455501
namespace OMA.S_mo_455501
open Finset SimpleGraph
variable {V W : Type} [Fintype V] [Fintype W]

private lemma sum_neighbors (G : SimpleGraph V) (v : V) (f : V → ℝ) :
    ∑ j ∈ neighbors G v,f j = ∑ j, @ite ℝ (G.Adj v j) (Classical.propDecidable _) (f j) 0 := by
  classical
  have hh : neighbors G v = univ.filter (G.Adj v) := by ext; simp [neighbors]
  rw [hh,sum_filter]

private lemma positive_top [Nonempty V] (G : SimpleGraph V) (r : ℝ) (f : V → ℝ)
    (hf : ∀ i,0<f i) (he : ∀ i,∑ j ∈ neighbors G i,f j = r*f i) :
    topEigen G r := by
  classical
  refine ⟨⟨f,fun h => ?_,he⟩,?_⟩
  · have hi := hf (Classical.arbitrary V)
    simp [h] at hi
  · rintro s ⟨x,hx,hv⟩
    obtain ⟨w,hw⟩ := Function.ne_iff.mp hx
    obtain ⟨i,_,hi⟩ := exists_max_image univ (fun j => |x j|/f j) ⟨w,mem_univ _⟩
    have hratio := hi w (mem_univ _)
    have hp : 0 < |x i|/f i := (div_pos (abs_pos.mpr hw) (hf w)).trans_le hratio
    have hxpos : 0 < |x i| := (div_pos_iff_of_pos_right (hf i)).mp hp
    have hle : |s| * |x i| ≤ (|x i|/f i) * (r*f i) := by
      calc _ = |∑ j ∈ neighbors G i,x j| := by rw [hv,abs_mul]
           _ ≤ ∑ j ∈ neighbors G i,|x j| := abs_sum_le_sum_abs _ _
           _ ≤ ∑ j ∈ neighbors G i,(|x i| / f i)*f j := sum_le_sum fun j _ => (div_le_iff₀ (hf j)).mp (hi j (mem_univ _))
           _ = _ := by rw [← mul_sum, he]
    have heq : |x i|/f i * (r*f i) = r*|x i| := by field_simp [(hf i).ne']
    rw [heq] at hle
    exact (le_abs_self _).trans (le_of_mul_le_mul_right hle hxpos)

private abbrev bip (u v : ℕ) := completeBipartiteGraph (Fin u) (Fin v)

private lemma bip_sum (u v : ℕ) (a b : ℝ) (x : Fin u ⊕ Fin v) :
    ∑ j ∈ neighbors (bip u v) x, Sum.elim (fun _ => a) (fun _ => b) j =
      Sum.elim (fun _ => (v:ℝ)*b) (fun _ => (u:ℝ)*a) x := by
  classical
  rw [sum_neighbors,Fintype.sum_sum_type]
  cases x <;> simp [bip,completeBipartiteGraph]

private lemma box_sum (G : SimpleGraph V) (H : SimpleGraph W) (x : V × W) (f : V → ℝ) :
    ∑ j ∈ neighbors (G.boxProd H) x,f j.1 =
      (∑ j ∈ neighbors G x.1, f j) + (neighbors H x.2).card*f x.1 := by
  classical
  unfold neighbors
  rw [neighborFinset_boxProd,sum_disjUnion]
  simp [sum_product]

private lemma bip_connected {u v : ℕ} (hu : 0<u) (hv : 0<v) : (bip u v).Connected := by
  have l : Fin u := ⟨0,hu⟩
  have r : Fin v := ⟨0,hv⟩
  letI : Nonempty (Fin u ⊕ Fin v) := ⟨Sum.inl l⟩
  have h (a : Fin u) (b : Fin v) : (bip u v).Adj (.inl a) (.inr b) := by simp [bip,completeBipartiteGraph]
  constructor
  rintro (a|b) (c|d)
  · exact (h a r).reachable.trans (h c r).reachable.symm
  · exact (h a d).reachable
  · exact (h c b).reachable.symm
  · exact (h l b).reachable.symm.trans (h l d).reachable

private abbrev family (b L k : ℕ) := (bip b (b*L^2)).boxProd (bip k k)

private lemma regular_card (k : ℕ) (i : Fin k ⊕ Fin k) : (neighbors (bip k k) i).card = k := by
  have h := bip_sum k k 1 1 i
  have h1 (x : Fin k ⊕ Fin k) : Sum.elim (fun _ => (1:ℝ)) (fun _ => 1) x = 1 := by cases x <;> rfl
  simp_rw [h1] at h
  cases i <;> simpa using h

private lemma family_bip (b L k : ℕ) : (family b L k).IsBipartite := by
  apply Nonempty.intro
  apply SimpleGraph.Coloring.mk (fun i => if i.1.isLeft = i.2.isLeft then (0 : Fin 2) else 1)
  rintro ⟨a|a,c|c⟩ ⟨v|v,w|w⟩ <;>
    simp [family,SimpleGraph.boxProd,bip,completeBipartiteGraph]

private lemma family_rows (b L k : ℕ) (a c : ℝ) (v : (Fin b ⊕ Fin (b*L^2)) × (Fin k ⊕ Fin k)) :
    ∑ j ∈ neighbors (family b L k) v, Sum.elim (fun _ => a) (fun _ => c) j.1 =
      Sum.elim (fun _ => ((b*L^2:ℕ):ℝ)*c) (fun _ => (b:ℝ)*a) v.1 +
        (k:ℝ)*Sum.elim (fun _ => a) (fun _ => c) v.1 := by
  rw [box_sum,bip_sum,regular_card]

private lemma family_data (b L k : ℕ) (hb : 0<b) (hL : 0<L) (hk : 0<k) :
    topEigen (family b L k) (b*L+k:ℝ) ∧
    meanDegree (family b L k) = (2*b*L^2)/(1+L^2)+(k:ℝ) := by
  have bp : 0 < b*L^2 := by positivity
  letI : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  letI : Nonempty (Fin b) := ⟨⟨0,hb⟩⟩
  constructor
  · apply positive_top _ _ (fun v => Sum.elim (fun _ => (L:ℝ)) (fun _ => 1) v.1)
    · rintro ⟨i|i,j⟩ <;> simp [show (0:ℝ)<L by exact_mod_cast hL]
    · rintro ⟨i|i,j⟩ <;> rw [family_rows] <;> push_cast <;> simp <;> ring
  · have hd (v : (Fin b ⊕ Fin (b*L^2)) × (Fin k ⊕ Fin k)) :
        ((neighbors (family b L k) v).card : ℝ) =
          Sum.elim (fun _ => ((b*L^2:ℕ):ℝ)) (fun _ => (b:ℝ)) v.1 + k := by
      have hh := family_rows b L k 1 1 v
      have hc (j : Fin b ⊕ Fin (b*L^2)) : Sum.elim (fun _ => (1:ℝ)) (fun _ => 1) j = 1 := by cases j <;> rfl
      simpa [hc] using hh
    unfold meanDegree totalDegree
    push_cast
    simp_rw [hd]
    rw [Fintype.sum_prod_type]
    simp [Fintype.sum_sum_type, Fintype.card_prod,Fintype.card_sum,add_mul]
    field_simp [(show (k:ℝ) ≠ 0 by positivity),(show (b:ℝ) ≠ 0 by positivity)]
    ring

end OMA.S_mo_455501
namespace OMA.S_mo_455501
open Finset SimpleGraph

private abbrev starIso (r z : ℕ) := (bip 1 r).sum (⊥ : SimpleGraph (Fin z))

private lemma star_rows (r z : ℕ) (a b c : ℝ) (x : (Fin 1 ⊕ Fin r) ⊕ Fin z) :
    ∑ j ∈ neighbors (starIso r z) x, Sum.elim (Sum.elim (fun _ => a) (fun _ => b)) (fun _ => c) j =
    Sum.elim (Sum.elim (fun _ => (r:ℝ)*b) (fun _ => a)) (fun _ => 0) x := by
  classical
  rw [sum_neighbors]
  rcases x with (i|i)|i <;>
    simp [Fintype.sum_sum_type, starIso,SimpleGraph.sum,bip,completeBipartiteGraph]

private lemma star_degree (r z : ℕ) (x : (Fin 1 ⊕ Fin r) ⊕ Fin z) :
    (neighbors (starIso r z) x).card = Sum.elim (Sum.elim (fun _ => r) (fun _ => 1)) (fun _ => 0) x := by
  have hh := star_rows r z 1 1 1 x
  have hu (j : (Fin 1 ⊕ Fin r) ⊕ Fin z) :
      Sum.elim (Sum.elim (fun _ => (1:ℝ)) (fun _ => 1)) (fun _ => 1) j = 1 := by
    rcases j with (j|j)|j <;> rfl
  simp_rw [hu] at hh
  rcases x with (i|i)|i <;> simpa using hh

private lemma star_data (r z : ℕ) (hr : 0<r) :
    (active (starIso r z)).card = r+1 ∧ totalDegree (starIso r z)=2*r ∧
     topEigen (starIso r z) (Real.sqrt r) := by
  classical
  have hs : active (starIso r z) = univ.map (Function.Embedding.inl : ((Fin 1 ⊕ Fin r) ↪ _)) := by
    ext i
    rcases i with (i|i)|i <;> simp [active,← card_pos,star_degree,hr]
  have hc : (active (starIso r z)).card = r+1 := by simp [hs,add_comm]
  have ht : totalDegree (starIso r z)=2*r := by
    simp [totalDegree,star_degree,Fintype.sum_sum_type,two_mul]
  refine ⟨hc,ht,?_,?_⟩
  · let f : (Fin 1 ⊕ Fin r) ⊕ Fin z → ℝ :=
      Sum.elim (Sum.elim (fun _ => Real.sqrt r) (fun _ => 1)) (fun _ => 0)
    refine ⟨f,fun hf => ?_,?_⟩
    · have h := congrFun hf (.inl (.inr ⟨0,hr⟩))
      norm_num [f] at h
    · intro x
      dsimp only [f]
      rw [star_rows]
      rcases x with (i|i)|i <;> simp [Real.mul_self_sqrt (by positivity : (0:ℝ) ≤ r)]
  · intro t ht'
    have ha : (active (starIso r z)).Nonempty := card_pos.mp (hc ▸ by omega)
    have hb := hong ht' ha
    rw [hc,ht] at hb
    push_cast at hb
    exact Real.le_sqrt_of_sq_le (by linarith)

end OMA.S_mo_455501
namespace OMA.S_mo_455501
open Finset SimpleGraph

private lemma realize (p q : ℕ) (hq : 0<q) (hp : q≤p) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (r : ℝ),
      G.Connected ∧ G.IsBipartite ∧ 0 < meanDegree G ∧ topEigen G r ∧ q*r=p*meanDegree G := by
  by_cases h : p=q
  · subst p
    obtain ⟨hh,hd⟩ := family_data 1 1 1 (by decide) (by decide) (by decide)
    refine ⟨_,inferInstance,family 1 1 1,_, (bip_connected (by decide) (by decide)).boxProd (bip_connected (by decide) (by decide)),family_bip _ _ _,?_,hh,?_⟩ <;> rw [hd] <;> norm_num
  obtain ⟨t,rfl⟩ : ∃ t,q=t+1 := ⟨q-1,by omega⟩
  obtain ⟨d,rfl⟩ : ∃ d,p=(t+1)+(d+1) := ⟨p-(t+1)-1,by omega⟩
  let L := 2*((t+1)+(d+1))
  let b := (d+1)*(1+L^2)
  let k := L*((t+1)+t*L^2)
  have hl : 0<L := by dsimp [L]; positivity
  have hb : 0<b := by dsimp [b]; positivity
  have hk : 0<k := by dsimp [k]; positivity
  obtain ⟨hh,hd⟩ := family_data b L k hb hl hk
  refine ⟨_,inferInstance,family b L k,_,(bip_connected hb (by positivity)).boxProd (bip_connected hk hk),family_bip _ _ _,?_,hh,?_⟩
  · rw [hd]; positivity
  · rw [hd]
    dsimp [b,k,L]
    push_cast
    field_simp
    ring

end OMA.S_mo_455501
namespace OMA.S_mo_455501
open Finset SimpleGraph

private def weights (i : Fin 20) : ℕ := if i=0 then 10 else if i.val<5 then 5 else 2

private def en (i : Fin 20) : Finset (Fin 20) :=
  univ.filter fun j => i ≠ j ∧ (i=0 ∨ j=0 ∨ i.val<5 ∧ j.val<5)

private lemma example_data : pineapple.Connected ∧ meanDegree pineapple = 5/2 ∧ topEigen pineapple 5 := by
  have hn (i : Fin 20) : neighbors pineapple i = en i := by
    ext j
    rw [mem_neighbors]
    simp only [en,mem_filter,mem_univ,true_and]
    rfl
  have he : ∀ i : Fin 20, (∑ j ∈ en i,weights j) = 5*weights i := by decide
  have ht : (∑ i : Fin 20,(en i).card) = 50 := by decide
  have hc (i : Fin 20) : pineapple.Reachable i 0 := by
    by_cases hi : i=0
    · subst i; exact Reachable.rfl
    · exact (show pineapple.Adj i 0 from ⟨hi,Or.inr (Or.inl rfl)⟩).reachable
  refine ⟨⟨fun i j => (hc i).trans (hc j).symm⟩,?_,?_⟩
  · unfold meanDegree totalDegree
    simp_rw [hn]
    rw [ht]
    norm_num
  · apply positive_top _ _ (fun i => (weights i:ℝ))
    · intro i
      exact_mod_cast (show ∀ j,0<weights j by decide) i
    · intro i; rw [hn]; exact_mod_cast he i

end OMA.S_mo_455501
open OMA.S_mo_455501 in
theorem OMA.solution : type_of% @OMA.S_mo_455501.main := by
  refine ⟨fun _ _ _ _ h ha => ⟨hong h ha,sharp_bound h ha⟩,?_,realize,example_data⟩
  intro r z hr
  refine ⟨_,inferInstance,starIso r z,?_,star_data r z hr⟩
  simp [Fintype.card_sum,add_comm,add_left_comm]
