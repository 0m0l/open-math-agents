import OMAReductions.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R2

/- Credit: Astra 6.3 Medium.

For a tripartite triple system with three private subdivision vertices
per triple, the leading constant in the upper bound is 1/2. We first
supply the private-witness and degree-truncation lemmas used here.

The main argument starts at TriGrid. Dense ordered triples yield many
complete tripartite grids. Projecting a grid to its prescribed colours
gives many labelled copies, even after discarding repeated coordinates.
Thus triples with at least three but fewer than T common neighbours are
sparse globally, while those with at least T are sparse in every large
vertex set. Apply the latter estimate INSIDE each pairwise neighbourhood.

For each vertex a, the sum of cubes of its off-diagonal codegrees counts
triples in its neighbourhood, weighted by their other common neighbours.
The excess of this sum over d(a)^3 is negligible on average. A row-wise
power-mean estimate with a separate positive error term then retains the
constant even for very irregular degrees. -/

/- Credit: Astra 6.3 Medium.
Call a tuple spoiled at (e,i) if i is outside e and the i-th vertex
equals or sees a common neighbour of e. Forgetting coordinate i
leaves at most L closed neighbourhoods for its value. A union bound
therefore gives an unspoiled tuple. Its common-neighbour sets are
disjoint from the tuple and from one another, since two distinct
triples differ on some coordinate. -/

open Finset SimpleGraph
open scoped Classical

namespace TripleChoice

lemma bound {α β : Type} [Fintype β] (U : Finset α) (F : β → Finset α)
    (m : ℕ) (cover : ∀ a ∈ U, ∃ b, a ∈ F b) (limit : ∀ b, (F b).card ≤ m) :
    U.card ≤ Fintype.card β * m := by
  have s : U ⊆ univ.biUnion F := by
    intro a h
    obtain ⟨b,x⟩ := cover a h
    exact mem_biUnion.mpr ⟨b,mem_univ _,x⟩
  have t := sum_le_sum (s:=univ) (fun b _ => limit b)
  exact (card_le_card s).trans (card_biUnion_le.trans (by simpa using t))

variable {s n : ℕ} (G : SimpleGraph (Fin n))

noncomputable def W (f : Fin s → Fin n) (e : Finset (Fin s)) :=
  univ.filter (fun w => ∀ i ∈ e, G.Adj (f i) w)

def spoiled (e : Finset (Fin s)) (i : Fin s) (f : Fin s → Fin n) :=
  i ∉ e ∧ ∃ w ∈ W G f e, f i = w ∨ G.Adj (f i) w

lemma count {D L : ℕ} (d : ∀ v, G.degree v ≤ D)
    (e : Finset (Fin s)) (i : Fin s) (U : Finset (Fin s → Fin n))
    (bad : ∀ f ∈ U, spoiled G e i f ∧ (W G f e).card ≤ L) :
    U.card ≤ n^(s-1) * (L*(D+1)) := by
  let I := {j : Fin s // j ≠ i}
  let rest (f : Fin s → Fin n) (j : I) := f j.val
  let F (b : I → Fin n) := U.filter fun f => rest f = b
  have sz : Fintype.card (I → Fin n) = n^(s-1) := by
    rw [Fintype.card_fun,Fintype.card_fin]
    simp [I]
  rw [←sz]
  refine bound U F _ (fun f m => ⟨rest f,mem_filter.mpr ⟨m,rfl⟩⟩) ?_
  intro b
  by_cases h : (F b).Nonempty
  · obtain ⟨g,hg⟩ := h
    obtain ⟨gu,gb⟩ := mem_filter.mp hg
    let A (w) := insert w (G.neighborFinset w)
    have cap : ((W G g e).biUnion A).card ≤ L * (D+1) := by
      have le (w) (_ : w ∈ W G g e) : (A w).card ≤ D+1 := by
        exact (card_insert_le _ _).trans (Nat.add_le_add_right
          ((G.card_neighborFinset_eq_degree w).le.trans (d w)) _)
      apply card_biUnion_le.trans
      apply (sum_le_sum le).trans
      simpa using Nat.mul_le_mul_right (D+1) (bad g gu).2
    apply le_trans _ cap
    apply card_le_card_of_injOn (fun f : Fin s → Fin n => f i)
    · intro f hf
      obtain ⟨fu,fb⟩ := mem_filter.mp hf
      obtain ⟨ie,w,hw,a⟩ := (bad f fu).1
      have gw : w ∈ W G g e := by
        refine mem_filter.mpr ⟨mem_univ _,?_⟩
        intro j m
        have ne : j ≠ i := fun q => ie (q ▸ m)
        have same : g j = f j := congrFun (gb.trans fb.symm) ⟨j,ne⟩
        rw [same]
        exact (mem_filter.mp hw).2 j m
      exact mem_biUnion.mpr ⟨w,gw,mem_insert.mpr (a.imp_right fun x =>
        (G.mem_neighborFinset _ _).mpr x.symm)⟩
    · intro f hf g' hg' eq
      funext j
      by_cases q : j = i
      · subst j; exact eq
      exact congrFun ((mem_filter.mp hf).2.trans (mem_filter.mp hg').2.symm) ⟨j,q⟩
  · simp [not_nonempty_iff_eq_empty.mp h]

end TripleChoice

open TripleChoice

lemma privateWitness : ∀ (s n : ℕ) (G : SimpleGraph (Fin n)) (P : Finset (Fin s) → Prop),
    (∀ e, P e → e.card = 3) → ∀ D L : ℕ, (∀ v, G.degree v ≤ D) → ∀ U : Finset (Fin s → Fin n),
    (∀ f ∈ U, Function.Injective f ∧ ∀ e, P e →
      let W := univ.filter (fun w => ∀ i ∈ e, G.Adj (f i) w)
      3 ≤ W.card ∧ W.card ≤ L) →
    (2^s*s)*n^(s-1)*(L*(D+1)) < U.card → (SimpleGraph.fromRel (fun (a b : Fin s ⊕ ({e : Finset (Fin s) // P e} × Fin 3)) =>
      ∃ i e k, a = Sum.inl i ∧ b = Sum.inr (e,k) ∧ i ∈ e.val)) ⊑ G := by
  intro s n G P triple D L deg U good large
  have clean : ∃ f ∈ U, ∀ e, P e → ∀ i, ¬ spoiled G e i f := by
    by_contra! all
    let F (p : Finset (Fin s) × Fin s) := U.filter fun f => P p.1 ∧ spoiled G p.1 p.2 f
    have cap (p) : (F p).card ≤ n^(s-1)*(L*(D+1)) := by
      refine count G deg p.1 p.2 _ ?_
      intro f m
      obtain ⟨a,b,c⟩ := mem_filter.mp m
      exact ⟨c,((good f a).2 _ b).2⟩
    have u := bound U F _ (by
      intro f m
      obtain ⟨e,p,i,q⟩ := all f m
      exact ⟨(e,i),mem_filter.mpr ⟨m,p,q⟩⟩) cap
    apply (not_le_of_gt large)
    simpa [mul_assoc] using u
  obtain ⟨f,m,ok⟩ := clean
  obtain ⟨inj,options⟩ := good f m
  let T := {e : Finset (Fin s) // P e}
  have many (e : T) : Fintype.card (Fin 3) ≤ Fintype.card (W G f e.val) := by
    rw [Fintype.card_fin,Fintype.card_coe]
    exact (options _ e.property).1
  let pick (e : T) := (Function.Embedding.nonempty_of_card_le (many e)).some
  let a (e : T) (k : Fin 3) := (pick e k).val
  have hit (e : T) (k : Fin 3) (i) (h : i ∈ e.val) : G.Adj (f i) (a e k) :=
    (mem_filter.mp (pick e k).property).2 i h
  have apart (i) (e : T) (k) : f i ≠ a e k := by
    intro eq
    by_cases ie : i ∈ e.val
    · exact (hit e k i ie).ne eq
    exact ok _ e.property i ⟨ie,_,(pick e k).property,.inl eq⟩
  let p : Fin s ⊕ (T × Fin 3) → Fin n := Sum.elim f (fun x => a x.1 x.2)
  refine ⟨⟨⟨p,?_⟩,?_⟩⟩
  · intro x y h
    rw [fromRel_adj] at h
    rcases h.2 with ⟨i,e,k,rfl,rfl,t⟩|⟨i,e,k,rfl,rfl,t⟩
    · exact hit e k i t
    · exact (hit e k i t).symm
  · rintro (i|⟨e,k⟩) (j|⟨b,l⟩) h
    · exact congrArg Sum.inl (inj h)
    · exact False.elim (apart i b l h)
    · exact False.elim (apart j e k h.symm)
    · change a e k = a b l at h
      have sub : e.val ⊆ b.val := by
        intro i hi
        by_contra n
        exact ok _ b.property i ⟨n,_,(pick b l).property,.inr (show G.Adj (f i) (a b l) by rw [←h]; exact hit e k i hi)⟩
      have eq : e = b := Subtype.ext (eq_of_subset_of_card_le sub
        (by rw [triple _ b.property,triple _ e.property]))
      subst b
      have kl := (pick e).injective (Subtype.ext (show (pick e k).val = (pick e l).val from h))
      rw [kl]


/- Credit: Astra 6.3 Medium.
Use dependent random choice on the set of high-degree vertices.
A common neighbourhood of three samples has many triples with
small common neighbourhoods, or Hall's theorem embeds the forbidden
expansion. We count triples by assigning each branch vertex its own
bucket. Samples with replacement convert the estimate into a cubic
moment bound. This controls the total degree of high-degree vertices. -/

open Finset SimpleGraph
open scoped Classical

namespace Truncate

variable {s n : ℕ}

abbrev Roles (P : Finset (Fin s) → Prop) := {e : Finset (Fin s) // P e} × Fin 3

noncomputable def threshold (P : Finset (Fin s) → Prop) := s + Fintype.card (Roles P)

noncomputable def pattern (P : Finset (Fin s) → Prop) :=
  SimpleGraph.fromRel (fun (a b : Fin s ⊕ Roles P) =>
    ∃ i e k, a = Sum.inl i ∧ b = Sum.inr (e,k) ∧ i ∈ e.val)

noncomputable def common (G : SimpleGraph (Fin n)) (z : Fin 3 → Fin n) :=
  univ.filter fun x => ∀ i, G.Adj (z i) x

noncomputable def bad (G : SimpleGraph (Fin n)) (T : ℕ) (Y : Finset (Fin n)) :=
  univ.filter fun z : Fin 3 → Fin n => (∀ i, z i ∈ Y) ∧ (common G z).card < T

lemma missing (G : SimpleGraph (Fin n)) (P : Finset (Fin s) → Prop)
    (h : (pattern P).Free G) (f : Fin s → Fin n) (inj : Function.Injective f) :
    ∃ e, P e ∧ (univ.filter fun w => ∀ i ∈ e, G.Adj (f i) w).card < threshold P := by
  by_contra! all
  let U := univ.image f
  let N (r : Roles P) := (univ.filter fun w => ∀ i ∈ r.1.val, G.Adj (f i) w) \ U
  have hall : ∀ S : Finset (Roles P), S.card ≤ (S.biUnion N).card := by
    intro S
    by_cases a : S.Nonempty
    · obtain ⟨v,m⟩ := a
      apply le_trans (card_le_univ S)
      apply le_trans _ (card_le_card (subset_biUnion_of_mem N m))
      let W := univ.filter fun w => ∀ i ∈ v.1.val, G.Adj (f i) w
      have bound : s + Fintype.card (Roles P) ≤ W.card := all v.1.val v.1.property
      have u : U.card ≤ s := by simpa using (card_image_le (s:=univ) (f:=f))
      have t := card_le_card (show W ⊆ W ∪ U from subset_union_left)
      rw [←card_sdiff_add_card] at t
      change _ ≤ (W \ U).card
      omega
    · simp [not_nonempty_iff_eq_empty.mp a]
  obtain ⟨g,j,p⟩ := (all_card_le_biUnion_card_iff_exists_injective N).mp hall
  have dis (i : Fin s) (r : Roles P) : f i ≠ g r := fun eq =>
    (mem_sdiff.mp (p r)).2 (mem_image.mpr ⟨i,mem_univ _,eq⟩)
  apply h
  refine ⟨⟨⟨Sum.elim f g,?_⟩,?_⟩⟩
  · intro a b d
    rcases (fromRel_adj _ _ _).mp d |>.2 with ⟨i,e,k,rfl,rfl,t⟩|⟨i,e,k,rfl,rfl,t⟩
    · exact (mem_filter.mp (mem_sdiff.mp (p (e,k))).1).2 i t
    · exact ((mem_filter.mp (mem_sdiff.mp (p (e,k))).1).2 i t).symm
  · rintro (a|a) (b|b) eq
    · exact congrArg Sum.inl (inj eq)
    · exact False.elim (dis a b eq)
    · exact False.elim (dis b a eq.symm)
    · exact congrArg Sum.inr (j eq)

lemma bucket (G : SimpleGraph (Fin n)) (P : Finset (Fin s) → Prop)
    (tr : ∀ e, P e → e.card = 3) (h : (pattern P).Free G)
    (Y : Finset (Fin n)) (q : ℕ) (pos : 0 < q) (fit : s*q ≤ Y.card) :
    q^3 ≤ 2^s * (bad G (threshold P) Y).card := by
  have sz : Fintype.card (Fin s × Fin q) ≤ Fintype.card Y := by simpa using fit
  let j := (Function.Embedding.nonempty_of_card_le sz).some
  let f (z : Fin s → Fin q) (i : Fin s) := (j (i,z i)).val
  have inj (z) : Function.Injective (f z) := by
    intro i k eq
    exact congrArg Prod.fst (j.injective (Subtype.ext eq))
  let A (e : Finset (Fin s)) := univ.filter fun z : Fin s → Fin q =>
    P e ∧ (univ.filter fun w => ∀ i ∈ e, G.Adj (f z i) w).card < threshold P
  have cover : univ ⊆ univ.biUnion A := by
    intro z _
    obtain ⟨e,m,b⟩ := missing G P h (f z) (inj z)
    exact mem_biUnion.mpr ⟨e,mem_univ _,mem_filter.mpr ⟨mem_univ _,m,b⟩⟩
  have low : 3 ≤ s := by
    obtain ⟨e,m,_⟩ := missing G P h (f (fun _ => ⟨0,pos⟩)) (inj _)
    simpa [tr e m] using card_le_univ e
  let B := bad G (threshold P) Y
  have cap (e : Finset (Fin s)) (_ : e ∈ univ) : (A e).card ≤ B.card*q^(s-3) := by
    by_cases m : P e
    · let b : Fin 3 ≃ e := Fintype.equivOfCardEq (by simp [tr e m])
      let F (z : Fin s → Fin q) := ((fun i : Fin 3 => f z (b i).val),
        (fun i : ↥(univ \ e : Finset (Fin s)) => z i.val))
      have im : Set.MapsTo F ↑(A e) ↑(B ×ˢ (univ : Finset (↥(univ \ e : Finset (Fin s)) → Fin q))) := by
        intro z hz
        refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,fun i => (j _).property,?_⟩,mem_univ _⟩
        apply lt_of_le_of_lt _ (mem_filter.mp hz).2.2
        apply card_le_card
        intro w hw
        refine mem_filter.mpr ⟨mem_univ _,?_⟩
        intro i mi
        obtain ⟨k,eq⟩ := b.surjective ⟨i,mi⟩
        have a := (mem_filter.mp hw).2 k
        change G.Adj (f z (b k).val) w at a
        rwa [eq] at a
      have on : Set.InjOn F ↑(A e) := by
        intro z _ t _ eq
        funext i
        by_cases ie : i ∈ e
        · obtain ⟨k,p⟩ := b.surjective ⟨i,ie⟩
          have d : f z (b k).val = f t (b k).val := congrFun (congrArg Prod.fst eq) k
          rw [p] at d
          exact congrArg Prod.snd (j.injective (Subtype.ext d))
        exact congrFun (congrArg Prod.snd eq) ⟨i,mem_sdiff.mpr ⟨mem_univ _,ie⟩⟩
      have l := card_le_card_of_injOn F im on
      simpa [Fintype.card_fun,card_sdiff_of_subset (subset_univ e),tr e m] using l
    · simp [A,m]
  have g := (card_le_card cover).trans (card_biUnion_le.trans (sum_le_sum cap))
  simp only [card_univ,Fintype.card_fun,Fintype.card_fin,sum_const,smul_eq_mul,
    Fintype.card_finset] at g
  apply le_of_mul_le_mul_right _ (pow_pos pos (s-3))
  rw [←pow_add,Nat.add_sub_of_le low,mul_assoc]
  exact g


lemma linear (G : SimpleGraph (Fin n)) (P : Finset (Fin s) → Prop)
    (tr : ∀ e, P e → e.card = 3) (h : (pattern P).Free G)
    (Y : Finset (Fin n)) (M : ℕ) (pos : 0 < M) :
    M * Y.card ≤ (s+1)*M^2 + 2*(s+1)*2^s*(bad G (threshold P) Y).card := by
  let q := Y.card / (s+1)
  have a : (s+1)*q ≤ Y.card := Nat.mul_div_le _ _
  have b : Y.card < (s+1)*(q+1) := by
    rw [mul_add,mul_one]
    have m := Nat.mod_lt Y.card (show 0 < s+1 by omega)
    have g := Nat.mod_add_div Y.card (s+1)
    unfold q
    omega
  by_cases l : q < M
  · have d : Y.card ≤ (s+1)*M := b.le.trans (Nat.mul_le_mul_left _ l)
    apply le_add_right
    calc
      M * Y.card ≤ M*((s+1)*M) := Nat.mul_le_mul_left _ d
      _ = _ := by ring
  · have z : 0 < q := by omega
    have r := bucket G P tr h Y q z (by nlinarith)
    apply le_add_left
    calc
      M * Y.card ≤ q*((s+1)*(2*q)) :=
        Nat.mul_le_mul (by omega) (b.le.trans (Nat.mul_le_mul_left _ (by omega)))
      _ = 2*(s+1)*q^2 := by ring
      _ ≤ 2*(s+1)*q^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right z (by decide))
      _ ≤ _ := by rw [mul_assoc (2*(s+1))]; exact Nat.mul_le_mul_left _ r

noncomputable def samples (X : Finset (Fin n)) :=
  Fintype.piFinset (fun _ : Fin 3 => X)

lemma sample_card (X : Finset (Fin n)) : (samples X).card = X.card^3 := by
  simp [samples,Fintype.card_piFinset]

lemma sample_mass (G : SimpleGraph (Fin n)) (X : Finset (Fin n)) :
    (∑ z ∈ samples X, (common G z).card) =
    ∑ i, (X.filter (G.Adj i)).card ^ 3 := by
  unfold common
  simp only [card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [←card_filter,←card_filter,←sample_card]
  congr 1
  ext z
  simp only [samples,mem_filter,Fintype.mem_piFinset]
  constructor
  · exact fun h j => ⟨h.1 j,(h.2 j).symm⟩
  · exact fun h => ⟨fun j => (h j).1,fun j => (h j).2.symm⟩

lemma count_bad (G : SimpleGraph (Fin n)) (X : Finset (Fin n)) (T : ℕ) :
    (∑ z ∈ samples X, (bad G T (common G z)).card) ≤ n^3*T^3 := by
  unfold bad
  simp only [card_filter]
  rw [sum_comm]
  have f : n^3 * T^3 = ∑ _ : Fin 3 → Fin n, T^3 := by simp
  rw [f]
  apply sum_le_sum
  intro b _
  rw [←card_filter]
  by_cases t : (common G b).card < T
  · apply le_trans _ (Nat.pow_le_pow_left t.le 3)
    rw [←sample_card]
    apply card_le_card
    intro z m
    apply Fintype.mem_piFinset.mpr
    intro j
    refine mem_filter.mpr ⟨mem_univ _,fun i => ?_⟩
    exact ((mem_filter.mp ((mem_filter.mp m).2.1 i)).2 j).symm
  · simp [t]

lemma moments (G : SimpleGraph (Fin n)) (P : Finset (Fin s) → Prop)
    (tr : ∀ e, P e → e.card = 3) (h : (pattern P).Free G)
    (X : Finset (Fin n)) (M : ℕ) (pos : 0 < M) :
    M * (∑ i, (X.filter (G.Adj i)).card ^ 3) ≤
      X.card^3*((s+1)*M^2) + 2*(s+1)*2^s*(n^3*(threshold P)^3) := by
  have t := sum_le_sum (s:=samples X) (fun z _ => linear G P tr h (common G z) M pos)
  rw [←mul_sum,sample_mass,sum_add_distrib,sum_const,smul_eq_mul,sample_card,←mul_sum] at t
  exact t.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (count_bad G X (threshold P))) _)

end Truncate


namespace Truncate

variable {n s : ℕ}

lemma cube_sum (d : Fin n → ℕ) :
    (∑ i, d i)^3 ≤ n^2 * ∑ i, (d i)^3 := by
  have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg univ (f:=fun i => (d i : ℝ))
    (show (1 : ℝ) ≤ 3 by norm_num) (fun i _ => by positivity)
  rw [card_univ,Fintype.card_fin,show (3:ℝ) - 1 = 2 by norm_num] at h
  norm_num [Real.rpow_ofNat] at h
  exact_mod_cast h

lemma compare (e m v a b k L η : ℝ) (_e0 : 0 ≤ e) (m0 : 0 ≤ m) (v0 : 0 ≤ v)
    (a0 : 0 ≤ a) (k0 : 0 < k) (η0 : 0 < η) (defL : L = 2*a*k+1)
    (small : 16*b ≤ k*η^3)
    (lower : m * (L * v^(2/3:ℝ)) ≤ e)
    (upper : k * e^3 ≤ a*k^2*m^3*v^2 + b*v^5) :
    2*e ≤ η*v^(5/3:ℝ) := by
  have two : (v^(2/3:ℝ))^3 = v^2 := by
    rw [← Real.rpow_mul_natCast v0]
    norm_num
  have five : (v^(5/3:ℝ))^3 = v^5 := by
    rw [← Real.rpow_mul_natCast v0]
    norm_num
  have l0 : 0 < L := by rw [defL]; positivity
  have lp : 2*a*k ≤ L^3 := by
    have t : 1 ≤ L := by nlinarith
    exact le_trans (by nlinarith : 2*a*k ≤ L) (le_self_pow₀ t (by decide : 3 ≠ 0))
  have left : 2 * (a*k^2*m^3*v^2) ≤ k*e^3 := by
    calc
      _ = k * (m^3 * (2*a*k * v^2)) := by ring
      _ ≤ k * (m^3 * (L^3 * v^2)) := by gcongr
      _ = k * (m * (L * v^(2/3:ℝ)))^3 := by rw [mul_pow,mul_pow,two]
      _ ≤ _ := by gcongr
  by_contra! bad
  have right : 16*(b*v^5) < 8*(k*e^3) := by
    calc
      _ = (16*b)*v^5 := by ring
      _ ≤ k*η^3*v^5 := by gcongr
      _ = k*(η*v^(5/3:ℝ))^3 := by rw [mul_pow,five]; ring
      _ < k*(2*e)^3 := by gcongr
      _ = _ := by ring
  linarith only [left,right,upper]

lemma swap (G : SimpleGraph (Fin n)) (X : Finset (Fin n)) :
    (∑ i, (X.filter (G.Adj i)).card) = ∑ i ∈ X, G.degree i := by
  simp only [card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp_rw [show ∀ j, G.Adj j i ↔ G.Adj i j from fun j => G.adj_comm j i]
  rw [←card_filter,←G.card_neighborFinset_eq_degree]
  congr 1
  ext j
  simp

lemma delete (G : SimpleGraph (Fin n)) (X : Finset (Fin n)) :
    ∃ H : SimpleGraph (Fin n), H ≤ G ∧ (∀ i ∈ X, H.degree i = 0) ∧
      (∀ i, H.degree i ≤ G.degree i) ∧
      2*G.edgeFinset.card ≤ 2*H.edgeFinset.card + 2*(∑ i ∈ X, G.degree i) := by
  obtain ⟨H,adj⟩ : ∃ H : SimpleGraph (Fin n), ∀ i j,
      H.Adj i j ↔ G.Adj i j ∧ i ∉ X ∧ j ∉ X := by
    refine ⟨SimpleGraph.fromRel (fun i j => G.Adj i j ∧ i ∉ X ∧ j ∉ X),?_⟩
    intro i j
    rw [fromRel_adj]
    exact ⟨fun e => e.2.elim id (fun a => ⟨a.1.symm,a.2.2,a.2.1⟩),
      fun a => ⟨a.1.ne,.inl a⟩⟩
  have le : H ≤ G := fun i j e => ((adj i j).mp e).1
  refine ⟨H,le,?_,?_,?_⟩
  · intro i m
    rw [←H.card_neighborFinset_eq_degree,card_eq_zero]
    ext j
    simp [adj,m]
  · intro i
    rw [←H.card_neighborFinset_eq_degree,←G.card_neighborFinset_eq_degree]
    exact card_le_card fun j a => (G.mem_neighborFinset _ _).mpr
      (le ((H.mem_neighborFinset _ _).mp a))
  · have bound (i : Fin n) (_ : i ∈ univ) : G.degree i ≤
        H.degree i + (X.filter (G.Adj i)).card + (if i ∈ X then G.degree i else 0) := by
      by_cases m : i ∈ X
      · simp [m]
      simp only [if_neg m,add_zero]
      rw [←G.card_neighborFinset_eq_degree,←H.card_neighborFinset_eq_degree]
      apply le_trans _ (card_union_le _ _)
      apply card_le_card
      intro j b
      have e := (G.mem_neighborFinset _ _).mp b
      by_cases q : j ∈ X
      · exact mem_union_right _ (mem_filter.mpr ⟨q,e⟩)
      exact mem_union_left _ ((H.mem_neighborFinset _ _).mpr ((adj _ _).mpr ⟨e,m,q⟩))
    have a := sum_le_sum bound
    rw [sum_add_distrib,sum_add_distrib,swap,←sum_filter,filter_mem_eq_inter,univ_inter,
      G.sum_degrees_eq_twice_card_edges,H.sum_degrees_eq_twice_card_edges] at a
    omega

end Truncate


open Truncate

lemma degreeCut : ∀ (s : ℕ) (P : Finset (Fin s) → Prop), (∀ e, P e → e.card=3) →
    ∀ η : ℝ, 0<η → ∃ Λ : ℝ, 0<Λ ∧ ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    (SimpleGraph.fromRel (fun (a b : Fin s ⊕ ({e : Finset (Fin s) // P e} × Fin 3)) =>
      ∃ i e k, a = Sum.inl i ∧ b = Sum.inr (e,k) ∧ i ∈ e.val)).Free G →
    ∃ H : SimpleGraph (Fin n), H ≤ G ∧ (∀ v, (H.degree v : ℝ) ≤ Λ*(n : ℝ)^(2/3 : ℝ)) ∧
      2*(G.edgeFinset.card : ℝ) ≤ 2*(H.edgeFinset.card : ℝ) + η*(n : ℝ)^(5/3 : ℝ) := by
  intro s P tr η η0
  let A := s+1
  let B := 2*A*2^s*(threshold P)^3
  obtain ⟨M,m⟩ := exists_nat_gt (16*(B:ℝ)/η^3)
  have mp : 0 < M := by
    have pos : (0:ℝ) < M := lt_of_le_of_lt (by positivity) m
    exact_mod_cast pos
  let L : ℝ := 2*A*(M:ℝ)+1
  refine ⟨L,by unfold L; positivity,?_⟩
  intro n G h
  let X := univ.filter fun i => L*(n:ℝ)^(2/3:ℝ) < G.degree i
  obtain ⟨H,sub,zero,deg,cut⟩ := Truncate.delete G X
  refine ⟨H,sub,?_,?_⟩
  · intro i
    by_cases a : i ∈ X
    · rw [zero i a,Nat.cast_zero]
      unfold L
      positivity
    exact le_trans (Nat.cast_le.mpr (deg i))
      (le_of_not_gt fun b => a (mem_filter.mpr ⟨mem_univ _,b⟩))
  let e := ∑ i ∈ X, G.degree i
  have lower : (X.card:ℝ) * (L*(n:ℝ)^(2/3:ℝ)) ≤ e := by
    have t := sum_le_sum (s:=X) (fun i mi => ((mem_filter.mp mi).2).le)
    simpa [e] using t
  have upper : M * e^3 ≤ A*M^2*X.card^3*n^2 + B*n^5 := by
    have d := cube_sum (fun i => (X.filter (G.Adj i)).card)
    rw [swap G X] at d
    calc
      _ ≤ M * (n^2 * ∑ i, (X.filter (G.Adj i)).card^3) := Nat.mul_le_mul_left _ d
      _ = n^2 * (M * ∑ i, (X.filter (G.Adj i)).card^3) := by ring
      _ ≤ _ := (Nat.mul_le_mul_left (n^2) (moments G P tr h X M mp)).trans (by unfold B A; exact le_of_eq (by ring))
  have answer := compare (e:ℝ) X.card n A B M L η (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) η0 rfl
    (le_of_lt ((div_lt_iff₀ (by positivity)).mp m)) lower (by exact_mod_cast upper)
  have old : 2*(G.edgeFinset.card:ℝ) ≤ 2*(H.edgeFinset.card:ℝ) + 2*(e:ℝ) := by
    unfold e
    exact_mod_cast cut
  exact old.trans (add_le_add_right answer _)


open SimpleGraph Finset Filter
open scoped Classical

namespace TriGrid

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

noncomputable def hits (R : A → B → C → Prop) :=
  ∑ a, ∑ b, ∑ c, if R a b c then 1 else 0

lemma rotate (R : A → B → C → Prop) :
    hits R = hits (fun b c a => R a b c) := by
  unfold hits
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

def rise (s j : ℕ) := (2*j)^s * (2*j)

lemma expand (s j : ℕ) (jp : 0 < j) (R : A → B → C → Prop)
    (h : Fintype.card A * Fintype.card B * Fintype.card C ≤ j * hits R) :
    Fintype.card (Fin s → A) * Fintype.card B * Fintype.card C ≤
      rise s j * hits (fun (f : Fin s → A) b c => ∀ i : Fin s, R (f i) b c) := by
  let m := Fintype.card A
  let N (p : B × C) := univ.filter fun a => R a p.1 p.2
  let S := univ.filter fun p => m ≤ 2*j*(N p).card
  have e : hits R = ∑ p, (N p).card := by
    rw [rotate]
    simp only [N,hits,card_filter,Fintype.sum_prod_type]
  have g : hits (fun (f : Fin s → A) b c => ∀ i, R (f i) b c) =
      ∑ p, (N p).card^s := by
    rw [rotate]
    unfold hits
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro b _
    apply sum_congr rfl
    intro c _
    dsimp only
    have eq : univ.filter (fun f : Fin s → A => ∀ i, R (f i) b c) =
        Fintype.piFinset (fun _ : Fin s => N (b,c)) := by ext; simp [N]
    trans (univ.filter (fun f : Fin s → A => ∀ i, R (f i) b c)).card
    · rw [card_filter]; apply sum_congr rfl; intro t _; split_ifs <;> rfl
    rw [eq,Fintype.card_piFinset]
    simp
  rw [g,Fintype.card_fun,Fintype.card_fin]
  have bound (p) (_ : p ∈ univ) :
      2*j*(N p).card ≤ m + (if p ∈ S then 2*j*m else 0) := by
    by_cases t : p ∈ S
    · rw [if_pos t]
      exact le_add_left (Nat.mul_le_mul_left _ (card_le_univ _))
    · rw [if_neg t,add_zero]
      exact le_of_not_ge fun r => t (mem_filter.mpr ⟨mem_univ _,r⟩)
  have b := sum_le_sum bound
  rw [←mul_sum,←e,sum_add_distrib,sum_const,smul_eq_mul,card_univ,Fintype.card_prod,
    ←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul] at b
  have cnt : Fintype.card B * Fintype.card C ≤ 2*j*S.card := by
    by_cases a : m = 0
    · have z : S = univ := by ext; simp [S,a]
      rw [z,card_univ,Fintype.card_prod]
      exact Nat.le_mul_of_pos_left _ (by omega)
    apply le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero a)
    change m * _ * _ ≤ _ at h
    nlinarith only [h,b]
  have lower : S.card*m^s ≤ (2*j)^s * ∑ p, (N p).card^s := by
    have sum := sum_le_sum (s:=S) (fun p u => Nat.pow_le_pow_left (mem_filter.mp u).2 s)
    simp only [sum_const,smul_eq_mul,mul_pow,←mul_sum] at sum
    rw [←mul_pow] at sum
    exact sum.trans (Nat.mul_le_mul_left _ (sum_le_sum_of_subset (subset_univ _)))
  calc
    _ = (Fintype.card B * Fintype.card C) * m^s := by unfold m; ring
    _ ≤ 2*j*S.card*m^s := Nat.mul_le_mul_right _ cnt
    _ = 2*j*(S.card*m^s) := by ring
    _ ≤ _ := (Nat.mul_le_mul_left _ lower).trans (le_of_eq (by unfold rise; ring))


def cost (s j : ℕ) := rise s (rise s (rise s j))

variable {s : ℕ}

abbrev Grid (s : ℕ) (A : Type) := (Fin s → A) × (Fin s → A) × (Fin s → A)

noncomputable def boxes (s : ℕ) (R : A → A → A → Prop) :=
  univ.filter (fun p : Grid s A => ∀ i j k, R (p.1 i) (p.2.1 j) (p.2.2 k))

lemma boxes_many (s j : ℕ) (jp : 0 < j) (R : A → A → A → Prop)
    (h : Fintype.card A ^ 3 ≤ j * hits R) :
    (Fintype.card A ^ s)^3 ≤ cost s j * (boxes s R).card := by
  have r := expand s j jp R (by simpa only [pow_succ,pow_zero,one_mul] using h)
  rw [rotate] at r
  rw [mul_assoc,mul_comm (Fintype.card (Fin s → A))] at r
  have t := expand s _ (by unfold rise; positivity) _ r
  rw [rotate] at t
  rw [mul_assoc,mul_comm (Fintype.card (Fin s → A))] at t
  have a := expand s _ (by unfold rise; positivity) _ t
  rw [rotate] at a
  have eq : (boxes s R).card =
      hits (fun (x y z : Fin s → A) => ∀ k j i, R (x i) (y j) (z k)) := by
    simp only [boxes,card_filter,Fintype.sum_prod_type,hits]
    apply sum_congr rfl; intro x _
    apply sum_congr rfl; intro y _
    apply sum_congr rfl; intro z _
    simp only [show (∀ i j k, R (x i) (y j) (z k)) ↔
      (∀ k j i, R (x i) (y j) (z k)) from
        ⟨fun b k j i => b i j k,fun b i j k => b k j i⟩]
    split_ifs <;> rfl
  rw [eq]
  simpa only [Fintype.card_fun,Fintype.card_fin,pow_succ,pow_zero,one_mul,cost] using a

def fst (b : Fin s → Fin 3) (p : Grid s A) (i : Fin s) :=
  if b i = 0 then p.1 i else if b i = 1 then p.2.1 i else p.2.2 i

def snd (b : Fin s → Fin 3) (p : Grid s A) (i : Fin s) :=
  if b i = 0 then p.2.1 i else p.1 i

def thd (b : Fin s → Fin 3) (p : Grid s A) (i : Fin s) :=
  if b i = 0 ∨ b i = 1 then p.2.2 i else p.2.1 i

noncomputable def chosen (b : Fin s → Fin 3) (R : A → A → A → Prop) :=
  univ.filter fun f : Fin s → A => ∀ i j k, b i = 0 → b j = 1 → b k = 2 → R (f i) (f j) (f k)

lemma projected (b : Fin s → Fin 3) (j : ℕ) (jp : 0 < j) (R : A → A → A → Prop)
    (ap : 0 < Fintype.card A) (h : Fintype.card A ^ 3 ≤ j * hits R) :
    Fintype.card A ^ s ≤ cost s j * (chosen b R).card := by
  let f (p : Grid s A) := (fst b p,snd b p,thd b p)
  have inj : Function.Injective f := by
    rintro ⟨x,y,z⟩ ⟨u,v,w⟩ e
    have t (i : Fin s) : x i = u i ∧ y i = v i ∧ z i = w i := by
      have a := congrFun (congrArg Prod.fst e) i
      have d := congrFun (congrArg (fun p => p.2.1) e) i
      have g := congrFun (congrArg (fun p => p.2.2) e) i
      simp only [f,fst,snd,thd] at a d g
      grind
    exact Prod.ext (funext fun i => (t i).1)
      (Prod.ext (funext fun i => (t i).2.1) (funext fun i => (t i).2.2))
  have sub : Set.MapsTo f ↑(boxes s R) ↑((chosen b R) ×ˢ
      (univ : Finset ((Fin s → A) × (Fin s → A)))) := by
    intro x m
    refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,mem_univ _⟩
    intro i l k hi hl hk
    simpa [f,fst,hi,hl,hk] using (mem_filter.mp m).2 i l k
  have r := (boxes_many s j jp R h).trans (Nat.mul_le_mul_left _ (card_le_card_of_injOn f sub inj.injOn))
  rw [card_product,card_univ,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin] at r
  apply le_of_mul_le_mul_right _ (pow_pos (pow_pos ap s) 2)
  rwa [←pow_succ',mul_assoc,pow_two (Fintype.card A ^ s)]

end TriGrid

namespace TriGrid

variable {s : ℕ} {A : Type} [Fintype A]

lemma duplicates (U : Finset (Fin s → A)) (bad : ∀ f ∈ U, ¬Function.Injective f) :
    U.card ≤ s^2 * Fintype.card A^(s-1) := by
  let F (p : Fin s × Fin s) := U.filter fun f => p.1 ≠ p.2 ∧ f p.1 = f p.2
  rw [show s^2 = Fintype.card (Fin s × Fin s) by simp [pow_two]]
  apply TripleChoice.bound U F
  · intro f m
    have a := bad f m
    unfold Function.Injective at a
    push Not at a
    obtain ⟨i,l,e,n⟩ := a
    exact ⟨(i,l),mem_filter.mpr ⟨m,n,e⟩⟩
  rintro ⟨i,l⟩
  let I := {x : Fin s // x ≠ i}
  have t : Fintype.card (I → A) = Fintype.card A^(s-1) := by
    rw [Fintype.card_fun]
    simp [I]
  rw [t.symm,←card_univ]
  refine card_le_card_of_injOn (fun (f : Fin s → A) (x : I) => f x.val)
    (fun _ _ => mem_univ _) ?_
  intro f a g d e
  obtain ⟨_,ne,eq⟩ := mem_filter.mp a
  funext x
  by_cases u : x = i
  · subst x
    exact eq.trans ((congrFun e ⟨l,Ne.symm ne⟩).trans (mem_filter.mp d).2.2.symm)
  exact congrFun e ⟨x,u⟩

noncomputable def embeddings (b : Fin s → Fin 3) (R : A → A → A → Prop) :=
  (chosen b R).filter Function.Injective

lemma mem_embeddings {b : Fin s → Fin 3} {R : A → A → A → Prop} {f : Fin s → A}
    (a : f ∈ embeddings b R) : f ∈ chosen b R ∧ Function.Injective f := mem_filter.mp a

lemma sparse (b : Fin s → Fin 3) (j : ℕ) (jp : 0 < j) (R : A → A → A → Prop)
    (sp : 0 < s) (M : ℕ)
    (little : (embeddings b R).card ≤ M * Fintype.card A^(s-1))
    (large : cost s j * (s^2+M) < Fintype.card A) :
    j * hits R ≤ Fintype.card A ^ 3 := by
  by_contra! fail
  have p : 0 < Fintype.card A := Nat.zero_lt_of_lt large
  have u := projected b j jp R p fail.le
  have e := duplicates ((chosen b R).filter fun f => ¬ Function.Injective f)
    (fun _ a => (mem_filter.mp a).2)
  have v : (chosen b R).card ≤ (s^2+M) * Fintype.card A^(s-1) := by
    rw [add_mul,← card_filter_add_card_filter_not (s:=chosen b R) Function.Injective,add_comm]
    exact Nat.add_le_add e little
  have x := u.trans (Nat.mul_le_mul_left _ v)
  rw [←mul_assoc] at x
  have l := lt_of_le_of_lt x (Nat.mul_lt_mul_of_pos_right large (pow_pos p (s-1)))
  rw [←pow_succ',Nat.sub_add_cancel sp] at l
  exact lt_irrefl _ l

end TriGrid


namespace Sharp
open TriGrid Truncate

variable {s n : ℕ}

def rainbow (b : Fin s → Fin 3) (e : Finset (Fin s)) :=
  e.card = 3 ∧ ∃ i j k, b i = 0 ∧ b j = 1 ∧ b k = 2 ∧ e = {i,j,k}

noncomputable def region (G : SimpleGraph (Fin n)) (p : ℕ → Prop) (Y : Finset (Fin n)) :=
  (samples Y).filter fun z => p (common G z).card

lemma region_bound (b : Fin s → Fin 3) (sp : 0 < s) (G : SimpleGraph (Fin n))
    (p : ℕ → Prop) (Y : Finset (Fin n)) (j : ℕ) (jp : 0 < j) (M : ℕ)
    (large : cost s j * (s^2+M) < Y.card)
    (few : ∀ U : Finset (Fin s → Fin n), (∀ f ∈ U, Function.Injective f ∧
      ∀ e, rainbow b e → p (W G f e).card) → U.card ≤ M * Y.card^(s-1)) :
    j * (region G p Y).card ≤ Y.card^3 := by
  let R (x y z : Y) := p (common G ![x.val,y.val,z.val]).card
  have cY : Fintype.card Y = Y.card := Fintype.card_coe _
  have small : (embeddings b R).card ≤ M * Fintype.card Y^(s-1) := by
    let π (f : Fin s → Y) (i) := (f i).val
    have inj : Function.Injective π := by
      intro f g h
      exact funext fun i => Subtype.ext (congrFun h i)
    rw [cY,←card_image_of_injective (embeddings b R) inj]
    apply few
    intro g a
    obtain ⟨f,m,rfl⟩ := mem_image.mp a
    obtain ⟨c,t⟩ := mem_embeddings m
    refine ⟨Subtype.val_injective.comp t,?_⟩
    rintro _ ⟨_,i,l,k,hi,hl,hk,rfl⟩
    have e : W G (π f) {i,l,k} = common G ![(f i).val,(f l).val,(f k).val] := by
      ext w
      simp [W,common,π,Fin.forall_fin_succ]
    rw [e]
    exact (mem_filter.mp c).2 i l k hi hl hk
  have up := sparse b j jp R sp M small (by rw [cY]; exact large)
  rw [cY] at up
  apply le_trans _ up
  apply Nat.mul_le_mul_left
  let Z := univ.filter fun t : Y × Y × Y => R t.1 t.2.1 t.2.2
  have eq : Z.card = hits R := by simp only [Z,hits,card_filter,Fintype.sum_prod_type]
  rw [←eq]
  obtain ⟨a,ma⟩ := card_pos.mp (Nat.zero_lt_of_lt large)
  let ι (x : Fin n) : Y := if h : x ∈ Y then ⟨x,h⟩ else ⟨a,ma⟩
  let φ (z : Fin 3 → Fin n) := (ι (z 0),ι (z 1),ι (z 2))
  let ψ (t : Y × Y × Y) := ![t.1.val,t.2.1.val,t.2.2.val]
  have inv (z) (m : z ∈ region G p Y) : ψ (φ z) = z := by
    have w : ∀ i, z i ∈ Y := Fintype.mem_piFinset.mp (mem_filter.mp m).1
    funext i
    fin_cases i <;> simp [ψ,φ,ι,w]
  apply card_le_card_of_injOn φ
  · intro z m
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    change p (common G (ψ (φ z))).card
    rw [inv z m]
    exact (mem_filter.mp m).2
  · intro z m t u h
    exact (inv z m).symm.trans ((congrArg ψ h).trans (inv t u))


def heavy (T w : ℕ) := T ≤ w
def middle (T w : ℕ) := 3 ≤ w ∧ w < T

def K (s j : ℕ) := j * (cost s j * s^2)^3
def L (s j T : ℕ) := cost s j * (s^2 + 2^s*s*T)

lemma high (b : Fin s → Fin 3) (sp : 0 < s) (G : SimpleGraph (Fin n))
    (h : (pattern (rainbow b)).Free G) (j : ℕ) (jp : 0 < j) (Y : Finset (Fin n)) :
    j * (region G (heavy (threshold (rainbow b))) Y).card ≤ Y.card^3 + K s j := by
  by_cases w : cost s j * s^2 < Y.card
  · apply le_add_right
    apply region_bound b sp G _ Y j jp 0 (by simpa using w)
    intro U a
    by_cases t : U.Nonempty
    · obtain ⟨f,m⟩ := t
      obtain ⟨i,u,z⟩ := missing G _ h f (a _ m).1
      exact False.elim ((not_lt.mpr ((a _ m).2 i u)) z)
    · simp [not_nonempty_iff_eq_empty.mp t]
  · apply le_add_left
    apply Nat.mul_le_mul_left
    apply (card_le_card (filter_subset _ _)).trans
    rw [sample_card]
    exact Nat.pow_le_pow_left (le_of_not_gt w) _

lemma medium (b : Fin s → Fin 3) (sp : 0 < s) (G : SimpleGraph (Fin n))
    (h : (pattern (rainbow b)).Free G) (j : ℕ) (jp : 0 < j) (D : ℕ)
    (deg : ∀ v, G.degree v ≤ D) (large : L s j (threshold (rainbow b)) * (D+1) < n) :
    j * (region G (middle (threshold (rainbow b))) univ).card ≤ n^3 := by
  let T := threshold (rainbow b)
  let M := 2^s*s*T*(D+1)
  have size : (univ : Finset (Fin n)).card = n := by simp
  have big : cost s j * (s^2+M) < (univ : Finset (Fin n)).card := by
    rw [size]
    apply lt_of_le_of_lt _ large
    change _ ≤ cost s j * (s^2+2^s*s*T) * (D+1)
    rw [mul_assoc,add_mul]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (by omega)) _)
  refine le_trans (region_bound b sp G _ univ j jp M big ?_) (by rw [size])
  intro U a
  rw [size]
  by_contra! full
  apply h
  apply privateWitness s n G _ (fun _ r => r.1) D T deg U
  · intro f m
    exact ⟨(a f m).1,fun e u => ⟨((a f m).2 e u).1,((a f m).2 e u).2.le⟩⟩
  · apply lt_of_eq_of_lt _ full
    unfold M
    ring


variable (G : SimpleGraph (Fin n))

noncomputable def sectionN (a c : Fin n) := (G.neighborFinset a).filter (G.Adj c)
noncomputable def off (a c : Fin n) := if a = c then 0 else (sectionN G a c).card
noncomputable def energy (a : Fin n) := ∑ c, (off G a c)^3
noncomputable def excess (a : Fin n) := energy G a - (G.degree a)^3

lemma diagonal (a : Fin n) (k : ℕ) (kp : 0 < k) :
    (∑ c, (off G a c)^k) + (G.degree a)^k = ∑ c, (sectionN G a c).card^k := by
  have h : (sectionN G a a) = G.neighborFinset a := by ext x; simp [sectionN]
  have t : (G.degree a)^k = ∑ c, if a = c then (G.degree a)^k else 0 := by simp
  rw [t,← sum_add_distrib]
  apply sum_congr rfl
  intro c _
  by_cases u : a = c
  · subst c
    simp [off,h,zero_pow (ne_of_gt kp)]
  · simp [off,u]

lemma belongs (X : Finset (Fin n)) (p : ℕ → Prop) (z) :
    z ∈ region G p X ↔ (∀ i, z i ∈ X) ∧ p (common G z).card := by
  unfold region samples
  rw [mem_filter,Fintype.mem_piFinset]

lemma mass (X : Finset (Fin n)) (p : ℕ → Prop) :
    (∑ c, (region G p (X.filter (G.Adj c))).card) =
      ∑ z ∈ region G p X, (common G z).card := by
  have e (c : Fin n) : region G p (X.filter (G.Adj c)) =
      (region G p X).filter fun z => c ∈ common G z := by
    ext z
    rw [mem_filter,belongs,belongs]
    simp only [mem_filter, common, mem_univ, true_and]
    constructor
    · exact fun h => ⟨⟨fun i => (h.1 i).1,h.2⟩,fun i => (h.1 i).2.symm⟩
    · exact fun h => ⟨fun i => ⟨h.1.1 i,(h.2 i).symm⟩,h.1.2⟩
  simp_rw [e]
  simp only [card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  simp

lemma row (a : Fin n) (T : ℕ) :
    energy G a ≤ (G.degree a)^3 + T * (region G (middle T) (G.neighborFinset a)).card +
      ∑ c, (region G (heavy T) (sectionN G a c)).card := by
  let X := G.neighborFinset a
  have e : energy G a + (G.degree a)^3 =
      ∑ z ∈ samples X, (common G z).card :=
    (diagonal G a 3 (by decide)).trans (sample_mass G X).symm
  have u (z) (_ : z ∈ samples X) : (common G z).card ≤
      2 + (if middle T (common G z).card then T else 0) +
        (if heavy T (common G z).card then (common G z).card else 0) := by
    unfold heavy middle
    split_ifs <;> omega
  have v := sum_le_sum u
  rw [←e,sum_add_distrib,sum_add_distrib,←sum_filter,←sum_filter,
    sum_const,sum_const,smul_eq_mul,smul_eq_mul,sample_card] at v
  change _ ≤ _ + _ + ∑ z ∈ region G (heavy T) X, (common G z).card at v
  rw [←mass,show X.card = G.degree a from G.card_neighborFinset_eq_degree a] at v
  change _ ≤ _ + (region G (middle T) X).card*T +
    ∑ c, (region G (heavy T) (sectionN G a c)).card at v
  change _ ≤ _ + T*(region G (middle T) X).card + _
  rw [mul_comm T]
  omega

lemma local_sum (b : Fin s → Fin 3) (sp : 0 < s)
    (h : (pattern (rainbow b)).Free G) (j : ℕ) (a : Fin n) :
    j * excess G a ≤ 2 * (G.degree a)^3 +
      (j+1)*(threshold (rainbow b)) *
      (region G (middle (threshold (rainbow b))) (G.neighborFinset a)).card +
      n*K s (j+1) := by
  let T := threshold (rainbow b)
  have u := sum_le_sum (s:=univ)
    (fun c _ => high b sp G h (j+1) (by omega) (sectionN G a c))
  rw [←mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
    smul_eq_mul,←diagonal G a 3 (by decide)] at u
  change _ ≤ energy G a + _ + _ at u
  have t := Nat.mul_le_mul_left (j+1) (row G a (threshold (rainbow b)))
  unfold excess
  by_cases z : energy G a ≤ (G.degree a)^3
  · simp [Nat.sub_eq_zero_of_le z]
  rw [Nat.mul_sub]
  apply Nat.sub_le_of_le_add
  nlinarith only [u,t]

lemma global_sum (b : Fin s → Fin 3) (sp : 0 < s)
    (h : (pattern (rainbow b)).Free G) (j D : ℕ) (deg : ∀ v, G.degree v ≤ D)
    (large : L s (j+1) (threshold (rainbow b)) * (D+1) < n) :
    j * (∑ a, excess G a) ≤ 2 * (∑ a, (G.degree a)^3) +
      (threshold (rainbow b))^2*n^3 + n^2*K s (j+1) := by
  let T := threshold (rainbow b)
  have u := sum_le_sum (s:=univ) (fun a _ => local_sum G b sp h j a)
  rw [←mul_sum,sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,
    sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at u
  have sub (c : Fin n) : univ.filter (G.Adj c) = G.neighborFinset c := by ext; simp
  have m := mass G univ (middle T)
  simp_rw [sub] at m
  have l := sum_le_sum (s:=region G (middle T) univ)
    (fun z r => ((belongs G _ _ z).mp r).2.2.le)
  rw [←m,sum_const,smul_eq_mul] at l
  have r := medium b sp G h (j+1) (by omega) D deg large
  apply u.trans
  rw [pow_two n,mul_assoc n]
  apply Nat.add_le_add_right
  apply Nat.add_le_add_left
  calc
    _ ≤ (j+1)*T*((region G (middle T) univ).card*T) := Nat.mul_le_mul_left _ l
    _ = T^2*((j+1)*(region G (middle T) univ).card) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ r

lemma degree_identity :
    (∑ a, ∑ c, off G a c) + (∑ a, G.degree a) = ∑ a, (G.degree a)^2 := by
  have each (a : Fin n) : (∑ c, off G a c) + G.degree a =
      ∑ i ∈ G.neighborFinset a, G.degree i := by
    simpa only [pow_one,sectionN] using
      (diagonal G a 1 (by decide)).trans (by simpa only [pow_one,sectionN] using swap G (G.neighborFinset a))
  rw [←sum_add_distrib]
  simp_rw [each]
  have filt (a : Fin n) : G.neighborFinset a = univ.filter fun i => G.Adj i a := by
    ext i
    simp [G.adj_comm a i]
  simp_rw [filt,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [←sum_filter,sum_const,smul_eq_mul,pow_two]
  have e : univ.filter (G.Adj i) = G.neighborFinset i := by ext; simp
  rw [e,G.card_neighborFinset_eq_degree]


noncomputable def err (x : ℝ) (a : Fin n) :=
  max 0 (((∑ c, off G a c) : ℕ) - x^2*G.degree a : ℝ)

lemma row_err (x : ℝ) (eq : x^3 = (n:ℝ)) (a : Fin n) :
    (err G x a)^3 ≤ (n:ℝ)^2 * excess G a := by
  let u := (∑ c, off G a c : ℕ)
  let v := x^2 * G.degree a
  have vn : 0 ≤ v := by unfold v; positivity
  have bound : (u:ℝ)^3 ≤ (n:ℝ)^2 * ((excess G a:ℝ) + (G.degree a:ℝ)^3) := by
    have e : energy G a ≤ excess G a + (G.degree a)^3 := by unfold excess; omega
    exact_mod_cast (cube_sum (off G a)).trans (Nat.mul_le_mul_left _ e)
  have ve : v^3 = (n:ℝ)^2 * (G.degree a:ℝ)^3 := by unfold v; rw [←eq]; ring
  change (max 0 ((u:ℝ) - v))^3 ≤ _
  rcases le_total (u:ℝ) v with l|l
  · rw [max_eq_left (sub_nonpos.mpr l),zero_pow (by decide : 3 ≠ 0)]
    positivity
  rw [max_eq_right (sub_nonneg.mpr l)]
  nlinarith only [bound,ve,mul_nonneg (mul_nonneg (show (0:ℝ) ≤ u by positivity) vn) (sub_nonneg.mpr l)]

lemma err_total (x δ : ℝ) (xp : 0 < x) (dp : 0 < δ) (eq : x^3 = (n:ℝ))
    (bound : ((∑ a, excess G a : ℕ):ℝ) ≤ δ^3*(n:ℝ)^3) :
    (∑ a, err G x a) ≤ δ*x^7 := by
  have t := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg univ
    (f:=err G x) (show (1 : ℝ) ≤ 3 by norm_num) (fun i _ => le_max_left _ _)
  rw [card_univ,Fintype.card_fin,show (3:ℝ) - 1 = 2 by norm_num] at t
  norm_num [Real.rpow_ofNat] at t
  have u := sum_le_sum (s:=univ) (fun a _ => row_err G x eq a)
  rw [←mul_sum,←Nat.cast_sum] at u
  by_contra! bad
  apply (not_lt.mpr (t.trans (mul_le_mul_of_nonneg_left u (sq_nonneg _))))
  calc
    _ ≤ (n:ℝ)^2 * ((n:ℝ)^2 * (δ^3*(n:ℝ)^3)) := by gcongr
    _ = (δ*x^7)^3 := by rw [←eq]; ring
    _ < _ := by gcongr

lemma quadratic :
    ((∑ a, G.degree a : ℕ):ℝ)^2 ≤ (n:ℝ)*((∑ a, (G.degree a)^2 : ℕ):ℝ) := by
  have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg univ
    (f:=fun i => (G.degree i:ℝ)) (show (1 : ℝ) ≤ 2 by norm_num) (fun i _ => by positivity)
  rw [card_univ,Fintype.card_fin,show (2:ℝ) - 1 = 1 by norm_num] at h
  norm_num [Real.rpow_ofNat] at h
  simpa using h

lemma finish (x δ : ℝ) (xp : 0 < x) (dp : 0 < δ) (eq : x^3 = (n:ℝ))
    (big : 1 ≤ δ*x^2) (bound : ((∑ a, excess G a : ℕ):ℝ) ≤ δ^3*(n:ℝ)^3) :
    2*(G.edgeFinset.card:ℝ) ≤ (1 + 2*δ)*x^5 := by
  let S := ((∑ a, G.degree a : ℕ):ℝ)
  have e : S = 2*(G.edgeFinset.card:ℝ) := by
    unfold S
    rw [G.sum_degrees_eq_twice_card_edges]
    norm_cast
  rw [←e]
  have r (a : Fin n) (_ : a ∈ univ) :
      ((∑ c, off G a c : ℕ):ℝ) ≤ x^2*(G.degree a:ℝ) + err G x a :=
    sub_le_iff_le_add'.mp (le_max_right _ _)
  have u := sum_le_sum r
  rw [sum_add_distrib,←mul_sum,←Nat.cast_sum,←Nat.cast_sum] at u
  have t : S^2 ≤ (n:ℝ)*(x^2*S + δ*x^7 + S) := by
    apply (quadratic G).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [←degree_identity,Nat.cast_add]
    exact add_le_add_left (u.trans (add_le_add_right (err_total G x δ xp dp eq bound) _)) _
  by_contra! v
  have sp : 0 < S := lt_trans (by positivity) v
  have f : x^5 ≤ S := le_trans (le_mul_of_one_le_left (by positivity) (by linarith)) v.le
  have d : δ*x^7 ≤ δ*x^2*S := by
    rw [show δ*x^7 = δ*x^2*x^5 by ring]
    exact mul_le_mul_of_nonneg_left f (by positivity)
  have w : S ≤ δ*x^2*S := le_mul_of_one_le_left sp.le big
  apply not_lt.mpr t
  calc
    _ ≤ (n:ℝ)*(x^2*S + δ*x^2*S + δ*x^2*S) := by gcongr
    _ = ((1+2*δ)*x^5)*S := by rw [←eq];ring
    _ < _ := by rw [sq S]; exact mul_lt_mul_of_pos_right v sp

lemma budget (b : Fin s → Fin 3) (sp : 0 < s)
    (h : (pattern (rainbow b)).Free G) (j D : ℕ) (deg : ∀ v, G.degree v ≤ D)
    (large : L s (j+1) (threshold (rainbow b)) * (D+1) < n)
    (Λ x δ : ℝ) (eq : x^3 = (n:ℝ)) (cap : ∀ v, (G.degree v:ℝ) ≤ Λ*x^2)
    (jp : 0 < j) (kp : K s (j+1) ≤ n)
    (enough : 2*Λ^3 + (threshold (rainbow b):ℝ)^2 + 1 ≤ j*δ^3) :
    ((∑ a, excess G a : ℕ):ℝ) ≤ δ^3*(n:ℝ)^3 := by
  have t : (j:ℝ)*((∑ a, excess G a : ℕ):ℝ) ≤ 2*((∑ a, (G.degree a)^3 : ℕ):ℝ) +
      (threshold (rainbow b):ℝ)^2*(n:ℝ)^3 + (n:ℝ)^2*K s (j+1) := by
    exact_mod_cast global_sum G b sp h j D deg large
  have small : ((∑ a, (G.degree a)^3 : ℕ):ℝ) ≤ Λ^3*(n:ℝ)^3 := by
    push_cast
    apply le_trans (sum_le_sum (s:=univ) (fun a _ => pow_le_pow_left₀
      (show (0:ℝ) ≤ G.degree a by positivity) (cap a) 3))
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←eq]
    exact le_of_eq (by ring)
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<j by positivity)
  calc
    _ ≤ _ := t
    _ ≤ 2*(Λ^3*(n:ℝ)^3) + (threshold (rainbow b):ℝ)^2*(n:ℝ)^3 +
      (n:ℝ)^2*n := by gcongr
    _ = (2*Λ^3 + (threshold (rainbow b):ℝ)^2 + 1)*(n:ℝ)^3 := by ring
    _ ≤ j*δ^3*(n:ℝ)^3 := by gcongr
    _ = _ := by ring

lemma eventually_size (Λ δ : ℝ) (lp : 0 < Λ) (dp : 0 < δ) (B : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ x : ℝ, 0 < x ∧ x^3 = (n:ℝ) ∧
      (n:ℝ)^(2/3:ℝ) = x^2 ∧ (n:ℝ)^(5/3:ℝ) = x^5 ∧ 1 ≤ δ*x^2 ∧
      B * (⌈Λ*x^2⌉₊ + 1) < n := by
  let R := (B:ℝ)*(Λ+2)+1/δ+1
  obtain ⟨k,m⟩ := exists_nat_gt (R^3)
  filter_upwards [eventually_ge_atTop k] with n kn
  let x := (n:ℝ)^(1/3:ℝ)
  have eq : x^3 = (n:ℝ) := by
    unfold x
    rw [←Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ n)]
    norm_num
  have xn : 0 ≤ x := by unfold x; positivity
  have t : R < x := by
    by_contra! h
    have e := pow_le_pow_left₀ xn h 3
    rw [eq] at e
    exact (not_lt.mpr (Nat.cast_le.mpr kn)) (lt_of_le_of_lt e m)
  unfold R at t
  have x1 : 1 ≤ x := by linarith [show (0:ℝ) ≤ B*(Λ+2) by positivity,show 0 ≤ 1/δ by positivity]
  have xp : 0 < x := by linarith
  have xx : x ≤ x^2 := by nlinarith
  refine ⟨x,xp,eq,?_,?_,?_,?_⟩
  · unfold x
    rw [←Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ n)]
    norm_num
  · unfold x
    rw [←Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ n)]
    norm_num
  · rw [mul_comm δ]
    apply (div_le_iff₀ dp).mp
    linarith [show (0:ℝ) ≤ B*(Λ+2) by positivity]
  · have q := Nat.ceil_lt_add_one (show 0 ≤ Λ*x^2 by positivity)
    have e : (B:ℝ)*((⌈Λ*x^2⌉₊:ℝ)+1) < n := by
      calc
        _ ≤ (B:ℝ)*((Λ+2)*x^2) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = (B:ℝ)*(Λ+2)*x^2 := by ring
        _ < x*x^2 := mul_lt_mul_of_pos_right (by linarith [show 0 < 1/δ by positivity]) (by positivity)
        _ = _ := by rw [←eq];ring
    exact_mod_cast e

end Sharp


open Sharp

set_option maxHeartbeats 650000 in
theorem OMA.solution : OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R2.H1 := by
  intro s b ε ep
  let δ := ε/4
  have dp : 0 < δ := by unfold δ; positivity
  let P := rainbow b
  let T := threshold P
  obtain ⟨Λ,lp,cut⟩ := degreeCut s P (fun _ a => a.1) (ε/2) (by positivity)
  obtain ⟨j,t⟩ := exists_nat_gt ((2*Λ^3 + (T:ℝ)^2 + 1)/δ^3)
  have jp : 0 < j := by
    have e : (0:ℝ) < j := lt_trans (by positivity) t
    exact_mod_cast e
  have enough := ((div_lt_iff₀ (by positivity : 0 < δ^3)).mp t).le
  filter_upwards [eventually_ge_atTop (K s (j+1)),
    eventually_size Λ δ lp dp (L s (j+1) T)] with n kn size
  obtain ⟨x,xp,eq,two,five,big,large⟩ := size
  let rhs := (1+ε)*(1/2)*(n:ℝ)^(5/3:ℝ)
  change (extremalNumber n (pattern P):ℝ) ≤ rhs
  rw [← Fintype.card_fin n]
  apply (extremalNumber_le_iff_of_nonneg _ (show 0 ≤ rhs by unfold rhs;positivity)).mpr
  intro G dec h
  have changeDec : dec = (fun a b => Classical.propDecidable (G.Adj a b)) := Subsingleton.elim _ _
  subst dec
  have sp : 0 < s := by
    by_contra! l
    have z : s = 0 := by omega
    subst s
    obtain ⟨e,u,_⟩ := missing G P h Fin.elim0 (fun i => Fin.elim0 i)
    obtain ⟨i,_⟩ := u.2
    exact Fin.elim0 i
  obtain ⟨H,sub,cap,loss⟩ := cut n G h
  have free : (pattern P).Free H := fun q => h (q.mono_right sub)
  rw [two] at cap
  have deg (a) : H.degree a ≤ ⌈Λ*x^2⌉₊ :=
    Nat.cast_le.mp ((cap a).trans (Nat.le_ceil _))
  have ok := budget H b sp free j _ deg large Λ x δ eq cap jp kn enough
  have r := finish H x δ xp dp eq big ok
  rw [five] at loss
  unfold rhs
  rw [five]
  unfold δ at r
  linarith! only [r,loss]
